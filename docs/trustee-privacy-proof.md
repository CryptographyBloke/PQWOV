# T-PRIV-3：门限 winner-only 隐私（含真实恶意预处理）与安全声明层级（扩域基线）

取代 spec §12.2 的 T-PRIV-2（理想 F_Offline）与 §18 的 T-HNDL（半诚实 OLE）。
预处理：`docs/preprocessing-proof.md`。QROM 部分：`docs/extraction-assumptions.md`。具体界：原研究档案。

## 1. 模型

**参与方**：
- 投票者：任意多个，可恶意；
- 受托人 T₁..T_a：静态腐化集合 C，|C| ≤ a − 1；
- 发布者：运营公告板，恶意。
- 审计员：只读。

**通信**：
- F_BB：认证、仅追加、共视的公告板。发布者可以延迟、丢弃或在密封前排序，但**不能分叉**（向不同参与方展示不同内容）。
- 受托人之间的点对点信道：只要求认证，不要求机密性。OLE 消息本身是 RLWE 密文；PoK 转录的隐私是统计的或基于 RLWE（§4.3）。
- 消息调度与 abort 由敌手控制。

**腐化方状态**：腐化参与方的完整内部状态从一开始就属于敌手。

**理想功能 F_PQWOV**（spec §6.4、§10）：
- 敌手选定被接受的选票集合（受诚实投票者包含检查约束）；
- 腐化投票者的输入由提取得到；
- 输出 L ∥ b，其中 L = (pp, ctx, m, nullifier 列表, 参与与权重（保守地视为公开）, 腐化方输入与状态)，b = [W ≥ τ]；
- 敌手可在看到 b 后 abort（不提供公平性）；
- 每个 (ctx, seal) 只有一次谓词查询。

**规则层假设**（非密码学强制）：
- §6.7 (iv)：诚实受托人对同一 ctx 只运行一次 DtD，τ 固定在 ctx 中。
- 发布者若排除诚实选票，会改变 b 所在的集合；这是理想功能允许的行为（敌手选择被接受的集合）。
- 关键节点（pivotal voter）泄露属于理想输出。

## 2. 定理 T-PRIV-3（S-CLASSICAL）

**陈述**：在经典 ROM 中，对静态腐化 ≤ a − 1 个受托人、任意投票者与恶意发布者的 PPT 敌手，Π_PA-DtD v0.4（spec §21：Π_MalOLE 预处理 + v0.3 在线阶段）以 security-with-abort 实现 F_PQWOV。

**前提**：
1. RLWE：选票与密钥（N = 4096，Goldilocks）；OLE（n = 2^14，log q = 222）；
2. Ligero 的 ZK 与知识（ROM 中直线抽取），MultiShotZK / Binding；
3. T-OLE-MAL；
4. 牺牲检查可靠性（Lean `sacrifice_card_le_one`、`sacrifice_prob_le`、`fs_grinding_bound`）；
5. SHA-512 / Poseidon2 抗碰撞；
6. F_BB 不分叉；§6.7 规则。

**优势界**：见 原研究档案 的 privacy 部分。

**状态**：PROVED ON PAPER（CONDITIONAL）。已形式化的组件：
- `openings_indep`（自适应掩码开启独立）
- `disclosure_masking` / `statement_masking`
- `sacrifice_value` / `sacrifice_card_le_one`
- `ole_then_beaver`

### 2.1 模拟器

- 模拟器替诚实受托人生成长期密钥 s_h（它们不是 F_PQWOV 的输入）。
- 预处理阶段，模拟器**诚实执行**诚实方的 Π_MalOLE 代码，使用新鲜随机数（预处理不含投票输入）。
- 其余步骤按以下混合序列进行。

### 2.2 混合序列

- **H0**：真实执行。
- **H1（证明模拟）**：诚实方的全部 Ligero 证明由 ZK 模拟器生成，并对 RO 编程，包括 π^K、π^B（代诚实投票者）以及 shot-0 / shot-1（MultiShotZK）。
  - 差距 ≤ #证明·ε_ZK + 加盐叶子项。
- **H2（腐化见证抽取）**：腐化受托人公布 root 时，直线抽取其见证 w_c：经典模型中观察 RO 查询，QROM 中用引理 QE-1。
  - 腐化投票者公布选票时，抽取 (cred, v, w)。
  - 抽取失败而证明仍被接受的概率 ≤ ε_KS。
- **H3（预处理隐私）**：按 `malicious-preprocessing.md` §6.2 的 H1–H3 替换诚实方的 OLE 消息：
  - 诚实发送方的响应 → S_PoK2(p, C, 0, y)，y 均匀；
  - 诚实接收方的密文 → Enc(0)，PoK1 → 模拟；
  - 腐化方的有效输入 (r̄, b̄)、x̄ 由分叉重绕抽取（**经典**）。

  此后，在"未被 Doom"的三元组上，诚实三元组份额 (a_h, b_h, x′_h, y′_h) 在敌手视图下均匀且独立。偏离的三元组映射到 Doom，相应会话在牺牲检查处以 ≥ 1 − ε_sac 的概率 abort，而且发生在任何含输入的开启之前。
- **H4（牺牲开启）**：
  - ρ_h、σ_h 由新鲜的 x′_h、y′_h 掩码，替换为均匀值；
  - Z_h := (χδ − δ′) − Σ_c Z̃_c，其中 Z̃_c 由 H2 抽取的见证算出，δ、δ′ 由 H3 抽取的偏离算出；
  - 依据：Lean `openings_indep`、`sacrifice_value`。
- **H5（延迟验证审计）**：诚实方的 Beaver 开启 d_h = x_h − a_h、e_h = y_h − b_h 逐层替换为均匀值。
  - 掩码 a_h、b_h 是只在该门使用一次的新鲜三元组分量。`openings_indep` 允许导线值以任意方式依赖此前的全部公开开启，所以即使腐化方此前发送了错误开启（错误掩码）、使用了偏移输入（A-SHIFT），或在之后按错误值继续计算，诚实方此后的开启**仍然**均匀。
  - **结论**：shot-0 验证之前的全部中间通信，都可以在不知道诚实输入的情况下模拟。即使最终验证拒绝，此前公开的消息也不泄露诚实输入。因此**无需修改延迟验证的顺序**。
  - 唯一必须"先验证后发布"的是输出份额：T-PRIV-2 的 H4 已说明，若在 shot-0 验证前发布 out_h，A-SHIFT 会让 out_h 编码另一个谓词。实现中保持两阶段输出（`pa.rs`、`mpnode` 的阶段 7 → 8）。
- **H6（输出）**：只有全部 shot-0 证明都被接受时，才进入输出阶段。
  - 此时由 R_mpc 的可靠性、牺牲检查与 T-ARC-2，腐化方的有效输入等于正确舍入份额，三元组良构。
  - 令 out_h = b − Σ_c õut_c，b 来自 F_PQWOV。
  - 腐化方随后若发布错误的 out_c，其 shot-1 证明失败，公开 abort 并归责。这对应理想功能"看到 b 后 abort"。
- **H7（RLWE）**：
  - b_h = A s_h + e_h 替换为均匀（单样本、三元秘密）；
  - 诚实选票密文替换为均匀（秘密 u，两样本）；
  - 此时 s_h 与诚实投票均不再出现。
- **H8**：诚实投票 V₀ → V₁（b 与 L 相同），分布相同。

### 2.3 任务 §5 检查清单的对应

| 检查项 | 处理 |
|---|---|
| MPC 中间开启 | H4、H5（掩码均匀，自适应） |
| 错误输入和错误掩码 | H5（诚实开启仍均匀）。正确性由 shot-0 验证在输出前强制 |
| 恶意预处理 | H3（T-OLE-MAL）。Doom ⇒ 在任何输入开启之前 abort |
| shot-0 验证之前的全部中间通信 | H1、H4、H5 |
| 错误开启之后的继续计算 | H5（`openings_indep` 的自适应性） |
| 选择性 abort | 输出前诚实消息与输入无关 ⇒ abort 决定与诚实输入无关。Doom 的 abort 只由敌手自己的偏离决定（`malicious-preprocessing.md` §6.2 H3） |
| 重复释放 | 同一 (ctx, seal) 重跑得到相同的 b（理想输出），新三元组逐会话混合 |
| 同一密封板不同 τ 的查询 | §6.7 (iv)（规则，非密码学强制）。理想功能每个 ctx 只给一个 b |
| 跨会话的密钥与承诺复用 | 长期密钥 s_h 只出现在零知识证明与不公开的舍入中。Ligero 承诺、OLE 密钥与三元组每个会话都是新的（M5、§21），逐会话混合 |
| 腐化方的完整允许状态 | 静态腐化，模拟器在 H2/H3 中拥有它们 |

## 3. S-HNDL（T-HNDL-2）

**游戏**：
- 执行期间，敌手为经典 PPT，按 §1 的模型行动（腐化 ≤ a − 1 个受托人）。
- 执行结束后，QPT 区分器 D 获得全部允许的历史记录（公告板、全部证明，如被记录则还有点对点 OLE 消息）、腐化方状态，以及对（被编程的）RO 的量子访问。D 区分 V₀ 与 V₁。

**定理 T-HNDL-2**：|Pr[D → 1 | V₀] − Pr[D → 1 | V₁]| 不超过以下各项之和：
- ε_RLWE^Q：选票、密钥与 OLE 实例的量子困难性；
- ε_stat：电路隐私、PoK 泄露引理、Ligero 统计 ZK、加盐隐藏；
- ε_prog：执行期 RO 编程点（FS 输入含高熵承诺）对事后量子访问的不可察觉性，由 GHHM21 的界给出（p_max ≤ 2^-512）；
- #session·ε。

**证明**：沿用 §2 的混合序列，执行期的模拟器是经典的（可以重绕）。所有计算性步骤都只用 RLWE（量子困难），其余步骤是统计的，所以对事后量子区分器同样成立。

**状态**：PROVED ON PAPER（CONDITIONAL）。

**前提与边界**：
- 诚实受托人会话后不泄露 s_h，诚实方擦除 OLE 密钥（每会话新生成）。
- 若部署中存在经典 KEM（例如 TLS）保护的信道，其内容在 HNDL 下视为公开：本协议不依赖信道机密性，所以不受影响。
- 全部 a 个长期密钥份额日后泄露 ⇒ 所有历史选票都可解密。**无前向安全**，不作此主张。

## 4. S-PQ-ACTIVE

**要求**：执行期 QPT 敌手。需要：
1. 引理 QE-1：PROVED ON PAPER，用于 π^B 与受托人承诺的执行中抽取；
2. PO-MS-1：PROVED ON PAPER；
3. 全部 FS 证明在 QROM 中可靠：Ligero 由 CMS19 给出，参数满足；PoK1/PoK2 需 ℓ = 19；牺牲磨削由 Lean `sacrificeGrind_le` 给出；
4. **PO-QROM-OLE**：PoK2 的执行中抽取，**OPEN**；
5. 认证信道与公告板使用 PQ 签名（部署假设）。

**结论**：
- S-PQ-ACTIVE 在 **F_Offline^mal-混合模型**中为 PROVED ON PAPER（CONDITIONAL：QE-1、PO-MS-1 的胶合论证）。
- 使用真实 Π_MalOLE 时为 **OPEN**。
- 不使用"后量子困难性 + 经典模拟"直接推出主动量子安全。

## 5. 安全声明层级（对应任务 §6.3）

| 层级 | 定义 | 假设 | 定理 | 状态 | 实现对应 |
|---|---|---|---|---|---|
| S-CLASSICAL | 经典主动敌手下的接受结果正确性（全部受托人可恶意）与门限隐私（≤ a − 1） | ROM；RLWE；Ligero 知识 / ZK；T-OLE-MAL；SHA-512 / Poseidon2 抗碰撞；F_BB | T-ARC-2（Lean，数学部分已证）+ T-PRIV-3 | 正确性：FORMALLY PROVED（数学）+ CONDITIONAL（提取）；隐私：PROVED ON PAPER（CONDITIONAL） | `pa.rs`、`mole.rs`、`mpnode`；E2/E6 攻击测试 |
| S-HNDL | 执行期经典 + 事后 QPT 区分器 | 上述 + RLWE 量子困难 + GHHM21 | T-HNDL-2 | PROVED ON PAPER（CONDITIONAL） | 同上；参数见 `budget.json` |
| S-PQ-ACTIVE | 执行期 QPT，正确性与隐私 | QROM；CMS19；DFMS21；GHHM21；PQ 签名 | 正确性：CMS19 + `sacrificeGrind_le` + T-ARC-2；隐私：§4 | 正确性：CONDITIONAL（参数满足）；隐私：F_Offline^mal-混合模型中 PROVED ON PAPER，真实预处理下 **OPEN**（PO-QROM-OLE） | 同上（ℓ = 19 的 PoK 配置） |
