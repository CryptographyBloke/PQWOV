# PQ-WOV 规范 v0.5（基域会话实验）— 构造 Π_PA-DtD（Publicly Auditable Decrypt-to-Decision）

> **版本说明（基域会话实验）**：§26–§29 为 v0.5 新增：
> - 精确离散高斯采样与具体预算；
> - F_p 三元组与 κ = 5 重牺牲（v0.5 默认配置）；
> - 安全层级 v0.5（HNDL 精确定义）；
> - 状态表 v0.5。
>
> v0.4 保持可复现（`mpnode --mpc ext --profile v04`，`bench2 --offline malole_v04`）。§21.4 补充了组合范围；§23 的 τ 改为任意长度。

> **版本说明（扩域基线）**：§21–§25 为 v0.4 新增（恶意安全预处理 Π_MalOLE 与 F_Offline^mal、T-PRIV-3 与安全层级、封存公告板与验证模式、具体安全预算、状态表 v0.4）。§17 的半诚实 RLWE-OLE 保留为对照（`--offline ole`），不再是默认预处理；§16 的 t = 866 被 §24.2 的 t = 899 取代。

> **版本说明（无发牌者预处理原型）**：§14–§20 为 v0.3 新增（多 shot 规则、完整选票关系、量子安全参数、去发牌者预处理、HNDL、数据可用性、状态表 v0.3）；§9 的 F_{p^3}/SHA-256 参数被 §16 取代。
> **版本说明（公开审计原型）**：§1–§8 为 v0.1（Λ-DtD，早期计票原型）原文，保留作语义、选票与安全目标的基础；
> 其中被 v0.2 取代的部分：模数 `q = 2^64` → Goldilocks 素数（§9）；§4.4 RoundShare → T-RPS-G（§11.3）；
> §4.5 DecCirc（借位比较器）→ DecCirc-D（公开阈值平移 + MSB，§11.5）；§4.6 Π_DMPC-LCG（半诚实格条件门，**弃用**）→
> 可公开审计的决策 MPC（§11.5）；§5 PublicVerify → §11.7；§7 状态表 → §13。新内容见 §9–§13。

本文件是 PQ-WOV 定义、算法、假设与定理陈述的**唯一权威来源**。推导见 `docs/`；Lean 与原型在注释中引用本文件小节号。状态标签区分机器验证、书面证明、实验验证和待证义务。

## 1. 记号

- `λ`：计算安全参数（目标 128-bit 经典 core-SVP）；`κ_s`：统计安全参数。
- `R_q = Z_q[X]/(X^N + 1)`，`q = 2^{log q}`（v0.1：`log q = 64`，`N = 4096`）。`‖·‖∞` 取中心代表元。
- `χ_s`：`{−1,0,1}` 均匀三元分布；`χ_e = CBD(η)`（`|·| ≤ η`，v0.1：`η = 2`）。
- trustees `T_0 … T_{a−1}`（v0.1：a-of-a 加性；`T_0` 为相位份额中携带 `c0` 的指定成员，无额外权限）。
- 板 `BB`：有序、仅追加；`H(dom, ·)`：域分离、长度前缀的 SHA-256（实现中；PQ 版本可用 SHA3/SHAKE）。

## 2. 功能与决策规则

对注册快照中的凭证 `c`（权重 `w_c ∈ [0, 2^{L_w})`），接受的选票集合 `S`（每个凭证至多一张），投票 `v_c ∈ {0,1}`：

```
W = Σ_{c∈S} v_c · w_c ,        b = [W ≥ τ] .
```
`τ` 在投票开始前固定于上下文 `ctx`。唯一规定的输出是 `b`（加上 §6.4 列出的允许泄露）。

## 3. 参数与 SetupValid 算术条件

| 参数 | 含义 | 取值规则（`prototype/src/params.rs::derive`） |
|---|---|---|
| `n` | 选票容量 | 任意 `n ≥ 1`（不要求 2 的幂） |
| `a` | trustees 数 | v0.1 a-of-a |
| `β, K` | limb 位宽与个数 | 最小 `K` 使下列条件成立，`β = ⌈L_w / K⌉` |
| `ℓ_p` | 每 limb 明文位数，`M = 2^{ℓ_p}` | 最小 `ℓ_p` 使 `n(2^β − 1) < 2^{ℓ_p}` |
| `γ` | 保护位，`G = 2^γ` | `γ = ⌈log₂ a⌉ + 1`（`G ≥ 2a`） |
| `r` | 舍入位移，`P = 2^r` | `r = log q − ℓ_p − γ` |
| `Δ` | 明文缩放 | `Δ = P·G = q / M` |
| `ℓ` | DMPC 输入字宽 | `ℓ = ℓ_p + γ` |
| `L'` | 重组宽度 | `L' = ⌈log₂ n⌉ + L_w + 1`；要求 `τ < 2^{L'}` |
| `B_ballot` | 单票最坏噪声 | `2·N·a·η + η`（`‖e u + e1 − e2 s‖∞`，`e = Σ e_j`, `s = Σ s_j`） |
| `B` | 聚合最坏噪声 | `n · B_ballot` |

**SetupValid**（公开可检）：
- C1 `ℓ_p + γ + r = log q`；
- C2（无 limb 回绕）`n(2^β − 1) < 2^{ℓ_p}`；
- C3（RPS gap）`2B + aP < GP`；
- C4 `βK ≥ L_w`；C5 `K ≤ N`；
- C6 每个 trustee 的密钥贡献 `b_j` 附带有效短性证明 `π^K_j`（PO-ZK-K）；`pk = (A, Σ_j b_j)`，`A` 由公开种子导出；
- C7 bit key 同理（§4.6），且 `a·C_flood + B_open < Δ_2/2`；
- C8 上下文 `ctx = (poll, rt, τ, H(pk), H(pk_2), n, params)` 在投票开始前固定并上链/公告。

## 4. 算法

### 4.1 KeyGen（无 dealer 的加性 DKG）
`A ← H_expand(seed)`；每个 `T_j`：`s_j ← χ_s^N`，`e_j ← χ_e^N`，**先承诺** `H("kc", j, b_j)`，全部承诺到齐后再发布 `b_j = A s_j + e_j` 与 `π^K_j`（关系 `R_key = {(A, b_j; s_j, e_j) : b_j = A s_j + e_j, ‖s_j‖∞ ≤ 1, ‖e_j‖∞ ≤ η}`，需为知识证明）。`pk = (A, b = Σ_j b_j)`，对应秘密 `s = Σ_j s_j`（Lean `joint_pk`）。
承诺-揭示与知识证明共同阻止 rogue-key 攻击（腐化方令 `b_C = A s' + e' − b_h` 以获得已知陷门的 `pk`）：没有 `s_h` 就无法对 `b_C` 给出短秘密的知识证明。近似可靠性（松弛开启）的 NIZK 需要相应放宽 C3 中的噪声界（PO-ZK-K）。

### 4.2 Register / BallotGen / BallotVerify
- **Register**（快照，可信公开输入，同 WOV）：凭证秘密 `σ_c`，叶子 `H("leaf", H("cred", σ_c), w_c)`，Merkle 根 `rt`。
- **BallotGen**`(pk, ctx, σ, w, path, v)`：`x = v·w`；limbs `x_k = ⌊x / 2^{βk}⌋ mod 2^β`；`u ← χ_s`，`e1, e2 ← χ_e`；
  `C = (b·u + e1 + Δ·Σ_k x_k X^k ,  A·u + e2)`；nullifier `ν = H("nf", σ, poll)`；证明 `π^B` 对关系
  ```
  R_ballot = { (pk, rt, poll, C, ν ; σ, w, v, path, u, e1, e2) :
       v ∈ {0,1} ∧ 0 ≤ w < 2^{L_w} ∧ MerkleVerify(rt, H("leaf",H("cred",σ),w), path)
     ∧ ν = H("nf", σ, poll) ∧ ‖u‖∞ ≤ 1 ∧ ‖e1‖∞,‖e2‖∞ ≤ η
     ∧ C = Enc(pk, limbs(v·w); u, e1, e2) }
  ```
  `π^B` 必须是**模拟可提取**的 PQ NIZK，并把 `ν`、`ctx` 绑定为 Fiat–Shamir 标签（防复制/重放）。PO-ZK-B。
- **BallotVerify**`(ctx, BB, (C, ν, π^B))`：验证 `π^B`；`ν` 未出现；计数 < n。原型以 witness 检查替代 `π^B`（`ballot::relation_check`）。

### 4.3 Seal / Evaluate
- **Seal**：`acc_0 = H("acc0", H(ctx))`，`acc_i = H("acc", acc_{i−1}, H(ballot_i))`；`seal = H("seal", H(ctx), acc_m, m)`。
- **Evaluate**（公开、确定性）：`C_agg = Σ_i C_i + (⌊Δ/2⌋·Σ_{k<K} X^k, 0)`。
  正确性（Lean `agg_phase`, `phase_addConst`）：`phase_s(C_agg)_k = Δ·S_k + Δ/2 + e_k`，`S_k = Σ_i x_{i,k}`，`|e_k| ≤ B`（需 PO-NORM）。

### 4.4 RoundShare（本地，结果**从不发布**）
对 `k < K`：`φ_{j,k} = [j = 0]·c0_k − (c1·s_j)_k mod q`；`h_{j,k} = ⌊(φ_{j,k} + P/2) / P⌋ mod 2^ℓ`。
`T_j` 将 `h_{j,k}` 作为私有输入提交给 Π_DMPC，并给出 `π^T_j` 证明：
```
R_share = { (A, b_j, C_agg, Inp_j ; s_j, e_j, ρ_j) : b_j = A s_j + e_j ∧ ‖s_j‖∞ ≤ 1 ∧ ‖e_j‖∞ ≤ η
          ∧ ∀k: h_{j,k} = RoundShare_j(C_agg, s_j)_k ∧ Inp_j = InputCommit(bits(h_j); ρ_j) }
```
（PO-ZK-T；`InputCommit` 由 Π_DMPC 的实例决定，在 LCG 实例中为 bit key 下的 LWE 加密。）

**定理 T-RPS**（§7）：若 C1–C3 成立且 `Σ_j φ_{j,k} ≡ Δ S_k + Δ/2 + e_k (mod q)`、`|e_k| ≤ B`，则 `⌊(Σ_j h_{j,k} mod 2^ℓ) / 2^γ⌋ = S_k`。

### 4.5 DecCirc（决策电路）
输入：`a × K` 个 `ℓ` 比特字 `h_{j,k}`（LSB 优先）。
1. 每个 limb：`Σ_j h_{j,k} mod 2^ℓ` —— Wallace 层（相邻三元组做 3:2 压缩，余项透传）直到 ≤ 2 个操作数，再用 ripple（证明版）或 Sklansky（低深度版）加法器；
2. 去掉低 `γ` 位得 `S_k`（`ℓ_p` 比特）；
3. 将 `S_k` 放到偏移 `βk`、宽度 `L'` 的向量（越界截断、补零）；多操作数相加得 `W mod 2^{L'}`；
4. 输出 `[τ ≤ W]`：公开 τ 的借位链（1 乘法/比特；证明版）或 generate/propagate 树（低深度版）。
成本模型：每个乘法 = 一个安全乘积；仿射运算免费；常量折叠。

### 4.6 Π_DMPC
**理想功能 `F_DMPC`**（带 abort）：接收每个 `T_j` 的输入（及其承诺 `Inp_j`），计算 `b = DecCirc(·)`，先把 `b` 交给敌手，敌手可选择 `deliver` 或 `abort`，然后公布 `b` 或 `⊥`。要求：实现对**承诺输入**公开可验证（全部 trustees 恶意时，接受的 `b` 仍等于 `DecCirc(承诺的输入)`；PO-DMPC）。

**实例 Π_DMPC-LCG（早期计票原型 原型，半诚实；v0.2 已弃用，见 §11.5 与 原研究档案 X7）**：bit key 为 §4.1 同构的 RLWE 密钥（`N_2 = 4096`，`q_2 = 2^64`），LWE 样本由 RLWE 密文 sample extraction 得到；明文空间 `Z_3`，`Δ_2 = ⌊2^64/3⌋`。
- 输入：`T_j` 加密 `bits(h_j)`（打包 RLWE，公开提取）。
- 乘法门 `xy`（`x, y ∈ {0,1}`）：`X_0 = Enc(x)`，`Y_0 = 2·Enc(y) − 1`；依次每个 `T_j`：`(X, Y) ← (σ_j X + Enc(0), σ_j Y + Enc(0))`，`σ_j ← {±1}`；flooded 门限打开 `y' = σ(2y−1)`；`Z = 2(X_0 + y'·X_a)`（`= Enc(4xy) = Enc(xy)` mod 3）。
- 刷新：每个 `T_j` 发布 `Enc(r_j)`（`r_j ← Z_3`），flooded 打开 `m = xy + Σ r_j`，`Z' = (0, mΔ_2) − Σ Enc(r_j)`。
- flooded 打开：`d_j = [j=0]·b − ⟨a, s^{(2)}_j⟩ + E_j`，`E_j ← U[−C, C]`，`C = 2^{58}`。
- 恶意安全所需证明（PO-ZK-G）：符号一致性、再随机化噪声界、份额正确性与 flooding 界、刷新掩码良构性。

### 4.7 Release 与执行授权
发布 `(seal, H(C_agg), {π^T_j}, transcript_DMPC, b)`，`H(T)` 为全 transcript 哈希。执行层：PQ 签名（如 ML-DSA）的验证机构证明，或链上验证 PublicVerify 的简洁证明（OPEN）。链层（L1/L2 交易签名）不在应用层安全边界内。

## 5. PublicVerify

```
Accept = SetupValid ∧ Admission ∧ Binding ∧ Aggregate ∧ Shares ∧ DMPC ∧ Claim
```
- Admission：重放全部 `BallotVerify`（证明、nullifier 唯一、容量）；
- Binding：由有序选票重算 `seal` 并与上下文、公告值一致（拒绝替换、遗漏、注入、重排、重随机化）；
- Aggregate：重算 `C_agg` 并比对 `H(C_agg)`；
- Shares：验证 `π^T_j` 对 `(C_agg, b_j, Inp_j)`；
- DMPC：重放全部仿射运算、验证每步证明与开启；
- Claim：`b ∈ {0,1}` 与 transcript 输出一致，`H(T)` 匹配。
原型实现：SetupValid（C1–C5）、Admission（witness 替代）、Binding、Aggregate、Claim；Shares/DMPC 证明标记为未实现。

## 6. 安全模型

### 6.1 敌手与模型
- 敌手为 QPT；S1/S2/S4 下可控制全部 trustees、publisher、任意投票者与网络（受 SetupValid 与真实链视图约束）；S3 下静态主动腐化 `f < a` 个 trustees 与任意投票者，控制调度与 abort。
- 通信：认证的共视广播（PQ 签名 + 非多义中继），与 WOV (A6) 同构；链视图真实。
- 随机预言：经典 ROM 证明不得直接解释为 QROM；所有基于 Fiat–Shamir 的组件在主动量子模型下需 QROM 论证（PO-QROM）。

### 6.2 S1 选票合法性
游戏 `G^{BV}`：敌手输出被 `Admission` 接受的板。敌手获胜若不存在单射 `ι : 接受的选票 → 已注册凭证` 与 `v_i ∈ {0,1}`，使每张选票的明文 limbs 等于 `limbs(v_i w_{ι(i)})`。
目标：`Adv ≤ n·ε_KS(π^B) + ε_CR(H)`。值部分与唯一性部分由 Lean `validContribution_zero_or_weight`、`cred_injOn`、`tally_le_registered` 给出（条件于提取）。

### 6.3 S2 结果正确性（全部 trustees 可恶意）
游戏 `G^{ARC}`：敌手控制全部 trustees、publisher、投票者；输出 `(BB, T, b̂)`。敌手获胜若 `Accept = 1` 且 `b̂ ≠ [Σ v_i w_{ι(i)} ≥ τ]`（`ι, v` 由 S1 的提取给出）。
目标：`Adv ≤ n ε_KS(π^B) + a ε_KS(π^K) + a ε_KS(π^T) + ε_sound(DMPC) + ε_CR`。
机器证明部分：T-ARC（Lean `accepted_result_correct`）在 NIZK 提取与 DMPC 可靠性的显式假设下证明结论；概率部分未形式化。

### 6.4 S3 门限 winner-only 隐私
理想功能 `F_PQWOV`：接收 ctx；接收每个合法投票者的 `(cred, v)`（腐化投票者的输入由提取得到）；输出给所有人：
`L = (pp, ctx, 接受选票数 m, nullifier 列表, 每张选票对应的权重与参与（保守地视为公开）, 腐化方的输入与状态, b)`，并允许敌手在看到 `b` 后 abort。
安全定义：对任意 QPT 敌手（腐化 `f < a` trustees + 任意投票者），存在 QPT 模拟器使真实 transcript + 腐化状态与理想世界不可区分。
不可区分形式（便于游戏证明）：对任意两组诚实投票向量 `V_0, V_1`（相同参与与权重、相同 `b`），敌手区分优势可忽略。
**注**：`b` 本身蕴含的泄露（pivotal voter）属于理想输出（WOV §5 同）。

### 6.5 S4 精确板绑定
Binding 检查使接受的输出与 `(poll, rt, τ, pk, pk_2, 有序选票集合, seal)` 唯一对应，除外 `ε_CR`。不允许公开重随机化（v0.1 不提供重随机化接口）。

### 6.6 S5 后量子安全
- **HNDL**：投票结束后 QPT 敌手获得全部公开记录（可选：`f < a` 腐化状态）。隐私应归约到 RLWE（ballot key 与 bit key）+ 统计项（flooding、ZK 的统计/完美性）。不依赖签名或随机预言的可编程性（若 NIZK 为统计 ZK）。
- **主动量子**：S1/S2 需 NIZK 在 QROM 下的知识可靠性（Ligero 经 BCS 变换的 QROM 可靠性见 [PQK] §3 Thm 1 引述）；认证广播需 PQ 签名；S3 需模拟在 QROM 下成立（直线提取或可接受的 rewinding）。

### 6.7 解密授权边界
诚实 trustee 只在以下条件下运行 RoundShare 与 Π_DMPC：(i) `seal` 与本地重放一致；(ii) `C_agg = Evaluate(sealed board)`（本地重算）；(iii) `τ` 取自固定 ctx；(iv) 每个 ctx 只执行一次（防止用不同 τ 或不同板反复调用 DMPC 获得多比特泄露）；(v) DMPC 只输出 `DecCirc` 的输出线，不提供通用解密接口。恶意 trustees 可以 abort（可用性损失）但不能在没有诚实 trustee 份额的情况下得到任何与 ballot key 有关的解密。

## 7. 定理与证明义务

| ID | 陈述 | 状态 | 证据 |
|---|---|---|---|
| T-SEM | 合法贡献为 0 或权重；`W ≤ n(2^L−1)`；无回绕；`(W+2^L−τ)/2^L = [W≥τ]`；limb 聚合精确 | FORMALLY PROVED | `lean/PQWOV/Semantics.lean` |
| T-PHASE | 相位线性、加密相位恒等式、聚合相位、相位份额之和、联合公钥（任意交换环） | FORMALLY PROVED | `lean/PQWOV/Phase.lean` |
| PO-NORM | `‖e u + e1 − e2 s‖∞ ≤ 2Naη + η`（负循环卷积范数界） | PROVED ON PAPER（标准）；未形式化 | 原型测试 `enc_phase_and_noise_bound` |
| T-RPS | 舍入相位份额精确恢复 `S_k`（任意偶数 P, G） | FORMALLY PROVED | `rps_exact`, `rps_decision`, `decrypt_exact` |
| T-CIRC | DecCirc（Wallace + ripple + 借位比较）输出 `[τ ≤ Σ 2^{βk} S_k]` | FORMALLY PROVED | `decCirc_correct`, `addMany_spec`, `geqPub_spec` |
| T-CIRC-LD | 低深度变体（Sklansky + 树比较）等价 | EXPERIMENTALLY VALIDATED | 穷举（≤5 位 × ≤4 操作数；比较器 ≤7 位）+ 随机测试 |
| T-ARC | 在 NIZK 提取、DMPC 可靠性与 C2/C3 下，接受的 `b` 等于真实决策 | FORMALLY PROVED（条件化；假设显式） | `accepted_result_correct`；非空性实例 `tarc_instance` |
| L-SHARE | 加性分享：任意缺一方的视图对应唯一分享 ⇒ 与秘密独立 | FORMALLY PROVED | `share_unique_completion`, `share_view_count` |
| L-SMUDGE | `TV(U[−C,C], δ + U[−C,C]) ≤ |δ|/(2C+1)` | FORMALLY PROVED | `smudge_tv_le` |
| T-PRIV | S3：Λ-DtD 在 `F_DMPC`-混合模型中实现 `F_PQWOV` | CONDITIONAL（书面证明草图 §8；依赖 RLWE、PO-ZK-*, PO-DMPC） | 本文件 §8 |
| T-HNDL | HNDL 隐私归约到 RLWE + 统计项 | CONJECTURED（草图） | §8 |
| PO-ZK-B/K/T/G | 四类 PQ NIZK 的构造、规模与 QROM 可靠性 | OPEN | — |
| PO-DMPC | 对承诺输入公开可验证、恶意安全的 PQ DMPC | OPEN（半诚实 LCG 实例 EXPERIMENTALLY VALIDATED） | `prototype/src/gates.rs` |
| PO-FLOOD | LCG 实例统计安全 ≥ 40 bit（总） | OPEN：q2=2^64 时最坏 κ_s≈32/开启，总 SD 界 2^{-18…-25} | 原研究档案 E3 |
| PO-SHAMIR | t-of-a（素数 q 或 Galois 环）下的 T-RPS 推广 | OPEN | — |
| PO-QROM | 所有 FS 组件的 QROM 论证 | OPEN | — |
| PO-DA | 64 KiB 选票的链上/链下数据可用性与 gas | OPEN | — |
| PO-PARAM | 参数的完整 lattice-estimator 评估（非仅 core-SVP primal/简化 dual） | OPEN（core-SVP 已做，Kyber-512 校准） | 原研究档案 |

## 8. S3 证明草图（T-PRIV，CONDITIONAL）

腐化集合 `C`（`|C| < a`），取诚实 trustee `h ∉ C`。
- H0：真实执行。
- H1：诚实方的所有 NIZK 由模拟器生成（ZK；QROM 下需 PO-QROM）。
- H2：用 `F_DMPC` 替换 Π_DMPC（PO-DMPC 的模拟安全）；腐化 trustees 的 DMPC 输入由 DMPC 模拟器提取，`π^T` 的可靠性保证它们等于正确舍入份额，否则只能导致 abort。
- H3：令 `F_DMPC` 直接由挑战者已知的明文票计算 `b`。由 T-RPS + T-CIRC（精确，非概率），H3 与 H2 的 `b` 相同。此后 `s_h` 只出现在 `b_h = A s_h + e_h` 中。
- H4：把 `b_h` 换成均匀（RLWE，秘密 `s_h`）；于是 `pk` 均匀（腐化方贡献不影响）。
- H5：诚实投票者的密文 `(b u + e1 + Δm, A u + e2)` 换成均匀（RLWE，秘密 `u`，两样本）；DMPC 中诚实方输入密文在 bit key 下同理（需 bit key 的对应论证）。
- H6：诚实票 `V_0 → V_1`（相同 `b`）不改变分布。腐化投票者的输入由 `π^B` 提取（模拟可提取 NIZK，防止复制/相关票）。
剩余：flooding 的统计项（L-SMUDGE × 开启次数）、abort 的选择性（理想功能允许看到 `b` 后 abort）。
**关键结构性事实**：ballot key 下没有任何解密份额或掩码值被发布，因此该草图不需要 ballot key 的 flooding 项。

---

## 9. v0.2 参数与编码（Π_PA-DtD）

| 参数 | v0.2 取值 / 规则（`prototype/src/pa.rs::PaParams::derive`） |
|---|---|
| `q` | Goldilocks 素数 `p = 2^64 − 2^32 + 1`（RLWE 模数 = 证明系统基域；`R_q` 中运算可直接表示为 `F_p` 线性约束） |
| `N, χ_s, χ_e` | `N = 4096`，三元秘密，`CBD(2)` 噪声（同 v0.1） |
| `β, K, ℓ_p, M` | 最小 `K` 使 `n(2^β − 1) + c_k < 2^{ℓ_p}`；`M = 2^{ℓ_p}` |
| `γ, G, G'` | `γ = bits(a−1) + 1`，`G = 2^γ ≥ 2a`，`G' = G/2` |
| `ℓ` | `ℓ = ℓ_p + γ`（每 limb 的 MPC 输入位数） |
| `L'` | `W < 2^{L'}`；`τ ≤ 2^{L'}`；DecCirc-D 宽度 `L' + 1` |
| 编码 | 选票 limb：`enc(x) = round(q·x / M)`；平移 digit：`off_k = round(q(2c_k + 1)/(2M))` |
| 平移 | `C = 2^{L'} − τ = Σ_k 2^{βk} c_k`（radix-`2^β` digit，顶 limb 取余数；由公开 ctx 计算） |
| `B_ballot` | `2Naη + η`（PO-NORM，Lean `ballot_noise_bound`） |
| `B` | `n·B_ballot + (n+2)/2 + 1`（含 `n+1` 个舍入编码误差，Lean `encoding_error` + `encStar_spec`） |
| `D` | `2^64 − 1 − (q−1)/2 = 2^63 + 2^31 − 1`（松弛舍入关系的最大偏差，Lean `round_slack`） |

**SetupValid v0.2**：
- C2' 无 limb 回绕：`n(2^β − 1) + c_k < 2^{ℓ_p}`（∀k）；
- C3' gap：`G'·M·(2B + 1) + a·D < q·G'`（Lean `rps_general` 的 `hgap`；E1 全部 60 个配置满足，最紧为 n=1024、L_w=256、a=9：余量 0.25 bit）；
- C6' 每个 `T_j` 在 setup 时发布 `b_j` 及 `π^K_j`（R_key 的 Ligero 证明，先承诺后揭示）；
- C8' `ctx = (poll, rt, τ, H(pk), n, params, H(code))` 固定；`sid = H("sid", ctx, seal, H(C_agg), attempt)`。

## 10. 理想功能

- **`F_PQWOV`**（目标，§6.4）：输出 `L(ctx, board) ∥ b`，敌手可在看到 `b` 后 abort（不提供公平性）。
- **`F_DtD`**（解密到判定）：输入 `(ctx, seal, C_agg)`；从每个 `T_j` 接收 `go`；以联合秘密 `s = Σ s_j` 计算 `b = [Σ_k 2^{βk} Decode_k(C_agg) ≥ τ]`；先交给敌手，敌手选 `deliver/abort(blame ⊆ C)`。**只**实现一次谓词查询：同一 `(ctx, seal)` 的重复调用返回同一 `b`；不同 `τ` 需要新的 `ctx`（§6.7 (iv)）。
- **`F_Commit`**（每 trustee、每 session 一次性向量承诺）：`commit(sid, j, w)` → 公布 `root_j`；`prove(sid, j, R, x)` 公布 "`R(x, w) = 1`" 且只泄露 `R` 的公开输出。实例：Ligero（Merkle + Reed–Solomon，ROM），**同一承诺的多个 shot 共享同一个 `w`**（committed-input linkage 的来源）。
- **`F_Offline`**（预处理）：为每个乘法门向各方发放 `F_{p^3}` 上两个 Beaver 三元组的加性份额；腐化方可**选择**自己的份额（不影响正确性：牺牲检查对承诺份额公开验证）。隐私需 `F_Offline` 诚实（PO-OFFLINE）。
- **`F_DMPC`**（带承诺输入）：输入为 `F_Commit` 中各 `w_j` 的指定坐标；计算 `DecCirc-D`；输出前要求所有 shot-0 证明被接受；可 abort 且可归责。
- **`F_BB`**：认证、仅追加、共视公告板；`F_RO`：随机预言（经典 ROM；QROM 为 PO-QROM）。

## 11. 构造 Π_PA-DtD

### 11.1 KeyGen（setup）
同 §4.1，但 `q` 为 Goldilocks；`π^K_j` 为 R_key 的 Ligero 证明：`b_j = A(s⁺_j − s⁻_j) + Σ_i 2^{…}(e^{(2i)}_j − e^{(2i+1)}_j)`，`s^±, e^{(·)}` 为比特向量（三元与 CBD(2) 的比特表示）。**原型现状**：每个 session 的 shot-0 证明都包含 R_key（检出 WrongKey），setup 时的独立 `π^K_j` 尚未单独实现（同一 LinearStatement 的子集；防 rogue key 必需）。

### 11.2 Ballot
同 §4.2，编码改为 `round(q·x_k/M)`。`π^B` 原型只覆盖 RLWE 加密线性关系与比特分解（`bench2 --ballotproof`）；成员证明、nullifier、`x_k = v·w_k` 未实现（PO-ZK-B）。

### 11.3 T-RPS-G（本地舍入，**不发布**）
`φ_{j,k} = [j=0]·c0_k − (c1·s_j)_k ∈ [0, q)`（`c0 ← c0 + Σ_k off_k X^k`）；
`h'_{j,k} = ⌊(2^ℓ·φ_{j,k} + (q−1)/2) / q⌋ ∈ [0, 2^{ℓ+1})`，`ρ_{j,k} = 2^ℓ φ + (q−1)/2 − q h' ∈ [0, q)`；MPC 输入 `h_{j,k} = h'_{j,k} mod 2^ℓ`。
**定理 T-RPS-G**（Lean `rps_general`）：若 `Σ_j φ_{j,k} ≡ enc* + e (mod q)`、`|2M·enc* − q(2S+1)| ≤ M`、`|e| ≤ B`、`|q h'_j − 2^ℓ φ_j| ≤ D` 且 C3'，则 `⌊(Σ_j h_j mod 2^ℓ)/2^γ⌋ = S`。
**辅助引理地位**：两方情形即 BKS19 §3.1 Lemma 1 的确定性版本；多方 + 保护位在 MPC 内去误差的形式与 Ajax 的"本地模 Δ 约简 + mask-then-open"同族（见 原研究档案）。v0.2 将其降级为**辅助引理**。

### 11.4 R_share（显式公开输入）
公开输入 `x_j = (poll, seal, H(C_agg), C_agg 的 c1 与 c0 limb 系数, j, b_j, root_j, params, τ, sid)`；见证 `w_j`（同一 Ligero 承诺 `root_j`）：
```
R_share(x_j; w_j) = R_key ∧ R_phase ∧ R_round，其中
  R_key   : b_j = A(s⁺ − s⁻) + e(bits)，s⁺,s⁻,e-bits ∈ {0,1}               （N 个 F_p 线性方程 + 比特约束）
  R_phase : ∀k: Σ_{i<64} 2^i φ_{k,i} = [j=0]·c0_k − (c1·(s⁺−s⁻))_k  (mod p)   （φ 的比特分解；φ < 2^64 松弛）
  R_round : ∀k: 2^ℓ·φ_k + (q−1)/2 = q·h'_k + ρ_k 在 Z 上成立                （四个 32-bit 块方程 + 进位 κ ∈ [−8,7]，ρ < 2^64 松弛）
R_mpc(x_j, 公开开启; w_j)：所有牺牲开启 (ρ,σ,Z) 与 Beaver 开启 (d,e) 是 w_j 中三元组份额与输入比特（h' 的低 ℓ 位）的规定仿射函数
R_out(x_j, 公开开启; w_j)：输出份额是 w_j 的规定仿射函数（shot 1，仅在全部 shot-0 证明通过后）
```
`sid` 与全部 `root` 进入 Fiat–Shamir 转录（防跨 session 重放：E2 `ReplayProof` 6/6 检出）。
**Committed-input linkage**：MPC 的输入线就是 `w_j` 中被 R_round 约束的 `h'` 比特坐标——不存在第二个输入承诺，因此"两个独立证明的隐藏见证是否相同"的问题不出现（`SubstituteRoot` 与 `ShiftInput` 均被检出）。

### 11.5 决策 MPC（加性份额，`F_{p^3}`，`x^3 = 7`）
1. 输入：`T_j` 的输入比特 `h_{j,k,i}` 作为其自己的份额（其余方份额为 0），**无输入阶段**。
2. 电路 DecCirc-D（Lean `decCircDirect`）：每 limb `a` 个 `ℓ` 位操作数相加 mod `2^ℓ`（Wallace + ripple/Sklansky）→ 去 `γ` 位 → 放到 `βk` → 宽 `L'+1` 多操作数加法 → 输出第 `L'` 位（= `[τ ≤ W]`，Lean `decCircDirect_decision`）。算术编码：XOR `x+y−2xy`，FA 两个乘积（Lean `arithXor_bit`, `arithFA_bit`）。
3. 每门两个三元组；`χ_g = H(sid, roots, g)`；牺牲开启 `ρ = χa − x'`、`σ = b − y'`，检查 `Σ_j Z_j = 0`（`Z = χc − z' − σx' − ρy' − σρ`，Lean `sacrifice_value`；坏三元组通过概率 ≤ 1/p³，`PQWOVProb.sacrifice_prob_le`；Q 次磨削 ≤ Q/p³，`fs_grinding_bound`）。
4. Beaver 开启按层广播（Lean `beaver_correct`）。
5. 两阶段输出：先验证所有 shot-0 证明，再发布输出份额 + shot-1 证明；`b = Σ_j out_j ∈ {0,1}`。
**为什么在 `F_{p^3}` 而不是 `F_p`**：挑战必须来自 `|F| ≥ 2^{192}`（`F_{p^2}` 的域项约 2^-116/次，在 FS 磨削下不足）；若三元组在 `F_p` 而挑战在 `F_{p^3}`，牺牲开启 `ρ = χa − x'` 的三个分量会泄露 `a`。

### 11.6 L-SHARE 的适用范围（重新评估）
L-SHARE（`Security.lean`）只适用于**新鲜**加性分享/掩码：Beaver/牺牲开启的掩码是 `F_Offline` 新发的三元组分量，诚实方的广播在给定敌手视图下均匀（Lean `PQWOVProb.openings_indep`，自适应组合）。它**不**适用于相位份额：`φ_{j,k}` 是 `(C_agg, s_j)` 的确定性函数，彼此高度相关，且 `Σ_j φ_j` 等于明文相位；`φ_h` 与 `h'_h` 从不发布，其隐私来自 (i) MPC 只发布掩码值，(ii) Ligero ZK，(iii) `s_h` 的 RLWE。早期计票原型 §8 中"`φ` 为加性份额故均匀"的直觉不能作为证明步骤。

### 11.7 PublicVerify v0.2
`Accept = SetupValid' ∧ Admission ∧ Binding ∧ Aggregate ∧ ∀j Verify(π^0_j) ∧ Sacrifice(ΣZ = 0) ∧ ∀j Verify(π^1_j) ∧ Claim`。审计员只读公告板（`verify_transcript`），不需要任何秘密；E1 中 n=1024、8-bit、a=5 的审计时间 1.28 s（单线程原型）。

## 12. 安全性（v0.2）

### 12.1 T-ARC-2（接受结果正确性，全部 trustee 可恶意）
Lean `accepted_result_correct_v2`：假设 ballot 提取（`hBallot, hEnc, hν`）、PO-LINK∘(R_key∧R_phase)（`hLink`，由 `coeff_congr_link` 给出）、R_round（`hRound`）、MPC 正确性（`hOut`：R_mpc + 牺牲 + Beaver + 算术桥），以及公开参数条件（`hB, hgap, hLimb, hD`），则 `b = decision`。概率合成（§12.4）：`Adv^{ARC} ≤ n·ε_KS(π^B) + Σ_j ε_KS(Ligero_j) + G·Q/p^3 + Q²/2^{256}`（经典 ROM）。

### 12.2 T-PRIV-2（门限 winner-only 隐私；书面证明，CONDITIONAL）
腐化集合 `C`（`|C| ≤ a−1`，静态），诚实 `h`。假设：RLWE（`N=4096`，§12.5）、Ligero 的 HVZK + ROM 中的直线提取（BCS 编译的 IOP）、`F_Offline` 诚实、认证广播。
- **H0** 真实执行。
- **H1** 用 Ligero 模拟器生成诚实方的承诺与两次 shot 证明（加盐叶子 ROM 隐藏 + 打开列的完美 HVZK：`k_dom ≥ ℓ + shots·t`）。差距 ≤ `ε_ZK + Q/2^{128}`。
- **H2** 模拟器从腐化方的根中提取其见证 `w_c`（ROM 直线提取；失败概率 ≤ `ε_KS`），并由此算出腐化方"应当"广播的全部开启值与三元组误差 `δ_c`。
- **H3** 诚实方的牺牲/Beaver 开启（掩码为新鲜三元组分量）替换为均匀值；`Z_h` 设为 `(χδ − δ') − Σ_{c} Z̃_c`。由 `openings_indep`（自适应：线值可依赖此前全部公开开启），分布不变。此后诚实方的输入比特与 `s_h` 不再出现在开启值中。
- **H4** 输出阶段：只有当全部 shot-0 证明通过时才进入。此时由提取与 T-ARC-2，腐化方的有效输入等于正确舍入份额且三元组良构（否则以 ≥ 1 − 1/p³ 被牺牲检查拒绝）；令 `out_h = b − Σ_c õut_c`（`b` 来自 `F_PQWOV`）。若腐化方随后发布错误 `out_c`，其 shot-1 证明失败，公开 abort 并归责——与理想功能的 "看到 b 后 abort" 一致。**两阶段顺序是必要的**：若在验证 shot-0 之前发布 `out_h`，A-SHIFT 式输入偏移会让 `out_h` 编码另一个关于诚实输入的谓词（多比特泄露）。
- **H5** `b_h = A s_h + e_h` 换为均匀（RLWE，单样本，三元秘密）。此时 `s_h` 不再出现在任何地方。
- **H6** 诚实选票密文换为均匀（RLWE，秘密 `u`，两样本，公钥已均匀）。
- **H7** 诚实投票 `V_0 → V_1`（相同 `b` 与相同泄露 `L`）：分布相同。腐化投票者输入由 `π^B` 的模拟可提取性给出（PO-ZK-B）。
多 session：同一 `(ctx, seal)` 的重跑计算同一 `b`，新的三元组与新的 ZK 证明逐 session 混合；不同 `ctx` 的 session 各自泄露其 `b`（理想输出）。**未覆盖**：自适应腐化、QROM（H1/H2 中的 FS 编程与提取）、真实预处理协议。

### 12.3 攻击目录与对策
| 攻击 | 对策 | 证据 |
|---|---|---|
| A-SHIFT（输入偏移） | MPC 输入 = 被 R_round 约束的承诺坐标 | E2 12/12 检出并归责；T-PRIV-2 H4 |
| Rogue key | 先承诺后揭示 + setup 时 `π^K`（R_key 知识证明 ⇒ 对诚实 `b_h` 的短表示 ⇒ RLWE 搜索） | spec §11.1；setup `π^K` 原型未单独实现 |
| 非法选票 / 恶意噪声 | `π^B` 的范数与比特约束；gap 只容忍合法噪声 | `pa_noise` 测试：最大合法噪声通过，单票越界一个 Δ 时判定被改变（证明 `π^B` 必需） |
| 份额 / 承诺替换 | FS 绑定 `root`；`b_j` 为公开输入 | E2 SubstituteRoot、WrongKey 6/6 |
| MPC 输入不一致 | 无独立输入承诺（§11.4） | E2 ShiftInput |
| 预处理篡改 | 对承诺份额的公开牺牲检查 | E2 BadTriple 6/6 检出（归责到 `F_Offline`，不归责 trustee） |
| 跨 session 重放 | `sid` 进入 FS 转录 | E2 ReplayProof 6/6 |
| 同一密封板的重复谓词查询 | 授权规则 §6.7 (iv)：`τ` 固定于 ctx；a-of-a 下任一诚实 trustee 拒绝即阻止 | 规范规则（非密码学强制，依赖诚实 trustee 本地检查） |
| 选择性 abort | 理想功能允许；可归责；无公平性 | E2 WithholdOutput 6/6 归责 |
| HNDL / 日后密钥泄露 | HNDL：RLWE（量子 core-SVP ≥ 164 bit）+ 哈希隐藏；**全部** `a` 个密钥份额日后泄露 ⇒ 所有选票可解密（无前向安全，固有） | §12.5 |

### 12.4 统计误差合成（每 session，经典 ROM，Q = 2^64 次查询）
可靠性：`2a·Q·2^{-164.1}`（Ligero，每证明每 shot；需 RBR 可靠性 ≤ 交互可靠性界，CONJECTURED）+ `Q/p^3`（牺牲磨削，FORMALLY PROVED 于 ROM 模型）+ `Q²/2^{256}`（SHA-256 碰撞）⇒ a = 9 时 ≈ 2^{−95.9}（工作量/优势比 ≥ 2^{159}）。隐私：开启值完美；Ligero 打开列完美 HVZK；加盐叶子隐藏 ≤ `Q/2^{128}`；无 flooding 项。原研究档案。

### 12.5 格参数（core-SVP，原研究档案）
选票实例与诚实密钥份额实例（三元秘密、CBD(2)、`q ≈ 2^64`、`N = 4096`）：primal 193.9/176.0，dual 196.2/178.1，hybrid（穷举）187.5/170.1，hybrid（理想化 MITM，忽略内存）180.3/164.6（经典/量子 bit）。校准：Kyber-512 primal 118.6/107.6（公开值 118/107）；HE 标准点（N=4096, log q=109, σ=3.2）core-SVP 95.5（完整估计器为 128）⇒ core-SVP 比完整估计器保守约 30 bit。N=2048 ⇒ 69.5（拒绝）。

## 13. 定理与证明义务（v0.2 状态表；取代 §7）

| ID | 陈述 | 状态 | 证据 |
|---|---|---|---|
| T-SEM, T-PHASE, T-CIRC, L-SHARE, L-SMUDGE | 同 §7 | FORMALLY PROVED | 早期计票原型 文件 |
| T-RPS-G | 一般模数、松弛舍入关系下的精确恢复 | FORMALLY PROVED（**辅助引理**） | `RoundingGeneral.lean::rps_general`, `round_slack` |
| T-CIRC-D | DecCirc-D 输出 `Y` 的顶位；平移后等于 `[τ ≤ W]` | FORMALLY PROVED | `Direct.lean::decCircDirect_spec/decision` |
| PO-LINK | 环恒等式 → 系数级模 q 同余（任意 Z_q-线性系数泛函；R_q 用幂基坐标） | FORMALLY PROVED | `RingLink.lean::coeff_congr_link`, `rqCoeff`, `rq_dim` |
| PO-LINK-MUL | AdjoinRoot 乘积系数 = 显式负循环卷积 | FORMALLY PROVED（无发牌者预处理原型，任意交换系数环；整数形式 + PO-NORM 界） | `LinkMul.lean::modByMonic_negacyclic`, `rq_coord_mul`, `rq_coord_mul_int`, `rq_coord_mul_bound` |
| PO-NORM | 负循环卷积范数界、单票 `2Naη+η`、聚合 `n·B_b`、编码误差 `(n+1)M` | FORMALLY PROVED | `ncConv_bound`, `ballot_noise_bound`, `agg_noise_bound`, `encoding_error` |
| T-ARC-2 | 见 §12.1 | FORMALLY PROVED（条件化，假设显式） | `ProtocolV2.lean::accepted_result_correct_v2`；参数实例 `ExampleV2.lean` |
| L-BEAVER / L-SAC | Beaver 加性攻击模型；牺牲值 = `χδ − δ'`；≤1 个坏挑战 | FORMALLY PROVED | `MPC.lean` |
| L-ARITH | 算术 XOR/FA 门 = 布尔门 | FORMALLY PROVED（单元级） | `arithXor_bit`, `arithFA_bit` |
| PO-ARITH-LIFT | 整个算术电路求值 = 布尔电路（结构归纳） | FORMALLY PROVED（无发牌者预处理原型；ripple 数据流，任意交换环） | `ArithLift.lean::decCircDirectA_bit`, `decCircDirectA_decision` |
| PO-ARITH-IMPL | 原型门列表（含常量折叠）= `decCircDirectA` 数据流；Sklansky 变体 | OPEN（运行时断言 + 测试） | `circuit.rs` |
| L-SAC-PROB / L-FS-GRIND / L-MASK | 牺牲 ≤ 1/|F|；Q 次自适应磨削 ≤ Q/|F|（经典 ROM 游戏）；掩码开启自适应独立 | FORMALLY PROVED（VCVio） | `PQWOVProb/MPCProb.lean` |
| T-PRIV-2 | §12.2 | PROVED ON PAPER（CONDITIONAL：RLWE、Ligero ZK/提取（ROM）、诚实 F_Offline、PO-ZK-B） | 本文件 §12.2 |
| PO-ZK-T | R_share ∧ R_mpc 的 Ligero 证明 | EXPERIMENTALLY VALIDATED（实现 + 篡改测试）；可靠性界为文献定理（Ligero Thm 4.6） | `pa.rs`, `ligero.rs` |
| PO-ZK-B | 完整选票关系 | OPEN（线性 + 比特部分已实现，642 KiB/票） | `bench2 --ballotproof` |
| PO-ZK-K | setup 时的 `π^K` | OPEN（实现层面；关系与 session 中 R_key 相同） | — |
| PO-DMPC | 对承诺输入公开可验证、恶意安全的决策 MPC | 正确性：FORMALLY PROVED（条件化）+ EXPERIMENTALLY VALIDATED；隐私：CONDITIONAL（F_Offline） | §11.5 |
| PO-FLOOD | 统计安全 | **CLOSED**（v0.2 无 flooding；B1 路线弃用） | §12.4 |
| PO-OFFLINE | 真实 PQ 预处理（OLE/VOLE-PCG 或可审计预处理） | OPEN | — |
| PO-QROM | Ligero/BCS 与牺牲挑战的 QROM 论证 | Ligero/BCS：CONDITIONAL（CMS19 Thm 8.6，§16）；牺牲挑战磨削：FORMALLY PROVED（无发牌者预处理原型，VCVio 量子框架） | `PQWOVProb/QromSacrifice.lean::sacrificeGrind_le` |
| PO-SHAMIR | t-of-a：素数 q 使 Shamir 可行，T-RPS-G 对 Lagrange 加权份额同样成立；R_key 需改为 VSS 形式 | OPEN（障碍 X6 已消除） | — |
| PO-DA | 选票数据（64 KiB 密文 + 642 KiB 证明）可用性 | OPEN | — |
| PO-PARAM | 完整 lattice-estimator | OPEN（core-SVP primal/dual/hybrid 已做，Kyber 校准） | 原研究档案 |

---

## 14. Multi-shot Ligero 规则（v0.3）

一个 Ligero 承诺上进行 S 个 shot（PA-DtD：S = 2）时，必须满足以下规则：
- **M1**：邻近性检验与二次检验只在 shot 0 进行，各自的盲化行只使用一次；
- **M2**：每个 shot 有独立的线性检验盲化行；
- **M3**：每个 shot 的关系由协议固定，只有公开输入可以自适应；
- **M4**：k_dom − ℓ ≥ S·t（代码断言）；
- **M5**：每个 session 使用全新承诺，sid 进入 FS 链；
- **M6**：审计员按 shot 顺序验证。shot 1 的可靠性依赖 shot 0 的邻近性检验。

定义（MultiShotZK、MultiShotBinding）、精确秩审计结果与联合模拟证明见 `docs/multi-stage-commitment-proof.md`。状态：
- 线性部分：EXPERIMENTALLY VALIDATED（精确秩，excess = 0），并有 Lean 掩码引理（FORMALLY PROVED）；
- 二次部分：PROVED ON PAPER；
- QROM 下的自适应多阶段 ZK：OPEN（PO-MS-1）。

## 15. 权威选票关系 R_ballot（v0.3，取代 §4.2 的选票部分）

**公开输入**：
- 参数（N, η, depth, L_w, β, K, ℓ_p）、pk = (a, b)、选票密文 (c0, c1)；
- 快照根 rt（Poseidon2，6 个元素）、nullifier ν（6 个元素）、poll id（2 个元素）；
- 上下文 ctx = H(poll, rt, H(pk), params, …)。

**见证**：
- 凭证秘密 σ ∈ F_p^4、权重比特 w（L_w 个）、投票 v；
- Merkle 路径（depth 个兄弟节点，各 6 个元素；方向比特）；
- u⁺、u⁻ 比特；e1、e2 的 CBD(2) 比特（每个系数 4 比特）；
- 每个 limb 的 enc_k 比特（64）与 rem_k 比特（ℓ_p）。

**关系**（全部在同一个 Ligero 承诺中证明，`prototype/src/ballot_full.rs`）：
1. cred = H_cred(σ)，leaf = H_leaf(cred, w 的 52 位分块)，MerklePath(leaf) = rt。H 为 Poseidon2-Goldilocks（t = 12），通过参考实现 KAT。
2. ν = H_null(σ, poll)。
3. v ∈ {0,1}，w ∈ [0, 2^{L_w})；逐比特 x_{k,i} = v·w_{kβ+i}；超过 L_w 的比特在结构上为 0。
4. 整数关系 p·x_k + 2^{ℓ_p−1} = 2^{ℓ_p}·enc_k + rem_k，0 ≤ rem_k < 2^{ℓ_p}：
   - 用 32 位分块方程表示，进位 ∈ [−8, 7]（Lean `chunks_telescope`、`int_eq_of_zmod_eq_of_small`）；
   - 由此得 |2M·enc − 2p·x| ≤ M，正是 T-ARC-2 的 `hEnc`（Lean `enc_bound_of_relation`）。
5. 在 R_p 中逐系数满足 c1 = a·u + e2、c0 = b·u + e1 + Σ_{k<K} enc_k X^k；j ≥ K 的系数不携带消息。
6. ‖u‖∞ ≤ 1、‖e‖∞ ≤ 2 由比特表示精确给出，没有范数松弛。

**准入**：
- 验证证明（FS 链吸收 ctx 与陈述 digest）；
- ν 未出现过；
- 选票数量不超过容量。

**测试**：非法选票共 9 类（v = 2、伪造权重、超界权重、超界误差、多余系数、伪造路径、跨 poll 重放、enc + p、伪造余数），全部被真实验证器拒绝；重复 nullifier 在准入时被拒绝（`tests/ballot_full.rs`）。

**π^K**（PO-ZK-K）：b_j = a(s⁺ − s⁻) + Σ ±e 比特，`keyproof.rs`。setup 时每个受托人都验证全部 π^K，mpnode 中已实现。

## 16. 安全级别矩阵与量子参数（v0.3）

| 性质 | 经典执行 | HNDL | 主动 QPT | ROM | QROM | 通信 / 账本假设 |
|---|---|---|---|---|---|---|
| 选票合法性（S1） | 是（Ligero 知识可靠性） | — | CONDITIONAL（CMS19 知识，抽取概率 ≥ μ − 6(t²κ + 4t³/2^λ)） | 是 | 参数满足（t = 866、F_{p^5}、SHA-512） | 公告板不可分叉 |
| 接受结果正确性（S2） | T-ARC-2（Lean，条件化） | — | CONDITIONAL（同上 + 牺牲 QROM 搜索界） | 是（`fs_grinding_bound`） | 磨削界 (k/\|F\|)(1+2√(qQ))²：Lean `sacrificeGrind_le`（VCVio 量子框架，机器验证；建模假设：三元组误差是被哈希地址的函数）；F_{p^5}、k = 1 时 Adv(2^64) ≤ 2^-190 | 同上 |
| 隐私（S3） | 理想 F_Offline：T-PRIV-2（书面）；RLWE-OLE：仅半诚实 | §18 T-HNDL | OPEN（QROM 在线抽取，PO-QROM-EXT） | 书面 | ZK：CMS19(3) + 多阶段 PO-MS-1 | 认证信道（PQ 签名） |
| 板绑定（S4） | 是 | — | 是（SHA-512 / Poseidon2 的通用量子碰撞界：BHT 下 2^{170} 与约 2^{128}） | — | — | 链上承诺 + 数据可用性（§19） |

**参数（原研究档案 → 原研究档案）**：
- 严格 128-bit 量子工作量（任意 T ≤ 2^128 次 QRO 查询，Adv ≤ T/2^128）需要 ε_rbr ≤ 2^-258.6、λ ≥ 389；
- 采用 F_{p^5}、SHA-512、t = 866：ε_rbr = 2^-259.3，工作量 128.7 bit；
- 指定查询预算下的优势：Adv(2^64) ≤ 2^-128.7，Adv(2^80) ≤ 2^-96.7；
- 牺牲检查：取 F_{p^5} 满足严格 128 bit；
- 公开审计原型 参数（F_{p^3}、SHA-256、t = 548）**不满足**：Adv(2^64) ≤ 2^-33.5；
- F_{p^4} 同样不满足（域项 2^-244）；
- 盐 32 字节；
- 多证明联合：每次选举需要 n + 2a 个证明，联合界 ×(n + 2a) ≤ 2^11。

**代价**（同一机器实测）：每个 trustee 的证明从 0.97 MB 增至约 1.9 MB；在线开启每门每方 5×40 B。

## 17. 去发牌者预处理（v0.3，PO-OFFLINE 的部分关闭）

**构造**：成对打包 RLWE-OLE（BFV 风格，`prototype/src/ole.rs`）：
- 明文模数 t = p，密文模数 Q = p·q₂·q₃·q₄ ≈ 2^253（Δ = Q/p 精确），N = 16384，每批 16384 个 F_p 槽；
- 每方自己采样 a_l、b_l；
- 加密方用 sk 加密 A 的 D 个分量，c1 由种子生成；
- 响应方计算 Σ Enc(A_u)·coef·B_v，再加 Enc_{pk_i}(0) 和 flooding 噪声 [−2^136, 2^136]（每个响应密文 SD ≤ 2^-40），最后减去 Δ·R；
- c_l = a_l b_l + Σα + Σβ（Lean `ole_triple_correct`）。

**安全**：
- 正确性：任何偏离都表现为加性三元组误差，由公开牺牲检查发现（Lean `ole_then_beaver`，PROVED）；
- 隐私：对**半诚实**受托人成立（RLWE + 统计 flooding；CONDITIONAL）；
- **恶意隐私不成立**：存在反例 `malicious_noise_leaks_b`，需要 ZKPoPK，见 PO-OFFLINE-M；
- 不提供公开可审计的隐私；不声称量子 UC。

**OT 路线评估**（未采用）：
- Quach20 的 LWE-UC OT（CRS 模型，次指数模噪比）：理论可行，但需要整套 OT 扩展与 Gilboa，代价更高；
- QuietOT（IPM-wPRF + ROM，RingLWE 公钥设置）："plausible PQ"；
- Masny–Rindal OT：BJ26 证明它对 QPT **不是 UC 安全**，因此不采用。

**代价**：a = 3 时 1 批：广播 9.4 MB、点对点 31.5 MB、约 1.5–1.9 s（单进程）。多进程实测见 原研究档案。

## 18. T-HNDL（历史记录隐私；书面证明，CONDITIONAL）

**游戏 G^HNDL_b**：
1. 挑战者按协议运行一次选举，参与者包括 a 个受托人和全部投票者；诚实投票向量为 V_b（V_0、V_1 的 b 值和泄露 L 相同）。
2. 选举结束后，敌手 A（QPT）获得：全部公开记录（选票、证明、公告板、MPC 广播、OLE 消息、π^K）以及至多 a−1 个受托人的完整状态（长期腐化）。
3. A 输出 b'。

**定理 T-HNDL**：
- 在理想 F_Offline 或半诚实 OLE 下，|Pr[b' = 1 | b = 0] − Pr[b' = 1 | b = 1]| ≤ ε_RLWE（选票、密钥、OLE 密钥，量子 core-SVP ≥ 164 bit）+ ε_ZK（统计，加盐叶子）+ ε_flood（SD）+ #session·ε。
- 证明沿用 T-PRIV-2 的 H1–H7，但敌手在协议结束后才行动（无需在线抽取）。腐化受托人的状态由模拟器根据其输入生成。
- 前提：
  - 诚实受托人在会话结束后不泄露其 s_h；
  - 认证信道的历史记录本身不需要机密性，因为 OLE 消息已是 RLWE 密文；
  - 若部署中有其他机密信道（例如 TLS），则必须使用 PQ KEM。

**全部 a 个密钥份额最终泄露**：所有历史选票均可解密，**不提供**前向安全。
- 可选机制：每次选举一把新密钥，并在计票后擦除 s_j。
- 安全性依赖"诚实受托人确实擦除"这一不可公开验证的假设，本轮**未实现**，也不作此主张。

## 19. 数据可用性与链上绑定（最小设计，v0.3）

1. **链上**只存承诺：ctx（poll、rt、τ、H(pk)、params）、选票承诺累加器 acc_i = H(acc_{i−1}, H(ballot_i))（早期计票原型 的 seal）、受托人根与最终 (b, H(transcript))。
2. **链下**以内容寻址的方式存储选票（64 KiB 密文 + 约 1.37 MB 证明）和完整 transcript。H(ballot_i) 即存储地址。
3. **可用性假设**：至少一个诚实存储节点在审计窗口内提供完整数据。哈希承诺本身不提供可用性。
4. **规则**：受托人只对自己已完整获取并验证的选票集合（seal 一致）启动计票；若数据不可用，则 abort（不输出 b）。审计员获取全部数据后执行 PublicVerify。
5. **接口正确性**：PublicVerify 的 Binding 检查（§5）把 b 绑定到链上的 seal；链层的签名与共识不在应用层安全边界内。

状态：设计（未实现 EVM 合约）。

## 20. 定理与证明义务（v0.3 状态表；在 §13 基础上更新）

| ID | 状态 | 证据 |
|---|---|---|
| L-LIFT（域到整数提升、分块望远镜、编码界、逐比特积） | FORMALLY PROVED | `Lifting.lean` |
| L-OLE（去发牌者三元组正确性、误差加性、与 Beaver 组合） | FORMALLY PROVED | `OleAlgebra.lean` |
| L-MASK（披露掩码、两见证不可区分、陈述泄露） | FORMALLY PROVED（VCVio） | `PQWOVProb/Masking.lean` |
| MultiShotZK（线性部分） | EXPERIMENTALLY VALIDATED（精确秩）+ PROVED ON PAPER | `multishot_audit`、`docs/multi-stage-commitment-proof.md` |
| MultiShotBinding | PROVED ON PAPER（唯一译码） | 同上 |
| R_ballot 完整性 | EXPERIMENTALLY VALIDATED（9 类拒绝测试）；关系数学的部分引理 FORMALLY PROVED | `ballot_full.rs`、`Lifting.lean` |
| PO-ZK-B / PO-ZK-K | **CLOSED（实现层面）**；可靠性为文献定理 | 同上 |
| QROM 可靠性与知识（BCS） | CONDITIONAL（CMS19 Thm 8.6 + Ligero RBR 界，参数满足） | §16 |
| QROM 牺牲挑战磨削界（目标依赖地址的量子搜索） | FORMALLY PROVED（Lean + VCVio 量子框架；建模假设：误差为被哈希地址的函数，挑战即预言机回答） | `PQWOVProb/QromSacrifice.lean::markedAnswerAdvantage_le_of_isPointBound`, `sacrificeGrind_le` |
| PO-MS-1（QROM 下自适应多阶段 ZK） | OPEN | — |
| PO-QROM-EXT（模拟所需的在线抽取） | OPEN（存在 BJ26 型障碍的风险） | — |
| PO-OFFLINE | 半诚实：EXPERIMENTALLY VALIDATED；恶意隐私：**REFUTED**（有反例，需 ZKPoPK） | `ole.rs` |
| T-HNDL | PROVED ON PAPER（CONDITIONAL） | §18 |
| 前向安全 | 不主张 | §18 |
| PO-ARITH-LIFT（整个算术决策电路 = 布尔电路的比特嵌入） | FORMALLY PROVED（ripple 数据流） | `ArithLift.lean::decCircDirectA_bit`, `decCircDirectA_decision` |
| PO-ARITH-IMPL（原型门列表 = 上述数据流；Sklansky 变体） | OPEN（测试） | `circuit.rs` |
| PO-LINK-MUL（R_q 乘积坐标 = 显式负循环卷积；= 整数卷积 mod q，且 `|z| ≤ N·A·B`） | FORMALLY PROVED | `LinkMul.lean::rq_coord_mul`, `rq_coord_mul_bound` |
| PO-DA | 设计（§19） | — |
| 选票证明 ≤ 150 KiB | 未达成：Ligero 1.37 MB；格基路线约 120 KB（论文数据），但需重新设计模数与哈希 | 原研究档案 |

## 21. 恶意安全预处理 Π_MalOLE 与 F_Offline^mal（v0.4；取代 §17 作为默认预处理）

推导、候选路线与证明梗概：`docs/preprocessing-proof.md`；实现：`prototype/src/mole.rs`；参数：原研究档案 → 原研究档案。

### 21.1 理想功能 F_Offline^mal
参数：a ∈ {3, 5, 9} 个受托人，静态腐化集合 C，|C| ≤ a − 1；security with abort；无可信发牌者。
- **Triples(sid, m)**：对每个 g < m，敌手提交腐化方份额 {(a_c, b_c, c_c)}_{c∈C} 与加性错误 δ_g ∈ F_{p^5}（只能依赖敌手视图）。功能体为诚实方采样均匀份额，使 Σ_l c_l = (Σ_l a_l)(Σ_l b_l) + δ_g，并输出给诚实方。
- **Doom(sid, g)**：敌手可对任意 g 宣告偏离。功能体把 g 的诚实份额交给敌手，并把会话标记为"注定 abort"：此后的在线牺牲检查以概率 ≥ 1 − ε_sac 失败，且失败发生在任何含输入的开启之前。
- **新鲜性**：每个 sid 只调用一次，份额不跨会话复用。**会话分离**：所有消息与 FS 哈希绑定 sid = ctx 摘要。
- **离线到在线的绑定**：参与方在线使用的份额由它自己的 Ligero 承诺 root_j 固定；腐化方的有效份额从承诺中抽取（经典：读取 RO 查询；QROM：DFMS21 的 S.E，引理 QE-1）。
与 BZ26 Fig. 14 的 F_Offline 同型（敌手可选份额并加加性错误，由在线阶段纠正）；本节额外刻画 Doom（§21.4 H3）。

### 21.2 参数（n = 2^14，t = p，q = p·q₂·q₃·q₄，log q = 222.0，Δ = q/p）
| 量 | 值 |
|---|---|
| 平滑参数 ε / η_ε(Zⁿ) | 2^-140 / 5.85（§24.4 的统计预算要求 ε ≤ 2^-140） |
| 密钥 / 加密噪声 | s ← {−1,0,1}ⁿ；ρ₀ = 2η = 11.70，ρ₁ = √2·ρ₀ = 16.54 |
| 挑战 | 单项式 X^j（j < 2n），×2 抽取（证明 2c 与 2c′） |
| 重复次数 ℓ | 10（经典：交互误差 2^-150）；19（QROM 严格：§24.3） |
| 每对每批次三元组 | 16384 个 F_{p^5} 三元组（ω 分量 5 个密文） |
| 解密噪声上界 / 所需 log Δ / 实际 log Δ | 2^153.7 / 155.7 / 158.0（log q 余量 2.3 bit；ℓ = 19 时噪声 2^154.3，余量 1.7 bit） |
| 格安全（core-SVP 经典/量子） | 密钥 238.3 / 216.8；泄露实例 239.6 / 218.1；lattice-estimator 见 §24.5 |

### 21.3 协议（每个会话 sid，每个参与方 l）
1. **密钥**：p₁ = Expand(H(sid ‖ l))（验证方重新展开），p₀ = −p₁s + e_p。
2. **第 1 轮（广播）**：采样 a_l, b_l ∈ F_{p^5}^m（m = 2·门数），c_l = a_l b_l；把 a_l 的每个 ω 分量逐批加密为 c_{l,u}；PoK1 对全部 U 个密文批量证明 R_ole_ciphertext（每次重复一个掩码、每个密文一个独立单项式挑战），FS 哈希含 sid、l、pk 与全部密文。
3. **第 2 轮（点对点 j → i）**：j **先验证** i 的 p₁ 与 PoK1，失败则 abort 并指认 i。之后对 C_u = 2c_{i,u} 计算 c′_k = Σ_u w_{k,u} r_{v(k,u)} C_u + Enc(β_k, e′_k)（r_v ← D_{b_v/2 + tZⁿ, σ₁}，w ∈ {1, 7}，β_k = −R_k 均匀，e′_k ← D³_{τ₁}），并附 PoK2（R_ole_response，对该对的全部批次批量证明）。
4. **第 3 轮（本地）**：i **先验证** PoK2，失败则 abort 并指认 j（只对 i 可信，见 §21.6）。之后解密 2c′_k、乘 2^{-1}，得 α_k = (a_i b_j)_k − R_k；c_i += α，c_j += R。
**强制顺序**：诚实响应方只在 PoK1 通过后发送任何依赖 b_j 的消息；诚实接收方只在 PoK2 通过后解密。`MoleParty::check_r1` / `respond_to` / `absorb` 与 `mpnode` 的受托人循环按此顺序执行。

### 21.4 定理 T-OLE-MAL（经典 ROM）
**陈述**：设 RLWE(n, q, ρ₁, {−1,0,1}) 与 RLWE(n, q, ρ₀/√2, ρ₀/√2) 困难，dCKKLMS24 Thm 1、Lem 11–14 与 `docs/preprocessing-proof.md` §6.1 的五项修改论证成立。则 Π_MalOLE 在静态恶意腐化 ≤ a − 1 方时以 security-with-abort 实现 F_Offline^mal，误差 ≤ O(a²)·ε + a(a−1)·(q_H + 1)·(2n)^{-ℓ} + ε_RLWE。
**状态**：PROVED ON PAPER（CONDITIONAL）；仅经典（H2 需要分叉引理重绕抽取 PoK2 见证）。
**范围（基域会话实验 审计 F6）**：由于需要重绕，定理只覆盖独立执行与顺序组合（各会话依次运行），不覆盖并发组合或 UC。
**证明结构**：H1（诚实发送方的响应 → S_PoK2 模拟，电路隐私 Thm 1 / Cor 2）、H2（诚实接收方密文 → Enc(0)，PoK1 模拟；解密结果由抽取的 (r̄, b̄) 仿射计算）、H3（偏离分类：仅依赖敌手视图的错误 ↦ Triples 的 δ_g；依赖诚实份额的错误 ↦ Doom，由牺牲检查以 1 − 1/|F| 拒绝，且 abort 与否只由敌手的选择决定）。

### 21.5 保留的反例
- **REFUTED（无发牌者预处理原型）**：无密文证明时，加密方用超大噪声读出响应方的 b_j（`ole::tests::malicious_noise_leaks_b`）。PoK1 拒绝该密文（`mole::tests::t003_attack_blocked_by_pok1`）。
- **新反例（扩域基线）**：只有 PoK1、没有 PoK2 时，恶意响应方在一个系数上加 ⌊Δ/2⌋，诚实方是否 abort 等于秘密噪声符号 [ν₀ > 0]（选择性失败通道）。`mole::tests::selective_failure_channel_closed_by_pok2`：24 次试验两种结果都出现；PoK2 拒绝该响应。R_q 线性偏离不能泄露明文 x（research §6.4），但缺少 PoK2 时模拟论证不成立。

### 21.6 不覆盖的范围
- QROM / 主动量子敌手：PoK2 的执行中直线抽取为 **OPEN（PO-QROM-OLE）**；
- 实现的离散高斯采样器为 f64、非常数时间，统计距离约 2^-50（规范要求 2^-140 量级）；
- PoK2 失败的指认不可公开验证（OLE 消息点对点）；三元组正确性仍由公开牺牲检查保证；
- 不跨会话摊销：一个批次（16384 个三元组）即使只用 2·门数 个也全额付费。

## 22. T-PRIV-3 与安全声明层级（v0.4；取代 §12.2 与 §18 的预处理前提）

详细证明：`docs/trustee-privacy-proof.md`；QROM 抽取：`docs/extraction-assumptions.md`；具体界：原研究档案。

### 22.1 模型
- 投票者任意恶意；受托人静态腐化 C，|C| ≤ a − 1；发布者恶意（可延迟、丢弃、在封存前排序）；审计员只读。
- F_BB：认证、仅追加、共视（发布者不能分叉）；受托人点对点信道只需认证；调度与 abort 由敌手控制。
- 泄露 L = (pp, ctx, m, nullifier 列表, 参与与权重（保守地视为公开）, 腐化方输入与状态)，输出 L ∥ b，敌手可在看到 b 后 abort（无公平性）；每个 (ctx, seal) 只有一次谓词查询（§6.7 (iv)，规则层）。

### 22.2 定理 T-PRIV-3（S-CLASSICAL）
在经典 ROM 中，对上述 PPT 敌手，Π_PA-DtD v0.4（Π_MalOLE + v0.3 在线阶段 + §23 公告板）以 security-with-abort 实现 F_PQWOV。
**前提**：RLWE（选票/密钥 N = 4096；OLE n = 2^14）；Ligero 的 ZK 与 ROM 直线抽取、MultiShotZK / Binding；T-OLE-MAL；牺牲可靠性；SHA-512 / Poseidon2 抗碰撞；F_BB 不分叉。
**混合**：H0 真实 → H1 Ligero 模拟 → H2 抽取腐化方见证（经典：RO 查询；QROM：引理 QE-1）→ H3 预处理换为 F_Offline^mal（T-OLE-MAL，经典重绕）→ H4 牺牲开启换均匀（Lean `openings_indep`、`sacrifice_value`）→ H5 Beaver 开启换均匀，即延迟验证审计（`openings_indep`；abort 前缀 `stoppedOpenings_indep`；无需重排）→ H6 输出阶段（两阶段顺序必需）→ H7 RLWE 换密钥与选票 → H8 V₀ → V₁。
**状态**：PROVED ON PAPER（CONDITIONAL）。

### 22.3 T-HNDL-2（S-HNDL）
执行期经典敌手（含 ≤ a − 1 个恶意受托人）+ 事后 QPT 区分器，获得全部公开记录与腐化状态。优势 ≤ ε_RLWE^{QPT}（四个格实例）+ 统计项（电路隐私、PoK 泄露、加盐叶子）+ GHHM21 重编程项。**状态**：PROVED ON PAPER（CONDITIONAL）。前提：诚实方会话后不泄露 s_h；若使用经典 KEM（TLS）的信道，其内容在 HNDL 下视为公开（OLE 消息本身是 RLWE 密文，不依赖信道机密性）。

### 22.4 层级
| 层级 | 正确性（全部受托人可恶意） | 隐私（≤ a − 1） |
|---|---|---|
| S-CLASSICAL | T-ARC-3（Lean，数学部分）+ Ligero 知识 + 牺牲：CONDITIONAL | T-PRIV-3：PROVED ON PAPER（CONDITIONAL） |
| S-HNDL | 同上 | T-HNDL-2：PROVED ON PAPER（CONDITIONAL） |
| S-PQ-ACTIVE | CMS19 + `sacrificeGrind_le` + T-ARC-3，参数满足（t = 899、ℓ = 19）：CONDITIONAL | F_Offline^mal-混合模型：PROVED ON PAPER（CONDITIONAL：QE-1、PO-MS-1）；真实 Π_MalOLE：**OPEN（PO-QROM-OLE）** |
不从"后量子困难性 + 经典模拟"推出主动量子安全。

## 23. 封存公告板、数据可用性与验证模式（v0.4；实现 §19）

实现：`prototype/src/sealed_board.rs`；测试：`prototype/tests/sealed_board.rs`（8 项）；合约：`contracts/SealedBoard.sol`。

### 23.1 对象
- **PollCtx** = (poll ∈ F_p², snapshot_root（注册树根）, τ（u128）, H(pk), H(params), capacity)；digest = SHA-512("PQWOV/ctx/v1" ‖ 各字段)；fs_tag 由 digest 派生并进入每张选票的 FS 转录。
- **内容地址**：addr(bytes) = SHA-512("PQWOV/blob/v1" ‖ len ‖ bytes)；选票编码为确定性的手写编码（证明部分为 bincode）。
- **Entry** = (seq, addr, nullifier)；**seal** = acc_m，acc_0 = H(ctx digest)，acc_i = H(acc_{i−1} ‖ seq ‖ addr ‖ nullifier)；**Manifest** = (ctx digest, entries)。
- **链上记录**（一次写入）：ctx digest、seal、claim = (b, H(transcript))，以及审计员签署的 attestation 集合。

### 23.2 算法
- **Submit**（发布者）：按序检查 未封存 → 容量 → poll → snapshot_root → nullifier 未出现 → 选票证明（R_ballot，FS 标签 = fs_tag）；通过后写入存储并追加 Entry。
- **Seal**：计算 seal 并上链；之后的 Submit 返回 Sealed。
- **Audit**（任何人）：ctx digest 与链上一致 → 由 manifest 重算 seal 并与链上比较 → seq 连续 → 每个地址可取回 → 内容哈希等于地址 → 解码 → poll / root → nullifier 与条目一致且不重复 → 证明验证 → 重算聚合密文。`audit_par` 并行验证证明，接受集合与 `audit` 相同。
- 受托人只对通过 Audit 的 (ctx, seal) 启动计票（§6.7 (i)–(ii)）；数据不可用时 abort，不输出 b。

### 23.3 拒绝类别与测试
| 攻击 | 结果 | 测试 |
|---|---|---|
| 存储节点扣留数据 | DataUnavailable{seq} | `missing_data_aborts_audit` |
| 封存后重排 | SealMismatch | `reordering_is_detected` |
| 替换（同地址换内容 / 换成另一张合法选票） | AddressMismatch / SealMismatch | `substitution_is_detected` |
| 跨 poll 重放（原样 / 改标签） | WrongPoll / BadProof | `cross_poll_replay_rejected` |
| 重复 nullifier（准入时 / 伪造 manifest） | DuplicateNullifier | `duplicate_nullifier_rejected_at_admission_and_audit` |
| 封存后注入 | Sealed / SealMismatch | `injection_after_seal_rejected` |
| 发布者封存无效证明的选票 | BadProof（顺序与并行审计一致） | `parallel_audit_agrees_with_sequential_audit` |

### 23.4 三种验证模式（互不等同）
1. **公开可验证性**（已实现）：任何持有链上记录与全部数据的人运行 Audit + PublicVerify（§11.7）。假设：可用性（§23.5）与 F_BB。
2. **合约强制验证**：**不提供**。`SealedBoard.sol` 只做一次写入的摘要存储与 k-of-m attestation 计数；seal 与 claim 只能由发布者写入（扩域基线 自审发现开放的 postClaim 可被抢跑，已修复）（solc 0.8.26：creation 5688 B、runtime 4365 B，原研究档案）；链上不验证 Ligero 证明（单票证明约 1.4 MB）。
3. **审计员证明（attestation）**：结果在 ≥ k 个登记审计员签署 claim 后视为接受。正确性前提：腐化审计员 < k（至少一个诚实审计员实际运行了 Audit）。这是信任假设，不是密码学保证。

### 23.5 数据可用性假设
至少一个诚实存储节点在审计窗口内提供全部数据；哈希承诺只提供绑定，不提供可用性。

## 24. 具体安全预算与参数（v0.4）

脚本：原研究档案 → 原研究档案；格估计：原研究档案 → `data/security-bounds/parameter-estimates.json`。

### 24.1 计数
每次选举的 BCS-Ligero 证明数 k = n + 3a（选票 + 每受托人的 π^K 与两个 shot；a ≤ 9、n ≤ 1024 时 k ≤ 1051）；OLE PoK 数 a²（a 个 PoK1 + a(a−1) 个 PoK2）；牺牲检查门数 G ≤ 7551。

### 24.2 Ligero 与联合界（推导：`docs/earlier-budget-derivation.md`）
- 两种界：经典 ROM 下 BCS 的界关于查询数 T 线性（T·ε_rbr）；QROM 下为 CMS19 的 c·T²·ε_rbr（c ≈ 6）。"严格 128 bit" 定义在 QROM 中：对所有 T ≤ 2^128，Adv ≤ T/2^128。
- t = 866（ε_rbr = 2^-259.3）：QROM 下单证明 128.7 bit，但对 k = 1051 个证明做联合界后只有 118.7 bit（Adv(2^64) = 2^-118.7）。无发牌者预处理原型（§16）的 2^-117.7 是把 k 上取整为 2^11 的同一联合界；本节按精确计数取代之。经典 ROM 下联合界为 2^-185.3，余量充足。
- **采用 t = 899**（ε_rbr = 2^-269.2）：QROM 联合界后严格工作量 128.6 bit（Adv(2^64) ≤ 2^-128.6）；证明大小 ×1.038；掩码预算 k_dom − ℓ ≥ 2t 仍满足。
- **全局预算**：经典 ROM 下引理 GB（域分离 + 逐查询界 ⇒ 与 k 无关）为 PROVED ON PAPER，但经典下本来就有余量。QROM 版本（使 t = 866 足够）为 CONJECTURED：量子查询可在多个定义域上叠加，不能按证明划分查询。当前主张不依赖它。
- 2^20 次选举的 QROM 终身联合界：t = 866 时 2^-98.7，t = 899 时 2^-108.6（Adv(2^64)）。

### 24.3 其他可靠性项（Adv(2^64)，a = 9）
牺牲磨削 2^-177.1（Lean `sacrificeGrind_le` 形式）；OLE PoK：ℓ = 10 时经典 FS 误差 (q_H + 1)·2^-150（工作量 150 bit），QROM 下按 O(T²ε) 只有 2^-13.1（无用），ℓ = 19 时 2^-148.1；Poseidon2 通用碰撞 2^-241.1。

### 24.4 统计与计算隐私项（a = 9）
电路隐私：ε = 2^-128 时累计 2^-116.5，因此采用 ε = 2^-140；PoK 泄露引理 2^-120.7；加盐叶子隐藏 2^-182（T = 2^64）；QROM 重编程 2^-212；多密文 RLWE 损失 10 bit。实现采样器 2^-50/样本（原型限制）。

### 24.5 格安全（lattice-estimator，MATZOV 经典 / LaaMosPol14 量子；最小值）
`data/security-bounds/parameter-estimates.json`（estimator commit 67e4e7d；攻击 usvp、bdd、bdd_hybrid、bdd_mitm_hybrid、dual、dual_hybrid）：

| 实例 | 经典 | 量子 |
|---|---|---|
| 选票 / 密钥（N = 4096，Goldilocks，三元，CBD(2)） | 216.6 | 205.1 |
| MalOLE 密钥（n = 2^14，log q = 222） | 268.5 | 254.2 |
| MalOLE 泄露实例 | 270.0 | 256.4 |
| 无发牌者预处理原型 半诚实 OLE（对照） | 229.5 | 217.5 |
| 校准：HE 标准点（n = 8192，log q = 218，σ = 3.2，标称 128） | 125.7 | 119.0 |

**PO-PARAM 关闭**：全部实例的量子估计 ≥ 205 bit。core-SVP（公开审计原型/扩域基线 脚本）比完整估计器保守约 25–30 bit，二者都记录。估计器的 MalOLE 实例用 ε = 2^-128 的噪声（6.32 / 3.16），小于 v0.4 的规范值，结果偏保守。

### 24.6 Poseidon2 与通信
- 摘要 6 个 Goldilocks 元素（384 bit），凭证秘密 256 bit；无单元素摘要用于安全目的；hash_fixed 用 state[11] 的标签做域分离，compress 带前馈。
- 通用界：碰撞 192（经典）/ 128（BHT 量子）bit，原像 384 / 192 bit；M 个 nullifier 的多目标 Grover 原像 ≥ 2^{192}/√M。Poseidon2 的代数密码分析按设计目标 128 bit（经典）计；量子代数分析不作主张。
- FS、Merkle、transcript：SHA-512。信道只需认证（PQ 签名，部署假设）；若使用经典 KEM，内容在 HNDL 下视为公开。

## 25. 定理与证明义务（v0.4 状态表；在 §20 基础上更新）

| ID | 状态 | 证据 |
|---|---|---|
| T-ARC-3（端到端：选票整数关系 + 算术电路 ⇒ 接受结果 = 判定） | FORMALLY PROVED（前提：提取得到的整数关系 hRel 与电路输出 hOutA） | `EndToEnd.lean::accepted_result_correct_v3`、`_iff` |
| PO-ARITH-IMPL（门列表的常量折叠 / 线性项合并正确性） | FORMALLY PROVED（折叠语义）+ EXPERIMENTALLY VALIDATED（Lean 生成的 48 个测试向量与 Rust 电路一致）；NTT 在 TCB 内 | `GateFold.lean`、`prototype/tests/fixtures/lean-decision-vectors.jsonl`、`tests/lean_vectors.rs` |
| 多门牺牲磨削界（QROM） | FORMALLY PROVED（建模假设同 §20） | `QromSacrifice.lean::sacrificeGrind_multigate_le` |
| abort 前缀的开启独立性 | FORMALLY PROVED | `AbortPrefix.lean::stoppedOpenings_indep` |
| PO-OFFLINE-M（恶意预处理） | 经典：PROVED ON PAPER（CONDITIONAL，T-OLE-MAL）+ EXPERIMENTALLY VALIDATED（6 项测试；61 次多进程运行全部正确，a ∈ {3, 5, 9}）；量子：OPEN | §21 |
| 选择性失败通道（无 PoK2） | 新反例（实验） | §21.5 |
| T-PRIV-3 | PROVED ON PAPER（CONDITIONAL） | §22.2 |
| T-HNDL-2 | PROVED ON PAPER（CONDITIONAL） | §22.3 |
| 引理 QE-1（BCS-Ligero 的执行中抽取，QROM） | PROVED ON PAPER（CONDITIONAL：DFMS21 Thm 4.3 + CMS19 胶合） | `docs/extraction-assumptions.md` §2 |
| PO-MS-1 | PROVED ON PAPER（IOP 级多 shot HVZK + GHHM21） | 同上 §3 |
| PO-QROM-OLE | OPEN | 同上 §4 |
| S-PQ-ACTIVE 隐私 | F_Offline^mal-混合：PROVED ON PAPER（CONDITIONAL）；真实预处理：OPEN | §22.4 |
| 全局预算（经典 ROM）/（QROM） | PROVED ON PAPER（经典下本来就有余量）/ CONJECTURED（若成立则 t = 866 已足够） | §24.2、`docs/earlier-budget-derivation.md` |
| PO-DA / 封存公告板 | EXPERIMENTALLY VALIDATED（8 项拒绝测试）；可用性为假设 | §23 |
| 合约强制验证 | 不提供 | §23.4 |
| PO-PARAM | **CLOSED**（lattice-estimator：全部实例量子 ≥ 205 bit） | §24.5；`data/security-bounds/parameter-estimates.json` |


## 26. 精确采样与具体预算（v0.5）

推导：`docs/exact-sampling.md`、`docs/security-budget-derivation.md`；审计：原研究档案。

### 26.1 采样
- Π_MalOLE 的全部离散高斯采样都用精确采样器（`prototype/src/dgauss.rs`）：CKS20 Algorithm 1–3 在有理算术中实现，并推广到有理中心。
- 给定均匀比特时，每个样本的统计距离为 0。
- 宽度只向上取整（窄分布 σ² = a/2^20，宽分布 σ² = t(t − 1)）；验证界按实际宽度重新计算。
- 均匀域元素一律用拒绝采样（`field::FieldRng`），不使用 "64 比特随机数 mod P"（审计 F1）。
- 平滑参数 ε = 2^-170（v0.4 为 2^-140）。log q 的需求为 220.1 bit（ℓ = 10）和 220.7 bit（ℓ = 19），均不超过 222 bit。
- **实现约束**：
  - 诚实方的 PRG 种子必须取自 256 bit 系统熵（实验用 64 bit 种子，只为复现）；
  - 采样器不是常数时间（计时侧信道不在模型内）。

### 26.2 两种配置
| 配置 | OLE PoK ℓ | 支持的主张 |
|---|---|---|
| C-CLASSICAL | 10 | S-CLASSICAL、S-HNDL；正确性在 QROM 中也成立（见下） |
| C-QROM | 19 | 另外让 OLE PoK 在 QROM 中可靠（S-PQ-ACTIVE 隐私的必要前提；在线抽取仍 OPEN） |

**基域会话实验 审稿修订 R1-3**：接受结果的正确性只依赖 Ligero 证明、牺牲检查与哈希抗碰撞，不依赖 OLE PoK。伪造的 PoK 至多产生错误的三元组，而牺牲检查会拒绝它。所以 "S-PQ-ACTIVE 的正确性" 在两种配置下都成立（QROM 工作量 128.0 bit）。OLE PoK 只在隐私证明中用于抽取 OLE 输入。此前把 PoK 项计入 "可靠性总和" 的表述（本节初稿、扩域基线 §24）合并了服务于不同性质的项；数值本身没有变化。

### 26.3 预算（最坏实例 a = 9、n = 1024、L_w = 256）
- 正确性项（Ligero 联合界、牺牲、SHA-512 / Poseidon2 碰撞；两配置相同）：Adv(2^64) = 2^-195.2（经典）/ 2^-128.6（QROM）；工作量 255.9（经典）/ 128.0（QROM）。
- OLE PoK 项（隐私证明中的抽取）：ℓ = 10 时 Adv_classical(2^64) = 2^-79.7，经典工作量 143.1 bit（QROM 下无意义）；ℓ = 19 时 Adv_QROM(2^64) = 2^-148.1，QROM 工作量 148.1 bit。
- 合并口径（初稿，保留以便核对）：C-CLASSICAL 经典工作量 143.1 bit；C-QROM 的 QROM 严格工作量 128.0 bit。
- 统计（隐私）：每个会话 2^-156.9，每次选举（≤ 16 个会话）2^-152.9，终身（2^20 次选举）2^-132.9。
- Lean `PQWOV/Budget.lean`：`soundness_per_election`、`correctness_per_election_qrom`（只含正确性项）、`stat_budget_lifetime`、`pok_qrom_ell10_useless`、`stat_budget_lifetime_v04_fails`。
- 数据：`data/security-bounds/protocol-budget.json` 的 `by_property` 字段。
- 计算性攻击代价（lattice-estimator 等）单独列出，不计入上面的优势之和。

## 27. F_p 三元组与 κ 重牺牲（v0.5 默认）

推导：`docs/base-field-preprocessing.md`；Lean：`PQWOVProb/RepeatedSacrifice.lean`。

### 27.1 构造
- 决策 MPC 在 F_p 上运行。每个门有 1 个主三元组和 κ = 5 个辅助三元组，全部由 Π_MalOLE（dim = 1：每批 1 个密文、无 ω 结构、W = 1）生成。
- 挑战 χ_{g,j} ∈ F_p 共 G·κ 个，由 FS 从 (ctx, 全部根) 派生。
- 检查 j 使用辅助三元组 j：ρ = χa − x_j，σ = b − y_j，Z = χc − z_j − σx_j − ρy_j − σρ，要求 Σ_l Z_l = 0。

### 27.2 安全
- 正确性：`sacrifice_value`（每个 j）。
- 经典可靠性：(Q + 1)·p^-κ。
- QROM：p^-κ(1 + 2√(qQ))²（`repeatedSacrificeGrind_le`，FORMALLY PROVED，建模假设同 §20）。κ = 5 时与 v0.4 的 F_{p^5} 单检查相同。
- 隐私：每个辅助三元组只用一次（`sacrifice_openings_bijective`）；重复使用掩码会泄露差值（`reused_mask_reveals_difference`）。

### 27.3 验证方的附加检查
- F_p 模式下，任何扩域坐标非零的开启值都被拒绝，并归责于发布它的一方（`verify_transcript`）。
- 每类开启的数量必须等于 G·κ 或 G。

### 27.4 运行规则（审计 Doom 分支）
1. 一个 OLE 批次只服务于一个会话（sid）。
2. abort 后丢弃该会话的全部预处理材料；重跑必须用新的 sid 和新的 OLE。
3. 牺牲检查先于任何含输入的开启；检查失败立即 abort。

## 28. 安全层级与正式主张（v0.5）

| 层级 | 正确性（全部受托人可恶意） | 隐私（≤ a − 1 受托人） | 论文 |
|---|---|---|---|
| S-CLASSICAL | T-ARC-3（Lean 数学部分 + 书面抽取）；C-CLASSICAL 参数 | T-PRIV-3（PROVED ON PAPER，CONDITIONAL；独立执行 / 顺序组合） | 主定理 |
| S-HNDL | 同上 | T-HNDL-2（`docs/historical-privacy-proof.md`：执行期经典 PPT、事后 QPT 区分器带量子 RO 访问；不含长期密钥泄露；无前向安全） | 主定理 |
| S-PQ-ACTIVE | 两种配置下 QROM 工作量 128 bit（CONDITIONAL：CMS19；R1-3） | F_Offline^mal-混合模型：PROVED ON PAPER（CONDITIONAL：QE-1、PO-MS-1）；真实 Π_MalOLE：**OPEN**（PO-QROM-OLE；本轮停止该路线，见 原研究档案） | 开放问题 |

## 29. 定理与证明义务（v0.5 状态表；在 §25 基础上更新）

| ID | 状态 | 证据 |
|---|---|---|
| 精确采样器（有理中心推广） | PROVED ON PAPER + EXPERIMENTALLY VALIDATED（χ² 检验） | `docs/exact-sampling.md`；`dgauss::tests` |
| 均匀采样偏差修复（F1） | 实现修复 | `field::FieldRng` |
| 2/(X^k − 1) 的系数属于 {−1, 0, 1}（n = 2^s） | PROVED ON PAPER + 有限实例全量验证（n = 2^14，全部 k） | 原研究档案中的基域实现审计 §2.2；`two_over_monomial_difference_all_k_exhaustive` |
| κ 重牺牲（经典 / QROM） | FORMALLY PROVED（计数与 QROM 界）+ PROVED ON PAPER（组合） | `RepeatedSacrifice.lean` |
| 牺牲开启的掩码新鲜性 | FORMALLY PROVED（双射）+ PROVED ON PAPER | 同上 |
| 预算组合不等式 | FORMALLY PROVED（ℕ 上的精确算术） | `Budget.lean` |
| T-OLE-MAL | PROVED ON PAPER（CONDITIONAL；经典；独立执行 / 顺序组合） | §21.4 |
| T-PRIV-3 / T-HNDL-2 | PROVED ON PAPER（CONDITIONAL） | `t-priv-3.md`、`hndl.md` |
| QE-1 / PO-MS-1 | PROVED ON PAPER（CONDITIONAL；无第三方审稿） | `qrom-extraction.md` |
| PO-QROM-OLE | **OPEN**（停止） | `pq-active-final.md` |
| 端到端流水线（真实选票 → 公告板 → 封存 → 审计 → 会话） | EXPERIMENTALLY VALIDATED | `mpnode --ballots full`；原研究档案 |
| F_p 优化的实测代价 | EXPERIMENTALLY VALIDATED | 原研究档案 |

## 30. 紧凑编码与流水线实验 修订（v0.6 = v0.5 的协议与参数 + 实现层绑定与编码；安全模型不变）

审计记录：原研究档案。

### 30.1 会话与封存公告板的绑定（审计 A-1、A-2）
- 会话上下文 sid = H("PQWOV/session/v1" ‖ poll 上下文摘要 ‖ seal ‖ (Σc0, Σc1))，其中 (Σc0, Σc1) 是封存公告板全部选票密文之和（`sealed_board::session_ctx`）。
- 诚实受托人与审计员在使用 (聚合密文, sid) 之前检查以下三点（`node::BoardBinding::check`）：
  1. poll 上下文中的 pk 哈希 = 联合公钥的哈希；
  2. sid 由 (poll 上下文, seal, 密文和) 推导；
  3. 聚合密文 = 密文和按 τ 平移。
- 公告板审计报告包含完整的 (Σc0, Σc1)。
- 原型中由协调者扮演投票者、发布者与公告板审计员，并把绑定信息转发给受托人。部署时每个受托人应从公告板自己计算密文和（§6.7 (ii)）。

### 30.2 规范编码（审计 A-3、A-4、A-5）
- `Fp` 的反序列化只接受 x < P（字节格式不变）。
- 收到的 OLE 公钥、密文与响应：每个 RNS 余数 < q_l、长度 = N，在任何证明验证或解密之前检查。
- poll 上下文的 params_hash 绑定完整的参数集。

### 30.3 可选的线格式与测量（默认关闭，v0.5 按字节可复现）
- `--wire compact`：基域 MPC 的开启值用 8 字节 F_p 编码，非基域值无法编码。FS 挑战与证明语句不依赖序列化，所以 transcript 绑定不变。
- `--bw MBPS`：每条参与方–中继连接在双向都用内核 TCP pacing（SO_MAX_PACING_RATE）限速，用于带宽受限的本地测量。
- 公告板审计按 8 × 线程数的块流式进行；流水线在准入后只保留密文。

### 30.4 安全陈述的修订
- T-HNDL-2 改为模拟式陈述，支持多次顺序 poll；博弈形式为推论（`docs/historical-privacy-proof.md` §5）。
- 归约对 A₂ 的预言机模拟需要 4q₂-wise 独立函数（Zha12）。
- 新增 Lean 通用定理 `fsCheckGrind_le`（每个地址至多 k 个坏挑战的 FS 检查）及实例 `repeatedSacrifice_fsCheck`、`polyCheckGrind_le`；公开入口 `lean/PQWOVProb/Paper.lean`。
