# 论文主张与证据

| 论文内容 | 证据入口 |
|---|---|
| 接受结果正确性、重复牺牲与 Fiat–Shamir 概率界 | [论文章节与附录](main.tex)，[Lean 公开入口](../lean/PQWOVProb/Paper.lean) |
| 预处理、受托人隐私与历史隐私 | [书面证明](appendix/b_proofs.tex)，[预处理推导](../docs/preprocessing-proof.md)，[历史隐私推导](../docs/historical-privacy-proof.md) |
| 安全与错误概率预算 | [冻结预算](../data/security-bounds/protocol-budget.json)，[编程点计数](../data/security-bounds/random-oracle-call-counts.jsonl)，[Lean 预算引理](../lean/PQWOV/Budget.lean) |
| 单机性能和跨环境对照 | [实验数据与口径](../data/README.md)，[图表复现命令](../ARTIFACT.md) |

执行期量子隐私、并发组合、公开失败归责和真实多机性能的范围见论文 Limitations。
