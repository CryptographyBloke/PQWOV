# 实验数据

| 目录 | 内容 |
|---|---|
| `benchmarks/i7-14650hx-wsl2/` | 论文的主测量数据及主机和来宾环境 |
| `benchmarks/xeon-linux/` | 四核 Xeon 环境的复现对照 |
| `security-bounds/` | 冻结安全预算、参数估计以及随机预言机编程点计数 |
| `formal-verification/` | Lean 公理审计参考输出 |

两套硬件各有 139 条多进程记录。记录中的 `exp` 是固定矩阵的组别字段。`G` 为参数网格，`K` 为主要配置，`R` 为延迟，`Q` 为 QROM 配置，`W` 为紧凑编码，`B` 为限带宽，`P` 为流水线。组件文件单列选票证明、输入一致性证明和 dealer 实验。方括号为最小值与最大值。

[会话源码快照](../experiments/sources/session-prototype.tar.gz)对应提交 `ae18e9c37d2edfaf9a590534176ae261a955e2282f0c7e16e53c618cf6b52920`。[网络与公告板源码快照](../experiments/sources/network-prototype.tar.gz)对应提交 `f2f663ab7622a4de24016117be2ab0208a8c2f984c5fb9179925f5fde9b65a15`。每个包保留对应 Cargo.lock 和编译所需源码。
