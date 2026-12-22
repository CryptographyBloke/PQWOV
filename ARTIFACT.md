# 构建与复现

从仓库根目录开始。全稿保留 LaTeX 源码和已编译 PDF。

## 论文与图表

需要 TeX Live、latexmk、Springer LNCS 的 `llncs.cls` 和 `splncs04.bst`，以及 Python 3 与 Matplotlib（图表用 3.10.9）。

```sh
python3 -m pip install -r experiments/requirements.txt
python3 experiments/generate_tables.py
python3 experiments/plot_benchmarks.py
(cd paper/figures && pdflatex -halt-on-error fig_workflow.tex)
(cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex)
```

- 测量表与两张性能图读取 [i7 / WSL2 原始数据](data/benchmarks/i7-14650hx-wsl2/)。[Xeon 数据](data/benchmarks/xeon-linux/)用于跨环境对照。
- 安全预算表读取 [protocol-budget.json](data/security-bounds/protocol-budget.json)。可用 `python3 experiments/calculate_security_budget.py` 独立生成预算。
- 公告板流程图由 `paper/figures/fig_workflow.tex` 生成。

## Rust 与 Lean

```sh
(cd prototype && cargo test --locked --release)
(cd lean && lake build && lake env lean PQWOV/Audit.lean && lake env lean PQWOVProb/Audit.lean)
```

实验使用 Rust 1.97.0，依赖由 Cargo.lock 固定。Lean 使用 [lean-toolchain](lean/lean-toolchain) 与 [Lake 清单](lean/lake-manifest.json)。[Lean 入口](lean/README.md)给出论文定理和测试向量的对应关系。

## 重新测量

在 Linux 或 WSL2 用 Rust 1.97.0 运行：

```sh
bash experiments/run_benchmarks.sh benchmark-output
```

脚本依次运行原始会话矩阵与紧凑编码、限带宽和流水线矩阵，写入一个新目录。原始记录保留种子对应的配置与重复编号，[数据说明](data/README.md)解释记录和源码版本。运行计时实验时保持主机空闲。本机两组计时约 34 和 20 分钟。

交接验收：Rust 61 项测试通过、1 项基准忽略，LaTeX 重编译 28 页，表格与冻结数据一致。Lean 重新构建在下载 VCVio 时超时，保留了既有公理审计输出。
