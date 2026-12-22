# PQWOV

PQ-WOV 是可公开验证的加权投票研究原型。公众可以验证阈值判定，协议按论文定义限制对精确票数的披露。

- [论文 PDF](paper/main.pdf) · [LaTeX 主文件](paper/main.tex)
- [接手说明](HANDOFF.md) · [构建与实验复现](ARTIFACT.md)
- [协议规范](spec/pq-wov-spec.md) · [主张与证据](paper/claims.md)

有 TeX Live 和 Springer LNCS 模板时，从仓库根目录运行：

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

论文源码和图表都在 `paper/`。Rust 原型、Lean 证明和实验脚本分别在 `prototype/`、`lean/`、`experiments/`。
