# Lean 形式化

从本目录运行：

```sh
lake build
lake env lean PQWOV/Audit.lean
lake env lean PQWOVProb/Audit.lean
```

- [Paper.lean](PQWOVProb/Paper.lean)是论文定理入口，命名与论文及附录对应。
- `PQWOV` 包含整数语义、电路、代数和协议正确性核心，`PQWOVProb` 包含概率模型中的引理。
- [公理审计参考输出](../data/formal-verification/)用于核对。
- 可用 `lake env lean PQWOV/TestVectors.lean` 生成 [Rust 测试向量](../prototype/tests/fixtures/lean-decision-vectors.jsonl)。
