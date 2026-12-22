# Rust 原型

在本目录运行 `cargo test --locked --release`。实验使用 Rust 1.97.0。原型用于研究与复现。

Linux 或 WSL2 上运行一次三受托人会话：

```sh
cargo run --locked --release --bin mpnode -- --n 1024 --lw 64 --a 3 --rtt 50 --offline mal --mpc fp --wire compact
```

`mpnode` 用独立进程和回环 TCP 模拟受托人及审计员，逐次输出 JSON。论文使用的两套源码快照与完整矩阵见 [ARTIFACT.md](../ARTIFACT.md)。
