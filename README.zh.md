# 孙智伟猜想 4.8(i) 的证明

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24887310.svg)](https://doi.org/10.5281/zenodo.24887310)

对于每个奇素数，孙智伟提出的无符号错排积和模 $p$ 同余于 $1-2(-1)^{(p-1)/2}$。给每个不动点赋权后，整条积和式多项式的系数还可用 Euler 数写出。[原题 v3](https://arxiv.org/abs/2207.13039v3) · [中文完整证明](docs/proof.zh.md) · [英文论文](paper/sun-4-8-i.pdf) · 预印本：[doi:10.5281/zenodo.24887310](https://doi.org/10.5281/zenodo.24887310)

Claude 给出了按轮换支集分组的证明并编写 Lean 代码。GPT 在复核时给出了平移与交错求和的短证。英文稿采用后一条路线。工作论文由 Shuo Zhang 协调发布。

**书面证明覆盖原猜想。** Lean 4 验证了从 She–Sun–Xia 的积和式恒等式和空心 Cauchy 行列式的匹配展开到原题有理同余的推导。两条恒等式都是最终定理的显式参数。带不动点权的多项式结论有书面证明。[Lean 源码](Sun48.lean) · [复算说明](BUILD.md)
