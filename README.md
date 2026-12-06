# A proof of Zhi-Wei Sun’s Conjecture 4.8(i) on derangements

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24887310.svg)](https://doi.org/10.5281/zenodo.24887310)

[English paper (PDF)](paper/sun-4-8-i.pdf) · [LaTeX](paper/sun-4-8-i.tex) · Preprint: [doi:10.5281/zenodo.24887310](https://doi.org/10.5281/zenodo.24887310) · [中文说明](README.zh.md) · [中文证明](docs/proof.zh.md) · [Lean source](Sun48.lean) · [Verification](BUILD.md)

For every odd prime $p$, let $D(p-1)$ be the derangements of $\{1,\ldots,p-1\}$. The working paper proves

$$
\sum_{\tau\in D(p-1)}\prod_{j=1}^{p-1}\frac{j+\tau(j)}{j-\tau(j)}
\equiv 1-2(-1)^{(p-1)/2}\pmod p .
$$

The denominators are prime to $p$. Equivalently, the sum is the permanent of the zero-diagonal matrix with off-diagonal entries $(j+k)/(j-k)$. The paper also determines the entire polynomial obtained by assigning a weight to each fixed point. The original conjecture is 4.8(i) in the final version and 4.7(i) in version 1. [Sun’s original paper](https://arxiv.org/abs/2207.13039v3)

**Formalization scope.** Lean 4.33.1 checks the deduction of the original rational congruence from two explicit hypotheses in `Sun48.sun_conj_4_8_i_rat`. They are the She–Sun–Xia permanent identity and the perfect-matching expansion of the hollow Cauchy determinant. Both have published proofs. The Lean file takes both as parameters. The fixed-point polynomial theorem has a written proof. [Source of the identities](https://arxiv.org/abs/2208.12167v2) · [Verification record](verification/review.md)

Shuo Zhang coordinated and publishes this AI-assisted working paper. Claude developed the cycle-support proof and Lean code. GPT reviewed the proof, contributed the shift argument and prepared the English exposition. External peer review is pending. [Related results and literature check](verification/literature.md)
