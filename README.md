# A proof of Zhi-Wei Sun’s Conjecture 4.8(i) on derangements

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24887310.svg)](https://doi.org/10.5281/zenodo.24887310)

> **Project difficulty · v1　60/120 · 3-high**　No [v2 rating](https://github.com/SRestia/ai-for-math-research/blob/main/docs/scoring-v2.md) for this problem.

[English paper (PDF)](paper/sun-4-8-i.pdf) · [LaTeX](paper/sun-4-8-i.tex) · Preprint: [doi:10.5281/zenodo.24887310](https://doi.org/10.5281/zenodo.24887310) · [中文说明](README.zh.md) · [中文证明](docs/proof.zh.md) · [Lean source](Sun48.lean) · [Verification](BUILD.md)

For every odd prime $p$, let $D(p-1)$ be the derangements of $\{1,\ldots,p-1\}$. The working paper proves

$$
\sum_{\tau\in D(p-1)}\prod_{j=1}^{p-1}\frac{j+\tau(j)}{j-\tau(j)}
\equiv 1-2(-1)^{(p-1)/2}\pmod p .
$$

The denominators are prime to $p$. Equivalently, the sum is the permanent of the zero-diagonal matrix with off-diagonal entries $(j+k)/(j-k)$. The paper also determines the entire polynomial obtained by assigning a weight to each fixed point. The original conjecture is 4.8(i) in the final version and 4.7(i) in version 1. [Sun’s original paper](https://arxiv.org/abs/2207.13039v3)

**Formalization scope.** Lean 4.33.1 checks the deduction of the original rational congruence from two explicit hypotheses in `Sun48.sun_conj_4_8_i_rat`. They are the She–Sun–Xia permanent identity and the perfect-matching expansion of the hollow Cauchy determinant. Both have published proofs. The Lean file takes both as parameters. The fixed-point polynomial theorem has a written proof. [Source of the identities](https://arxiv.org/abs/2208.12167v2) · [Verification record](verification/review.md)

Shuo Zhang coordinated and publishes this AI-assisted working paper. Claude developed the cycle-support proof and Lean code. GPT reviewed the proof, contributed the shift argument and prepared the English exposition. External peer review is pending. [Related results and literature check](verification/literature.md)

## Difficulty in our project

### Original rating and scale (v1)

Layers 3 and 4 retain their original ratings. See the [scope of v2](https://github.com/SRestia/ai-for-math-research/blob/main/docs/scoring-v2.md#覆盖范围).

In our project this problem is rated **60/120, layer 3-high**.

**How we score.** The score rates the difficulty of the problem itself, as it stood before it was solved; it is not lowered by later tools (including our own methods) or by how quickly we solved it. It is subjective, with an error of about ±10. One AI model proposes the score and a model from another vendor challenges and adjusts it. The scale runs from 1 to 120 in six layers of 20 points, each split into low, medium and high thirds, with Millennium Prize problems at 120. Effort grows roughly by an order of magnitude per layer. Solved famous problems are placed by their difficulty before they were solved. Calibration points: Elizalde's Conjecture 6.2 ≈ 52 and Chen–Lin's Problem 6.2 ≈ 58.

| Layer | Score | Typical effort | Reference examples |
| --- | --- | --- | --- |
| 1 | 1–20 | Textbook exercises | — |
| 2 | 21–40 | Hours to days for a strong competitor | Hard olympiad problems |
| 3 (low / medium / high) | 41–47 / 48–53 / 54–60 | Weeks to months for a strong PhD student or an expert | Problems posed at the end of papers; problem-column and Kourovka-type problems |
| 4 (low / medium / high) | 61–67 / 68–73 / 74–80 | Months to years for experts, or large computations | R(4,5) = 25; nonexistence of a projective plane of order 10 |
| 5 (low / medium / high) | 81–87 / 88–93 / 94–100 | Open for decades; breakthroughs by top teams | Sensitivity conjecture; four colour theorem; bounded prime gaps |
| 6 (low / medium / high) | 101–107 / 108–113 / 114–120 | Central problems open for 50–100+ years up to Millennium level | Mordell conjecture; Fermat's Last Theorem; Poincaré conjecture |
