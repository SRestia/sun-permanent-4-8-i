# Verification and attribution

On 5 December 2026 the project’s final GPT review accepted the written proof and found the rational statement faithful to the original conjecture. Its formalization verdict was conditional. The final theorem takes `SSX_Theorem_1_1 (ZMod p)` and `HollowCauchyDet (ZMod p)` as explicit arguments. These specialize characteristic-zero identities by clearing products of pairwise differences, which stay invertible on distinct residues. The paper records their provenance. Ordinary Lean axiom reports do not list theorem arguments.

Claude Fable 5.2 developed the cycle-support proof and the Lean code. GPT contributed the shorter shift and telescoping argument during review. For publication Codex checked the proof against the source statements, prepared the English exposition, and reran the code. A separate Claude API reading checked the English exposition against the Chinese text. These are project-arranged checks.

The archived Linux kernel output comes from a fresh project directory with only the pinned dependency cache reused. The rational theorem and the explicit computation for the smallest odd prime both report the standard axioms. For that prime the sole derangement contributes −9, congruent to the predicted 3 modulo 3. The three Python transcripts were regenerated from the distributed sources.

The Windows kernel compiled the same source using the matching native mathlib checkout. Its twelve axiom reports agree with the Linux run. [Windows](lean-windows.txt) · [Linux](lean-linux.txt)
