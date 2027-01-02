# The Narrowest Universal Networks Are Already Rate-Optimal for Univariate Inputs

Version 1, January 2027. [Paper (PDF)](paper/paper.pdf) · [Lean 4 formalization](lean/)

Minimum width (minimal width) for universal approximation by deep narrow ReLU and leaky ReLU networks, and the optimal approximation rate at that width.

A network of fixed width can approximate every continuous function only if it is wide enough. For maps from an interval into R^m, the smallest sufficient width of leaky ReLU networks is known: 2 for m = 1, 3 for m = 2, and m for m ≥ 3. This work shows that, for every m ≠ 3, such a narrowest network is also as fast as any network of fixed width.

| networks on [0,1] | universal from width | error C/L⁴ from width |
|---|---|---|
| leaky ReLU, m = 1 | 2 | 2 |
| leaky ReLU, m = 2 | 3 | 3 |
| leaky ReLU, m = 3 | 3 | 3 or 4 (open) |
| leaky ReLU, m ≥ 4 | m | m |
| ReLU, m = 1 | 2 | 3 |

L is the depth, and the targets have second derivatives bounded by one. The first column was known (Li, Duan, Ji and Cai, ICML 2023; Hwang, NeurIPS 2025; Hanin and Sellke, 2017); the second is the subject of the paper.

## Questions answered here

**What is the minimum width at which leaky ReLU networks reach the optimal approximation rate?** For functions of one variable it equals the minimum width for universal approximation: 2 for one output, 3 for two outputs, and m for m ≥ 4 outputs. The case of three outputs is open.

**Does minimal width cost extra depth?** At most a constant factor. Deep narrow networks of minimal width reach uniform error of order L⁻⁴ on functions with bounded second derivative, and no fixed width does better.

**Do ReLU and leaky ReLU networks behave the same at width 2?** No. Both are universal approximators for scalar functions on an interval, but width-2 ReLU networks have error at least of order L⁻³/log² L, so scalar ReLU networks need width 3 for the optimal rate.

**Is the proof formally verified?** The main statements are proved in Lean 4 with Mathlib.

中文摘要：输入为一维时，最小宽度的 Leaky ReLU 网络已经达到最优逼近速率 L⁻⁴（三维输出除外）；标量 ReLU 网络宽度 2 虽有万能逼近性质，却要宽度 3 才能达到这一速率。主要定理已在 Lean 4 中形式化证明。

## Supplement: other activations

[Approximation Rates at Narrow Widths for Smooth Activations and Univariate Inputs (PDF)](notes/smooth-activations/rates.pdf), January 2027. This note has written proofs only. They are not part of the Lean development and have not been peer reviewed.

- **Same upper bound for smooth activations.** ELU, Softplus, SiLU, GELU, tanh and the logistic function reach error C/L⁴ on functions with bounded second derivative at width 2 for one output, 3 for two outputs, and m for m ≥ 4 outputs. A nonzero first and second derivative at a single point is enough.
- **What is not known.** For these activations with unrestricted weights we prove only the lower bound c/L⁸, so we do not claim that the fourth power is optimal. For ELU, Softplus, SiLU and GELU with weights at most exponential in a power of L, it is optimal up to a factor log² L. For semialgebraic smooth activations such as Squareplus it is optimal.
- **Two outputs at width two.** SiLU and GELU approximate every planar curve at width 2, but not at rate L⁻⁴: the worst-case error lies between c/L³ and C/L².

## How it works

**Idea.** One leaky ReLU layer can fold the plane and still be unfolded. Conjugating a shear by a fold doubles its oscillations at a constant cost in depth and no cost in width.

**Lean.** The statements listed in the last appendix are proved in Lean 4.24.0 with Mathlib v4.24.0, without `sorry` and with only the three standard axioms. To check them:

```
cd lean
lake exe cache get
lake build CriticalWidthFinal CW4 CWL CW3
```

**Use of generative AI.** OpenAI Codex was used to develop and check arguments and to write the Lean formalization. The authors take full responsibility for the content.

## License

The Lean code is released under the MIT License.
