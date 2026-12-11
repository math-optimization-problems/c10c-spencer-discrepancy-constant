# SpencerDiscrepancyC10c: Unconditional All-`n` Upper Bound `C_{10c} <= 1157 / 400`

This repository contains a self-contained Lean 4.36.0 (+ Mathlib v4.36.0) formalization proving `C10c.c10c_spencer_upper_bound`: the Spencer discrepancy constant satisfies

$$C_{10c} \le \frac{1157}{400} = 2.8925,$$

and for every natural number $n$ and every matrix $A \in [-1, 1]^{n \times n}$, there exists a sign vector $x \in \{-1, 1\}^n$ with

$$\|Ax\|_\infty \le \frac{1157}{400}\sqrt{n},$$

verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Mathematical Background & Result

For a square matrix $A \in [-1, 1]^{n \times n}$, its combinatorial discrepancy is

$$\mathrm{disc}(A) := \min_{x \in \{-1, 1\}^n} \|Ax\|_\infty = \min_{x \in \{-1, 1\}^n} \max_{1 \le i \le n} \left|\sum_{j=1}^n a_{ij} x_j\right|.$$

Constant `10c` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/10c.html) is the least constant $C_{10c}$ such that $\mathrm{disc}(A) \le C_{10c}\sqrt{n}$ for all $n \ge 1$ and all $A \in [-1, 1]^{n \times n}$. Prior all-$n$ upper bounds include $5.32$ (Spencer 1985), $5.199$ (Belshaw 2013), $3.999112$ (Reis–Song 2026, asymptotic constant $\sqrt{3\,\mathrm{arsinh}\,10} \approx 2.999111$), and the candidate bound $2.899^*$ (Iqbal 2026). This formalization adopts the general concave polynomial coordinate-barrier and rational-Gaussian row-potential paradigm while independently developing (with zero shared code) a degree-12 concave barrier, a 14-term $C^2$ cubic-glued rational-Gaussian row potential, a 10-macro / 145-subinterval Hermite cover, a cleared-polynomial analytic tail, and a self-contained all-$n$ Lean 4.36.0 proof yielding $C_{10c} \le 1157/400 = 2.8925$.

## Proof Architecture

The main theorem in `Solution.lean` imports `Spencer.MainProof` and combines five self-contained components over Mathlib:

1. **Deterministic Potential-Barrier Method (`Spencer.LinearAlgebra`, `Spencer.KaramataRounding`, `Spencer.PotentialSetup`, `Spencer.TangentHessian`, `Spencer.PotentialMethod`)**:
   - Minimizes the normalized row potential $\Phi(z) = (R(z) - 1)^{-1} \sum_{i, \pm} F((\beta \mp (Az)_i)/\sqrt{(R(z)-1)/\gamma})$ on $\{z \in [-1, 1]^n : R(z) \ge 1 + \delta,\; \|Az\|_\infty < \beta\}$. Using the certified divergence of the cubic inverse branch as the row slack tends to $0$ together with the initial bound $\Phi(0) < 1$, the search restricts to a compact sublevel set staying at a positive margin from the row boundary, ensuring that a minimizer $z^*$ exists.
   - Rules out interior-budget minimizers $R(z^*) > 1 + \delta$ via an elementary Sherman–Morrison rank-1 trace-inverse decomposition on the Hessian-rescaled tangent subspace $H'$ (avoiding spectral theory and probabilistic arguments).
   - Extracts the free row margin at $R(z^*) = 1 + \delta$ and rounds $z^*$ to a vertex $x \in \{-1, 1\}^n$ via an inductive Karamata $\ell_1$ concavity bound.
2. **Fixed-Point & Polynomial Arithmetic (`Spencer.IntervalArith`, `Spencer.ExpArith`, `Spencer.PolyArith`, `Spencer.HermiteBound`)**:
   - Implements 52-bit dyadic integer interval arithmetic (`S = 2^52`) with certified `exp(-z)` enclosures via range reduction and Mathlib's `Real.exp_bound`, pure `List Int` polynomial algebra, a Bernstein-basis positivity engine on `[0, 1]`, and a second-order Hermite concavity lower bound.
3. **Coordinate Barrier Certificate (`Spencer.BarrierCert`)**:
   - Certifies the even degree-12 coordinate barrier $\rho(u) = \rho_0 - \sum_{m=1}^6 a_m u^{2m}$ ($\rho_0 = 223633/500000$, $\gamma = 3471/12500$, $\delta = 24347/100000$, $u_{\mathrm{lo}} = 224379/500000$) via exact Bernstein positivity (degrees 5, 5, 6, 38) and exact rational Karamata verification.
4. **Row Potential Certificate (`Spencer.RowPotentialDef`, `Spencer.RowPotentialMod4`, `Spencer.RowPotentialBounds`, `Spencer.DefectCoeffs`, `Spencer.RowPotentialDefect`, `Spencer.RowPotentialGlobal`, `Spencer.CertData`)**:
   - Defines $F(x) = w(x)/D(w(x))$ ($w(x) = \frac{225297}{200000} x e^{-x^2/2}$) on $[x_1, \infty)$ glued $C^2$-smoothly to a cubic inverse barrier on $(0, x_1]$ ($x_1 = 138551/100000$, $g_3 = 2000$).
   - Proves $F > 0$, $F' < 0$, $F'' > 0$, $\psi = -x F' - 2F > 0$, and $\psi - F''(1 - F) > 0$ on all of $(0, \infty)$ using exact discriminant verification on $(0, x_1]$, 19 monotone boxes on $[x_1, 7/4]$, 10 macro-intervals with 145 Hermite subintervals on $[x_1, 4]$, and a single cleared-polynomial analytic tail check on $[4, \infty)$.
5. **All-`n` Assembly & Axiom Audit (`Spencer.MarginBound`, `Spencer.AllNBound`, `Spencer.MainProof`, `Solution.lean`, `AxiomAudit.lean`)**:
   - Combines the trivial bound $n \le 8$ ($\sqrt{8} < 1157/400$), 63 certified $n$-chunks covering $9 \le n \le 500$ with strict $F(x_c) < y_{n_a}$, and a single monotone infinite tail check for all $n \ge 501$, and audits `#print axioms`.

## Scope & Limitations

- The Lean proof certifies `IsValidSpencerConst (1157 / 400)`, `spencerConst <= 1157 / 400`, and the explicit sign-vector existence bound unconditionally for all `n : ℕ` and every `A ∈ [-1, 1]^{n × n}` under standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The upper bound $C_{10c} \le 1157 / 400 = 2.8925$ does not determine the exact value of the Spencer discrepancy constant.
- The formalization has been verified mechanically (`lake build`, `lake comparator`, `con-ron`, `nanoda_bin`, `#print axioms`) and audited against the source statement.

## Building

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
