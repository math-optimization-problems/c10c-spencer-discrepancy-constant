module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Certified Upper Bound for the Spencer Discrepancy Constant (`C_10c`)

Challenge specification for Terence Tao's `teorth/optimizationproblems` constant `10c`
(Spencer's "six standard deviations suffice" discrepancy constant). Defines sign vectors
`IsSignVector`, unit-entry square matrices `IsUnitMatrix`, row inner products `rowSum`,
admissible discrepancy constants `IsValidSpencerConst`, and the Spencer constant
`spencerConst`, and states the unconditional all-`n` upper bound
`C_{10c} ≤ 1157 / 400 = 2.8925`.
-/

@[expose] public section

namespace C10c

/-- A vector `x : Fin n → ℝ` is a sign vector if every coordinate lies in `{-1, 1}`. -/
def IsSignVector (n : ℕ) (x : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, x j = 1 ∨ x j = -1

/-- A square matrix `A : Fin n → Fin n → ℝ` has entries in `[-1, 1]`. -/
def IsUnitMatrix (n : ℕ) (A : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, |A i j| ≤ 1

/-- The `i`-th linear form `(Ax)_i = ∑ j, A i j * x j`. -/
def rowSum (n : ℕ) (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, A i j * x j

/-- `K` is an admissible Spencer discrepancy constant if for every `n : ℕ` and every
`A ∈ [-1, 1]^{n × n}` there exists `x ∈ {-1, 1}^n` with `‖Ax‖_∞ ≤ K √n`. -/
def IsValidSpencerConst (K : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℝ), IsUnitMatrix n A →
    ∃ x : Fin n → ℝ, IsSignVector n x ∧ ∀ i : Fin n, |rowSum n A x i| ≤ K * Real.sqrt n

/-- The Spencer discrepancy constant `C_{10c}` is the infimum of all admissible constants `K`. -/
noncomputable def spencerConst : ℝ :=
  sInf {K : ℝ | IsValidSpencerConst K}

/-- Certified rational upper bound `1157 / 400 = 2.8925` on `C_{10c}`. -/
noncomputable def spencerUB : ℝ :=
  (1157 : ℝ) / 400

/-- Unconditional upper bound for the Spencer discrepancy constant `C_{10c}`:
`C_{10c} ≤ 1157 / 400 = 2.8925` for all `n` and every `A ∈ [-1, 1]^{n × n}`. -/
theorem c10c_spencer_upper_bound :
    IsValidSpencerConst spencerUB ∧ spencerConst ≤ spencerUB ∧
    ∀ (n : ℕ) (A : Fin n → Fin n → ℝ), (∀ i j : Fin n, |A i j| ≤ 1) →
      ∃ x : Fin n → ℝ, (∀ j : Fin n, x j = 1 ∨ x j = -1) ∧
        ∀ i : Fin n, |∑ j : Fin n, A i j * x j| ≤ (1157 : ℝ) / 400 * Real.sqrt n := by
  sorry

end C10c
