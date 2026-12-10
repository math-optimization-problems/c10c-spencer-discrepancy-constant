module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Spencer.Spec

Mirrored problem definitions for the Spencer discrepancy constant `C_{10c}`,
matching `Challenge.lean` definitionally without importing `Challenge`.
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

lemma isValidSpencerConst_ge_one {K : ℝ} (hK : IsValidSpencerConst K) : (1 : ℝ) ≤ K := by
  have h1 : IsUnitMatrix 1 (fun _ _ => (1 : ℝ)) := by
    intro _ _
    simp
  obtain ⟨x, hx, hrow⟩ := hK 1 (fun _ _ => (1 : ℝ)) h1
  have h0 := hrow 0
  simp only [rowSum, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul,
    Nat.cast_one, Real.sqrt_one, mul_one] at h0
  rcases hx 0 with hpos | hneg
  · rw [hpos, abs_one] at h0; exact h0
  · rw [hneg, abs_neg, abs_one] at h0; exact h0

lemma spencerConst_le_of_valid {K : ℝ} (hK : IsValidSpencerConst K) : spencerConst ≤ K := by
  apply csInf_le
  · exact ⟨1, fun L hL => isValidSpencerConst_ge_one hL⟩
  · exact hK

end C10c
