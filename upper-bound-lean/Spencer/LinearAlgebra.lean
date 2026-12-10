module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Spencer.LinearAlgebra

Self-contained elementary Sherman–Morrison trace-inverse lemma on `ℝ^r`.
Given vectors `v_1, …, v_m ∈ ℝ^r` and weights `α_1, …, α_m ∈ [0, 1)`, constructs
`Σ = (I + ∑_k (α_k / (1 - α_k)) v̂_k v̂_kᵀ)⁻¹` explicitly by recursive rank-1 updates
without spectral theory, determinants, or matrix inversion, and produces an explicit finite
rank-1 decomposition of `Σ` satisfying:
- `tr(Σ) ≥ r - ∑_k α_k`,
- `⟨v_k, Σ v_k⟩ ≤ ‖v_k‖² (1 - α_k)` for every `k`.
-/

@[expose] public section

namespace C10c

/-- Standard Euclidean inner product on `Fin r → ℝ`. -/
def vdot {r : ℕ} (u v : Fin r → ℝ) : ℝ :=
  ∑ j : Fin r, u j * v j

/-- Standard `j`-th coordinate basis vector in `Fin r → ℝ`. -/
def eBasis {r : ℕ} (j : Fin r) : Fin r → ℝ :=
  fun i => if i = j then 1 else 0

lemma vdot_comm {r : ℕ} (u v : Fin r → ℝ) : vdot u v = vdot v u := by
  unfold vdot; exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma vdot_self_nonneg {r : ℕ} (u : Fin r → ℝ) : 0 ≤ vdot u u :=
  Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)

lemma vdot_add_left {r : ℕ} (u v w : Fin r → ℝ) :
    vdot (fun i => u i + v i) w = vdot u w + vdot v w := by
  unfold vdot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => add_mul _ _ _

lemma vdot_add_right {r : ℕ} (u v w : Fin r → ℝ) :
    vdot u (fun i => v i + w i) = vdot u v + vdot u w := by
  rw [vdot_comm, vdot_add_left, vdot_comm v u, vdot_comm w u]

lemma vdot_sub_right {r : ℕ} (u v w : Fin r → ℝ) :
    vdot u (fun i => v i - w i) = vdot u v - vdot u w := by
  unfold vdot
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _

lemma vdot_smul_right {r : ℕ} (u : Fin r → ℝ) (c : ℝ) (v : Fin r → ℝ) :
    vdot u (fun i => c * v i) = c * vdot u v := by
  unfold vdot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma vdot_smul_left {r : ℕ} (c : ℝ) (u v : Fin r → ℝ) :
    vdot (fun i => c * u i) v = c * vdot u v := by
  rw [vdot_comm, vdot_smul_right, vdot_comm]

lemma vdot_eBasis_right {r : ℕ} (u : Fin r → ℝ) (j : Fin r) :
    vdot u (eBasis j) = u j := by
  unfold vdot eBasis
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma vdot_eBasis_left {r : ℕ} (j : Fin r) (u : Fin r → ℝ) :
    vdot (eBasis j) u = u j := by
  rw [vdot_comm, vdot_eBasis_right]

lemma sum_vdot_eBasis_sq {r : ℕ} (u : Fin r → ℝ) :
    ∑ j : Fin r, (vdot u (eBasis j)) ^ 2 = vdot u u := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vdot_eBasis_right, sq]

lemma vdot_sq_le {r : ℕ} (u v : Fin r → ℝ) :
    (vdot u v) ^ 2 ≤ vdot u u * vdot v v := by
  unfold vdot
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r)) u v
  simpa only [sq] using h

/-- Trace of an operator `S : (Fin r → ℝ) → (Fin r → ℝ)` in the standard basis. -/
def opTrace {r : ℕ} (S : (Fin r → ℝ) → (Fin r → ℝ)) : ℝ :=
  ∑ j : Fin r, vdot (eBasis j) (S (eBasis j))

/-- One weighted rank-1 constraint `(u, α)` with unit vector `u` and `α ∈ [0, 1)`. -/
structure RankOneTerm (r : ℕ) where
  u : Fin r → ℝ
  alpha : ℝ

/-- Weight `c = α / (1 - α)` associated to `α ∈ [0, 1)`. -/
noncomputable def weightC (α : ℝ) : ℝ := α / (1 - α)

/-- Forward operator `A_ts(x) = x + ∑_{(u, α) ∈ ts} c(α) ⟨u, x⟩ u`. -/
noncomputable def fwdOp {r : ℕ} : List (RankOneTerm r) → (Fin r → ℝ) → (Fin r → ℝ)
  | [], x => x
  | t :: ts, x =>
    let y := fwdOp ts x
    let c := weightC t.alpha
    fun i => y i + c * vdot t.u x * t.u i

/-- Inverse operator `Σ_ts = A_ts⁻¹` built recursively via Sherman–Morrison updates. -/
noncomputable def invOp {r : ℕ} : List (RankOneTerm r) → (Fin r → ℝ) → (Fin r → ℝ)
  | [], x => x
  | t :: ts, x =>
    let S := invOp ts
    let w := S t.u
    let c := weightC t.alpha
    let q := vdot t.u w
    let coef := c / (1 + c * q)
    fun i => S x i - coef * vdot w x * w i

/-- Validity predicate for a list of rank-1 terms: each `u` is unit and `0 ≤ α < 1`. -/
def ValidTerms {r : ℕ} (ts : List (RankOneTerm r)) : Prop :=
  ∀ t ∈ ts, vdot t.u t.u = 1 ∧ 0 ≤ t.alpha ∧ t.alpha < 1

private lemma weightC_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) : 0 ≤ weightC α :=
  div_nonneg h0 (by linarith)

private lemma vdot_fwdOp_self {r : ℕ} (ts : List (RankOneTerm r)) (x : Fin r → ℝ) :
    vdot x (fwdOp ts x) =
      vdot x x + (ts.map fun t => weightC t.alpha * (vdot t.u x) ^ 2).sum := by
  induction ts with
  | nil => simp [fwdOp]
  | cons t ts ih =>
    simp only [fwdOp, List.map_cons, List.sum_cons]
    rw [vdot_add_right, ih]
    have hterm : vdot x (fun i => weightC t.alpha * vdot t.u x * t.u i) =
        weightC t.alpha * (vdot t.u x) ^ 2 := by
      rw [vdot_smul_right, vdot_comm x t.u]
      ring
    rw [hterm]; ring

lemma fwdOp_self_ge {r : ℕ} {ts : List (RankOneTerm r)} (hv : ValidTerms ts)
    (x : Fin r → ℝ) : vdot x x ≤ vdot x (fwdOp ts x) := by
  rw [vdot_fwdOp_self]
  have hnn : 0 ≤ (ts.map fun t => weightC t.alpha * (vdot t.u x) ^ 2).sum := by
    apply List.sum_nonneg
    intro y hy
    rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
    rcases hv t ht with ⟨_, h0, h1⟩
    exact mul_nonneg (weightC_nonneg h0 h1) (sq_nonneg _)
  linarith

lemma fwdOp_linear_sub_smul {r : ℕ} (ts : List (RankOneTerm r)) (a b : Fin r → ℝ)
    (s : ℝ) :
    fwdOp ts (fun i => a i - s * b i) = fun i => fwdOp ts a i - s * fwdOp ts b i := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    funext i
    simp only [fwdOp, ih]
    have hdot : vdot t.u (fun j => a j - s * b j) = vdot t.u a - s * vdot t.u b := by
      rw [vdot_sub_right, vdot_smul_right]
    rw [hdot]; ring

/-- Core recursive invariant for `invOp`: symmetry, exact inverse, and trace lower bound. -/
theorem invOp_invariants {r : ℕ} (ts : List (RankOneTerm r)) (hv : ValidTerms ts) :
    (∀ x y, vdot x (invOp ts y) = vdot (invOp ts x) y) ∧
    (∀ x, fwdOp ts (invOp ts x) = x) ∧
    (r : ℝ) - (ts.map fun t => t.alpha).sum ≤ opTrace (invOp ts) := by
  induction ts with
  | nil =>
    refine ⟨fun x y => rfl, fun x => rfl, ?_⟩
    simp only [List.map_nil, List.sum_nil, sub_zero, opTrace, invOp]
    have h1 : ∀ j : Fin r, vdot (eBasis j) (eBasis j) = 1 := by
      intro j; rw [vdot_eBasis_right]; simp [eBasis]
    simp [h1]
  | cons t ts ih =>
    have hv_ts : ValidTerms ts := fun s hs => hv s (List.mem_cons_of_mem t hs)
    rcases hv t List.mem_cons_self with ⟨hu1, hα0, hα1⟩
    rcases ih hv_ts with ⟨hsym, hinv, htr⟩
    set S := invOp ts
    set w := S t.u
    set c := weightC t.alpha
    set q := vdot t.u w
    have hc0 : 0 ≤ c := weightC_nonneg hα0 hα1
    have hAw : fwdOp ts w = t.u := hinv t.u
    have hw_le_q : vdot w w ≤ q := by
      have h1 := fwdOp_self_ge hv_ts w
      rw [hAw, vdot_comm w t.u] at h1
      exact h1
    have hq0 : 0 ≤ q := le_trans (vdot_self_nonneg w) hw_le_q
    have hq1 : q ≤ 1 := by
      have hcs := vdot_sq_le t.u w
      rw [hu1, one_mul] at hcs
      nlinarith
    have hden : 0 < 1 + c * q := by nlinarith
    set coef := c / (1 + c * q)
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      simp only [invOp]
      rw [vdot_sub_right, vdot_comm (fun i => S x i - coef * vdot w x * w i) y, vdot_sub_right]
      have h1 : vdot x (fun i => coef * vdot w y * w i) = coef * vdot w y * vdot w x := by
        rw [vdot_smul_right, vdot_comm x w]
      have h2 : vdot y (fun i => coef * vdot w x * w i) = coef * vdot w x * vdot w y := by
        rw [vdot_smul_right, vdot_comm y w]
      rw [h1, h2, hsym x y, vdot_comm y (S x)]; ring
    · intro x
      simp only [fwdOp, invOp]
      have hlin := fwdOp_linear_sub_smul ts (S x) w (coef * vdot w x)
      have hdot_u : vdot t.u (fun i => S x i - coef * vdot w x * w i) =
          vdot w x / (1 + c * q) := by
        rw [vdot_sub_right, vdot_smul_right, hsym t.u x]
        have : coef * vdot w x * q = (c * q / (1 + c * q)) * vdot w x := by unfold coef; ring
        have hd : 1 + c * q ≠ 0 := hden.ne'
        unfold coef; field_simp; ring
      funext i
      have hlin_i := congrFun hlin i
      simp only [hinv x, hAw] at hlin_i
      rw [hlin_i, hdot_u]
      have hd : 1 + c * q ≠ 0 := hden.ne'
      unfold coef; field_simp; ring
    · simp only [List.map_cons, List.sum_cons, opTrace, invOp]
      have hdiff : ∑ j : Fin r, vdot (eBasis j) (fun i => S (eBasis j) i - coef * vdot w (eBasis j) * w i) =
          opTrace S - coef * vdot w w := by
        have hstep : ∀ j : Fin r,
            vdot (eBasis j) (fun i => S (eBasis j) i - coef * vdot w (eBasis j) * w i) =
            vdot (eBasis j) (S (eBasis j)) - coef * (vdot w (eBasis j)) ^ 2 := by
          intro j
          rw [vdot_sub_right, vdot_smul_right, vdot_eBasis_left, vdot_eBasis_right, vdot_eBasis_left]
          ring
        simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_vdot_eBasis_sq]
        unfold opTrace; rfl
      rw [hdiff]
      have hstep_le : coef * vdot w w ≤ t.alpha := by
        have h1 : coef * vdot w w ≤ coef * q := mul_le_mul_of_nonneg_left hw_le_q (div_nonneg hc0 hden.le)
        have h2 : coef * q ≤ c / (1 + c) := by
          unfold coef
          rw [mul_comm, ← mul_div_assoc, div_le_div_iff₀ hden (by linarith)]
          nlinarith
        have h3 : c / (1 + c) = t.alpha := by
          unfold c weightC
          have h1m : 1 - t.alpha ≠ 0 := by linarith
          field_simp; ring
        linarith
      linarith

/-- Quadratic form upper bound: for every `(u, α) ∈ ts`, `⟨u, Σ u⟩ ≤ 1 - α`. -/
theorem invOp_quad_le {r : ℕ} {ts : List (RankOneTerm r)} (hv : ValidTerms ts)
    {t : RankOneTerm r} (ht : t ∈ ts) :
    vdot t.u (invOp ts t.u) ≤ 1 - t.alpha := by
  rcases invOp_invariants ts hv with ⟨_, hinv, _⟩
  rcases hv t ht with ⟨hu1, hα0, hα1⟩
  set y := invOp ts t.u
  set s := vdot t.u y
  have hAy : fwdOp ts y = t.u := hinv t.u
  have h1 := vdot_fwdOp_self ts y
  rw [hAy, vdot_comm y t.u] at h1
  have hterm_le : weightC t.alpha * s ^ 2 ≤
      (ts.map fun p => weightC p.alpha * (vdot p.u y) ^ 2).sum := by
    apply List.single_le_sum
    · intro z hz
      rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
      rcases hv p hp with ⟨_, hp0, hp1⟩
      exact mul_nonneg (weightC_nonneg hp0 hp1) (sq_nonneg _)
    · exact List.mem_map.mpr ⟨t, ht, rfl⟩
  have hcs := vdot_sq_le t.u y
  rw [hu1, one_mul] at hcs
  have hs0 : 0 ≤ s := by
    have := vdot_self_nonneg y
    have := fwdOp_self_ge hv y
    rw [hAy, vdot_comm y t.u] at this
    linarith
  have hquad : (1 + weightC t.alpha) * s ^ 2 ≤ s := by nlinarith
  have h1c : 1 + weightC t.alpha = 1 / (1 - t.alpha) := by
    unfold weightC
    have h1m : 1 - t.alpha ≠ 0 := by linarith
    field_simp; ring
  rw [h1c] at hquad
  have h1m_pos : 0 < 1 - t.alpha := by linarith
  have hmul : s ^ 2 ≤ s * (1 - t.alpha) := by
    have := mul_le_mul_of_nonneg_right hquad h1m_pos.le
    field_simp [h1m_pos.ne'] at this
    linarith
  by_cases hs_zero : s = 0
  · linarith
  · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
    nlinarith

/-- Explicit rank-1 quadratic decomposition identity for `Σ = Σ A Σ`:
for every vector `u ∈ ℝ^r`,
`∑_j ⟨u, Σ e_j⟩² + ∑_{(w,α) ∈ ts} c(α) ⟨u, Σ w⟩² = ⟨u, Σ u⟩`. -/
theorem invOp_rank1_decomp {r : ℕ} {ts : List (RankOneTerm r)} (hv : ValidTerms ts)
    (u : Fin r → ℝ) :
    (∑ j : Fin r, (vdot u (invOp ts (eBasis j))) ^ 2) +
    (ts.map fun t => weightC t.alpha * (vdot u (invOp ts t.u)) ^ 2).sum =
      vdot u (invOp ts u) := by
  rcases invOp_invariants ts hv with ⟨hsym, hinv, _⟩
  set y := invOp ts u
  have h1 : ∀ j : Fin r, vdot u (invOp ts (eBasis j)) = vdot y (eBasis j) :=
    fun j => hsym u (eBasis j)
  have h2 : ∀ t : RankOneTerm r, vdot u (invOp ts t.u) = vdot t.u y := by
    intro t; rw [hsym u t.u, vdot_comm]
  simp_rw [h1, h2]
  rw [sum_vdot_eBasis_sq y, ← vdot_fwdOp_self ts y, hinv u, vdot_comm]

/-- Explicit trace identity from the rank-1 decomposition of `Σ`:
`∑_j ‖Σ e_j‖² + ∑_{(w,α) ∈ ts} c(α) ‖Σ w‖² = tr(Σ)`. -/
theorem invOp_trace_decomp {r : ℕ} {ts : List (RankOneTerm r)} (hv : ValidTerms ts) :
    (∑ j : Fin r, vdot (invOp ts (eBasis j)) (invOp ts (eBasis j))) +
    (ts.map fun t => weightC t.alpha * vdot (invOp ts t.u) (invOp ts t.u)).sum =
      opTrace (invOp ts) := by
  unfold opTrace
  have hswap : ∀ i : Fin r,
      vdot (eBasis i) (invOp ts (eBasis i)) =
      (∑ j : Fin r, (vdot (eBasis i) (invOp ts (eBasis j))) ^ 2) +
      (ts.map fun t => weightC t.alpha * (vdot (eBasis i) (invOp ts t.u)) ^ 2).sum :=
    fun i => (invOp_rank1_decomp hv (eBasis i)).symm
  simp_rw [hswap, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := sum_vdot_eBasis_sq (invOp ts (eBasis j))
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [vdot_comm (invOp ts (eBasis j)) (eBasis i)]
  · set S := invOp ts
    have haux : ∀ ls : List (RankOneTerm r),
        (ls.map fun t => weightC t.alpha * vdot (S t.u) (S t.u)).sum =
        ∑ i : Fin r, (ls.map fun t => weightC t.alpha * (vdot (eBasis i) (S t.u)) ^ 2).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        rw [ih]
        congr 1
        rw [← Finset.mul_sum]
        congr 1
        have h := sum_vdot_eBasis_sq (S t.u)
        rw [← h]
        exact Finset.sum_congr rfl fun i _ => by rw [vdot_comm (S t.u) (eBasis i)]
    exact haux ts

end C10c
