module

public import Spencer.PotentialSetup
public import Spencer.LinearAlgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Spencer.TangentHessian

Step 2a of the potential-barrier theorem: at any minimizer `zStar ∈ Ω` with `R(zStar) > 1 + δ`,
constructs the Hessian-rescaled tangent subspace `H' = ker L ⊆ ℝ^I` (enforcing `t' = 0` and
orthogonality to all rows with `F(x_k) ≥ 1`), computes its dimension lower bound and Bessel
projection bounds, and derives the directional second-derivative inequality for every `ξ ∈ ℝ^{r'}`.
-/

@[expose] public section

namespace C10c

/-- Output of the tangent-subspace Hessian reduction at an interior-budget minimizer `zStar`. -/
structure TangentData (H : PotentialHyp) (n : ℕ) (A : Fin n → Fin n → ℝ) (β : ℝ)
    (zStar : Fin n → ℝ) where
  r' : ℕ
  CI : ℝ
  hCI_pos : 0 < CI
  B : Finset (Fin n × Bool)
  T : Finset (Fin n × Bool)
  hB_def : ∀ k, k ∈ B ↔ 1 ≤ H.F (rowSlack H A β k zStar)
  hT_def : ∀ k, k ∈ T ↔ H.F (rowSlack H A β k zStar) < 1
  hCI_lt : CI < (r' : ℝ) - ∑ k ∈ T, H.F (rowSlack H A β k zStar)
  projB : (Fin n × Bool) → (Fin r' → ℝ)
  hprojB_B : ∀ k ∈ B, projB k = 0
  hprojB_norm : ∀ k, H.γ * vdot (projB k) (projB k) ≤ CI
  hdir_nonneg : ∀ ξ : Fin r' → ℝ,
    0 ≤ ∑ k : Fin n × Bool,
      (-(vdot ξ ξ) * (-(rowSlack H A β k zStar * H.F' (rowSlack H A β k zStar)) -
          2 * H.F (rowSlack H A β k zStar)) +
        H.γ * (vdot (projB k) ξ) ^ 2 * H.F'' (rowSlack H A β k zStar))

/-- Constructs `TangentData` at a minimizer `zStar ∈ Ω` satisfying `Φ(zStar) < 1` and
`R(zStar) > 1 + δ`. -/
noncomputable def buildTangentData (H : PotentialHyp) {n : ℕ}
    {A : Fin n → Fin n → ℝ} (hA : IsUnitMatrix n A) {β : ℝ}
    {zStar : Fin n → ℝ} (hzStar_Ω : zStar ∈ FeasibleDom H A β)
    (hzStar_minΩ : ∀ z ∈ FeasibleDom H A β, potPhi H A β zStar ≤ potPhi H A β z)
    (hΦ : potPhi H A β zStar < 1) (hR_gt : 1 + H.δ < coordR H zStar) :
    TangentData H n A β zStar := by
  classical
  let tS : ℝ := coordT H zStar
  have htS_pos : 0 < tS := by unfold tS coordT; linarith [H.hδ]
  let I : Finset (Fin n) := Finset.univ.filter fun j => |zStar j| < 1
  have hR_I : coordR H zStar = ∑ j ∈ I, H.ρ (zStar j) := by
    unfold coordR
    rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin n => |zStar j| < 1) Finset.univ)]
    intro j _ hjI
    have hge1 : 1 ≤ |zStar j| := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjI; exact hjI
    have heq1 : |zStar j| = 1 := le_antisymm (hzStar_Ω.1 j) hge1
    rcases eq_or_eq_neg_of_abs_eq heq1 with hp | hm
    · rw [hp, H.hρ_one]
    · rw [hm, H.hρ_even, H.hρ_one]
  have hI_nonempty : I.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hR_I
    linarith [H.hδ]
  let xk : Fin n × Bool → ℝ := fun k => rowSlack H A β k zStar
  have hxk_pos : ∀ k, 0 < xk k := by
    intro k; unfold xk rowSlack
    have hsr_lt : signedRow A k zStar < β := by
      have habs := hzStar_Ω.2.2 k.1
      unfold signedRow; cases k.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        linarith [abs_lt.mp habs]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr H.hγ) (by linarith)) (Real.sqrt_pos.mpr htS_pos)
  have hsumF_lt : ∑ k : Fin n × Bool, H.F (xk k) < tS := by
    have h := hΦ; unfold potPhi at h; exact (div_lt_one htS_pos).mp h
  let wI : {j : Fin n // j ∈ I} → ℝ := fun j => Real.sqrt (-H.ρ'' (zStar j.1) / 2)
  let CI : ℝ := (I.card : ℝ) - coordR H zStar
  have hCI_pos : 0 < CI := by
    have hsum_lt : ∑ j ∈ I, H.ρ (zStar j) < ∑ _j ∈ I, (1 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hI_nonempty fun j _ => H.hρ_lt1 (zStar j) (hzStar_Ω.1 j)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_lt
    unfold CI; linarith
  let bVec : (Fin n × Bool) → EuclideanSpace ℝ {j : Fin n // j ∈ I} := fun k =>
    WithLp.toLp 2 (fun j : {j : Fin n // j ∈ I} => signedEntry A k j.1 / wI j)
  have hbVec_norm : ∀ k, H.γ * ‖bVec k‖ ^ 2 ≤ CI := by
    intro k
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : {j : Fin n // j ∈ I}, H.γ * ‖bVec k j‖ ^ 2 ≤ 1 - H.ρ (zStar j.1) := by
      intro j
      have hnrpp : 0 < -H.ρ'' (zStar j.1) := H.hρ_nrpp (zStar j.1) (hzStar_Ω.1 j.1)
      have hsq : (wI j) ^ 2 = -H.ρ'' (zStar j.1) / 2 := Real.sq_sqrt (div_nonneg hnrpp.le two_pos.le)
      have hnorm : ‖bVec k j‖ ^ 2 = (signedEntry A k j.1) ^ 2 / (wI j) ^ 2 := by
        simp only [bVec, Real.norm_eq_abs, sq_abs, div_pow]
      rw [hnorm, hsq]
      have h1 : (signedEntry A k j.1) ^ 2 ≤ 1 := signedEntry_sq_le_one hA k j.1
      have h2 : H.γ * ((signedEntry A k j.1) ^ 2 / (-H.ρ'' (zStar j.1) / 2)) ≤
          2 * H.γ / (-H.ρ'' (zStar j.1)) := by
        have hdiv : (signedEntry A k j.1) ^ 2 / (-H.ρ'' (zStar j.1) / 2) ≤
            1 / (-H.ρ'' (zStar j.1) / 2) :=
          div_le_div_of_nonneg_right h1 (div_nonneg hnrpp.le two_pos.le)
        have hmul := mul_le_mul_of_nonneg_left hdiv H.hγ.le
        have hEq : H.γ * (1 / (-H.ρ'' (zStar j.1) / 2)) = 2 * H.γ / (-H.ρ'' (zStar j.1)) := by
          field_simp [hnrpp.ne']
        linarith
      have hbud : 2 * H.γ / (-H.ρ'' (zStar j.1)) ≤ 1 - H.ρ (zStar j.1) :=
        (div_le_iff₀ hnrpp).mpr (by linarith [H.hρ_bud (zStar j.1) (hzStar_Ω.1 j.1)])
      linarith
    rw [Finset.mul_sum]
    calc ∑ j : {j : Fin n // j ∈ I}, H.γ * ‖bVec k j‖ ^ 2
        ≤ ∑ j : {j : Fin n // j ∈ I}, (1 - H.ρ (zStar j.1)) := Finset.sum_le_sum fun j _ => hterm j
      _ = ∑ j ∈ I, (1 - H.ρ (zStar j)) := Finset.sum_coe_sort I fun j => 1 - H.ρ (zStar j)
      _ = (I.card : ℝ) - ∑ j ∈ I, H.ρ (zStar j) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = CI := by unfold CI; linarith
  let B : Finset (Fin n × Bool) := Finset.univ.filter fun k => 1 ≤ H.F (xk k)
  let T : Finset (Fin n × Bool) := Finset.univ.filter fun k => H.F (xk k) < 1
  let gGrad : EuclideanSpace ℝ {j : Fin n // j ∈ I} :=
    WithLp.toLp 2 (fun j : {j : Fin n // j ∈ I} => H.ρ' (zStar j.1) / wI j)
  let L : EuclideanSpace ℝ {j : Fin n // j ∈ I} →ₗ[ℝ] (Option {k // k ∈ B} → ℝ) :=
    { toFun := fun ξ o => match o with
        | none => @inner ℝ _ _ gGrad ξ
        | some k => @inner ℝ _ _ (bVec k.1) ξ
      map_add' := fun x y => by ext o; cases o <;> simp [inner_add_right]
      map_smul' := fun c x => by ext o; cases o <;> simp [inner_smul_right] }
  let Hsub : Submodule ℝ (EuclideanSpace ℝ {j : Fin n // j ∈ I}) := LinearMap.ker L
  let r' : ℕ := Module.finrank ℝ Hsub
  have hr'_ge : (I.card : ℝ) - 1 - (B.card : ℝ) ≤ (r' : ℝ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℝ (EuclideanSpace ℝ {j : Fin n // j ∈ I}) = I.card := by
      rw [finrank_euclideanSpace, Fintype.card_coe]
    have hrng : Module.finrank ℝ (LinearMap.range L) ≤ 1 + B.card := by
      have hle := Submodule.finrank_le (LinearMap.range L)
      have hcod : Module.finrank ℝ (Option {k // k ∈ B} → ℝ) = 1 + B.card := by
        rw [Module.finrank_pi, Fintype.card_option, Fintype.card_coe, add_comm]
      omega
    have hnat : I.card ≤ 1 + B.card + r' := by unfold r' Hsub; omega
    have hreal : (I.card : ℝ) ≤ 1 + (B.card : ℝ) + (r' : ℝ) := by exact_mod_cast hnat
    linarith
  have hB_le : (B.card : ℝ) ≤ ∑ k ∈ B, H.F (xk k) := by
    calc (B.card : ℝ) = ∑ _k ∈ B, (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ B, H.F (xk k) := Finset.sum_le_sum fun k hk => (Finset.mem_filter.mp hk).2
  have hBT_sum : (∑ k ∈ B, H.F (xk k)) + (∑ k ∈ T, H.F (xk k)) = ∑ k : Fin n × Bool, H.F (xk k) := by
    have hdisj : Disjoint B T := by
      rw [Finset.disjoint_left]; intro k hkB hkT
      linarith [(Finset.mem_filter.mp hkB).2, (Finset.mem_filter.mp hkT).2]
    have hunion : B ∪ T = Finset.univ := by
      ext k; simp only [B, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt 1 (H.F (xk k))
    rw [← Finset.sum_union hdisj, hunion]
  have hCI_lt : CI < (r' : ℝ) - ∑ k ∈ T, H.F (xk k) := by
    unfold CI tS coordT at *; linarith
  let ob : OrthonormalBasis (Fin r') ℝ Hsub := stdOrthonormalBasis ℝ Hsub
  let emb : (Fin r' → ℝ) → EuclideanSpace ℝ {j : Fin n // j ∈ I} :=
    fun ξ => ∑ m : Fin r', ξ m • (ob m).1
  have hemb_mem : ∀ ξ, emb ξ ∈ Hsub := fun ξ =>
    Submodule.sum_mem Hsub fun m _ => Submodule.smul_mem Hsub (ξ m) (ob m).2
  have hemb_inner : ∀ ξ η, @inner ℝ _ _ (emb ξ) (emb η) = vdot ξ η := by
    intro ξ η
    unfold emb vdot
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single m]
    · have h1 : @inner ℝ _ _ (ob m).1 (ob m).1 = 1 := by
        rw [real_inner_self_eq_norm_sq]
        have hn : ‖(ob m).1‖ = 1 := ob.orthonormal.1 m
        rw [hn, one_pow]
      rw [h1]; ring
    · intro l _ hlm
      have h0 : @inner ℝ _ _ (ob l).1 (ob m).1 = 0 := ob.orthonormal.2 hlm
      rw [h0]; ring
    · intro h; exact absurd (Finset.mem_univ m) h
  let projB : (Fin n × Bool) → (Fin r' → ℝ) := fun k m => @inner ℝ _ _ (bVec k) (ob m).1
  have hproj_inner : ∀ k ξ, @inner ℝ _ _ (bVec k) (emb ξ) = vdot (projB k) ξ := by
    intro k ξ
    unfold emb projB vdot
    simp only [inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  have hbessel : ∀ k, vdot (projB k) (projB k) ≤ ‖bVec k‖ ^ 2 := by
    intro k
    have hnn : 0 ≤ @inner ℝ _ _ (bVec k - emb (projB k)) (bVec k - emb (projB k)) :=
      real_inner_self_nonneg
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hproj_inner k (projB k),
      real_inner_comm (bVec k) (emb (projB k)), hproj_inner k (projB k),
      hemb_inner (projB k) (projB k), real_inner_self_eq_norm_sq] at hnn
    linarith
  have hdir_nonneg : ∀ ξ : Fin r' → ℝ,
      0 ≤ ∑ k : Fin n × Bool,
        (-(vdot ξ ξ) * (-(rowSlack H A β k zStar * H.F' (rowSlack H A β k zStar)) -
            2 * H.F (rowSlack H A β k zStar)) +
          H.γ * (vdot (projB k) ξ) ^ 2 * H.F'' (rowSlack H A β k zStar)) := by
    intro ξ
    let v : Fin n → ℝ := fun j => if hj : j ∈ I then (emb ξ) ⟨j, hj⟩ / wI ⟨j, hj⟩ else 0
    let zLine : ℝ → (Fin n → ℝ) := fun s j => zStar j + s * v j
    have hline_Ω : ∀ᶠ s in nhds (0 : ℝ), zLine s ∈ FeasibleDom H A β := by
      have h1 : ∀ᶠ s in nhds (0 : ℝ), ∀ j : Fin n, |zLine s j| ≤ 1 := by
        rw [Filter.eventually_all]
        intro j
        by_cases hj : j ∈ I
        · have hlt : |zStar j| < 1 := (Finset.mem_filter.mp hj).2
          have hcont : ContinuousAt (fun s => |zLine s j|) 0 := by unfold zLine; fun_prop
          exact (hcont.eventually (Iio_mem_nhds (by simpa [zLine] using hlt))).mono fun s hs => hs.le
        · exact Filter.Eventually.of_forall fun s => by
            simp only [zLine, v, hj, ↓reduceDIte, mul_zero, add_zero]; exact hzStar_Ω.1 j
      have h2 : ∀ᶠ s in nhds (0 : ℝ), 1 + H.δ ≤ coordR H (zLine s) := by
        have hcont : ContinuousAt (fun s => coordR H (zLine s)) 0 :=
          (continuous_coordR H n).continuousAt.comp (continuous_pi fun j => by unfold zLine; fun_prop).continuousAt
        exact (hcont.eventually (Ioi_mem_nhds (by simpa [zLine] using hR_gt))).mono fun s hs => hs.le
      have h3 : ∀ᶠ s in nhds (0 : ℝ), ∀ i : Fin n, |rowSum n A (zLine s) i| < β := by
        rw [Filter.eventually_all]
        intro i
        have hcont : ContinuousAt (fun s => |rowSum n A (zLine s) i|) 0 :=
          (continuous_abs.comp (continuous_rowSum A i)).continuousAt.comp
            (continuous_pi fun j => by unfold zLine; fun_prop).continuousAt
        exact hcont.eventually (Iio_mem_nhds (by simpa [zLine] using hzStar_Ω.2.2 i))
      filter_upwards [h1, h2, h3] with s h1s h2s h3s using ⟨h1s, h2s, h3s⟩
    have hlocMin : IsLocalMin (fun s => potPhi H A β (zLine s)) 0 := by
      filter_upwards [hline_Ω] with s hs
      have h0 : zLine 0 = zStar := by ext j; simp [zLine]
      rw [h0]
      exact hzStar_minΩ (zLine s) hs
    let tL : ℝ → ℝ := fun s => coordT H (zLine s)
    let tL' : ℝ → ℝ := fun s => ∑ j : Fin n, H.ρ' (zLine s j) * v j
    let tL'' : ℝ := ∑ j : Fin n, H.ρ'' (zStar j) * (v j) ^ 2
    have htL_d1 : ∀ s, HasDerivAt tL (tL' s) s := by
      intro s
      have hsum : HasDerivAt (fun r => ∑ j : Fin n, H.ρ (zLine r j)) (tL' s) s := by
        apply HasDerivAt.fun_sum; intro j _
        have hlin : HasDerivAt (fun r => zStar j + r * v j) (v j) s := by
          simpa only [id_eq, one_mul] using ((hasDerivAt_id s).mul_const (v j)).const_add (zStar j)
        exact (H.hρ_d1 (zLine s j)).comp s hlin
      simpa [tL, coordT, coordR] using hsum.sub_const 1
    have htL_d2 : HasDerivAt tL' tL'' 0 := by
      have hsum : HasDerivAt tL' (∑ j : Fin n, (H.ρ'' (zLine 0 j) * v j) * v j) 0 := by
        change HasDerivAt (fun s => ∑ j : Fin n, H.ρ' (zLine s j) * v j) _ 0
        apply HasDerivAt.fun_sum; intro j _
        have hlin : HasDerivAt (fun r => zStar j + r * v j) (v j) 0 := by
          simpa only [id_eq, one_mul] using ((hasDerivAt_id 0).mul_const (v j)).const_add (zStar j)
        exact ((H.hρ_d2 (zLine 0 j)).comp 0 hlin).mul_const (v j)
      convert hsum using 1
      refine Finset.sum_congr rfl fun j _ => ?_; simp [zLine]; ring
    have htL0 : tL 0 = tS := by
      have h0 : zLine 0 = zStar := by ext j; simp [zLine]
      simp [tL, h0, tS]
    have htL'0 : tL' 0 = 0 := by
      have hL0 : L (emb ξ) none = 0 := congrFun (LinearMap.mem_ker.mp (hemb_mem ξ)) none
      have hL_eq : L (emb ξ) none = tL' 0 := by
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial, gGrad, tL', zLine, zero_mul, add_zero]
        rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin n => |zStar j| < 1) Finset.univ)]
        · rw [← Finset.sum_coe_sort I fun j => H.ρ' (zStar j) * v j]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [v, j.2, ↓reduceDIte]; ring
        · intro j _ hjI; change j ∉ I at hjI; simp only [v, hjI, ↓reduceDIte, mul_zero]
      linarith
    have htL''_eq : tL'' = -2 * vdot ξ ξ := by
      have hv_eq : tL'' = -2 * @inner ℝ _ _ (emb ξ) (emb ξ) := by
        simp only [tL'', PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin n => |zStar j| < 1) Finset.univ)]
        · rw [← Finset.sum_coe_sort I fun j => H.ρ'' (zStar j) * (v j) ^ 2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rcases j with ⟨j, hj⟩
          simp only [v, hj, ↓reduceDIte]
          have hnrpp : 0 < -H.ρ'' (zStar j) := H.hρ_nrpp (zStar j) (hzStar_Ω.1 j)
          have hsq : (wI ⟨j, hj⟩) ^ 2 = -H.ρ'' (zStar j) / 2 := Real.sq_sqrt (div_nonneg hnrpp.le two_pos.le)
          have hne : -H.ρ'' (zStar j) / 2 ≠ 0 := by linarith
          rw [div_pow, hsq, mul_div_assoc', div_eq_iff hne]
          ring
        · intro j _ hjI; change j ∉ I at hjI; simp only [v, hjI, ↓reduceDIte]; ring
      rw [hv_eq, hemb_inner ξ ξ]
    have hrow_lin : ∀ k s, β - signedRow A k (zLine s) =
        (β - signedRow A k zStar) - s * vdot (projB k) ξ := by
      intro k s
      have hα : signedRow A k v = vdot (projB k) ξ := by
        rw [← hproj_inner k ξ]
        simp only [signedRow_eq_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, bVec]
        rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin n => |zStar j| < 1) Finset.univ)]
        · rw [← Finset.sum_coe_sort I fun j => signedEntry A k j * v j]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [v, j.2, ↓reduceDIte]; ring
        · intro j _ hjI; change j ∉ I at hjI; simp only [v, hjI, ↓reduceDIte, mul_zero]
      have hsr : signedRow A k (zLine s) = signedRow A k zStar + s * signedRow A k v := by
        simp only [signedRow_eq_sum, zLine]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsr, hα]; ring
    have hterm_all : ∀ k : Fin n × Bool,
        let u0 := β - signedRow A k zStar
        let α := vdot (projB k) ξ
        let xkL : ℝ → ℝ := fun s => Real.sqrt H.γ * (u0 - s * α) / Real.sqrt (tL s)
        let xkL' : ℝ → ℝ := fun s =>
          -(Real.sqrt H.γ * α) / Real.sqrt (tL s) -
          (Real.sqrt H.γ * (u0 - s * α) * tL' s) / (2 * tL s * Real.sqrt (tL s))
        let gk : ℝ → ℝ := fun s => H.F (xkL s) / tL s
        let gk' : ℝ → ℝ := fun s => -tL' s / (tL s) ^ 2 * H.F (xkL s) + H.F' (xkL s) * xkL' s / tL s
        (∀ᶠ s in nhds (0 : ℝ), HasDerivAt gk (gk' s) s) ∧
        HasDerivAt gk'
          ((-(vdot ξ ξ) * (-(xk k * H.F' (xk k)) - 2 * H.F (xk k)) +
            H.γ * α ^ 2 * H.F'' (xk k)) / tS ^ 2) 0 := by
      intro k
      have hu0_pos : 0 < β - signedRow A k zStar := by
        have habs := hzStar_Ω.2.2 k.1
        unfold signedRow; cases k.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          linarith [abs_lt.mp habs]
      have hxk_eq : Real.sqrt H.γ * (β - signedRow A k zStar) / Real.sqrt tS = xk k := rfl
      have hcall := hasDerivAt_phi_term_deriv (t := tL) (t' := tL')
        (F := H.F) (F' := H.F') (t0 := tS) (t2 := tL'') (γ := H.γ)
        (u0 := β - signedRow A k zStar) (α := vdot (projB k) ξ) (F2 := H.F'' (xk k))
        htS_pos H.hγ hu0_pos (Filter.Eventually.of_forall htL_d1) htL0 htL'0 htL_d2
        H.hF_d1 (hxk_eq.symm ▸ H.hF_d2 (xk k) (hxk_pos k))
      refine ⟨hcall.1, ?_⟩
      convert hcall.2 using 2
      simp only [htL0, htL''_eq, hxk_eq, sub_zero, zero_mul]
      ring
    let gkSum' : ℝ → ℝ := fun s => ∑ k : Fin n × Bool,
      (-tL' s / (tL s) ^ 2 * H.F (rowSlack H A β k (zLine s)) +
       H.F' (rowSlack H A β k (zLine s)) *
         (-(Real.sqrt H.γ * vdot (projB k) ξ) / Real.sqrt (tL s) -
           (Real.sqrt H.γ * ((β - signedRow A k zStar) - s * vdot (projB k) ξ) * tL' s) /
           (2 * tL s * Real.sqrt (tL s))) / tL s)
    have hΦ_eq_sum : (fun s => potPhi H A β (zLine s)) = fun s =>
        ∑ k : Fin n × Bool, H.F (rowSlack H A β k (zLine s)) / tL s := by
      funext s; unfold potPhi tL; rw [Finset.sum_div]
    have hΦ_d1 : ∀ᶠ s in nhds (0 : ℝ), HasDerivAt (fun r => potPhi H A β (zLine r)) (gkSum' s) s := by
      have hall : ∀ᶠ s in nhds (0 : ℝ), ∀ k : Fin n × Bool,
          HasDerivAt (fun r => H.F (rowSlack H A β k (zLine r)) / tL r)
            (-tL' s / (tL s) ^ 2 * H.F (rowSlack H A β k (zLine s)) +
             H.F' (rowSlack H A β k (zLine s)) *
               (-(Real.sqrt H.γ * vdot (projB k) ξ) / Real.sqrt (tL s) -
                 (Real.sqrt H.γ * ((β - signedRow A k zStar) - s * vdot (projB k) ξ) * tL' s) /
                 (2 * tL s * Real.sqrt (tL s))) / tL s) s := by
        rw [Filter.eventually_all]
        intro k
        filter_upwards [(hterm_all k).1] with s hs
        have hceq : (fun r => H.F (rowSlack H A β k (zLine r)) / tL r) =
            fun r => H.F (Real.sqrt H.γ * ((β - signedRow A k zStar) - r * vdot (projB k) ξ) /
              Real.sqrt (tL r)) / tL r := by
          funext r; unfold rowSlack tL; rw [hrow_lin k r]
        rw [hceq]
        simpa only [rowSlack, tL, hrow_lin k s] using hs
      filter_upwards [hall] with s hs
      rw [hΦ_eq_sum]
      exact HasDerivAt.fun_sum fun k _ => hs k
    have hΦ_d2 : HasDerivAt gkSum'
        ((∑ k : Fin n × Bool,
          (-(vdot ξ ξ) * (-(xk k * H.F' (xk k)) - 2 * H.F (xk k)) +
            H.γ * (vdot (projB k) ξ) ^ 2 * H.F'' (xk k))) / tS ^ 2) 0 := by
      rw [Finset.sum_div]
      change HasDerivAt (fun s => ∑ k : Fin n × Bool, _) _ 0
      apply HasDerivAt.fun_sum; intro k _
      have hceq : (fun s => -tL' s / (tL s) ^ 2 * H.F (rowSlack H A β k (zLine s)) +
          H.F' (rowSlack H A β k (zLine s)) *
            (-(Real.sqrt H.γ * vdot (projB k) ξ) / Real.sqrt (tL s) -
              (Real.sqrt H.γ * ((β - signedRow A k zStar) - s * vdot (projB k) ξ) * tL' s) /
              (2 * tL s * Real.sqrt (tL s))) / tL s) =
          (fun s => -tL' s / (tL s) ^ 2 *
            H.F (Real.sqrt H.γ * ((β - signedRow A k zStar) - s * vdot (projB k) ξ) / Real.sqrt (tL s)) +
          H.F' (Real.sqrt H.γ * ((β - signedRow A k zStar) - s * vdot (projB k) ξ) / Real.sqrt (tL s)) *
            (-(Real.sqrt H.γ * vdot (projB k) ξ) / Real.sqrt (tL s) -
              (Real.sqrt H.γ * ((β - signedRow A k zStar) - s * vdot (projB k) ξ) * tL' s) /
              (2 * tL s * Real.sqrt (tL s))) / tL s) := by
        funext s; simp only [rowSlack, tL, hrow_lin k s]
      rw [hceq]
      exact (hterm_all k).2
    have hnn := second_deriv_nonneg_of_isLocalMin hlocMin hΦ_d1 hΦ_d2
    have ht2_pos : 0 < tS ^ 2 := sq_pos_of_pos htS_pos
    exact (div_nonneg_iff.mp hnn).resolve_right (fun h => not_lt_of_ge h.2 ht2_pos) |>.1
  exact
    { r' := r'
      CI := CI
      hCI_pos := hCI_pos
      B := B
      T := T
      hB_def := fun k => by simp [B, xk]
      hT_def := fun k => by simp [T, xk]
      hCI_lt := hCI_lt
      projB := projB
      hprojB_B := fun k hkB => by
        funext m
        have hL0 : L (ob m).1 (some ⟨k, hkB⟩) = 0 :=
          congrFun (LinearMap.mem_ker.mp (ob m).2) (some ⟨k, hkB⟩)
        exact hL0
      hprojB_norm := fun k => le_trans (mul_le_mul_of_nonneg_left (hbessel k) H.hγ.le) (hbVec_norm k)
      hdir_nonneg := hdir_nonneg }

end C10c
