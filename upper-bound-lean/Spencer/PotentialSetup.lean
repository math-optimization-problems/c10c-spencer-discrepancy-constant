module

public import Spencer.Spec
public import Spencer.KaramataRounding
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact

/-!
# Spencer.PotentialSetup

Setup, compact sublevel minimization (Step 1), and boundary-margin + Karamata rounding
(Step 3) for the `C_{10c}` potential-barrier proof.
-/

@[expose] public section

namespace C10c

/-- Bundled analytic hypotheses on the coordinate barrier `ρ` and row potential `F`. -/
structure PotentialHyp where
  ρ : ℝ → ℝ
  ρ' : ℝ → ℝ
  ρ'' : ℝ → ℝ
  F : ℝ → ℝ
  F' : ℝ → ℝ
  F'' : ℝ → ℝ
  ρ0 : ℝ
  γ : ℝ
  δ : ℝ
  uLo : ℝ
  k : ℕ
  hρ0 : 0 < ρ0
  hρ0_lt : ρ0 < 1
  hγ : 0 < γ
  hδ : 0 < δ
  huLo0 : 0 ≤ uLo
  huLo1 : uLo ≤ 1
  hρ_even : ∀ u, ρ (-u) = ρ u
  hρ_zero : ρ 0 = ρ0
  hρ_one : ρ 1 = 0
  hρ_d1 : ∀ u, HasDerivAt ρ (ρ' u) u
  hρ_d2 : ∀ u, HasDerivAt ρ' (ρ'' u) u
  hρ_nrpp : ∀ u, |u| ≤ 1 → 0 < -ρ'' u
  hρ_nn : ∀ u, |u| ≤ 1 → 0 ≤ ρ u
  hρ_lt1 : ∀ u, |u| ≤ 1 → ρ u < 1
  hρ_le0 : ∀ u, |u| ≤ 1 → ρ u ≤ ρ0
  hρ_bud : ∀ u, |u| ≤ 1 → 2 * γ ≤ (-ρ'' u) * (1 - ρ u)
  hρ_conc : ConcaveOn ℝ (Set.Icc 0 1) ρ
  hρ_anti : StrictAntiOn ρ (Set.Icc 0 1)
  hkar : 1 + δ - (k : ℝ) * ρ0 ≤ ρ uLo ∧ 1 + δ - (k : ℝ) * ρ0 < ρ0
  hF_d1 : ∀ x, 0 < x → HasDerivAt F (F' x) x
  hF_d2 : ∀ x, 0 < x → HasDerivAt F' (F'' x) x
  hF_pos : ∀ x, 0 < x → 0 < F x
  hF_neg1 : ∀ x, 0 < x → F' x < 0
  hF_pos2 : ∀ x, 0 < x → 0 < F'' x
  hF_psi : ∀ x, 0 < x → 0 < -(x * F' x) - 2 * F x
  hF_def : ∀ x, 0 < x → F'' x * (1 - F x) < -(x * F' x) - 2 * F x
  hF_blow : ∀ M : ℝ, ∃ η > 0, ∀ x, 0 < x → x < η → M ≤ F x

lemma F_strictAntiOn (H : PotentialHyp) : StrictAntiOn H.F (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · exact fun x hx => (H.hF_d1 x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(H.hF_d1 x hx).deriv]
    exact H.hF_neg1 x hx

/-- Signed row value `s * ⟨a_i, z⟩` indexed by `k = (i, s) : Fin n × Bool`. -/
def signedRow {n : ℕ} (A : Fin n → Fin n → ℝ) (k : Fin n × Bool) (z : Fin n → ℝ) : ℝ :=
  if k.2 then rowSum n A z k.1 else -rowSum n A z k.1

def signedEntry {n : ℕ} (A : Fin n → Fin n → ℝ) (k : Fin n × Bool) (j : Fin n) : ℝ :=
  if k.2 then A k.1 j else -A k.1 j

lemma signedRow_eq_sum {n : ℕ} (A : Fin n → Fin n → ℝ) (k : Fin n × Bool) (z : Fin n → ℝ) :
    signedRow A k z = ∑ j : Fin n, signedEntry A k j * z j := by
  unfold signedRow signedEntry rowSum
  cases k.2 <;> simp [Finset.sum_neg_distrib]

lemma signedEntry_sq_le_one {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsUnitMatrix n A)
    (k : Fin n × Bool) (j : Fin n) : (signedEntry A k j) ^ 2 ≤ 1 := by
  unfold signedEntry
  have h : |A k.1 j| ≤ 1 := hA k.1 j
  have hsq : (A k.1 j) ^ 2 ≤ 1 := by nlinarith [abs_le.mp h]
  cases k.2 <;> simpa using hsq

/-- Total coordinate barrier `R(z) = ∑_j ρ(z_j)`. -/
def coordR (H : PotentialHyp) {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, H.ρ (z j)

/-- Remaining coordinate budget `t(z) = R(z) - 1`. -/
def coordT (H : PotentialHyp) {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  coordR H z - 1

/-- Scaled row slack `x_k(z) = √γ (β - signedRow A k z) / √(t(z))`. -/
noncomputable def rowSlack (H : PotentialHyp) {n : ℕ} (A : Fin n → Fin n → ℝ) (β : ℝ)
    (k : Fin n × Bool) (z : Fin n → ℝ) : ℝ :=
  Real.sqrt H.γ * (β - signedRow A k z) / Real.sqrt (coordT H z)

/-- Normalized potential `Φ(z) = t(z)⁻¹ ∑_k F(x_k(z))`. -/
noncomputable def potPhi (H : PotentialHyp) {n : ℕ} (A : Fin n → Fin n → ℝ) (β : ℝ)
    (z : Fin n → ℝ) : ℝ :=
  (∑ k : Fin n × Bool, H.F (rowSlack H A β k z)) / coordT H z

/-- Feasible domain `Ω = {z ∈ [-1, 1]^n : R(z) ≥ 1 + δ, ‖Az‖_∞ < β}`. -/
def FeasibleDom (H : PotentialHyp) {n : ℕ} (A : Fin n → Fin n → ℝ) (β : ℝ) : Set (Fin n → ℝ) :=
  {z | (∀ j, |z j| ≤ 1) ∧ 1 + H.δ ≤ coordR H z ∧ ∀ i, |rowSum n A z i| < β}

lemma continuous_coordR (H : PotentialHyp) (n : ℕ) : Continuous (coordR H (n := n)) :=
  continuous_finsetSum _ fun j _ =>
    (continuous_iff_continuousAt.mpr fun u => (H.hρ_d1 u).continuousAt).comp (continuous_apply j)

lemma continuous_rowSum {n : ℕ} (A : Fin n → Fin n → ℝ) (i : Fin n) :
    Continuous (fun z : Fin n → ℝ => rowSum n A z i) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

/-- Step 1: Existence of a global minimizer `zStar ∈ Ω` of `Φ` with `Φ(zStar) < 1`. -/
theorem exists_potential_minimizer (H : PotentialHyp) {n : ℕ} (hn : 1 ≤ n)
    (A : Fin n → Fin n → ℝ) (hn_rho : 1 + H.δ < (n : ℝ) * H.ρ0)
    {xN : ℝ} (hxN : 0 < xN) (hFxN : H.F xN < ((n : ℝ) * H.ρ0 - 1) / (2 * (n : ℝ))) :
    let β := Real.sqrt (((n : ℝ) * H.ρ0 - 1) / H.γ) * xN
    ∃ zStar ∈ FeasibleDom H A β,
      potPhi H A β zStar < 1 ∧ ∀ z ∈ FeasibleDom H A β, potPhi H A β zStar ≤ potPhi H A β z := by
  intro β
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht0_pos : 0 < (n : ℝ) * H.ρ0 - 1 := by linarith [H.hδ]
  have hβ_pos : 0 < β := mul_pos (Real.sqrt_pos.mpr (div_pos ht0_pos H.hγ)) hxN
  have hR_zero : coordR H (0 : Fin n → ℝ) = (n : ℝ) * H.ρ0 := by simp [coordR, H.hρ_zero]
  have hΦ0_lt_one : potPhi H A β 0 < 1 := by
    have hcard : (Fintype.card (Fin n × Bool) : ℝ) = 2 * (n : ℝ) := by
      simp [Fintype.card_prod, mul_comm]
    have hx0 : ∀ k : Fin n × Bool, rowSlack H A β k 0 = xN := by
      intro k
      have hsr : signedRow A k 0 = 0 := by simp [signedRow, rowSum]
      unfold rowSlack coordT
      rw [hsr, sub_zero, hR_zero]
      have hsq : Real.sqrt (((n : ℝ) * H.ρ0 - 1) / H.γ) =
          Real.sqrt ((n : ℝ) * H.ρ0 - 1) / Real.sqrt H.γ := Real.sqrt_div ht0_pos.le H.γ
      unfold β; rw [hsq]
      have h1 : Real.sqrt H.γ ≠ 0 := Real.sqrt_ne_zero'.mpr H.hγ
      have h2 : Real.sqrt ((n : ℝ) * H.ρ0 - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr ht0_pos
      field_simp [h1, h2]
    unfold potPhi coordT
    simp_rw [hx0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, hR_zero]
    rw [div_lt_one ht0_pos]
    have h2n : 0 < 2 * (n : ℝ) := by positivity
    exact (lt_div_iff₀' h2n).mp hFxN
  obtain ⟨η0, hη0_pos, hη0_blow⟩ := H.hF_blow ((n : ℝ) * H.ρ0)
  set sDG : ℝ := Real.sqrt (H.δ / H.γ)
  have hsDG_pos : 0 < sDG := Real.sqrt_pos.mpr (div_pos H.hδ H.hγ)
  set η : ℝ := min η0 (β / (2 * sDG))
  have hη_pos : 0 < η := lt_min hη0_pos (div_pos hβ_pos (by positivity))
  set margin : ℝ := η * sDG
  have hmargin_pos : 0 < margin := mul_pos hη_pos hsDG_pos
  have hmargin_lt_β : margin < β := by
    have hle : η ≤ β / (2 * sDG) := min_le_right _ _
    have hmul : η * sDG ≤ β / 2 := by
      have := mul_le_mul_of_nonneg_right hle hsDG_pos.le
      have hsne : sDG ≠ 0 := hsDG_pos.ne'
      field_simp [hsne] at this ⊢; linarith
    linarith
  set Kη : Set (Fin n → ℝ) :=
    {z | (∀ j, |z j| ≤ 1) ∧ 1 + H.δ ≤ coordR H z ∧ ∀ i, |rowSum n A z i| ≤ β - margin}
  have hR_cont : Continuous (coordR H (n := n)) := continuous_coordR H n
  have hKη_compact : IsCompact Kη := by
    have hcube : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine hcube.of_isClosed_subset ?_ ?_
    · have h1 : IsClosed {z : Fin n → ℝ | ∀ j, |z j| ≤ 1} := by
        have : {z : Fin n → ℝ | ∀ j, |z j| ≤ 1} = ⋂ j, {z | |z j| ≤ 1} := by ext z; simp
        rw [this]
        exact isClosed_iInter fun j => isClosed_le (continuous_abs.comp (continuous_apply j)) continuous_const
      have h2 : IsClosed {z : Fin n → ℝ | 1 + H.δ ≤ coordR H z} := isClosed_le continuous_const hR_cont
      have h3 : IsClosed {z : Fin n → ℝ | ∀ i, |rowSum n A z i| ≤ β - margin} := by
        have : {z : Fin n → ℝ | ∀ i, |rowSum n A z i| ≤ β - margin} =
            ⋂ i, {z | |rowSum n A z i| ≤ β - margin} := by ext z; simp
        rw [this]
        exact isClosed_iInter fun i =>
          isClosed_le (continuous_abs.comp (continuous_rowSum A i)) continuous_const
      have hKeq : Kη = {z | ∀ j, |z j| ≤ 1} ∩ {z | 1 + H.δ ≤ coordR H z} ∩
          {z | ∀ i, |rowSum n A z i| ≤ β - margin} := by
        ext z; simp [Kη, and_assoc]
      rw [hKeq]
      exact (h1.inter h2).inter h3
    · intro z hz j _
      exact abs_le.mp (hz.1 j)
  have h0_Kη : (0 : Fin n → ℝ) ∈ Kη := by
    refine ⟨fun j => by simp, ?_, fun i => ?_⟩
    · rw [hR_zero]; exact hn_rho.le
    · simp only [rowSum, Pi.zero_apply, mul_zero, Finset.sum_const_zero, abs_zero]; linarith
  have hΦ_contOn : ContinuousOn (potPhi H A β) Kη := by
    intro z hz
    have htpos : 0 < coordT H z := by unfold coordT; linarith [hz.2.1, H.hδ]
    have hterm_cont : ∀ k : Fin n × Bool, ContinuousAt (fun w => H.F (rowSlack H A β k w)) z := by
      intro k
      have hsr_le : signedRow A k z ≤ β - margin := by
        have habs := hz.2.2 k.1
        unfold signedRow
        cases k.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith [abs_le.mp habs]
      have hxpos : 0 < rowSlack H A β k z := by
        unfold rowSlack
        exact div_pos (mul_pos (Real.sqrt_pos.mpr H.hγ) (by linarith)) (Real.sqrt_pos.mpr htpos)
      have hsr_cont : ContinuousAt (fun w => signedRow A k w) z := by
        unfold signedRow; cases k.2
        · exact (continuous_rowSum A k.1).neg.continuousAt
        · exact (continuous_rowSum A k.1).continuousAt
      have hx_cont : ContinuousAt (fun w => rowSlack H A β k w) z := by
        unfold rowSlack coordT
        exact (continuousAt_const.mul (continuousAt_const.sub hsr_cont)).div
          (Real.continuous_sqrt.continuousAt.comp (hR_cont.sub continuous_const).continuousAt)
          (Real.sqrt_ne_zero'.mpr htpos)
      exact (H.hF_d1 _ hxpos).continuousAt.comp hx_cont
    have hnum : ContinuousAt (fun w => ∑ k : Fin n × Bool, H.F (rowSlack H A β k w)) z := by
      classical
      have haux : ∀ s : Finset (Fin n × Bool), ContinuousAt (fun w => ∑ k ∈ s, H.F (rowSlack H A β k w)) z := by
        intro s
        induction s using Finset.induction with
        | empty => simpa using continuousAt_const
        | insert a s ha ih =>
          have heq : (fun w => ∑ k ∈ insert a s, H.F (rowSlack H A β k w)) =
              fun w => H.F (rowSlack H A β a w) + ∑ k ∈ s, H.F (rowSlack H A β k w) := by
            funext w; exact Finset.sum_insert ha
          rw [heq]; exact (hterm_cont a).add ih
      exact haux Finset.univ
    exact (hnum.div (hR_cont.sub continuous_const).continuousAt htpos.ne').continuousWithinAt
  obtain ⟨zStar, hzStar_Kη, hzStar_minK⟩ := hKη_compact.exists_isMinOn ⟨0, h0_Kη⟩ hΦ_contOn
  have hΦzStar_lt_one : potPhi H A β zStar < 1 := lt_of_le_of_lt (hzStar_minK h0_Kη) hΦ0_lt_one
  have hzStar_Ω : zStar ∈ FeasibleDom H A β :=
    ⟨hzStar_Kη.1, hzStar_Kη.2.1, fun i => lt_of_le_of_lt (hzStar_Kη.2.2 i) (by linarith)⟩
  refine ⟨zStar, hzStar_Ω, hΦzStar_lt_one, ?_⟩
  intro z hz
  by_cases hK : z ∈ Kη
  · exact hzStar_minK hK
  · have hfail : ∃ i : Fin n, β - margin < |rowSum n A z i| := by
      by_contra hall; push Not at hall; exact hK ⟨hz.1, hz.2.1, hall⟩
    obtain ⟨i0, hi0⟩ := hfail
    have ht_pos : 0 < coordT H z := by unfold coordT; linarith [hz.2.1, H.hδ]
    have ht_le : coordT H z < (n : ℝ) * H.ρ0 := by
      have hRle : coordR H z ≤ (n : ℝ) * H.ρ0 := by
        calc coordR H z = ∑ j : Fin n, H.ρ (z j) := rfl
          _ ≤ ∑ _j : Fin n, H.ρ0 := Finset.sum_le_sum fun j _ => H.hρ_le0 (z j) (hz.1 j)
          _ = (n : ℝ) * H.ρ0 := by simp
      unfold coordT; linarith
    set s0 : Bool := decide (0 ≤ rowSum n A z i0)
    set k0 : Fin n × Bool := (i0, s0)
    have hsr0 : signedRow A k0 z = |rowSum n A z i0| := by
      unfold signedRow k0 s0
      by_cases h0 : 0 ≤ rowSum n A z i0
      · simp [h0, abs_of_nonneg h0]
      · simp [h0, abs_of_neg (lt_of_not_ge h0)]
    have hx0_pos : 0 < rowSlack H A β k0 z := by
      unfold rowSlack; rw [hsr0]
      exact div_pos (mul_pos (Real.sqrt_pos.mpr H.hγ) (by linarith [hz.2.2 i0])) (Real.sqrt_pos.mpr ht_pos)
    have hx0_lt_η0 : rowSlack H A β k0 z < η0 := by
      have hx0_lt_η : rowSlack H A β k0 z < η := by
        unfold rowSlack; rw [hsr0]
        have h1 : β - |rowSum n A z i0| < margin := by linarith
        have h2 : Real.sqrt H.δ ≤ Real.sqrt (coordT H z) :=
          Real.sqrt_le_sqrt (by unfold coordT; linarith [hz.2.1])
        have h3 : Real.sqrt H.γ * (β - |rowSum n A z i0|) / Real.sqrt (coordT H z) <
            Real.sqrt H.γ * margin / Real.sqrt H.δ := by
          have hnum_lt : Real.sqrt H.γ * (β - |rowSum n A z i0|) < Real.sqrt H.γ * margin :=
            mul_lt_mul_of_pos_left h1 (Real.sqrt_pos.mpr H.hγ)
          calc Real.sqrt H.γ * (β - |rowSum n A z i0|) / Real.sqrt (coordT H z)
              < Real.sqrt H.γ * margin / Real.sqrt (coordT H z) :=
                div_lt_div_of_pos_right hnum_lt (Real.sqrt_pos.mpr ht_pos)
            _ ≤ Real.sqrt H.γ * margin / Real.sqrt H.δ :=
                div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) hmargin_pos.le)
                  (Real.sqrt_pos.mpr H.hδ) h2
        have h4 : Real.sqrt H.γ * margin / Real.sqrt H.δ = η := by
          unfold margin sDG
          rw [Real.sqrt_div H.hδ.le H.γ]
          have hsqγ : Real.sqrt H.γ ≠ 0 := Real.sqrt_ne_zero'.mpr H.hγ
          have hsqδ : Real.sqrt H.δ ≠ 0 := Real.sqrt_ne_zero'.mpr H.hδ
          field_simp [hsqγ, hsqδ]
        linarith
      exact lt_of_lt_of_le hx0_lt_η (min_le_left _ _)
    have hFk0 : (n : ℝ) * H.ρ0 ≤ H.F (rowSlack H A β k0 z) := hη0_blow _ hx0_pos hx0_lt_η0
    have hsum_ge : H.F (rowSlack H A β k0 z) ≤ ∑ k : Fin n × Bool, H.F (rowSlack H A β k z) := by
      refine Finset.single_le_sum (f := fun k => H.F (rowSlack H A β k z)) (fun k _ => ?_) (Finset.mem_univ k0)
      have hxkp : 0 < rowSlack H A β k z := by
        unfold rowSlack
        have hsr_lt : signedRow A k z < β := by
          have habs := hz.2.2 k.1
          unfold signedRow; cases k.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
            linarith [abs_lt.mp habs]
        exact div_pos (mul_pos (Real.sqrt_pos.mpr H.hγ) (by linarith)) (Real.sqrt_pos.mpr ht_pos)
      exact (H.hF_pos _ hxkp).le
    have hΦz_gt_one : 1 < potPhi H A β z := by
      unfold potPhi; rw [one_lt_div ht_pos]; linarith
    linarith

/-- Step 3: Free row margin + Karamata rounding from a boundary point `R(zStar) = 1 + δ`
with `Φ(zStar) < 1`. -/
theorem discrepancy_of_boundary_minimizer (H : PotentialHyp) {n : ℕ}
    {A : Fin n → Fin n → ℝ} (hA : IsUnitMatrix n A) {β xDelta : ℝ}
    (hxDelta : 0 < xDelta) (hFxDelta : H.δ ≤ H.F xDelta)
    {zStar : Fin n → ℝ} (hzStar_Ω : zStar ∈ FeasibleDom H A β)
    (hΦ : potPhi H A β zStar < 1) (hR_eq : coordR H zStar = 1 + H.δ) :
    ∃ x : Fin n → ℝ, IsSignVector n x ∧
      ∀ i : Fin n, |rowSum n A x i| ≤
        β - Real.sqrt (H.δ / H.γ) * xDelta + ((H.k : ℝ) + (1 - H.uLo)) := by
  have htStar : coordT H zStar = H.δ := by unfold coordT; linarith
  have hrow_zStar : ∀ i : Fin n, |rowSum n A zStar i| ≤ β - Real.sqrt (H.δ / H.γ) * xDelta := by
    intro i
    have hside : ∀ s : Bool, signedRow A (i, s) zStar ≤ β - Real.sqrt (H.δ / H.γ) * xDelta := by
      intro s
      have hsum_lt : ∑ k : Fin n × Bool, H.F (rowSlack H A β k zStar) < H.δ := by
        have h := hΦ; unfold potPhi at h; rw [htStar] at h
        exact (div_lt_one H.hδ).mp h
      have hterm_lt : H.F (rowSlack H A β (i, s) zStar) < H.δ := by
        have hle : H.F (rowSlack H A β (i, s) zStar) ≤
            ∑ k : Fin n × Bool, H.F (rowSlack H A β k zStar) := by
          refine Finset.single_le_sum (f := fun k => H.F (rowSlack H A β k zStar)) (fun k _ => ?_) (Finset.mem_univ (i, s))
          have hxkp : 0 < rowSlack H A β k zStar := by
            unfold rowSlack; rw [htStar]
            have habs := hzStar_Ω.2.2 k.1
            have hsr : signedRow A k zStar < β := by
              unfold signedRow; cases k.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
                linarith [abs_lt.mp habs]
            exact div_pos (mul_pos (Real.sqrt_pos.mpr H.hγ) (by linarith)) (Real.sqrt_pos.mpr H.hδ)
          exact (H.hF_pos _ hxkp).le
        linarith
      have hFx_lt : H.F (rowSlack H A β (i, s) zStar) < H.F xDelta := lt_of_lt_of_le hterm_lt hFxDelta
      have hx_pos : 0 < rowSlack H A β (i, s) zStar := by
        unfold rowSlack; rw [htStar]
        have habs := hzStar_Ω.2.2 i
        have hsr : signedRow A (i, s) zStar < β := by
          unfold signedRow; cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
            linarith [abs_lt.mp habs]
        exact div_pos (mul_pos (Real.sqrt_pos.mpr H.hγ) (by linarith)) (Real.sqrt_pos.mpr H.hδ)
      have hx_gt : xDelta < rowSlack H A β (i, s) zStar := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · linarith
        · linarith [F_strictAntiOn H hx_pos hxDelta hlt]
      unfold rowSlack at hx_gt; rw [htStar] at hx_gt
      have hmul := (lt_div_iff₀ (Real.sqrt_pos.mpr H.hδ)).mp hx_gt
      have hdiv : xDelta * Real.sqrt H.δ / Real.sqrt H.γ < β - signedRow A (i, s) zStar :=
        (div_lt_iff₀' (Real.sqrt_pos.mpr H.hγ)).mpr (by linarith)
      have hsq : Real.sqrt (H.δ / H.γ) = Real.sqrt H.δ / Real.sqrt H.γ := Real.sqrt_div H.hδ.le H.γ
      have h1 : Real.sqrt (H.δ / H.γ) * xDelta = xDelta * Real.sqrt H.δ / Real.sqrt H.γ := by
        rw [hsq]; ring
      linarith
    have hp := hside true
    have hm := hside false
    simp only [signedRow, ↓reduceIte, Bool.false_eq_true] at hp hm
    exact abs_le.mpr ⟨by linarith, hp⟩
  let x : Fin n → ℝ := fun j => if 0 ≤ zStar j then 1 else -1
  refine ⟨x, fun j => by unfold x; split_ifs <;> simp, fun i => ?_⟩
  have hl1_diff : |rowSum n A x i - rowSum n A zStar i| ≤ ∑ j : Fin n, (1 - |zStar j|) := by
    have hsub : rowSum n A x i - rowSum n A zStar i = ∑ j : Fin n, A i j * (x j - zStar j) := by
      unfold rowSum; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsub]
    calc |∑ j : Fin n, A i j * (x j - zStar j)|
        ≤ ∑ j : Fin n, |A i j * (x j - zStar j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, (1 - |zStar j|) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have hxj : |x j - zStar j| = 1 - |zStar j| := by
          unfold x
          have hle := hzStar_Ω.1 j
          split_ifs with h0
          · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith [abs_le.mp hle])]
          · have hlt : zStar j < 0 := lt_of_not_ge h0
            rw [abs_of_neg hlt, abs_of_nonpos (by linarith [abs_le.mp hle])]; ring
        rw [hxj]
        have hnn : 0 ≤ 1 - |zStar j| := sub_nonneg.mpr (hzStar_Ω.1 j)
        nlinarith [hA i j]
  have hrho_abs : ∑ j : Fin n, H.ρ |zStar j| ≤ (H.k : ℝ) * H.ρ0 + (1 + H.δ - (H.k : ℝ) * H.ρ0) := by
    have heq : ∑ j : Fin n, H.ρ |zStar j| = coordR H zStar := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases le_or_gt 0 (zStar j) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, H.hρ_even]
    rw [heq, hR_eq]; ring_nf; exact le_rfl
  have hkar_bd : ∑ j : Fin n, (1 - |zStar j|) ≤ (H.k : ℝ) + (1 - H.uLo) :=
    karamata_l1_bound H.hρ_conc H.hρ_anti H.hρ_zero H.hρ_one H.hρ0 H.hkar.2
      H.huLo0 H.huLo1 H.hkar.1 (fun j => |zStar j|) (fun j => ⟨abs_nonneg _, hzStar_Ω.1 j⟩) hrho_abs
  have htri : |rowSum n A x i| ≤ |rowSum n A zStar i| + |rowSum n A x i - rowSum n A zStar i| := by
    have := abs_add_le (rowSum n A zStar i) (rowSum n A x i - rowSum n A zStar i)
    simpa [add_sub_cancel] using this
  linarith [hrow_zStar i, hl1_diff, hkar_bd]

end C10c
