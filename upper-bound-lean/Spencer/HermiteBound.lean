module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Spencer.HermiteBound

Elementary second-order Hermite concavity lower bound on `[a, b]`:
if `g''(x) ≤ M₂` on `[a, b]` with `0 ≤ M₂`, then
`min (g a) (g b) - M₂ * (b - a)² / 8 ≤ g x` for every `x ∈ [a, b]`.
-/

@[expose] public section

namespace C10c

/-- Hermite second-order concavity lower bound on `[a, b]`:
if `g'' ≤ M₂` on `[a, b]` with `0 ≤ M₂`, then `g(x) ≥ min(g(a), g(b)) - M₂ (b - a)² / 8`. -/
lemma hermite_lower_bound {g g' g'' : ℝ → ℝ} {a b M2 : ℝ} (hab : a ≤ b) (hM2 : 0 ≤ M2)
    (hg1 : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg2 : ∀ x ∈ Set.Icc a b, HasDerivAt g' (g'' x) x)
    (hbd : ∀ x ∈ Set.Icc a b, g'' x ≤ M2) :
    ∀ x ∈ Set.Icc a b, min (g a) (g b) - M2 * (b - a) ^ 2 / 8 ≤ g x := by
  intro x hx
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hxe : x = a := le_antisymm hx.2 hx.1
    rw [hxe]; simp
  · let h : ℝ → ℝ := fun t =>
      g t - (((b - t) / (b - a)) * g a + ((t - a) / (b - a)) * g b) +
        (M2 / 2) * (t - a) * (b - t)
    let h' : ℝ → ℝ := fun t =>
      g' t - (g b - g a) / (b - a) + (M2 / 2) * (a + b - 2 * t)
    have hba : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
    have hh1 : ∀ t ∈ Set.Icc a b, HasDerivAt h (h' t) t := by
      intro t ht
      have d1 : HasDerivAt (fun s => ((b - s) / (b - a)) * g a) (-g a / (b - a)) t := by
        have h1 : HasDerivAt (fun s => b - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub b
        convert (h1.div_const (b - a)).mul_const (g a) using 1; ring
      have d2 : HasDerivAt (fun s => ((s - a) / (b - a)) * g b) (g b / (b - a)) t := by
        have h1 : HasDerivAt (fun s => s - a) 1 t := by simpa using (hasDerivAt_id t).sub_const a
        convert (h1.div_const (b - a)).mul_const (g b) using 1; ring
      have hlin : HasDerivAt (fun s => ((b - s) / (b - a)) * g a + ((s - a) / (b - a)) * g b)
          ((g b - g a) / (b - a)) t := by
        convert d1.add d2 using 1; ring
      have hq : HasDerivAt (fun s => (M2 / 2) * (s - a) * (b - s)) ((M2 / 2) * (a + b - 2 * t)) t := by
        have q1 : HasDerivAt (fun s => (M2 / 2) * (s - a)) (M2 / 2) t := by
          have h1 : HasDerivAt (fun s => s - a) 1 t := by simpa using (hasDerivAt_id t).sub_const a
          convert h1.const_mul (M2 / 2) using 1; ring
        have q2 : HasDerivAt (fun s => b - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub b
        convert q1.mul q2 using 1; ring
      exact ((hg1 t ht).sub hlin).add hq
    have hh2 : ∀ t ∈ Set.Icc a b, HasDerivAt h' (g'' t - M2) t := by
      intro t ht
      have hq' : HasDerivAt (fun s => (M2 / 2) * (a + b - 2 * s)) (-M2) t := by
        have d : HasDerivAt (fun s => a + b - 2 * s) (-2) t := by
          have h1 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
          simpa using h1.const_sub (a + b)
        convert d.const_mul (M2 / 2) using 1; ring
      have hsub : HasDerivAt (fun s => g' s - (g b - g a) / (b - a)) (g'' t) t :=
        (hg2 t ht).sub_const ((g b - g a) / (b - a))
      exact hsub.add hq'
    have hconc : ConcaveOn ℝ (Set.Icc a b) h := by
      apply concaveOn_of_deriv2_nonpos (convex_Icc a b)
      · exact fun t ht => (hh1 t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hh1 t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hev : deriv h =ᶠ[nhds t] h' :=
          Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs =>
            (hh1 s ⟨hs.1.le, hs.2.le⟩).deriv
        exact ((hh2 t ⟨ht.1.le, ht.2.le⟩).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hev : deriv h =ᶠ[nhds t] h' :=
          Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs =>
            (hh1 s ⟨hs.1.le, hs.2.le⟩).deriv
        have hd2 := ((hh2 t ⟨ht.1.le, ht.2.le⟩).congr_of_eventuallyEq hev).deriv
        rw [Function.iterate_succ_apply', Function.iterate_one, hd2]
        linarith [hbd t ⟨ht.1.le, ht.2.le⟩]
    have hha : h a = 0 := by unfold h; field_simp; ring
    have hhb : h b = 0 := by unfold h; field_simp; ring
    set lam := (b - x) / (b - a)
    set mu := (x - a) / (b - a)
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hx.2) (sub_pos.mpr hlt).le
    have hmu0 : 0 ≤ mu := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlt).le
    have hsum1 : lam + mu = 1 := by unfold lam mu; field_simp; ring
    have hxcomb : lam • a + mu • b = x := by
      simp only [smul_eq_mul]; unfold lam mu; field_simp; ring
    have hnonneg : 0 ≤ h x := by
      have hc := hconc.2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hlam0 hmu0 hsum1
      rw [hxcomb, hha, hhb, smul_zero, smul_zero, add_zero] at hc
      exact hc
    have hquad : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((x - a) - (b - x))]
    have hlin_ge : min (g a) (g b) ≤ lam * g a + mu * g b := by
      have h1 : lam * min (g a) (g b) ≤ lam * g a := mul_le_mul_of_nonneg_left (min_le_left _ _) hlam0
      have h2 : mu * min (g a) (g b) ≤ mu * g b := mul_le_mul_of_nonneg_left (min_le_right _ _) hmu0
      have hsum_m : lam * min (g a) (g b) + mu * min (g a) (g b) = min (g a) (g b) := by
        rw [← add_mul, hsum1, one_mul]
      linarith
    have hpen : (M2 / 2) * (x - a) * (b - x) ≤ M2 * (b - a) ^ 2 / 8 := by nlinarith
    unfold h at hnonneg
    unfold lam mu at hlin_ge
    linarith

end C10c
