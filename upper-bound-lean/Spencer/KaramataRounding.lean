module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Spencer.KaramataRounding

Two elementary analytic lemmas for the potential-barrier proof:
1. `karamata_l1_bound`: exact Karamata `ℓ₁` rounding bound for a concave, strictly decreasing
   coordinate barrier `ρ` on `[0, 1]`, proved by strong induction on the number of interior
   coordinates `|{j | 0 < u j < 1}|`.
2. `second_deriv_nonneg_of_isLocalMin` and `hasDerivAt_phi_term_deriv`: second-derivative
   optimality condition and exact formula along directions with `t'(0) = 0`.
-/

@[expose] public section

namespace C10c

/-- Concavity swap inequality: moving two interior points `x ≤ y` apart by `ε > 0`
within `[0, 1]` does not increase `ρ(x) + ρ(y)`. -/
lemma concave_spread_le {ρ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Icc 0 1) ρ)
    {x y ε : ℝ} (h0 : 0 ≤ x - ε) (hxy : x ≤ y) (h1 : y + ε ≤ 1) (hε : 0 < ε) :
    ρ (x - ε) + ρ (y + ε) ≤ ρ x + ρ y := by
  have ha : x - ε ∈ Set.Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have hb : y + ε ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, h1⟩
  set D := (y + ε) - (x - ε)
  have hD : 0 < D := by unfold D; linarith
  set lam := ε / D
  have hlam0 : 0 ≤ lam := div_nonneg hε.le hD.le
  have hlam1 : lam ≤ 1 := by
    unfold lam D; rw [div_le_one hD]; linarith
  have hDne : (y + ε) - (x - ε) ≠ 0 := hD.ne'
  have hx_eq : (1 - lam) • (x - ε) + lam • (y + ε) = x := by
    simp only [smul_eq_mul]; unfold lam D; field_simp [hDne]; ring
  have hy_eq : lam • (x - ε) + (1 - lam) • (y + ε) = y := by
    simp only [smul_eq_mul]; unfold lam D; field_simp [hDne]; ring
  have hcx := hconc.2 ha hb (by linarith : 0 ≤ 1 - lam) hlam0 (by ring)
  have hcy := hconc.2 ha hb hlam0 (by linarith : 0 ≤ 1 - lam) (by ring)
  rw [hx_eq] at hcx
  rw [hy_eq] at hcy
  simp only [smul_eq_mul] at hcx hcy
  linarith

/-- Karamata exact `ℓ₁` rounding bound for a concave strictly decreasing barrier `ρ` on `[0, 1]`:
if `∑ j, ρ (u j) ≤ k * ρ(0) + rem` with `0 ≤ rem < ρ(0)` and `rem ≤ ρ(u_lo)`, then
`∑ j, (1 - u j) ≤ k + (1 - u_lo)`. -/
theorem karamata_l1_bound {n k : ℕ} {ρ : ℝ → ℝ} {ρ0 rem uLo : ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc 0 1) ρ)
    (hanti : StrictAntiOn ρ (Set.Icc 0 1))
    (h0 : ρ 0 = ρ0) (h1 : ρ 1 = 0)
    (hρ0 : 0 < ρ0) (hrem_lt : rem < ρ0)
    (huLo0 : 0 ≤ uLo) (huLo1 : uLo ≤ 1) (huLo : rem ≤ ρ uLo)
    (u : Fin n → ℝ) (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1)
    (hsum : ∑ j : Fin n, ρ (u j) ≤ (k : ℝ) * ρ0 + rem) :
    ∑ j : Fin n, (1 - u j) ≤ (k : ℝ) + (1 - uLo) := by
  classical
  have hmain : ∀ m : ℕ, ∀ v : Fin n → ℝ,
      (Finset.univ.filter fun j => 0 < v j ∧ v j < 1).card ≤ m →
      (∀ j, 0 ≤ v j ∧ v j ≤ 1) →
      (∑ j : Fin n, ρ (v j) ≤ (k : ℝ) * ρ0 + rem) →
      ∑ j : Fin n, (1 - v j) ≤ (k : ℝ) + (1 - uLo) := by
    intro m
    induction m with
    | zero =>
      intro v hcard hv hvsum
      have hno : ∀ j : Fin n, v j = 0 ∨ v j = 1 := by
        intro j
        by_contra hne
        push Not at hne
        have hlt0 : 0 < v j := lt_of_le_of_ne (hv j).1 (Ne.symm hne.1)
        have hlt1 : v j < 1 := lt_of_le_of_ne (hv j).2 hne.2
        have hmem : j ∈ Finset.univ.filter (fun j => 0 < v j ∧ v j < 1) := by simp [hlt0, hlt1]
        have hpos : 0 < (Finset.univ.filter (fun j => 0 < v j ∧ v j < 1)).card :=
          Finset.card_pos.mpr ⟨j, hmem⟩
        omega
      set Z := Finset.univ.filter (fun j : Fin n => v j = 0)
      have hrho_eq : ∑ j : Fin n, ρ (v j) = (Z.card : ℝ) * ρ0 := by
        have hterm : ∀ j : Fin n, ρ (v j) = if v j = 0 then ρ0 else 0 := by
          intro j
          rcases hno j with hz | ho
          · simp [hz, h0]
          · simp [ho, h1]
        simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rfl
      have h1_eq : ∑ j : Fin n, (1 - v j) = (Z.card : ℝ) := by
        have hterm : ∀ j : Fin n, (1 - v j) = if v j = 0 then (1 : ℝ) else 0 := by
          intro j
          rcases hno j with hz | ho
          · simp [hz]
          · simp [ho]
        simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        rfl
      rw [hrho_eq] at hvsum
      rw [h1_eq]
      have hZle : Z.card ≤ k := by
        by_contra hgt
        push Not at hgt
        have hge : ((k : ℝ) + 1) ≤ (Z.card : ℝ) := by exact_mod_cast hgt
        nlinarith
      have hZleR : (Z.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hZle
      linarith
    | succ m ih =>
      intro v hcard hv hvsum
      set S := Finset.univ.filter (fun j : Fin n => 0 < v j ∧ v j < 1)
      by_cases hle1 : S.card ≤ 1
      · by_cases hzero : S.card = 0
        · exact ih v (by change S.card ≤ m; omega) hv hvsum
        · have hone : S.card = 1 := by omega
          obtain ⟨j0, hj0S⟩ := Finset.card_eq_one.mp hone
          have hj0_int : 0 < v j0 ∧ v j0 < 1 := by
            have : j0 ∈ S := by rw [hj0S]; simp
            exact (Finset.mem_filter.mp this).2
          have hother : ∀ j : Fin n, j ≠ j0 → v j = 0 ∨ v j = 1 := by
            intro j hj
            by_contra hne
            push Not at hne
            have hmem : j ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_univ j, lt_of_le_of_ne (hv j).1 (Ne.symm hne.1),
               lt_of_le_of_ne (hv j).2 hne.2⟩
            rw [hj0S, Finset.mem_singleton] at hmem
            exact hj hmem
          set Z := Finset.univ.filter (fun j : Fin n => v j = 0)
          have hrho_eq : ∑ j : Fin n, ρ (v j) = (Z.card : ℝ) * ρ0 + ρ (v j0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
            rw [add_comm]
            congr 1
            have hterm : ∀ j ∈ Finset.univ.erase j0, ρ (v j) = if v j = 0 then ρ0 else 0 := by
              intro j hj
              rcases hother j (Finset.ne_of_mem_erase hj) with hz | ho
              · simp [hz, h0]
              · simp [ho, h1]
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, nsmul_eq_mul]
            have hset : (Finset.univ.erase j0).filter (fun j => v j = 0) = Z := by
              ext j; simp only [Z, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨_, hz⟩; exact hz
              · intro hz; refine ⟨⟨fun h => ?_, trivial⟩, hz⟩; rw [h] at hz; linarith [hj0_int.1]
            rw [hset]
          have h1_eq : ∑ j : Fin n, (1 - v j) = (Z.card : ℝ) + (1 - v j0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
            rw [add_comm]
            congr 1
            have hterm : ∀ j ∈ Finset.univ.erase j0, (1 - v j) = if v j = 0 then (1 : ℝ) else 0 := by
              intro j hj
              rcases hother j (Finset.ne_of_mem_erase hj) with hz | ho
              · simp [hz]
              · simp [ho]
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, nsmul_eq_mul, mul_one]
            have hset : (Finset.univ.erase j0).filter (fun j => v j = 0) = Z := by
              ext j; simp only [Z, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨_, hz⟩; exact hz
              · intro hz; refine ⟨⟨fun h => ?_, trivial⟩, hz⟩; rw [h] at hz; linarith [hj0_int.1]
            rw [hset]
          have hrho_j0_pos : 0 < ρ (v j0) := by
            have := hanti ⟨(hv j0).1, (hv j0).2⟩ ⟨zero_le_one, le_rfl⟩ hj0_int.2
            linarith [h1]
          rw [hrho_eq] at hvsum
          rw [h1_eq]
          have hZle : Z.card ≤ k := by
            by_contra hgt
            push Not at hgt
            have hge : ((k : ℝ) + 1) ≤ (Z.card : ℝ) := by exact_mod_cast hgt
            nlinarith
          rcases lt_or_eq_of_le hZle with hlt | heq
          · have hle1' : (Z.card : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
            linarith [hj0_int.1]
          · rw [heq] at hvsum ⊢
            have hρle : ρ (v j0) ≤ ρ uLo := by linarith
            have huv : uLo ≤ v j0 := by
              by_contra hlt
              push Not at hlt
              have := hanti ⟨(hv j0).1, (hv j0).2⟩ ⟨huLo0, huLo1⟩ hlt
              linarith
            linarith
      · -- At least 2 interior coordinates: pick two distinct p, q ∈ S with v p ≤ v q and spread them!
        have hgt1 : 1 < S.card := by omega
        obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp hgt1
        have ha := (Finset.mem_filter.mp haS).2
        have hb := (Finset.mem_filter.mp hbS).2
        set p := if v a ≤ v b then a else b
        set q := if v a ≤ v b then b else a
        have hpq : p ≠ q := by unfold p q; split_ifs <;> [exact hab; exact hab.symm]
        have hpS : p ∈ S := by unfold p; split_ifs <;> assumption
        have hqS : q ∈ S := by unfold q; split_ifs <;> assumption
        have hp := (Finset.mem_filter.mp hpS).2
        have hq := (Finset.mem_filter.mp hqS).2
        have hvpq : v p ≤ v q := by unfold p q; split_ifs with h <;> [exact h; exact le_of_not_ge h]
        set ε := min (v p) (1 - v q)
        have hε : 0 < ε := lt_min hp.1 (sub_pos.mpr hq.2)
        let v' : Fin n → ℝ := fun j =>
          if j = p then v p - ε else if j = q then v q + ε else v j
        have hv' : ∀ j, 0 ≤ v' j ∧ v' j ≤ 1 := by
          intro j
          unfold v'
          split_ifs with hjp hjq
          · exact ⟨by linarith [min_le_left (v p) (1 - v q)], by linarith [hp.2]⟩
          · exact ⟨by linarith [hq.1], by linarith [min_le_right (v p) (1 - v q)]⟩
          · exact hv j
        have hpair : ∀ f : Fin n → ℝ,
            ∑ j : Fin n, f j = f p + f q + ∑ j ∈ (Finset.univ.erase p).erase q, f j := by
          intro f
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩), add_assoc]
        have hvp' : v' p = v p - ε := by simp [v']
        have hvq' : v' q = v q + ε := by simp [v', hpq.symm]
        have hsum_eq : ∑ j : Fin n, (1 - v' j) = ∑ j : Fin n, (1 - v j) := by
          rw [hpair (fun j => 1 - v' j), hpair (fun j => 1 - v j), hvp', hvq']
          have hrest : ∑ j ∈ (Finset.univ.erase p).erase q, (1 - v' j) =
              ∑ j ∈ (Finset.univ.erase p).erase q, (1 - v j) :=
            Finset.sum_congr rfl fun j hj => by
              simp [v', Finset.ne_of_mem_erase hj, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)]
          rw [hrest]; ring
        have hrho_le : ∑ j : Fin n, ρ (v' j) ≤ ∑ j : Fin n, ρ (v j) := by
          rw [hpair (fun j => ρ (v' j)), hpair (fun j => ρ (v j)), hvp', hvq']
          have hrest : ∑ j ∈ (Finset.univ.erase p).erase q, ρ (v' j) =
              ∑ j ∈ (Finset.univ.erase p).erase q, ρ (v j) :=
            Finset.sum_congr rfl fun j hj => by
              simp [v', Finset.ne_of_mem_erase hj, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)]
          rw [hrest]
          linarith [concave_spread_le hconc (by linarith [min_le_left (v p) (1 - v q)]) hvpq
            (by linarith [min_le_right (v p) (1 - v q)]) hε]
        set S' := Finset.univ.filter (fun j : Fin n => 0 < v' j ∧ v' j < 1)
        have hsub : S' ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          constructor
          · intro j hj
            have hj' := (Finset.mem_filter.mp hj).2
            by_cases hjp : j = p
            · subst hjp; exact hpS
            · by_cases hjq : j = q
              · subst hjq; exact hqS
              · simp only [v', hjp, hjq, ↓reduceIte] at hj'
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj'⟩
          · intro heq
            rcases min_cases (v p) (1 - v q) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · have hp_in : p ∈ S' := heq ▸ hpS
              have hp' := (Finset.mem_filter.mp hp_in).2
              simp only [v', ↓reduceIte] at hp'
              linarith
            · have hq_in : q ∈ S' := heq ▸ hqS
              have hq' := (Finset.mem_filter.mp hq_in).2
              simp only [v', hpq.symm, ↓reduceIte] at hq'
              linarith
        have hcard' : S'.card ≤ m := by
          have := Finset.card_lt_card hsub
          omega
        rw [← hsum_eq]
        exact ih v' hcard' hv' (le_trans hrho_le hvsum)
  exact hmain n u (le_trans (Finset.card_filter_le _ _) (by simp)) hu hsum

/-- Second-derivative test at a 1D local minimum: if `g` has a local minimum at `0`,
`g' = deriv g` near `0`, and `HasDerivAt g' d2 0`, then `0 ≤ d2`. -/
lemma second_deriv_nonneg_of_isLocalMin {g g' : ℝ → ℝ} {d2 : ℝ}
    (hmin : IsLocalMin g 0)
    (hg : ∀ᶠ s in nhds (0 : ℝ), HasDerivAt g (g' s) s)
    (hg' : HasDerivAt g' d2 0) : 0 ≤ d2 := by
  have hg0 : HasDerivAt g (g' 0) 0 := hg.self_of_nhds
  have hzero : g' 0 = 0 := hmin.hasDerivAt_eq_zero hg0
  by_contra hlt
  push Not at hlt
  have hslope := hg'.tendsto_slope_zero_right
  rw [hzero] at hslope
  have hneg_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), s⁻¹ * g' s < 0 := by
    have hmem : Set.Iio (0 : ℝ) ∈ nhds d2 := Iio_mem_nhds hlt
    have hev := hslope.eventually hmem
    filter_upwards [hev] with s hs
    simpa [slope_def_field, sub_zero, smul_eq_mul, inv_mul_eq_div] using hs
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hneg_ev
  rcases hneg_ev with ⟨δ1, hδ1, h1⟩
  have hmin_ev := Filter.eventually_and.mpr ⟨hmin, hg⟩
  rw [Metric.eventually_nhds_iff] at hmin_ev
  rcases hmin_ev with ⟨δ2, hδ2, h2⟩
  set δ := min δ1 δ2 / 2
  have hδ : 0 < δ := by unfold δ; positivity
  have hanti : StrictAntiOn g (Set.Icc 0 δ) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 δ)
    · intro s hs
      have hdist : dist s 0 < δ2 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        have : δ < δ2 := by unfold δ; linarith [min_le_right δ1 δ2]
        linarith [hs.2]
      exact (h2 hdist).2.continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hdist2 : dist s 0 < δ2 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1.le]
        have : δ < δ2 := by unfold δ; linarith [min_le_right δ1 δ2]
        linarith [hs.2]
      have hdist1 : dist s 0 < δ1 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1.le]
        have : δ < δ1 := by unfold δ; linarith [min_le_left δ1 δ2]
        linarith [hs.2]
      rw [(h2 hdist2).2.deriv]
      have hneg := h1 hdist1 hs.1
      have hspos : 0 < s := hs.1
      have hinv : 0 < s⁻¹ := inv_pos.mpr hspos
      nlinarith
  have hlt_val : g δ < g 0 := hanti ⟨le_rfl, hδ.le⟩ ⟨hδ.le, le_rfl⟩ hδ
  have hdist_δ : dist δ 0 < δ2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.le]
    unfold δ; linarith [min_le_right δ1 δ2]
  have hge_val : g 0 ≤ g δ := (h2 hdist_δ).1
  linarith

/-- Exact 1D second-derivative formula for a single potential term `g(s) = t(s)⁻¹ F(x(s))`
at `s = 0` when `t'(0) = 0`, requiring only `F ∈ C²` at `x(0)`. -/
lemma hasDerivAt_phi_term_deriv {t t' F F' : ℝ → ℝ} {t0 t2 γ u0 α F2 : ℝ}
    (ht0 : 0 < t0) (hγ : 0 < γ) (hu0 : 0 < u0)
    (ht : ∀ᶠ s in nhds (0 : ℝ), HasDerivAt t (t' s) s)
    (ht_val : t 0 = t0) (ht'_val : t' 0 = 0) (ht'' : HasDerivAt t' t2 0)
    (hF : ∀ x, 0 < x → HasDerivAt F (F' x) x)
    (hF' : HasDerivAt F' F2 (Real.sqrt γ * u0 / Real.sqrt t0)) :
    let x : ℝ → ℝ := fun s => Real.sqrt γ * (u0 - s * α) / Real.sqrt (t s)
    let x' : ℝ → ℝ := fun s =>
      -(Real.sqrt γ * α) / Real.sqrt (t s) -
      (Real.sqrt γ * (u0 - s * α) * t' s) / (2 * t s * Real.sqrt (t s))
    let g : ℝ → ℝ := fun s => F (x s) / t s
    let g' : ℝ → ℝ := fun s => -t' s / (t s) ^ 2 * F (x s) + F' (x s) * x' s / t s
    (∀ᶠ s in nhds (0 : ℝ), HasDerivAt g (g' s) s) ∧
    HasDerivAt g' ((t2 / 2 * (-(x 0 * F' (x 0)) - 2 * F (x 0)) + γ * α ^ 2 * F2) / t0 ^ 2) 0 := by
  intro x x' g g'
  have ht_cont : ContinuousAt t 0 := ht.self_of_nhds.continuousAt
  have ht_pos_ev : ∀ᶠ s in nhds (0 : ℝ), 0 < t s :=
    ht_cont.eventually (Ioi_mem_nhds (ht_val.symm ▸ ht0))
  have hu_pos_ev : ∀ᶠ s in nhds (0 : ℝ), 0 < u0 - s * α := by
    have hcont : ContinuousAt (fun s => u0 - s * α) 0 := by fun_prop
    exact hcont.eventually (Ioi_mem_nhds (by simpa using hu0))
  have hx_deriv_ev : ∀ᶠ s in nhds (0 : ℝ), HasDerivAt x (x' s) s := by
    filter_upwards [ht, ht_pos_ev] with s hts htpos
    have hnum : HasDerivAt (fun r => Real.sqrt γ * (u0 - r * α)) (-(Real.sqrt γ * α)) s := by
      have h1 : HasDerivAt (fun r : ℝ => u0 - r * α) (-α) s := by
        have hd := ((hasDerivAt_id s).mul_const α).const_sub u0
        simpa using hd
      convert h1.const_mul (Real.sqrt γ) using 1; ring
    have hsq : HasDerivAt (fun r => Real.sqrt (t r)) (t' s / (2 * Real.sqrt (t s))) s := by
      have h : HasDerivAt (fun r => Real.sqrt (t r)) (1 / (2 * Real.sqrt (t s)) * t' s) s :=
        (Real.hasDerivAt_sqrt htpos.ne').comp s hts
      convert h using 1; ring
    have hdiv := hnum.div hsq (Real.sqrt_ne_zero'.mpr htpos)
    convert hdiv using 1
    unfold x'
    have hsq2 : Real.sqrt (t s) ^ 2 = t s := Real.sq_sqrt htpos.le
    have hsqne : Real.sqrt (t s) ≠ 0 := Real.sqrt_ne_zero'.mpr htpos
    field_simp [htpos.ne', hsqne]
    rw [hsq2]; ring
  have hg_ev : ∀ᶠ s in nhds (0 : ℝ), HasDerivAt g (g' s) s := by
    filter_upwards [ht, ht_pos_ev, hu_pos_ev, hx_deriv_ev] with s hts htpos hupos hxs
    have hxpos : 0 < x s := by
      unfold x; exact div_pos (mul_pos (Real.sqrt_pos.mpr hγ) hupos) (Real.sqrt_pos.mpr htpos)
    have hFx : HasDerivAt (fun r => F (x r)) (F' (x s) * x' s) s :=
      (hF (x s) hxpos).comp s hxs
    have hdiv := hFx.div hts htpos.ne'
    convert hdiv using 1
    unfold g'; field_simp [htpos.ne']; ring
  refine ⟨hg_ev, ?_⟩
  have hts0 : HasDerivAt t 0 0 := by simpa [ht'_val] using ht.self_of_nhds
  have hxs0 : HasDerivAt x (x' 0) 0 := hx_deriv_ev.self_of_nhds
  have hx0_val : x 0 = Real.sqrt γ * u0 / Real.sqrt t0 := by simp [x, ht_val]
  have hx'0_val : x' 0 = -(Real.sqrt γ * α) / Real.sqrt t0 := by simp [x', ht_val, ht'_val]
  have hx0_pos : 0 < x 0 := by
    rw [hx0_val]; exact div_pos (mul_pos (Real.sqrt_pos.mpr hγ) hu0) (Real.sqrt_pos.mpr ht0)
  have hsq0 : Real.sqrt t0 ≠ 0 := Real.sqrt_ne_zero'.mpr ht0
  have hsqrt_t0 : HasDerivAt (fun r => Real.sqrt (t r)) 0 0 := by
    have h : HasDerivAt (fun r => Real.sqrt (t r)) (1 / (2 * Real.sqrt (t 0)) * 0) 0 :=
      (Real.hasDerivAt_sqrt (ht_val.symm ▸ ht0.ne')).comp 0 hts0
    simpa only [mul_zero] using h
  -- Term 1: derivative of (-t' s / (t s)^2) * F(x s) at 0
  have hT1 : HasDerivAt (fun s => -t' s / (t s) ^ 2 * F (x s)) (-t2 / t0 ^ 2 * F (x 0)) 0 := by
    have hq : HasDerivAt (fun s => -t' s / (t s) ^ 2) (-t2 / t0 ^ 2) 0 := by
      have ht2d : HasDerivAt (fun s => (t s) ^ 2) 0 0 := by
        have h : HasDerivAt (fun s => (t s) ^ 2) (2 * (t 0) ^ (2 - 1) * 0) 0 :=
          (hasDerivAt_pow 2 (t 0)).comp 0 hts0
        simpa only [mul_zero] using h
      have hd := ht''.neg.div ht2d (by rw [ht_val]; exact pow_ne_zero 2 ht0.ne')
      convert hd using 1
      simp only [ht_val, mul_zero, sub_zero]
      field_simp [ht0.ne']
    have hFx0 : HasDerivAt (fun s => F (x s)) (F' (x 0) * x' 0) 0 := (hF (x 0) hx0_pos).comp 0 hxs0
    have hm := hq.mul hFx0
    convert hm using 1
    simp [ht_val, ht'_val]
  -- Derivative of x' s at 0
  have hx''0 : HasDerivAt x' (-(x 0) * t2 / (2 * t0)) 0 := by
    have ha : HasDerivAt (fun s => -(Real.sqrt γ * α) / Real.sqrt (t s)) 0 0 := by
      have h := (hasDerivAt_const 0 (-(Real.sqrt γ * α))).div hsqrt_t0 (ht_val.symm ▸ hsq0)
      convert h using 1; simp
    have hb : HasDerivAt (fun s => (Real.sqrt γ * (u0 - s * α) * t' s) / (2 * t s * Real.sqrt (t s)))
        (x 0 * t2 / (2 * t0)) 0 := by
      have hnum : HasDerivAt (fun s => Real.sqrt γ * (u0 - s * α) * t' s)
          (Real.sqrt γ * u0 * t2) 0 := by
        have h1 : HasDerivAt (fun s => Real.sqrt γ * (u0 - s * α)) (-(Real.sqrt γ * α)) 0 := by
          have hd : HasDerivAt (fun s : ℝ => u0 - s * α) (-α) 0 := by
            have h := ((hasDerivAt_id 0).mul_const α).const_sub u0
            simpa using h
          convert hd.const_mul (Real.sqrt γ) using 1; ring
        have hm := h1.mul ht''
        convert hm using 1; simp [ht'_val]
      have hden : HasDerivAt (fun s => 2 * t s * Real.sqrt (t s)) 0 0 := by
        have hm := (hts0.const_mul 2).mul hsqrt_t0
        convert hm using 1; simp
      have hden_ne : 2 * t 0 * Real.sqrt (t 0) ≠ 0 := by
        rw [ht_val]; exact mul_ne_zero (mul_ne_zero two_ne_zero ht0.ne') hsq0
      have hdiv := hnum.div hden hden_ne
      convert hdiv using 1
      simp only [ht_val, ht'_val, mul_zero, sub_zero, zero_mul, hx0_val]
      field_simp [ht0.ne', hsq0]
    convert ha.sub hb using 1; ring
  -- Term 2: derivative of F'(x s) * x' s / t s at 0
  have hT2 : HasDerivAt (fun s => F' (x s) * x' s / t s)
      ((F2 * (x' 0) ^ 2 + F' (x 0) * (-(x 0) * t2 / (2 * t0))) / t0) 0 := by
    have hF'x : HasDerivAt (fun s => F' (x s)) (F2 * x' 0) 0 :=
      (hx0_val ▸ hF').comp 0 hxs0
    have hprod := hF'x.mul hx''0
    have hdiv := hprod.div hts0 (ht_val.symm ▸ ht0.ne')
    convert hdiv using 1
    simp only [ht_val, mul_zero, sub_zero]
    field_simp [ht0.ne']
  convert hT1.add hT2 using 1
  rw [hx'0_val]
  have hsqγ : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hsqt : Real.sqrt t0 ^ 2 = t0 := Real.sq_sqrt ht0.le
  field_simp [ht0.ne', hsq0]
  rw [hsqγ, hsqt]; ring

end C10c
