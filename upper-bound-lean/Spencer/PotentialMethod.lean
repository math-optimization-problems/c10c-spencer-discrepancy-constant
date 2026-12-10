module

public import Spencer.TangentHessian

/-!
# Spencer.PotentialMethod

Step 2b & master theorem of the potential-barrier method for `C_{10c}`:
combines `PotentialSetup` (compact minimization + free row margin + Karamata rounding),
`TangentHessian` (tangent-subspace directional second derivatives), and `LinearAlgebra`
(Sherman–Morrison trace-inverse decomposition) to rule out `R(z*) > 1 + δ` and prove
`spencer_potential_bound`.
-/

@[expose] public section

namespace C10c

/-- Step 2b: Apply the Sherman–Morrison rank-1 decomposition on `H'` to prove that any
minimizer `zStar ∈ Ω` with `Φ(zStar) < 1` must lie on the stopping boundary `R(zStar) = 1 + δ`. -/
theorem minimizer_on_stopping_boundary (H : PotentialHyp) {n : ℕ} (hn : 1 ≤ n)
    {A : Fin n → Fin n → ℝ} (hA : IsUnitMatrix n A) {β : ℝ}
    {zStar : Fin n → ℝ} (hzStar_Ω : zStar ∈ FeasibleDom H A β)
    (hzStar_minΩ : ∀ z ∈ FeasibleDom H A β, potPhi H A β zStar ≤ potPhi H A β z)
    (hΦ : potPhi H A β zStar < 1) :
    coordR H zStar = 1 + H.δ := by
  classical
  by_contra hne
  have hR_gt : 1 + H.δ < coordR H zStar := lt_of_le_of_ne hzStar_Ω.2.1 (Ne.symm hne)
  have htS_pos : 0 < coordT H zStar := by unfold coordT; linarith [H.hδ]
  let td := buildTangentData H hA hzStar_Ω hzStar_minΩ hΦ hR_gt
  let xk : Fin n × Bool → ℝ := fun k => rowSlack H A β k zStar
  have hxk_pos : ∀ k, 0 < xk k := by
    intro k; unfold xk rowSlack
    have hsr_lt : signedRow A k zStar < β := by
      have habs := hzStar_Ω.2.2 k.1
      unfold signedRow; cases k.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        linarith [abs_lt.mp habs]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr H.hγ) (by linarith)) (Real.sqrt_pos.mpr htS_pos)
  set Tpos : Finset (Fin n × Bool) := td.T.filter fun k => 0 < vdot (td.projB k) (td.projB k)
  let mkTerm : (Fin n × Bool) → RankOneTerm td.r' := fun k =>
    ⟨fun m => td.projB k m / Real.sqrt (vdot (td.projB k) (td.projB k)), H.F (xk k)⟩
  let ts : List (RankOneTerm td.r') := Tpos.toList.map mkTerm
  have hts_valid : ValidTerms ts := by
    intro tm htm
    rcases List.mem_map.mp htm with ⟨k, hkL, rfl⟩
    have hk := Finset.mem_toList.mp hkL
    have hkT := (Finset.mem_filter.mp hk).1
    have hkp := (Finset.mem_filter.mp hk).2
    refine ⟨?_, (H.hF_pos _ (hxk_pos k)).le, (td.hT_def k).mp hkT⟩
    unfold mkTerm vdot
    have hsq : Real.sqrt (vdot (td.projB k) (td.projB k)) ^ 2 = vdot (td.projB k) (td.projB k) :=
      Real.sq_sqrt hkp.le
    calc ∑ j : Fin td.r', td.projB k j / Real.sqrt (vdot (td.projB k) (td.projB k)) *
          (td.projB k j / Real.sqrt (vdot (td.projB k) (td.projB k)))
        = (∑ j : Fin td.r', td.projB k j * td.projB k j) /
            (Real.sqrt (vdot (td.projB k) (td.projB k))) ^ 2 := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 1 := by rw [hsq]; exact div_self hkp.ne'
  set S := invOp ts
  have hsum_nonneg : 0 ≤
      ∑ k : Fin n × Bool,
        (-opTrace S * (-(xk k * H.F' (xk k)) - 2 * H.F (xk k)) +
          H.γ * vdot (td.projB k) (S (td.projB k)) * H.F'' (xk k)) := by
    have hpart1 : 0 ≤ ∑ j : Fin td.r', ∑ k : Fin n × Bool,
        (-(vdot (S (eBasis j)) (S (eBasis j))) * (-(xk k * H.F' (xk k)) - 2 * H.F (xk k)) +
          H.γ * (vdot (td.projB k) (S (eBasis j))) ^ 2 * H.F'' (xk k)) :=
      Finset.sum_nonneg fun j _ => td.hdir_nonneg (S (eBasis j))
    have hpart2 : 0 ≤ (ts.map fun tm =>
        weightC tm.alpha * ∑ k : Fin n × Bool,
          (-(vdot (S tm.u) (S tm.u)) * (-(xk k * H.F' (xk k)) - 2 * H.F (xk k)) +
            H.γ * (vdot (td.projB k) (S tm.u)) ^ 2 * H.F'' (xk k))).sum := by
      apply List.sum_nonneg
      intro y hy
      rcases List.mem_map.mp hy with ⟨tm, htm, rfl⟩
      rcases hts_valid tm htm with ⟨_, h0, h1⟩
      exact mul_nonneg (div_nonneg h0 (by linarith)) (td.hdir_nonneg (S tm.u))
    have hcomb : (∑ j : Fin td.r', ∑ k : Fin n × Bool,
          (-(vdot (S (eBasis j)) (S (eBasis j))) * (-(xk k * H.F' (xk k)) - 2 * H.F (xk k)) +
            H.γ * (vdot (td.projB k) (S (eBasis j))) ^ 2 * H.F'' (xk k))) +
        (ts.map fun tm =>
          weightC tm.alpha * ∑ k : Fin n × Bool,
            (-(vdot (S tm.u) (S tm.u)) * (-(xk k * H.F' (xk k)) - 2 * H.F (xk k)) +
              H.γ * (vdot (td.projB k) (S tm.u)) ^ 2 * H.F'' (xk k))).sum =
        ∑ k : Fin n × Bool,
          (-opTrace S * (-(xk k * H.F' (xk k)) - 2 * H.F (xk k)) +
            H.γ * vdot (td.projB k) (S (td.projB k)) * H.F'' (xk k)) := by
      have hlist_swap : ∀ (ls : List (RankOneTerm td.r')) (f : RankOneTerm td.r' → Fin n × Bool → ℝ),
          (ls.map fun tm => ∑ k : Fin n × Bool, f tm k).sum =
          ∑ k : Fin n × Bool, (ls.map fun tm => f tm k).sum := by
        intro ls f
        induction ls with
        | nil => simp
        | cons tm rest ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
      have hmul_in : ∀ tm : RankOneTerm td.r',
          weightC tm.alpha * ∑ k : Fin n × Bool,
            (-(vdot (S tm.u) (S tm.u)) * (-(xk k * H.F' (xk k)) - 2 * H.F (xk k)) +
              H.γ * (vdot (td.projB k) (S tm.u)) ^ 2 * H.F'' (xk k)) =
          ∑ k : Fin n × Bool,
            (-(weightC tm.alpha * vdot (S tm.u) (S tm.u)) * (-(xk k * H.F' (xk k)) - 2 * H.F (xk k)) +
              H.γ * (weightC tm.alpha * (vdot (td.projB k) (S tm.u)) ^ 2) * H.F'' (xk k)) := by
        intro tm; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hmul_in]
      rw [Finset.sum_comm, hlist_swap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have htr := invOp_trace_decomp hts_valid
      have hr1 := invOp_rank1_decomp hts_valid (td.projB k)
      have hsum1 : ∑ j : Fin td.r',
          (-(vdot (S (eBasis j)) (S (eBasis j))) * (-(xk k * H.F' (xk k)) - 2 * H.F (xk k)) +
            H.γ * (vdot (td.projB k) (S (eBasis j))) ^ 2 * H.F'' (xk k)) =
          -(∑ j : Fin td.r', vdot (S (eBasis j)) (S (eBasis j))) * (-(xk k * H.F' (xk k)) - 2 * H.F (xk k)) +
          H.γ * (∑ j : Fin td.r', (vdot (td.projB k) (S (eBasis j))) ^ 2) * H.F'' (xk k) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_neg_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum]
      have hsum2 : (ts.map fun tm =>
          -(weightC tm.alpha * vdot (S tm.u) (S tm.u)) * (-(xk k * H.F' (xk k)) - 2 * H.F (xk k)) +
            H.γ * (weightC tm.alpha * (vdot (td.projB k) (S tm.u)) ^ 2) * H.F'' (xk k)).sum =
          -(ts.map fun tm => weightC tm.alpha * vdot (S tm.u) (S tm.u)).sum *
            (-(xk k * H.F' (xk k)) - 2 * H.F (xk k)) +
          H.γ * (ts.map fun tm => weightC tm.alpha * (vdot (td.projB k) (S tm.u)) ^ 2).sum *
            H.F'' (xk k) := by
        have haux : ∀ (ls : List (RankOneTerm td.r')) (f g : RankOneTerm td.r' → ℝ) (c1 c2 : ℝ),
            (ls.map fun tm => -(f tm) * c1 + H.γ * g tm * c2).sum =
            -(ls.map f).sum * c1 + H.γ * (ls.map g).sum * c2 := by
          intro ls f g c1 c2
          induction ls with
          | nil => simp
          | cons tm rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        exact haux ts _ _ _ _
      rw [hsum1, hsum2]
      have htr' : (∑ j : Fin td.r', vdot (S (eBasis j)) (S (eBasis j))) +
          (ts.map fun tm => weightC tm.alpha * vdot (S tm.u) (S tm.u)).sum = opTrace S := htr
      have hr1' : (∑ j : Fin td.r', (vdot (td.projB k) (S (eBasis j))) ^ 2) +
          (ts.map fun tm => weightC tm.alpha * (vdot (td.projB k) (S tm.u)) ^ 2).sum =
          vdot (td.projB k) (S (td.projB k)) := hr1
      rw [← htr', ← hr1']; ring
    linarith
  have htr_gt_CI : td.CI < opTrace S := by
    have htr_ge := (invOp_invariants ts hts_valid).2.2
    have hts_sum : (ts.map fun tm => tm.alpha).sum ≤ ∑ k ∈ td.T, H.F (xk k) := by
      have hmap : (ts.map fun tm => tm.alpha).sum = ∑ k ∈ Tpos, H.F (xk k) := by
        unfold ts mkTerm
        rw [List.map_map]
        change (Tpos.toList.map fun k => H.F (xk k)).sum = ∑ k ∈ Tpos, H.F (xk k)
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      rw [hmap]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun k _ _ => (H.hF_pos _ (hxk_pos k)).le
    linarith [td.hCI_lt]
  have hsum_neg : ∑ k : Fin n × Bool,
      (-opTrace S * (-(xk k * H.F' (xk k)) - 2 * H.F (xk k)) +
        H.γ * vdot (td.projB k) (S (td.projB k)) * H.F'' (xk k)) < 0 := by
    have hne_univ : (Finset.univ : Finset (Fin n × Bool)).Nonempty :=
      ⟨(⟨0, hn⟩, true), Finset.mem_univ _⟩
    have hzero : (0 : ℝ) = ∑ _k : Fin n × Bool, (0 : ℝ) := by simp
    rw [hzero]
    refine Finset.sum_lt_sum_of_nonempty hne_univ fun k _ => ?_
    have hpsi : 0 < -(xk k * H.F' (xk k)) - 2 * H.F (xk k) := H.hF_psi _ (hxk_pos k)
    have hterm1 : -opTrace S * (-(xk k * H.F' (xk k)) - 2 * H.F (xk k)) <
        -td.CI * (-(xk k * H.F' (xk k)) - 2 * H.F (xk k)) := by nlinarith
    by_cases hkB : k ∈ td.B
    · have hS0 : vdot (td.projB k) (S (td.projB k)) = 0 := by
        rw [td.hprojB_B k hkB]; simp [vdot]
      rw [hS0]; nlinarith [td.hCI_pos]
    · have hkT : k ∈ td.T := by
        have hnot : ¬ (1 ≤ H.F (xk k)) := fun h => hkB ((td.hB_def k).mpr h)
        exact (td.hT_def k).mpr (lt_of_not_ge hnot)
      have hquad_le : H.γ * vdot (td.projB k) (S (td.projB k)) ≤ td.CI * (1 - H.F (xk k)) := by
        by_cases hpos : 0 < vdot (td.projB k) (td.projB k)
        · have hkTp : k ∈ Tpos := Finset.mem_filter.mpr ⟨hkT, hpos⟩
          have hmem : mkTerm k ∈ ts := List.mem_map.mpr ⟨k, Finset.mem_toList.mpr hkTp, rfl⟩
          have hq := invOp_quad_le hts_valid hmem
          set sc : ℝ := Real.sqrt (vdot (td.projB k) (td.projB k))
          have hsc_pos : 0 < sc := Real.sqrt_pos.mpr hpos
          have hscale : vdot (td.projB k) (S (td.projB k)) =
              vdot (td.projB k) (td.projB k) * vdot (mkTerm k).u (S (mkTerm k).u) := by
            have hS_smul : ∀ (c : ℝ) (u : Fin td.r' → ℝ), S (fun i => c * u i) = fun i => c * S u i := by
              intro c u
              have hinv := (invOp_invariants ts hts_valid).2.1
              have hdiff := fwdOp_linear_sub_smul ts (S (fun i => c * u i)) (S u) c
              rw [hinv, hinv] at hdiff
              have hzero : fwdOp ts (fun i => S (fun j => c * u j) i - c * S u i) = 0 := by
                funext i; rw [congrFun hdiff i]; simp
              have hself := fwdOp_self_ge hts_valid (fun i => S (fun j => c * u j) i - c * S u i)
              rw [hzero] at hself
              have hdot0 : vdot (fun i => S (fun j => c * u j) i - c * S u i)
                  (fun i => S (fun j => c * u j) i - c * S u i) = 0 := by
                have : vdot (fun i => S (fun j => c * u j) i - c * S u i) 0 = 0 := by simp [vdot]
                linarith [vdot_self_nonneg (fun i => S (fun j => c * u j) i - c * S u i)]
              funext i
              have hterm0 : (S (fun j => c * u j) i - c * S u i) *
                  (S (fun j => c * u j) i - c * S u i) = 0 := by
                have hle := Finset.single_le_sum (f := fun j => (S (fun l => c * u l) j - c * S u j) *
                    (S (fun l => c * u l) j - c * S u j))
                  (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
                unfold vdot at hdot0
                linarith [mul_self_nonneg (S (fun j => c * u j) i - c * S u i)]
              have hsub0 : S (fun j => c * u j) i - c * S u i = 0 := mul_self_eq_zero.mp hterm0
              linarith
            have hpeq : td.projB k = fun i => sc * (mkTerm k).u i := by
              funext i; unfold mkTerm
              change td.projB k i = sc * (td.projB k i / sc)
              exact (mul_div_cancel₀ _ hsc_pos.ne').symm
            conv_lhs => rw [hpeq]
            rw [hS_smul sc (mkTerm k).u, vdot_smul_left, vdot_smul_right]
            have hsc2 : sc * sc = vdot (td.projB k) (td.projB k) := Real.mul_self_sqrt hpos.le
            rw [← mul_assoc, hsc2]
          rw [hscale]
          have h1m : 0 < 1 - H.F (xk k) := by linarith [(td.hT_def k).mp hkT]
          calc H.γ * (vdot (td.projB k) (td.projB k) * vdot (mkTerm k).u (S (mkTerm k).u))
              = (H.γ * vdot (td.projB k) (td.projB k)) * vdot (mkTerm k).u (S (mkTerm k).u) := by ring
            _ ≤ (H.γ * vdot (td.projB k) (td.projB k)) * (1 - H.F (xk k)) :=
                mul_le_mul_of_nonneg_left hq (mul_nonneg H.hγ.le hpos.le)
            _ ≤ td.CI * (1 - H.F (xk k)) := mul_le_mul_of_nonneg_right (td.hprojB_norm k) h1m.le
        · have hdot0 : vdot (td.projB k) (td.projB k) = 0 :=
            le_antisymm (le_of_not_gt hpos) (vdot_self_nonneg (td.projB k))
          have hproj0 : td.projB k = 0 := by
            funext i
            have hle := Finset.single_le_sum (f := fun j => td.projB k j * td.projB k j)
              (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
            unfold vdot at hdot0
            have : td.projB k i * td.projB k i = 0 := le_antisymm (hdot0 ▸ hle) (mul_self_nonneg _)
            exact mul_self_eq_zero.mp this
          rw [hproj0]; simp only [vdot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero]
          have h1m : 0 < 1 - H.F (xk k) := by linarith [(td.hT_def k).mp hkT]
          exact mul_nonneg td.hCI_pos.le h1m.le
      have hdef := H.hF_def _ (hxk_pos k)
      have hF2 := H.hF_pos2 _ (hxk_pos k)
      have hterm2 : H.γ * vdot (td.projB k) (S (td.projB k)) * H.F'' (xk k) ≤
          td.CI * (1 - H.F (xk k)) * H.F'' (xk k) :=
        mul_le_mul_of_nonneg_right hquad_le hF2.le
      have hterm3 : td.CI * (1 - H.F (xk k)) * H.F'' (xk k) <
          td.CI * (-(xk k * H.F' (xk k)) - 2 * H.F (xk k)) := by
        have := mul_lt_mul_of_pos_left hdef td.hCI_pos
        linarith
      linarith
  linarith

/-- Master potential-barrier theorem: given valid `(ρ, F)` and strict `F(x_n) < (n ρ₀ - 1)/(2n)`,
produces a sign vector `x ∈ {-1, 1}^n` achieving the free-margin + Karamata discrepancy bound. -/
theorem spencer_potential_bound (H : PotentialHyp) {n : ℕ} (hn : 1 ≤ n)
    {A : Fin n → Fin n → ℝ} (hA : IsUnitMatrix n A)
    (hn_rho : 1 + H.δ < (n : ℝ) * H.ρ0)
    {xN xDelta : ℝ} (hxN : 0 < xN) (hxDelta : 0 < xDelta)
    (hFxN : H.F xN < ((n : ℝ) * H.ρ0 - 1) / (2 * (n : ℝ)))
    (hFxDelta : H.δ ≤ H.F xDelta) :
    ∃ x : Fin n → ℝ, IsSignVector n x ∧
      ∀ i : Fin n, |rowSum n A x i| ≤
        Real.sqrt (((n : ℝ) * H.ρ0 - 1) / H.γ) * xN -
        Real.sqrt (H.δ / H.γ) * xDelta + ((H.k : ℝ) + (1 - H.uLo)) := by
  obtain ⟨zStar, hzStar_Ω, hΦ, hmin⟩ := exists_potential_minimizer H hn A hn_rho hxN hFxN
  have hR_eq := minimizer_on_stopping_boundary H hn hA hzStar_Ω hmin hΦ
  exact discrepancy_of_boundary_minimizer H hA hxDelta hFxDelta hzStar_Ω hΦ hR_eq

end C10c
