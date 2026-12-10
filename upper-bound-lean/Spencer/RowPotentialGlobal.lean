module

public import Spencer.RowPotentialDefect

/-!
# Spencer.RowPotentialGlobal

Module 3 analytic tail `[4, ∞)` and global `C²` assembly `rowF_global_props` on `(0, ∞)`.
-/

@[expose] public section

namespace C10c

/-! ### Module 3: Analytic Tail Check on `[4, ∞)` -/

def mod3TailBool : Bool :=
  forceIv (wPtIv (Iv.ofInt 4)) fun w4 =>
  forceIv ⟨0, w4.hi⟩ fun wTail =>
  forceIv (polyEvalIvRev a2IvRev wTail) fun a2t =>
  forceIv (polyEvalIvRev a0IvRev wTail) fun a0t =>
  forceIv (polyEvalIvRev am2IvRev wTail) fun am2t =>
  forceInt (a2t.lo * 16 + a0t.lo) fun inner =>
  forceInt (inner * 16 + am2t.lo) fun full =>
  decide (0 < a2t.lo) && decide (0 < inner) && decide (0 < full)

lemma mod3_tail_ok : mod3TailBool = true := by decide

lemma gDefect_pos_ge_x1 {x : ℝ} (hx : x1Val ≤ x) : 0 < gDefect x := by
  by_cases hx4 : x ≤ 4
  · have h1 : posRatVal ⟨x1Num, x1Den⟩ ≤ x := hx
    have h2 : x ≤ posRatVal ⟨4, 1⟩ := by unfold posRatVal; norm_num; exact hx4
    exact checkMacroList_sound defectMacros ⟨x1Num, x1Den⟩ ⟨4, 1⟩
      mod2b_defect_ok.1 mod2b_defect_ok.2.1 mod2b_defect_ok.2.2 x h1 h2
  · have hxgt : 4 < x := lt_of_not_ge hx4
    have hw4 := wPtIv_contains (Iv.ofInt_contains 4) (by decide) (by decide)
    have hwx_pos : 0 < wFn x := wFn_pos (by linarith)
    have hwx_le : wFn x ≤ wFn 4 :=
      (wFn_strictAntiOn (by norm_num) (by show (1 : ℝ) ≤ x; linarith) hxgt).le
    have hwt : (Iv.mk 0 (wPtIv (Iv.ofInt 4)).hi).contains (wFn x) :=
      ⟨by simp [ivVal]; exact hwx_pos.le, le_trans hwx_le hw4.2⟩
    have ha2 := polyEvalIvRev_contains a2PolyZ (by decide : 0 < M18_ROW) defectCoeffs_eq.1 hwt
    have ha0 := polyEvalIvRev_contains a0PolyZ (by decide : 0 < M18_ROW) defectCoeffs_eq.2.2.2.1 hwt
    have ham := polyEvalIvRev_contains am2PolyZ (by decide : 0 < M18_ROW) defectCoeffs_eq.2.2.2.2.2.2.1 hwt
    have hck := mod3_tail_ok
    unfold mod3TailBool at hck
    simp only [forceIv_eq, forceInt_eq, Bool.and_eq_true, decide_eq_true_eq] at hck
    rcases hck with ⟨⟨ha2p, hinner⟩, hfull⟩
    set wTail : Iv := ⟨0, (wPtIv (Iv.ofInt 4)).hi⟩
    have h1 : 0 < ivVal (polyEvalIvRev a2IvRev wTail).lo := div_pos (Int.cast_pos.mpr ha2p) S_REAL_pos
    have h2 : 0 < 16 * ivVal (polyEvalIvRev a2IvRev wTail).lo + ivVal (polyEvalIvRev a0IvRev wTail).lo := by
      have hp : 0 < ivVal ((polyEvalIvRev a2IvRev wTail).lo * 16 + (polyEvalIvRev a0IvRev wTail).lo) :=
        div_pos (Int.cast_pos.mpr hinner) S_REAL_pos
      unfold ivVal at hp ⊢; push_cast at hp
      have heq : 16 * (((polyEvalIvRev a2IvRev wTail).lo : ℝ) / (S_NAT : ℝ)) +
          ((polyEvalIvRev a0IvRev wTail).lo : ℝ) / (S_NAT : ℝ) =
          (((polyEvalIvRev a2IvRev wTail).lo : ℝ) * 16 + ((polyEvalIvRev a0IvRev wTail).lo : ℝ)) / (S_NAT : ℝ) := by
        ring
      rw [heq]; exact hp
    have h3 : 0 < 16 * (16 * ivVal (polyEvalIvRev a2IvRev wTail).lo + ivVal (polyEvalIvRev a0IvRev wTail).lo) +
        ivVal (polyEvalIvRev am2IvRev wTail).lo := by
      have hp : 0 < ivVal (((polyEvalIvRev a2IvRev wTail).lo * 16 + (polyEvalIvRev a0IvRev wTail).lo) * 16 +
          (polyEvalIvRev am2IvRev wTail).lo) := div_pos (Int.cast_pos.mpr hfull) S_REAL_pos
      unfold ivVal at hp ⊢; push_cast at hp
      have heq : 16 * (16 * (((polyEvalIvRev a2IvRev wTail).lo : ℝ) / (S_NAT : ℝ)) +
          ((polyEvalIvRev a0IvRev wTail).lo : ℝ) / (S_NAT : ℝ)) +
          ((polyEvalIvRev am2IvRev wTail).lo : ℝ) / (S_NAT : ℝ) =
          ((((polyEvalIvRev a2IvRev wTail).lo : ℝ) * 16 + ((polyEvalIvRev a0IvRev wTail).lo : ℝ)) * 16 +
            ((polyEvalIvRev am2IvRev wTail).lo : ℝ)) / (S_NAT : ℝ) := by
        ring
      rw [heq]; exact hp
    have hx2_ge : 16 ≤ x ^ 2 := by nlinarith
    have hstep1 : 16 * ivVal (polyEvalIvRev a2IvRev wTail).lo + ivVal (polyEvalIvRev a0IvRev wTail).lo ≤
        (evalPolyZ a2PolyZ (wFn x) / (M18_ROW : ℝ)) * x ^ 2 +
          evalPolyZ a0PolyZ (wFn x) / (M18_ROW : ℝ) := by
      nlinarith [ha2.1, ha0.1]
    unfold gDefect
    nlinarith [ham.1]

/-- Complete global row-potential properties for `rowF` on `(0, ∞)`. -/
lemma rowF_global_props :
    (∀ x, 0 < x → HasDerivAt rowF (rowFDeriv x) x) ∧
    (∀ x, 0 < x → HasDerivAt rowFDeriv (rowFDeriv2 x) x) ∧
    (∀ x, 0 < x → 0 < rowF x) ∧
    (∀ x, 0 < x → rowFDeriv x < 0) ∧
    (∀ x, 0 < x → 0 < rowFDeriv2 x) ∧
    (∀ x, 0 < x → 0 < -(x * rowFDeriv x) - 2 * rowF x) ∧
    (∀ x, 0 < x → rowFDeriv2 x * (1 - rowF x) < -(x * rowFDeriv x) - 2 * rowF x) ∧
    (∀ M : ℝ, ∃ η > 0, ∀ x, 0 < x → x < η → M ≤ rowF x) := by
  have hDne : ∀ t, x1Val ≤ t → dVal (wFn t) ≠ 0 := fun t ht => (dVal_pos_ge_x1 ht).ne'
  refine ⟨fun x hx => hasDerivAt_rowF hx hDne, fun x hx => hasDerivAt_rowFDeriv hx hDne,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; unfold rowF; split_ifs with h
    · linarith [(fLo_props hx h).1]
    · exact (fHi_basic_props (le_of_not_ge h)).1
  · intro x hx; unfold rowFDeriv; split_ifs with h
    · exact (fLo_props hx h).2.1
    · exact (fHi_basic_props (le_of_not_ge h)).2.1
  · intro x hx; unfold rowFDeriv2; split_ifs with h
    · exact (fLo_props hx h).2.2.1
    · exact (fHi_basic_props (le_of_not_ge h)).2.2.1
  · intro x hx; unfold rowF rowFDeriv; split_ifs with h
    · exact (fLo_props hx h).2.2.2.1
    · exact (fHi_basic_props (le_of_not_ge h)).2.2.2
  · intro x hx; unfold rowF rowFDeriv rowFDeriv2; split_ifs with h
    · obtain ⟨hge1, _, hfpp, hpsi, _⟩ := fLo_props hx h
      nlinarith
    · have hx1 : x1Val ≤ x := le_of_not_ge h
      have hD := dVal_pos_ge_x1 hx1
      have hident := cleared_defect_identity hx.ne' hD.ne'
      have hgd := gDefect_pos_ge_x1 hx1
      have hw := wFn_pos hx
      have hpos : 0 < x ^ 2 * (dVal (wFn x)) ^ 4 *
          ((-x * fHiDeriv x - 2 * fHi x) - fHiDeriv2 x * (1 - fHi x)) := by
        rw [hident]; positivity
      have hfac : 0 < x ^ 2 * (dVal (wFn x)) ^ 4 := by positivity
      have hsub : 0 < (-x * fHiDeriv x - 2 * fHi x) - fHiDeriv2 x * (1 - fHi x) :=
        pos_of_mul_pos_right hpos hfac.le
      linarith
  · intro M
    set K : ℝ := max 1 (M / g3Val)
    set η : ℝ := x1Val / (1 + K)
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hη_pos : 0 < η := div_pos x1Val_pos (by linarith)
    refine ⟨η, hη_pos, fun x hx0 hxη => ?_⟩
    have hx1 : x ≤ x1Val := by
      have h1 : η ≤ x1Val := by
        unfold η; exact div_le_self x1Val_pos.le (by linarith)
      linarith
    have hdiv_ge : K ≤ x1Val / x - 1 := by
      have h1 : 1 + K < x1Val / x := by
        rw [lt_div_iff₀ hx0]
        have := (lt_div_iff₀ (by linarith : 0 < 1 + K)).mp hxη
        linarith
      linarith
    have hcube : K ≤ (x1Val / x - 1) ^ 3 := by
      have hge1 : 1 ≤ K := le_max_left _ _
      nlinarith [sq_nonneg (x1Val / x - 1)]
    have hM_le : M ≤ g3Val * K := by
      have := le_max_right 1 (M / g3Val)
      have := mul_le_mul_of_nonneg_left this g3Val_pos.le
      rwa [mul_div_cancel₀ _ g3Val_pos.ne'] at this
    have hblo := (fLo_props hx0 hx1).2.2.2.2
    unfold rowF; simp only [hx1, ↓reduceIte]
    nlinarith [g3Val_pos]

end C10c
