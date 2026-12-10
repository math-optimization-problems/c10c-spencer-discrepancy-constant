module

public import Spencer.RowPotentialMod4

/-!
# Spencer.RowPotentialBounds

Glued lower-branch positivity (`fLo_props` on `(0, x₁]`) and Module 2a monotone-box
verification (`fHi_basic_props` on `[x₁, ∞)`).
-/

@[expose] public section

namespace C10c

lemma fLo_props {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ x1Val) :
    1 ≤ fLo x ∧ fLoDeriv x < 0 ∧ 0 < fLoDeriv2 x ∧
    0 < -(x * fLoDeriv x) - 2 * fLo x ∧ g3Val * (x1Val / x - 1) ^ 3 ≤ fLo x := by
  obtain ⟨hb0, hb1, hb2, hk0, hk2, hdisc⟩ := mod4_x1_props
  set v : ℝ := x1Val / x - 1
  have hv0 : 0 ≤ v := sub_nonneg.mpr ((one_le_div hx0).mpr hx1)
  have hxm : 0 ≤ x1Val - x := sub_nonneg.mpr hx1
  have hg3 : 0 < g3Val := g3Val_pos
  have hx1_pos : 0 < x1Val := x1Val_pos
  have hf_ge1 : 1 ≤ fLo x := by
    unfold fLo
    have h1 : 0 ≤ b1Val * (x1Val - x) := mul_nonneg hb1.le hxm
    have h2 : 0 ≤ b2Val * (x1Val - x) ^ 2 := by positivity
    have h3 : 0 ≤ g3Val * v ^ 3 := by positivity
    linarith
  have hf_blow : g3Val * (x1Val / x - 1) ^ 3 ≤ fLo x := by
    unfold fLo
    have h1 : 0 ≤ b1Val * (x1Val - x) := mul_nonneg hb1.le hxm
    have h2 : 0 ≤ b2Val * (x1Val - x) ^ 2 := by positivity
    linarith
  have hfp_neg : fLoDeriv x < 0 := by
    unfold fLoDeriv
    have h1 : 0 ≤ 2 * b2Val * (x1Val - x) := by positivity
    have h2 : 0 ≤ 3 * g3Val * (x1Val / x - 1) ^ 2 * (x1Val / x ^ 2) := by positivity
    linarith
  have hfpp_pos : 0 < fLoDeriv2 x := by
    unfold fLoDeriv2
    have h1 : 0 ≤ 6 * g3Val * (x1Val / x - 1) * (x1Val ^ 2 / x ^ 4) := by positivity
    have h2 : 0 ≤ 6 * g3Val * (x1Val / x - 1) ^ 2 * (x1Val / x ^ 3) := by positivity
    linarith
  have hpsi_pos : 0 < -(x * fLoDeriv x) - 2 * fLo x := by
    have h1v_pos : 0 < (1 + v) ^ 2 := by positivity
    have hid : (1 + v) ^ 2 * (-(x * fLoDeriv x) - 2 * fLo x) =
        (b1Val * x1Val - 2 * b0Val) +
        (-4 * b0Val - b1Val * x1Val + 2 * b2Val * x1Val ^ 2) * v +
        (-2 * b0Val - 2 * b1Val * x1Val - 2 * b2Val * x1Val ^ 2 + 3 * g3Val) * v ^ 2 +
        7 * g3Val * v ^ 3 + 5 * g3Val * v ^ 4 + g3Val * v ^ 5 := by
      unfold v fLo fLoDeriv
      field_simp [hx0.ne']
      ring
    set k0 := b1Val * x1Val - 2 * b0Val
    set k1 := -4 * b0Val - b1Val * x1Val + 2 * b2Val * x1Val ^ 2
    set k2 := -2 * b0Val - 2 * b1Val * x1Val - 2 * b2Val * x1Val ^ 2 + 3 * g3Val
    have hquad_pos : 0 < k0 + k1 * v + k2 * v ^ 2 := by
      have hsq : 4 * k0 * (k0 + k1 * v + k2 * v ^ 2) =
          (2 * k0 + k1 * v) ^ 2 + (4 * k0 * k2 - k1 ^ 2) * v ^ 2 := by ring
      have hpos4 : 0 < 4 * k0 * (k0 + k1 * v + k2 * v ^ 2) := by
        rw [hsq]
        rcases eq_or_lt_of_le hv0 with hvz | hvpos
        · rw [← hvz]; nlinarith
        · have : 0 < (4 * k0 * k2 - k1 ^ 2) * v ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hvpos)
          nlinarith [sq_nonneg (2 * k0 + k1 * v)]
      nlinarith
    have hhigh : 0 ≤ 7 * g3Val * v ^ 3 + 5 * g3Val * v ^ 4 + g3Val * v ^ 5 := by positivity
    have hmul_pos : 0 < (1 + v) ^ 2 * (-(x * fLoDeriv x) - 2 * fLo x) := by linarith
    nlinarith
  exact ⟨hf_ge1, hfp_neg, hfpp_pos, hpsi_pos, hf_blow⟩

/-! ### Module 2a: Monotone-Box Cover for `ψ > 0` and `F_hi'' > 0` on `[x₁, 7/4]` + `[7/4, ∞)` -/

def checkPsiFppBox (a b : PosRat) : Bool :=
  forceIv (posRatIv a) fun aIv =>
  forceIv (posRatIv b) fun bIv =>
  forceIv (wPtIv aIv) fun wa =>
  forceIv (wPtIv bIv) fun wb =>
  forceIv (polyEvalIv dPolyIv ⟨wa.hi, wa.hi⟩) fun da =>
  forceIv (polyEvalIv dPolyIv ⟨wb.lo, wb.lo⟩) fun db =>
  forceIv (polyEvalIv m1PolyIv ⟨wa.hi, wa.hi⟩) fun m1a =>
  forceIv (polyEvalIv m1PolyIv ⟨wb.lo, wb.lo⟩) fun m1b =>
  forceIv (polyEvalIv nDpPolyIv ⟨wb.lo, wb.lo⟩) fun nDpb =>
  forceIv (polyEvalIv nDppPolyIv ⟨wb.lo, wb.lo⟩) fun nDppb =>
  forceIv ((aIv.sqr.sub Iv.one).mul m1b |>.sub (db.mulInt 2)) fun psiNum =>
  forceIv (aIv.sub aIv.invPos) fun xmx =>
  forceIv ((xmx.sqr.mul (Iv.mk wb.lo wb.lo)).mul
    (((Iv.mk wb.lo wb.lo).mul nDppb).mul da |>.add ((m1b.mul nDpb).mulInt 2))) fun posPart =>
  forceIv (aIv.sqr.sub (Iv.ofInt 3)) fun a2m3 =>
  forceIv (if a2m3.lo < 0 then
    (Iv.mk a2m3.lo a2m3.lo).mul (Iv.mk db.hi db.hi) |>.mul (Iv.mk m1a.hi m1a.hi)
    else Iv.zero) fun negPart =>
  forceIv (posPart.add negPart) fun fppNum =>
  decide (0 < a.den) && decide (0 < b.den) &&
  decide (S_INT ≤ aIv.lo) && decide (aIv.hi ≤ 6 * S_INT) &&
  decide (0 ≤ bIv.lo) && decide (bIv.hi ≤ 6 * S_INT) &&
  decide (a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den) &&
  decide (0 ≤ wb.lo) && decide (0 < da.lo) && decide (0 < psiNum.lo) && decide (0 < fppNum.lo)

def checkPsiFppChain : List PosRat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => checkPsiFppBox a b && checkPsiFppChain (b :: rest)

lemma mod2a_psi_fpp_ok :
    psiKnots.head? = some ⟨x1Num, x1Den⟩ ∧
    psiKnots.getLast? = some ⟨7, 4⟩ ∧
    2 ≤ psiKnots.length ∧
    checkPsiFppChain psiKnots = true := by decide

private lemma checkPsiFppBox_sound {a b : PosRat} (hok : checkPsiFppBox a b = true)
    {x : ℝ} (hxa : posRatVal a ≤ x) (hxb : x ≤ posRatVal b) :
    0 < -(x * fHiDeriv x) - 2 * fHi x ∧ 0 < fHiDeriv2 x := by
  unfold checkPsiFppBox at hok
  simp only [forceIv_eq, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haD, hbD⟩, ha1⟩, ha6⟩, hb0⟩, hb6⟩, hab⟩, hwb0⟩, hda_pos⟩, hpsi_pos⟩, hfpp_pos⟩
  set aIv := posRatIv a
  set bIv := posRatIv b
  set wa := wPtIv aIv
  set wb := wPtIv bIv
  have ha_c : aIv.contains (posRatVal a) := posRatIv_contains a haD
  have hb_c : bIv.contains (posRatVal b) := posRatIv_contains b hbD
  have ha_ge1 : 1 ≤ posRatVal a := by
    have h1 : ivVal S_INT ≤ ivVal aIv.lo := ivVal_mono ha1
    have hS1 : ivVal S_INT = 1 := by
      unfold ivVal; have hEq : (S_INT : ℝ) = (S_NAT : ℝ) := rfl; rw [hEq, div_self S_REAL_pos.ne']
    linarith [ha_c.1]
  have hx_ge1 : 1 ≤ x := le_trans ha_ge1 hxa
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
  have hwa_c : wa.contains (wFn (posRatVal a)) :=
    wPtIv_contains ha_c (le_trans (by decide : (0 : Int) ≤ S_INT) ha1) ha6
  have hwb_c : wb.contains (wFn (posRatVal b)) := wPtIv_contains hb_c hb0 hb6
  have hwx_le : wFn x ≤ wFn (posRatVal a) := by
    rcases eq_or_lt_of_le hxa with rfl | hlt
    · exact le_rfl
    · exact (wFn_strictAntiOn ha_ge1 hx_ge1 hlt).le
  have hwx_ge : wFn (posRatVal b) ≤ wFn x := by
    rcases eq_or_lt_of_le hxb with rfl | hlt
    · exact le_rfl
    · exact (wFn_strictAntiOn hx_ge1 (le_trans hx_ge1 hxb) hlt).le
  have hwb_lo_nn : 0 ≤ ivVal wb.lo := div_nonneg (by exact_mod_cast hwb0) S_REAL_pos.le
  have hwb_le_wx : ivVal wb.lo ≤ wFn x := le_trans hwb_c.1 hwx_ge
  have hwx_le_wa : wFn x ≤ ivVal wa.hi := le_trans hwx_le hwa_c.2
  have hda_c : (polyEvalIv dPolyIv ⟨wa.hi, wa.hi⟩).contains (dVal (ivVal wa.hi)) :=
    polyEvalIv_contains (den := M6_ROW) dPolyZ (by decide) (⟨le_rfl, le_rfl⟩ : (Iv.mk wa.hi wa.hi).contains (ivVal wa.hi))
  have hdb_c : (polyEvalIv dPolyIv ⟨wb.lo, wb.lo⟩).contains (dVal (ivVal wb.lo)) :=
    polyEvalIv_contains (den := M6_ROW) dPolyZ (by decide) (⟨le_rfl, le_rfl⟩ : (Iv.mk wb.lo wb.lo).contains (ivVal wb.lo))
  have hm1a_c := polyEvalIv_contains (den := M6_ROW) m1PolyZ (by decide) (⟨le_rfl, le_rfl⟩ : (Iv.mk wa.hi wa.hi).contains (ivVal wa.hi))
  have hm1b_c := polyEvalIv_contains (den := M6_ROW) m1PolyZ (by decide) (⟨le_rfl, le_rfl⟩ : (Iv.mk wb.lo wb.lo).contains (ivVal wb.lo))
  have hnDpb_c := polyEvalIv_contains (den := M6_ROW) negDDerivZ (by decide) (⟨le_rfl, le_rfl⟩ : (Iv.mk wb.lo wb.lo).contains (ivVal wb.lo))
  have hnDppb_c := polyEvalIv_contains (den := M6_ROW) negDDeriv2Z (by decide) (⟨le_rfl, le_rfl⟩ : (Iv.mk wb.lo wb.lo).contains (ivVal wb.lo))
  have hD_lo : dVal (ivVal wa.hi) ≤ dVal (wFn x) := dVal_anti_nonneg (wFn_pos hx_pos).le hwx_le_wa
  have hD_hi : dVal (wFn x) ≤ dVal (ivVal wb.lo) := dVal_anti_nonneg hwb_lo_nn hwb_le_wx
  have hD_pos : 0 < dVal (wFn x) :=
    lt_of_lt_of_le (lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hda_pos) S_REAL_pos) hda_c.1) hD_lo
  have hM1_lo : m1Val (ivVal wb.lo) ≤ m1Val (wFn x) := m1Val_mono hwb_lo_nn hwb_le_wx
  have hM1_hi : m1Val (wFn x) ≤ m1Val (ivVal wa.hi) := m1Val_mono (wFn_pos hx_pos).le hwx_le_wa
  have hnDp_lo : -dDerivVal (ivVal wb.lo) ≤ -dDerivVal (wFn x) := neg_dDerivVal_mono hwb_lo_nn hwb_le_wx
  have hnDpp_lo : -dDeriv2Val (ivVal wb.lo) ≤ -dDeriv2Val (wFn x) := neg_dDeriv2Val_mono hwb_lo_nn hwb_le_wx
  -- Part 1: `psi > 0`
  have hpsi_eq : -(x * fHiDeriv x) - 2 * fHi x =
      wFn x / (dVal (wFn x)) ^ 2 * ((x ^ 2 - 1) * m1Val (wFn x) - 2 * dVal (wFn x)) := by
    unfold fHi fHiDeriv; rw [wDeriv_eq hx_pos.ne']; field_simp [hx_pos.ne', hD_pos.ne']; ring
  have hpsi_num_c := Iv.sub_contains
    (Iv.mul_contains (Iv.sub_contains (Iv.sqr_contains ha_c) Iv.one_contains) hm1b_c)
    (Iv.mulInt_contains hdb_c 2)
  have hpsi_num_pos : 0 < ((posRatVal a) ^ 2 - 1) * m1Val (ivVal wb.lo) - 2 * dVal (ivVal wb.lo) := by
    have h1 := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hpsi_pos) S_REAL_pos) hpsi_num_c.1
    rw [← m1Val_eq_poly] at h1
    change _ < ((posRatVal a) ^ 2 - 1) * m1Val (ivVal wb.lo) - dVal (ivVal wb.lo) * (2 : Int) at h1
    push_cast at h1; linarith
  have hpsi_x_pos : 0 < -(x * fHiDeriv x) - 2 * fHi x := by
    rw [hpsi_eq]
    have hx2_le : (posRatVal a) ^ 2 - 1 ≤ x ^ 2 - 1 := by nlinarith
    have hm1_nn : 0 ≤ m1Val (ivVal wb.lo) := le_trans zero_le_one (m1Val_ge_one hwb_lo_nn)
    have hnum_ge : ((posRatVal a) ^ 2 - 1) * m1Val (ivVal wb.lo) - 2 * dVal (ivVal wb.lo) ≤
        (x ^ 2 - 1) * m1Val (wFn x) - 2 * dVal (wFn x) := by
      have ha2 : 0 ≤ (posRatVal a) ^ 2 - 1 := by nlinarith
      nlinarith
    exact mul_pos (div_pos (wFn_pos hx_pos) (sq_pos_of_pos hD_pos)) (by linarith)
  -- Part 2: `F'' > 0`
  have hfpp_eq : fHiDeriv2 x = wFn x / (dVal (wFn x)) ^ 3 *
      ((x - 1 / x) ^ 2 * wFn x * (wFn x * (-dDeriv2Val (wFn x)) * dVal (wFn x) +
        2 * m1Val (wFn x) * (-dDerivVal (wFn x))) +
       (x ^ 2 - 3) * dVal (wFn x) * m1Val (wFn x)) := by
    unfold fHiDeriv2 m2Val wDeriv2; rw [wDeriv_eq hx_pos.ne']
    field_simp [hx_pos.ne', hD_pos.ne']; ring
  -- Direct containment for `posPart` and `negPart`:
  set da := polyEvalIv dPolyIv ⟨wa.hi, wa.hi⟩
  set db := polyEvalIv dPolyIv ⟨wb.lo, wb.lo⟩
  set m1a := polyEvalIv m1PolyIv ⟨wa.hi, wa.hi⟩
  set m1b := polyEvalIv m1PolyIv ⟨wb.lo, wb.lo⟩
  set nDpb := polyEvalIv nDpPolyIv ⟨wb.lo, wb.lo⟩
  set nDppb := polyEvalIv nDppPolyIv ⟨wb.lo, wb.lo⟩
  have hwb_pt : (Iv.mk wb.lo wb.lo).contains (ivVal wb.lo) := ⟨le_rfl, le_rfl⟩
  have hnDpb_c' : nDpb.contains (-dDerivVal (ivVal wb.lo)) := by
    have heq : evalPolyZ negDDerivZ (ivVal wb.lo) / (M6_ROW : ℝ) = -dDerivVal (ivVal wb.lo) := by
      unfold negDDerivZ dDerivVal; rw [evalPolyZ_scale]; push_cast; ring
    rwa [heq] at hnDpb_c
  have hnDppb_c' : nDppb.contains (-dDeriv2Val (ivVal wb.lo)) := by
    have heq : evalPolyZ negDDeriv2Z (ivVal wb.lo) / (M6_ROW : ℝ) = -dDeriv2Val (ivVal wb.lo) := by
      unfold negDDeriv2Z dDeriv2Val; rw [evalPolyZ_scale]; push_cast; ring
    rwa [heq] at hnDppb_c
  have hm1b_c' : m1b.contains (m1Val (ivVal wb.lo)) := by rw [m1Val_eq_poly]; exact hm1b_c
  have hm1a_c' : m1a.contains (m1Val (ivVal wa.hi)) := by rw [m1Val_eq_poly]; exact hm1a_c
  have ha_pos : 0 < aIv.lo := lt_of_lt_of_le (by decide : (0 : Int) < S_INT) ha1
  have hxmx_c := Iv.sqr_contains (Iv.sub_contains ha_c (Iv.invPos_contains ha_c ha_pos))
  have hpos_c := Iv.mul_contains (Iv.mul_contains hxmx_c hwb_pt)
    (Iv.add_contains (Iv.mul_contains (Iv.mul_contains hwb_pt hnDppb_c') hda_c)
      (Iv.mulInt_contains (Iv.mul_contains hm1b_c' hnDpb_c') 2))
  have hpos_ge :
      (posRatVal a - 1 / posRatVal a) ^ 2 * ivVal wb.lo *
        (ivVal wb.lo * (-dDeriv2Val (ivVal wb.lo)) * dVal (ivVal wa.hi) +
          m1Val (ivVal wb.lo) * (-dDerivVal (ivVal wb.lo)) * (2 : Int)) ≤
      (x - 1 / x) ^ 2 * wFn x *
        (wFn x * (-dDeriv2Val (wFn x)) * dVal (wFn x) +
          2 * m1Val (wFn x) * (-dDerivVal (wFn x))) := by
    have hxmx_le : posRatVal a - 1 / posRatVal a ≤ x - 1 / x := by
      have h1 : 1 / x ≤ 1 / posRatVal a := one_div_le_one_div_of_le (by linarith) hxa
      linarith
    have hxmx_nn : 0 ≤ posRatVal a - 1 / posRatVal a := by
      have : 1 / posRatVal a ≤ 1 := (div_le_one (by linarith)).mpr ha_ge1
      linarith
    have hsq_le : (posRatVal a - 1 / posRatVal a) ^ 2 ≤ (x - 1 / x) ^ 2 := by nlinarith
    have hda_nn : 0 ≤ dVal (ivVal wa.hi) :=
      le_trans (div_nonneg (Int.cast_pos.mpr hda_pos).le S_REAL_pos.le) hda_c.1
    have hnDpp_nn : 0 ≤ -dDeriv2Val (ivVal wb.lo) := neg_dDeriv2Val_nonneg hwb_lo_nn
    have hnDp_nn : 0 ≤ -dDerivVal (ivVal wb.lo) := neg_dDerivVal_nonneg hwb_lo_nn
    have hm1_nn : 0 ≤ m1Val (ivVal wb.lo) := le_trans zero_le_one (m1Val_ge_one hwb_lo_nn)
    have hinner1 : ivVal wb.lo * (-dDeriv2Val (ivVal wb.lo)) * dVal (ivVal wa.hi) ≤
        wFn x * (-dDeriv2Val (wFn x)) * dVal (wFn x) := by
      have h1 : ivVal wb.lo * (-dDeriv2Val (ivVal wb.lo)) ≤ wFn x * (-dDeriv2Val (wFn x)) :=
        mul_le_mul hwb_le_wx hnDpp_lo hnDpp_nn (wFn_pos hx_pos).le
      exact mul_le_mul h1 hD_lo hda_nn (mul_nonneg (wFn_pos hx_pos).le (le_trans hnDpp_nn hnDpp_lo))
    have hinner2 : m1Val (ivVal wb.lo) * (-dDerivVal (ivVal wb.lo)) * (2 : Int) ≤
        2 * m1Val (wFn x) * (-dDerivVal (wFn x)) := by
      push_cast
      have h1 : m1Val (ivVal wb.lo) * (-dDerivVal (ivVal wb.lo)) ≤ m1Val (wFn x) * (-dDerivVal (wFn x)) :=
        mul_le_mul hM1_lo hnDp_lo hnDp_nn (le_trans hm1_nn hM1_lo)
      linarith
    have hinner_nn : 0 ≤ ivVal wb.lo * (-dDeriv2Val (ivVal wb.lo)) * dVal (ivVal wa.hi) +
        m1Val (ivVal wb.lo) * (-dDerivVal (ivVal wb.lo)) * (2 : Int) := by
      push_cast; positivity
    have houter : (posRatVal a - 1 / posRatVal a) ^ 2 * ivVal wb.lo ≤ (x - 1 / x) ^ 2 * wFn x :=
      mul_le_mul hsq_le hwb_le_wx hwb_lo_nn (sq_nonneg _)
    exact mul_le_mul houter (add_le_add hinner1 hinner2) hinner_nn (mul_nonneg (sq_nonneg _) (wFn_pos hx_pos).le)
  have hneg_ge : ivVal (if (aIv.sqr.sub (Iv.ofInt 3)).lo < 0 then
        ((Iv.mk (aIv.sqr.sub (Iv.ofInt 3)).lo (aIv.sqr.sub (Iv.ofInt 3)).lo).mul
          (Iv.mk db.hi db.hi) |>.mul (Iv.mk m1a.hi m1a.hi)).lo else 0) ≤
      (x ^ 2 - 3) * dVal (wFn x) * m1Val (wFn x) := by
    have ha2m3_c := Iv.sub_contains (Iv.sqr_contains ha_c) (Iv.ofInt_contains 3)
    have h1 : ivVal (aIv.sqr.sub (Iv.ofInt 3)).lo ≤ x ^ 2 - 3 := by
      have : (posRatVal a) ^ 2 - 3 ≤ x ^ 2 - 3 := by nlinarith
      have hlo := ha2m3_c.1
      push_cast at hlo
      linarith
    split_ifs with hlt
    · have hneg_c := Iv.mul_contains (Iv.mul_contains
          (⟨le_rfl, le_rfl⟩ : (Iv.mk (aIv.sqr.sub (Iv.ofInt 3)).lo (aIv.sqr.sub (Iv.ofInt 3)).lo).contains _)
          (⟨le_rfl, le_rfl⟩ : (Iv.mk db.hi db.hi).contains (ivVal db.hi)))
        (⟨le_rfl, le_rfl⟩ : (Iv.mk m1a.hi m1a.hi).contains (ivVal m1a.hi))
      have hneg_lo : ivVal (aIv.sqr.sub (Iv.ofInt 3)).lo < 0 :=
        div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hlt) S_REAL_pos
      have hdm_le : dVal (wFn x) * m1Val (wFn x) ≤ ivVal db.hi * ivVal m1a.hi :=
        mul_le_mul (le_trans hD_hi hdb_c.2) (le_trans hM1_hi hm1a_c'.2)
          (le_trans zero_le_one (m1Val_ge_one (wFn_pos hx_pos).le))
          (le_trans hD_pos.le (le_trans hD_hi hdb_c.2))
      have hstep : ivVal (aIv.sqr.sub (Iv.ofInt 3)).lo * ivVal db.hi * ivVal m1a.hi ≤
          (x ^ 2 - 3) * dVal (wFn x) * m1Val (wFn x) := by
        have hdm_nn : 0 ≤ dVal (wFn x) * m1Val (wFn x) :=
          mul_nonneg hD_pos.le (le_trans zero_le_one (m1Val_ge_one (wFn_pos hx_pos).le))
        calc ivVal (aIv.sqr.sub (Iv.ofInt 3)).lo * ivVal db.hi * ivVal m1a.hi
            = ivVal (aIv.sqr.sub (Iv.ofInt 3)).lo * (ivVal db.hi * ivVal m1a.hi) := by ring
          _ ≤ ivVal (aIv.sqr.sub (Iv.ofInt 3)).lo * (dVal (wFn x) * m1Val (wFn x)) :=
              mul_le_mul_of_nonpos_left hdm_le hneg_lo.le
          _ ≤ (x ^ 2 - 3) * (dVal (wFn x) * m1Val (wFn x)) :=
              mul_le_mul_of_nonneg_right h1 hdm_nn
          _ = (x ^ 2 - 3) * dVal (wFn x) * m1Val (wFn x) := by ring
      exact le_trans hneg_c.1 hstep
    · have hge0 : 0 ≤ ivVal (aIv.sqr.sub (Iv.ofInt 3)).lo :=
        div_nonneg (by have : 0 ≤ (aIv.sqr.sub (Iv.ofInt 3)).lo := le_of_not_gt hlt; exact_mod_cast this) S_REAL_pos.le
      simp only [ivVal, Int.cast_zero, zero_div]
      have hx2m3 : 0 ≤ x ^ 2 - 3 := le_trans hge0 h1
      have hm1_nn : 0 ≤ m1Val (wFn x) := le_trans zero_le_one (m1Val_ge_one (wFn_pos hx_pos).le)
      exact mul_nonneg (mul_nonneg hx2m3 hD_pos.le) hm1_nn
  have hfpp_x_pos : 0 < fHiDeriv2 x := by
    rw [hfpp_eq]
    have hsum_pos : 0 < (x - 1 / x) ^ 2 * wFn x *
        (wFn x * (-dDeriv2Val (wFn x)) * dVal (wFn x) + 2 * m1Val (wFn x) * (-dDerivVal (wFn x))) +
        (x ^ 2 - 3) * dVal (wFn x) * m1Val (wFn x) := by
      simp only [Iv.add, apply_ite Iv.lo, Iv.zero] at hfpp_pos
      have htot : 0 < ivVal (((aIv.sub aIv.invPos).sqr.mul (Iv.mk wb.lo wb.lo) |>.mul
          (((Iv.mk wb.lo wb.lo).mul nDppb).mul da |>.add ((m1b.mul nDpb).mulInt 2))).lo +
          (if (aIv.sqr.sub (Iv.ofInt 3)).lo < 0 then
            ((Iv.mk (aIv.sqr.sub (Iv.ofInt 3)).lo (aIv.sqr.sub (Iv.ofInt 3)).lo).mul
              (Iv.mk db.hi db.hi) |>.mul (Iv.mk m1a.hi m1a.hi)).lo else 0)) :=
        div_pos (Int.cast_pos.mpr hfpp_pos) S_REAL_pos
      have hadd : ivVal (((aIv.sub aIv.invPos).sqr.mul (Iv.mk wb.lo wb.lo) |>.mul
          (((Iv.mk wb.lo wb.lo).mul nDppb).mul da |>.add ((m1b.mul nDpb).mulInt 2))).lo +
          (if (aIv.sqr.sub (Iv.ofInt 3)).lo < 0 then
            ((Iv.mk (aIv.sqr.sub (Iv.ofInt 3)).lo (aIv.sqr.sub (Iv.ofInt 3)).lo).mul
              (Iv.mk db.hi db.hi) |>.mul (Iv.mk m1a.hi m1a.hi)).lo else 0)) =
          ivVal (((aIv.sub aIv.invPos).sqr.mul (Iv.mk wb.lo wb.lo) |>.mul
            (((Iv.mk wb.lo wb.lo).mul nDppb).mul da |>.add ((m1b.mul nDpb).mulInt 2))).lo) +
          ivVal (if (aIv.sqr.sub (Iv.ofInt 3)).lo < 0 then
            ((Iv.mk (aIv.sqr.sub (Iv.ofInt 3)).lo (aIv.sqr.sub (Iv.ofInt 3)).lo).mul
              (Iv.mk db.hi db.hi) |>.mul (Iv.mk m1a.hi m1a.hi)).lo else 0) := by
        unfold ivVal; push_cast; ring
      rw [hadd] at htot
      linarith [hpos_c.1, hpos_ge, hneg_ge]
    exact mul_pos (div_pos (wFn_pos hx_pos) (pow_pos hD_pos 3)) hsum_pos
  exact ⟨hpsi_x_pos, hfpp_x_pos⟩

private lemma checkPsiFppChain_sound : ∀ (ks : List PosRat) (a b : PosRat),
    ks.head? = some a → ks.getLast? = some b → 2 ≤ ks.length → checkPsiFppChain ks = true →
    ∀ x : ℝ, posRatVal a ≤ x → x ≤ posRatVal b →
      0 < -(x * fHiDeriv x) - 2 * fHi x ∧ 0 < fHiDeriv2 x := by
  intro ks
  induction ks with
  | nil => intro _ _ _ _ hlen; simp at hlen
  | cons p rest ih =>
    cases rest with
    | nil => intro _ _ _ _ hlen; simp at hlen
    | cons q qs =>
      intro a b ha hb _ hch x hxa hxb
      simp only [List.head?_cons, Option.some.injEq] at ha
      subst ha
      simp only [checkPsiFppChain, Bool.and_eq_true] at hch
      by_cases hxq : x ≤ posRatVal q
      · exact checkPsiFppBox_sound hch.1 hxa hxq
      · have hq_last : (q :: qs).getLast? = some b := by
          simpa [List.getLast?_cons] using hb
        cases qs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hq_last
          subst hq_last; linarith
        | cons r rs =>
          exact ih q b rfl hq_last (by simp) hch.2 x (le_of_not_ge hxq) hxb

/-- Combined Module 2a + tail: for ALL `x ≥ x₁`, `F_hi > 0`, `F_hi' < 0`, `F_hi'' > 0`, `ψ > 0`. -/
lemma fHi_basic_props {x : ℝ} (hx : x1Val ≤ x) :
    0 < fHi x ∧ fHiDeriv x < 0 ∧ 0 < fHiDeriv2 x ∧ 0 < -(x * fHiDeriv x) - 2 * fHi x := by
  have hx_gt1 : 1 < x := lt_of_lt_of_le x1Val_gt_one hx
  have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
  have hD : 0 < dVal (wFn x) := dVal_pos_ge_x1 hx
  have hw : 0 < wFn x := wFn_pos hx_pos
  have hf_pos : 0 < fHi x := div_pos hw hD
  have hfp_neg : fHiDeriv x < 0 := by
    unfold fHiDeriv
    rw [wDeriv_eq hx_pos.ne']
    have hm1 : 0 < m1Val (wFn x) := lt_of_lt_of_le zero_lt_one (m1Val_ge_one hw.le)
    have h1x : 1 / x - x < 0 := by
      have : 1 / x < 1 := (div_lt_one hx_pos).mpr hx_gt1
      linarith
    exact mul_neg_of_pos_of_neg (div_pos hm1 (sq_pos_of_pos hD)) (mul_neg_of_neg_of_pos h1x hw)
  by_cases hx74 : x ≤ (7 : ℝ) / 4
  · have h1 : posRatVal ⟨x1Num, x1Den⟩ ≤ x := hx
    have h2 : x ≤ posRatVal ⟨7, 4⟩ := by unfold posRatVal; norm_num at hx74 ⊢; linarith
    have hpair := checkPsiFppChain_sound psiKnots ⟨x1Num, x1Den⟩ ⟨7, 4⟩
      mod2a_psi_fpp_ok.1 mod2a_psi_fpp_ok.2.1 mod2a_psi_fpp_ok.2.2.1 mod2a_psi_fpp_ok.2.2.2 x h1 h2
    exact ⟨hf_pos, hfp_neg, hpair.2, hpair.1⟩
  · have hxgt : (7 : ℝ) / 4 < x := lt_of_not_ge hx74
    have hx2_gt3 : 3 < x ^ 2 := by nlinarith
    have hm1 : 1 ≤ m1Val (wFn x) := m1Val_ge_one hw.le
    have hd1 : dVal (wFn x) ≤ 1 := dVal_le_one hw.le
    have hpsi : 0 < -(x * fHiDeriv x) - 2 * fHi x := by
      have heq : -(x * fHiDeriv x) - 2 * fHi x =
          wFn x / (dVal (wFn x)) ^ 2 * ((x ^ 2 - 1) * m1Val (wFn x) - 2 * dVal (wFn x)) := by
        unfold fHi fHiDeriv; rw [wDeriv_eq hx_pos.ne']; field_simp [hx_pos.ne', hD.ne']; ring
      rw [heq]
      exact mul_pos (div_pos hw (sq_pos_of_pos hD)) (by nlinarith)
    have hfpp : 0 < fHiDeriv2 x := by
      unfold fHiDeriv2 m2Val wDeriv2
      have hm2_nn : 0 ≤ -wFn x * dDeriv2Val (wFn x) * dVal (wFn x) -
          2 * m1Val (wFn x) * dDerivVal (wFn x) := by
        have h1 : 0 ≤ -dDeriv2Val (wFn x) := neg_dDeriv2Val_nonneg hw.le
        have h2 : 0 ≤ -dDerivVal (wFn x) := neg_dDerivVal_nonneg hw.le
        have hterm1 : 0 ≤ wFn x * (-dDeriv2Val (wFn x)) * dVal (wFn x) := by positivity
        have hterm2 : 0 ≤ 2 * m1Val (wFn x) * (-dDerivVal (wFn x)) := by positivity
        linarith
      have htermA : 0 ≤ (-wFn x * dDeriv2Val (wFn x) * dVal (wFn x) -
          2 * m1Val (wFn x) * dDerivVal (wFn x)) / (dVal (wFn x)) ^ 3 * (wDeriv x) ^ 2 :=
        mul_nonneg (div_nonneg hm2_nn (pow_pos hD 3).le) (sq_nonneg _)
      have htermB : 0 < m1Val (wFn x) / (dVal (wFn x)) ^ 2 * ((x ^ 2 - 3) * wFn x) :=
        mul_pos (div_pos (by linarith) (sq_pos_of_pos hD)) (mul_pos (by linarith) hw)
      linarith
    exact ⟨hf_pos, hfp_neg, hfpp, hpsi⟩

end C10c
