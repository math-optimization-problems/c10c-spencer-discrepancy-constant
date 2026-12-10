module

public import Spencer.RowPotentialDef
public import Spencer.CertData

/-!
# Spencer.RowPotentialBounds

Modules 4 and 2a of the `C_{10c}` certificate:
- Certified 52-bit interval evaluation of `w(x) = A x exp(-x² / 2)` and `F_hi(x) = w(x) / D(w(x))`.
- Exact sign-monotonicity of `D`, `-D'`, `-D''`, `M₁` on `w ≥ 0`.
- Module 4 (`(0, x₁]`): point check at `x₁` certifying `D(w(x₁)) > 0`, `F_hi(x₁) ≥ 1`,
  `F_hi'(x₁) < 0`, `F_hi''(x₁) > 0`, `ψ(x₁) > 0`, and positive quadratic discriminant
  `4 k₀ k₂ > k₁²`, yielding `F_lo ≥ 1`, `F_lo' < 0`, `F_lo'' > 0`, `ψ_lo > 0`, and blow-up.
- Module 2a (`[x₁, ∞)`): 19 monotone boxes on `[x₁, 7/4]` plus elementary algebra on `[7/4, ∞)`
  certifying `D > 0`, `F_hi' < 0`, `F_hi'' > 0`, and `ψ > 0` for all `x ≥ x₁`.
-/

@[expose] public section

namespace C10c

noncomputable def posRatVal (q : PosRat) : ℝ := (q.num : ℝ) / (q.den : ℝ)

def posRatIv (q : PosRat) : Iv := Iv.ofRat q.num q.den

lemma posRatIv_contains (q : PosRat) (hq : 0 < q.den) :
    (posRatIv q).contains (posRatVal q) :=
  Iv.ofRat_contains q.num hq

/-- Precomputed 52-bit interval polynomials for `D`, `-D'`, `-D''`, and `M₁`. -/
def dPolyIv : List Iv := scalePolyIv dPolyZ M6_ROW
def nDpPolyIv : List Iv := scalePolyIv negDDerivZ M6_ROW
def nDppPolyIv : List Iv := scalePolyIv negDDeriv2Z M6_ROW
def m1PolyIv : List Iv := scalePolyIv m1PolyZ M6_ROW

/-- Point interval enclosure of `w(x) = A x exp(-x² / 2)`. -/
def wPtIv (x : Iv) : Iv :=
  forceIv x fun x =>
    ((Iv.ofRat fANum fADen).mul x).mul (expNegIv (x.sqr.divPosNat 2))

/-- Interval enclosure of `F_hi(x) = w(x) / D(w(x))` at a point `x`. -/
def fHiPtIv (x : Iv) : Iv :=
  forceIv (wPtIv x) fun w =>
    forceIv (polyEvalIv dPolyIv w) fun d =>
      w.mul d.invPos

lemma wPtIv_contains {xIv : Iv} {x : ℝ} (hx : xIv.contains x)
    (hlo : 0 ≤ xIv.lo) (hhi : xIv.hi ≤ 6 * S_INT) :
    (wPtIv xIv).contains (wFn x) := by
  have hsq : xIv.sqr.contains (x ^ 2) := Iv.sqr_contains hx
  have hhalf : (xIv.sqr.divPosNat 2).contains (x ^ 2 / 2) := Iv.divPosNat_contains hsq (by decide)
  have hsq_lo : 0 ≤ xIv.sqr.lo := by
    unfold Iv.sqr; simp only [forceIv_eq, hlo, ↓reduceIte]
    exact floorDivNat_nonneg (mul_nonneg hlo hlo) S_NAT
  have hhalf_lo : 0 ≤ (xIv.sqr.divPosNat 2).lo := floorDivNat_nonneg hsq_lo 2
  have hhalf_hi : (xIv.sqr.divPosNat 2).hi ≤ 32 * S_INT := by
    have hsq_hi : xIv.sqr.hi ≤ 36 * S_INT := by
      unfold Iv.sqr; simp only [forceIv_eq, hlo, ↓reduceIte]
      have hle : xIv.hi * xIv.hi ≤ (6 * S_INT) * (6 * S_INT) :=
        mul_le_mul hhi hhi (le_trans hlo (iv_lo_le_hi_of_contains hx)) (by decide)
      exact ceilDivNat_le_of_le_mul S_NAT_pos (by change xIv.hi * xIv.hi ≤ 36 * S_INT * S_INT; linarith)
    unfold Iv.divPosNat
    have hSp : (0 : Int) < S_INT := by decide
    exact ceilDivNat_le_of_le_mul (by decide) (by change xIv.sqr.hi ≤ 32 * S_INT * 2; linarith)
  have hexp : (expNegIv (xIv.sqr.divPosNat 2)).contains (Real.exp (-(x ^ 2 / 2))) :=
    expNegIv_contains hhalf hhalf_lo hhalf_hi
  have hneg : -(x ^ 2) / 2 = -(x ^ 2 / 2) := by ring
  unfold wPtIv wFn fAVal; simp only [forceIv_eq]
  rw [hneg]
  exact Iv.mul_contains (Iv.mul_contains (Iv.ofRat_contains fANum (by decide)) hx) hexp

/-! ### Exact Sign-Monotonicity of `D`, `-D'`, `-D''`, and `M₁` for `w ≥ 0` -/

lemma evalPolyZ_mono_of_nonneg (p : List Int) (hnn : p.all (fun c => decide (0 ≤ c)) = true)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    evalPolyZ p u ≤ evalPolyZ p v := by
  induction p with
  | nil => simp [evalPolyZ]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hnn
    have hcs_nn : 0 ≤ evalPolyZ cs u := by
      have h0 : evalPolyZ cs 0 ≤ evalPolyZ cs u := by
        clear ih
        induction cs with
        | nil => simp [evalPolyZ]
        | cons a as iha =>
          simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hnn
          simp only [evalPolyZ, zero_mul, add_zero]
          have ha : 0 ≤ evalPolyZ as u := by
            have := iha ⟨hnn.1, hnn.2.2⟩
            have ha0 : (0 : ℝ) ≤ evalPolyZ as 0 := by
              cases as with
              | nil => simp [evalPolyZ]
              | cons b bs =>
                simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hnn
                simp only [evalPolyZ, zero_mul, add_zero]
                exact_mod_cast hnn.2.2.1
            linarith
          nlinarith [mul_nonneg hu ha]
      have hcs0 : 0 ≤ evalPolyZ cs 0 := by
        cases cs with
        | nil => simp [evalPolyZ]
        | cons a as =>
          simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hnn
          simp only [evalPolyZ, zero_mul, add_zero]
          exact_mod_cast hnn.2.1
      linarith
    have hrec := ih hnn.2
    simp only [evalPolyZ]
    have hv : 0 ≤ v := le_trans hu huv
    nlinarith

lemma evalPolyZ_nonneg_of_all_nonneg (p : List Int) (hnn : p.all (fun c => decide (0 ≤ c)) = true)
    {w : ℝ} (hw : 0 ≤ w) : 0 ≤ evalPolyZ p w := by
  induction p with
  | nil => simp [evalPolyZ]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hnn
    simp only [evalPolyZ]
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hnn.1
    exact add_nonneg hc (mul_nonneg hw (ih hnn.2))

private lemma dTail_nonpos : (dPolyZ.drop 1).all (fun c => decide (c ≤ 0)) = true := by decide
private lemma negDDeriv_nonneg : negDDerivZ.all (fun c => decide (0 ≤ c)) = true := by decide
private lemma negDDeriv2_nonneg : negDDeriv2Z.all (fun c => decide (0 ≤ c)) = true := by decide
private lemma m1Poly_nonneg : m1PolyZ.all (fun c => decide (0 ≤ c)) = true := by decide

lemma dVal_anti_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : dVal v ≤ dVal u := by
  have hneg : (polyScaleZ (-1) (dPolyZ.drop 1)).all (fun c => decide (0 ≤ c)) = true := by decide
  have hmono := evalPolyZ_mono_of_nonneg (polyScaleZ (-1) (dPolyZ.drop 1)) hneg hu huv
  rw [evalPolyZ_scale, evalPolyZ_scale] at hmono
  have hd : ∀ w, evalPolyZ dPolyZ w = (M6_ROW : ℝ) + w * evalPolyZ (dPolyZ.drop 1) w := by
    intro w; simp [dPolyZ, evalPolyZ, M6_ROW]
  have hnn : 0 ≤ evalPolyZ (polyScaleZ (-1) (dPolyZ.drop 1)) u :=
    evalPolyZ_nonneg_of_all_nonneg _ hneg hu
  rw [evalPolyZ_scale] at hnn
  unfold dVal; rw [hd u, hd v]
  have hM : (0 : ℝ) < (M6_ROW : ℝ) := by unfold M6_ROW; norm_num
  apply div_le_div_of_nonneg_right _ hM.le
  push_cast at hmono hnn
  nlinarith

lemma dVal_le_one {w : ℝ} (hw : 0 ≤ w) : dVal w ≤ 1 := by
  have h0 : dVal 0 = 1 := by unfold dVal dPolyZ evalPolyZ M6_ROW; norm_num
  linarith [dVal_anti_nonneg le_rfl hw]

lemma m1Val_ge_one {w : ℝ} (hw : 0 ≤ w) : 1 ≤ m1Val w := by
  have h0 : m1Val 0 = 1 := by
    rw [m1Val_eq_poly]; unfold m1PolyZ dPolyZ dDerivZ polyDerivZ polyDerivAux polySubZ
      polyAddZ polyScaleZ evalPolyZ M6_ROW; norm_num
  have hmono := evalPolyZ_mono_of_nonneg m1PolyZ m1Poly_nonneg le_rfl hw
  rw [m1Val_eq_poly]
  have hM : (0 : ℝ) < (M6_ROW : ℝ) := by unfold M6_ROW; norm_num
  have h0' : evalPolyZ m1PolyZ 0 / (M6_ROW : ℝ) = 1 := by rw [← m1Val_eq_poly]; exact h0
  rw [← h0']
  exact div_le_div_of_nonneg_right hmono hM.le

lemma neg_dDerivVal_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ -dDerivVal w := by
  have h := evalPolyZ_nonneg_of_all_nonneg negDDerivZ negDDeriv_nonneg hw
  unfold negDDerivZ at h; rw [evalPolyZ_scale] at h; push_cast at h
  unfold dDerivVal
  have hM : (0 : ℝ) < (M6_ROW : ℝ) := by unfold M6_ROW; norm_num
  rw [← neg_div]; exact div_nonneg (by linarith) hM.le

lemma neg_dDeriv2Val_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ -dDeriv2Val w := by
  have h := evalPolyZ_nonneg_of_all_nonneg negDDeriv2Z negDDeriv2_nonneg hw
  unfold negDDeriv2Z at h; rw [evalPolyZ_scale] at h; push_cast at h
  unfold dDeriv2Val
  have hM : (0 : ℝ) < (M6_ROW : ℝ) := by unfold M6_ROW; norm_num
  rw [← neg_div]; exact div_nonneg (by linarith) hM.le

lemma neg_dDerivVal_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    -dDerivVal u ≤ -dDerivVal v := by
  have h := evalPolyZ_mono_of_nonneg negDDerivZ negDDeriv_nonneg hu huv
  unfold negDDerivZ at h; rw [evalPolyZ_scale, evalPolyZ_scale] at h; push_cast at h
  unfold dDerivVal
  have hM : (0 : ℝ) < (M6_ROW : ℝ) := by unfold M6_ROW; norm_num
  rw [← neg_div, ← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hM.le

lemma neg_dDeriv2Val_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    -dDeriv2Val u ≤ -dDeriv2Val v := by
  have h := evalPolyZ_mono_of_nonneg negDDeriv2Z negDDeriv2_nonneg hu huv
  unfold negDDeriv2Z at h; rw [evalPolyZ_scale, evalPolyZ_scale] at h; push_cast at h
  unfold dDeriv2Val
  have hM : (0 : ℝ) < (M6_ROW : ℝ) := by unfold M6_ROW; norm_num
  rw [← neg_div, ← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hM.le

lemma m1Val_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : m1Val u ≤ m1Val v := by
  have h := evalPolyZ_mono_of_nonneg m1PolyZ m1Poly_nonneg hu huv
  rw [m1Val_eq_poly, m1Val_eq_poly]
  exact div_le_div_of_nonneg_right h (by unfold M6_ROW; norm_num)

/-! ### Module 4: Exact `C²` Cubic Inverse-Gluing Check at `x₁` -/

def mod4CheckBool : Bool :=
  forceIv (Iv.ofRat x1Num x1Den) fun x1Iv =>
  forceIv (wPtIv x1Iv) fun w1 =>
  forceIv (polyEvalIv dPolyIv w1) fun d1 =>
  forceIv (polyEvalIv nDpPolyIv w1) fun nDp1 =>
  forceIv (polyEvalIv nDppPolyIv w1) fun nDpp1 =>
  forceIv (d1.add (w1.mul nDp1)) fun m1 =>
  forceIv (w1.mul d1.invPos) fun f1 =>
  forceIv ((x1Iv.invPos.sub x1Iv).mul w1) fun wp1 =>
  forceIv ((x1Iv.sqr.sub (Iv.ofInt 3)).mul w1) fun wpp1 =>
  forceIv (m1.mul d1.sqr.invPos) fun fw1 =>
  forceIv (d1.sqr.mul d1) fun d3 =>
  forceIv (((w1.mul nDpp1).mul d1 |>.add ((m1.mul nDp1).mulInt 2)).mul d3.invPos) fun fww1 =>
  forceIv (fw1.mul wp1) fun fp1 =>
  forceIv ((fww1.mul wp1.sqr).add (fw1.mul wpp1)) fun fpp1 =>
  forceIv f1 fun b0 =>
  forceIv fp1.neg fun b1 =>
  forceIv (fpp1.divPosNat 2) fun b2 =>
  forceIv ((b1.mul x1Iv).sub (b0.mulInt 2)) fun k0 =>
  forceIv (((b0.mulInt 4).neg.sub (b1.mul x1Iv)).add ((b2.mul x1Iv.sqr).mulInt 2)) fun k1 =>
  forceIv ((((b0.mulInt 2).neg.sub ((b1.mul x1Iv).mulInt 2)).sub
    ((b2.mul x1Iv.sqr).mulInt 2)).add ((Iv.ofInt g3Num).mulInt 3)) fun k2 =>
  forceIv (((Iv.mk k0.lo k0.lo).mul (Iv.mk k2.lo k2.lo)).mulInt 4 |>.sub k1.sqr) fun disc =>
  decide (0 < d1.lo) && decide (0 < d1.sqr.lo) && decide (0 < d3.lo) &&
  decide (S_INT ≤ f1.lo) && decide (fp1.hi < 0) && decide (0 < fpp1.lo) &&
  decide (0 < k0.lo) && decide (0 < k2.lo) && decide (0 < disc.lo)

lemma mod4_x1_ok : mod4CheckBool = true := by decide

lemma dVal_pos_ge_x1 {x : ℝ} (hx : x1Val ≤ x) : 0 < dVal (wFn x) := by
  have hx1_iv : (Iv.ofRat x1Num x1Den).contains x1Val := Iv.ofRat_contains x1Num (by decide)
  have hw1 : (wPtIv (Iv.ofRat x1Num x1Den)).contains (wFn x1Val) :=
    wPtIv_contains hx1_iv (by decide) (by decide)
  have hd1 : (polyEvalIv dPolyIv (wPtIv (Iv.ofRat x1Num x1Den))).contains (dVal (wFn x1Val)) :=
    polyEvalIv_contains dPolyZ (by decide) hw1
  have hcheck := mod4_x1_ok
  unfold mod4CheckBool at hcheck
  simp only [forceIv_eq, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  have hd1_pos : 0 < dVal (wFn x1Val) :=
    lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hcheck.1.1.1.1.1.1.1.1) S_REAL_pos) hd1.1
  have hw_le : wFn x ≤ wFn x1Val := by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact le_rfl
    · exact (wFn_strictAntiOn x1Val_gt_one.le (le_trans x1Val_gt_one.le hx) hlt).le
  have hwx_pos : 0 ≤ wFn x := (wFn_pos (lt_of_lt_of_le x1Val_pos hx)).le
  exact lt_of_lt_of_le hd1_pos (dVal_anti_nonneg hwx_pos hw_le)

lemma mod4_x1_props :
    1 ≤ b0Val ∧ 0 < b1Val ∧ 0 < b2Val ∧
    let k0 := b1Val * x1Val - 2 * b0Val
    let k1 := -4 * b0Val - b1Val * x1Val + 2 * b2Val * x1Val ^ 2
    let k2 := -2 * b0Val - 2 * b1Val * x1Val - 2 * b2Val * x1Val ^ 2 + 3 * g3Val
    0 < k0 ∧ 0 < k2 ∧ k1 ^ 2 < 4 * k0 * k2 := by
  have hcheck := mod4_x1_ok
  unfold mod4CheckBool at hcheck
  simp only [forceIv_eq, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  set x1Iv := Iv.ofRat x1Num x1Den
  set w1 := wPtIv x1Iv
  set d1 := polyEvalIv dPolyIv w1
  set nDp1 := polyEvalIv nDpPolyIv w1
  set nDpp1 := polyEvalIv nDppPolyIv w1
  set m1 := d1.add (w1.mul nDp1)
  set f1 := w1.mul d1.invPos
  set wp1 := (x1Iv.invPos.sub x1Iv).mul w1
  set wpp1 := (x1Iv.sqr.sub (Iv.ofInt 3)).mul w1
  set fw1 := m1.mul d1.sqr.invPos
  set d3 := d1.sqr.mul d1
  set fww1 := ((w1.mul nDpp1).mul d1 |>.add ((m1.mul nDp1).mulInt 2)).mul d3.invPos
  set fp1 := fw1.mul wp1
  set fpp1 := (fww1.mul wp1.sqr).add (fw1.mul wpp1)
  set b0Iv := f1
  set b1Iv := fp1.neg
  set b2Iv := fpp1.divPosNat 2
  set k0Iv := (b1Iv.mul x1Iv).sub (b0Iv.mulInt 2)
  set k1Iv := ((b0Iv.mulInt 4).neg.sub (b1Iv.mul x1Iv)).add ((b2Iv.mul x1Iv.sqr).mulInt 2)
  set k2Iv := (((b0Iv.mulInt 2).neg.sub ((b1Iv.mul x1Iv).mulInt 2)).sub
    ((b2Iv.mul x1Iv.sqr).mulInt 2)).add ((Iv.ofInt g3Num).mulInt 3)
  have hx1_c : x1Iv.contains x1Val := Iv.ofRat_contains x1Num (by decide)
  have hw1_c : w1.contains (wFn x1Val) := wPtIv_contains hx1_c (by decide) (by decide)
  have hd1_c : d1.contains (dVal (wFn x1Val)) := polyEvalIv_contains dPolyZ (by decide) hw1_c
  have hnDp_c : nDp1.contains (-dDerivVal (wFn x1Val)) := by
    have h : nDp1.contains (evalPolyZ negDDerivZ (wFn x1Val) / (M6_ROW : ℝ)) :=
      polyEvalIv_contains (den := M6_ROW) negDDerivZ (by decide) hw1_c
    have heq : evalPolyZ negDDerivZ (wFn x1Val) / (M6_ROW : ℝ) = -dDerivVal (wFn x1Val) := by
      unfold negDDerivZ dDerivVal; rw [evalPolyZ_scale]; push_cast; ring
    rwa [heq] at h
  have hnDpp_c : nDpp1.contains (-dDeriv2Val (wFn x1Val)) := by
    have h : nDpp1.contains (evalPolyZ negDDeriv2Z (wFn x1Val) / (M6_ROW : ℝ)) :=
      polyEvalIv_contains (den := M6_ROW) negDDeriv2Z (by decide) hw1_c
    have heq : evalPolyZ negDDeriv2Z (wFn x1Val) / (M6_ROW : ℝ) = -dDeriv2Val (wFn x1Val) := by
      unfold negDDeriv2Z dDeriv2Val; rw [evalPolyZ_scale]; push_cast; ring
    rwa [heq] at h
  have hm1_c : m1.contains (m1Val (wFn x1Val)) := by
    convert Iv.add_contains hd1_c (Iv.mul_contains hw1_c hnDp_c) using 1
    unfold m1Val; ring
  have hf1_c : f1.contains b0Val := by
    convert Iv.mul_contains hw1_c (Iv.invPos_contains hd1_c hcheck.1.1.1.1.1.1.1.1) using 1
    unfold b0Val fHi; ring
  have hwp1_c : wp1.contains (wDeriv x1Val) := by
    rw [wDeriv_eq x1Val_pos.ne']
    exact Iv.mul_contains (Iv.sub_contains (Iv.invPos_contains hx1_c (by decide)) hx1_c) hw1_c
  have hwpp1_c : wpp1.contains (wDeriv2 x1Val) :=
    Iv.mul_contains (Iv.sub_contains (Iv.sqr_contains hx1_c) (Iv.ofInt_contains 3)) hw1_c
  have hfw1_c : fw1.contains (m1Val (wFn x1Val) / (dVal (wFn x1Val)) ^ 2) := by
    convert Iv.mul_contains hm1_c (Iv.invPos_contains (Iv.sqr_contains hd1_c) hcheck.1.1.1.1.1.1.1.2) using 1
    ring
  have hd3_c : d3.contains ((dVal (wFn x1Val)) ^ 3) := by
    convert Iv.mul_contains (Iv.sqr_contains hd1_c) hd1_c using 1; ring
  have hfww1_c : fww1.contains (m2Val (wFn x1Val) / (dVal (wFn x1Val)) ^ 3) := by
    have hnum := Iv.add_contains
      (Iv.mul_contains (Iv.mul_contains hw1_c hnDpp_c) hd1_c)
      (Iv.mulInt_contains (Iv.mul_contains hm1_c hnDp_c) 2)
    convert Iv.mul_contains hnum (Iv.invPos_contains hd3_c hcheck.1.1.1.1.1.1.2) using 1
    unfold m2Val; push_cast; ring
  have hfp1_c : fp1.contains (fHiDeriv x1Val) := Iv.mul_contains hfw1_c hwp1_c
  have hfpp1_c : fpp1.contains (fHiDeriv2 x1Val) :=
    Iv.add_contains (Iv.mul_contains hfww1_c (Iv.sqr_contains hwp1_c)) (Iv.mul_contains hfw1_c hwpp1_c)
  have hb1_c : b1Iv.contains b1Val := Iv.neg_contains hfp1_c
  have hb2_c : b2Iv.contains b2Val := Iv.divPosNat_contains hfpp1_c (by decide)
  have hk0_c : k0Iv.contains (b1Val * x1Val - 2 * b0Val) := by
    convert Iv.sub_contains (Iv.mul_contains hb1_c hx1_c) (Iv.mulInt_contains hf1_c 2) using 1
    push_cast; ring
  have hk1_c : k1Iv.contains (-4 * b0Val - b1Val * x1Val + 2 * b2Val * x1Val ^ 2) := by
    convert Iv.add_contains
      (Iv.sub_contains (Iv.neg_contains (Iv.mulInt_contains hf1_c 4)) (Iv.mul_contains hb1_c hx1_c))
      (Iv.mulInt_contains (Iv.mul_contains hb2_c (Iv.sqr_contains hx1_c)) 2) using 1
    push_cast; ring
  have hk2_c : k2Iv.contains (-2 * b0Val - 2 * b1Val * x1Val - 2 * b2Val * x1Val ^ 2 + 3 * g3Val) := by
    convert Iv.add_contains
      (Iv.sub_contains
        (Iv.sub_contains (Iv.neg_contains (Iv.mulInt_contains hf1_c 2))
          (Iv.mulInt_contains (Iv.mul_contains hb1_c hx1_c) 2))
        (Iv.mulInt_contains (Iv.mul_contains hb2_c (Iv.sqr_contains hx1_c)) 2))
      (Iv.mulInt_contains (Iv.ofInt_contains g3Num) 3) using 1
    unfold g3Val; push_cast; ring
  have hb0_ge1 : 1 ≤ b0Val := by
    have h1 : ivVal S_INT ≤ ivVal f1.lo := ivVal_mono hcheck.1.1.1.1.1.2
    have hS1 : ivVal S_INT = 1 := by
      unfold ivVal; have hEq : (S_INT : ℝ) = (S_NAT : ℝ) := rfl; rw [hEq, div_self S_REAL_pos.ne']
    linarith [hf1_c.1]
  have hb1_pos : 0 < b1Val := by
    have : fHiDeriv x1Val < 0 := lt_of_le_of_lt hfp1_c.2
      (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hcheck.1.1.1.1.2) S_REAL_pos)
    unfold b1Val; linarith
  have hb2_pos : 0 < b2Val := by
    have : 0 < fHiDeriv2 x1Val := lt_of_lt_of_le
      (div_pos (Int.cast_pos.mpr hcheck.1.1.1.2) S_REAL_pos) hfpp1_c.1
    unfold b2Val; linarith
  have hk0_pos : 0 < b1Val * x1Val - 2 * b0Val :=
    lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hcheck.1.1.2) S_REAL_pos) hk0_c.1
  have hk2_pos : 0 < -2 * b0Val - 2 * b1Val * x1Val - 2 * b2Val * x1Val ^ 2 + 3 * g3Val :=
    lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hcheck.1.2) S_REAL_pos) hk2_c.1
  have hdisc_pos : (-4 * b0Val - b1Val * x1Val + 2 * b2Val * x1Val ^ 2) ^ 2 <
      4 * (b1Val * x1Val - 2 * b0Val) *
        (-2 * b0Val - 2 * b1Val * x1Val - 2 * b2Val * x1Val ^ 2 + 3 * g3Val) := by
    have hprod_c := Iv.mul_contains (⟨le_rfl, le_rfl⟩ : (Iv.mk k0Iv.lo k0Iv.lo).contains (ivVal k0Iv.lo))
      (⟨le_rfl, le_rfl⟩ : (Iv.mk k2Iv.lo k2Iv.lo).contains (ivVal k2Iv.lo))
    have h4_c := Iv.mulInt_contains hprod_c 4
    have hd_c := Iv.sub_contains h4_c (Iv.sqr_contains hk1_c)
    have hd_pos : 0 < ivVal k0Iv.lo * ivVal k2Iv.lo * (4 : Int) -
        (-4 * b0Val - b1Val * x1Val + 2 * b2Val * x1Val ^ 2) ^ 2 :=
      lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hcheck.2) S_REAL_pos) hd_c.1
    have h0lo : 0 < ivVal k0Iv.lo := div_pos (Int.cast_pos.mpr hcheck.1.1.2) S_REAL_pos
    have h2lo : 0 < ivVal k2Iv.lo := div_pos (Int.cast_pos.mpr hcheck.1.2) S_REAL_pos
    push_cast at hd_pos
    nlinarith [hk0_c.1, hk2_c.1]
  exact ⟨hb0_ge1, hb1_pos, hb2_pos, hk0_pos, hk2_pos, hdisc_pos⟩

end C10c
