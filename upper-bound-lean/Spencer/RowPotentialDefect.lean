module

public import Spencer.RowPotentialBounds
public import Spencer.HermiteBound
public import Spencer.DefectCoeffs

/-!
# Spencer.RowPotentialDefect

Modules 2b and 3 of the `C_{10c}` certificate:
- Exact derivatives `gDefectDeriv`, `gDefectDeriv2` of `gDefect(x) = (A₂(w) x⁴ + A₀(w) x² + A_{-2}(w)) / 10¹⁸`.
- Module 2b (`[x₁, 4]`): 10 macro-intervals (`M₂` upper bounds) + 145 Hermite subintervals
  certifying `0 < gDefect x` for every `x ∈ [x₁, 4]`.
- Module 3 (`[4, ∞)`): single analytic tail check on `w ∈ [0, w(4)]` certifying `0 < gDefect x`
  for every `x ≥ 4`.
- Global assembly of all `PotentialHyp` row-potential properties for `rowF` on `(0, ∞)`.
-/

@[expose] public section

namespace C10c

def a2pPolyZ : List Int := polyDerivZ a2PolyZ
def a2ppPolyZ : List Int := polyDerivZ a2pPolyZ
def a0pPolyZ : List Int := polyDerivZ a0PolyZ
def a0ppPolyZ : List Int := polyDerivZ a0pPolyZ
def am2pPolyZ : List Int := polyDerivZ am2PolyZ
def am2ppPolyZ : List Int := polyDerivZ am2pPolyZ

noncomputable def p18 (p : List Int) (w : ℝ) : ℝ := evalPolyZ p w / (M18_ROW : ℝ)

noncomputable def gDefectDeriv (x : ℝ) : ℝ :=
  (p18 a2pPolyZ (wFn x) * wDeriv x * x ^ 4 + 4 * p18 a2PolyZ (wFn x) * x ^ 3) +
  (p18 a0pPolyZ (wFn x) * wDeriv x * x ^ 2 + 2 * p18 a0PolyZ (wFn x) * x) +
  (p18 am2pPolyZ (wFn x) * wDeriv x)

noncomputable def gDefectDeriv2 (x : ℝ) : ℝ :=
  ((p18 a2ppPolyZ (wFn x) * (wDeriv x) ^ 2 + p18 a2pPolyZ (wFn x) * wDeriv2 x) * x ^ 4 +
    8 * p18 a2pPolyZ (wFn x) * wDeriv x * x ^ 3 + 12 * p18 a2PolyZ (wFn x) * x ^ 2) +
  ((p18 a0ppPolyZ (wFn x) * (wDeriv x) ^ 2 + p18 a0pPolyZ (wFn x) * wDeriv2 x) * x ^ 2 +
    4 * p18 a0pPolyZ (wFn x) * wDeriv x * x + 2 * p18 a0PolyZ (wFn x)) +
  (p18 am2ppPolyZ (wFn x) * (wDeriv x) ^ 2 + p18 am2pPolyZ (wFn x) * wDeriv2 x)

private lemma hasDerivAt_eq_d {f g : ℝ → ℝ} {a b x : ℝ}
    (h : HasDerivAt f a x) (hf : ∀ t, g t = f t) (hd : b = a) : HasDerivAt g b x := by
  have hfun : g = f := funext hf
  rw [hfun, hd]; exact h

private lemma hasDerivAt_p18_w (p : List Int) (x : ℝ) :
    HasDerivAt (fun t => p18 p (wFn t)) (p18 (polyDerivZ p) (wFn x) * wDeriv x) x := by
  have h1 : HasDerivAt (p18 p) (p18 (polyDerivZ p) (wFn x)) (wFn x) :=
    (hasDerivAt_evalPolyZ p (wFn x)).div_const (M18_ROW : ℝ)
  exact h1.comp x (hasDerivAt_wFn x)

lemma hasDerivAt_gDefect (x : ℝ) : HasDerivAt gDefect (gDefectDeriv x) x := by
  have ht1 : HasDerivAt (fun t => p18 a2PolyZ (wFn t) * t ^ 4)
      (p18 a2pPolyZ (wFn x) * wDeriv x * x ^ 4 + 4 * p18 a2PolyZ (wFn x) * x ^ 3) x :=
    hasDerivAt_eq_d ((hasDerivAt_p18_w a2PolyZ x).mul (hasDerivAt_pow 4 x))
      (fun _ => rfl) (by unfold a2pPolyZ; ring)
  have ht2 : HasDerivAt (fun t => p18 a0PolyZ (wFn t) * t ^ 2)
      (p18 a0pPolyZ (wFn x) * wDeriv x * x ^ 2 + 2 * p18 a0PolyZ (wFn x) * x) x :=
    hasDerivAt_eq_d ((hasDerivAt_p18_w a0PolyZ x).mul (hasDerivAt_pow 2 x))
      (fun _ => rfl) (by unfold a0pPolyZ; ring)
  have ht3 : HasDerivAt (fun t => p18 am2PolyZ (wFn t)) (p18 am2pPolyZ (wFn x) * wDeriv x) x :=
    hasDerivAt_p18_w am2PolyZ x
  exact hasDerivAt_eq_d ((ht1.add ht2).add ht3) (fun _ => by unfold gDefect p18; rfl) rfl

lemma hasDerivAt_gDefectDeriv (x : ℝ) : HasDerivAt gDefectDeriv (gDefectDeriv2 x) x := by
  have h2p : HasDerivAt (fun t => p18 a2pPolyZ (wFn t) * wDeriv t)
      (p18 a2ppPolyZ (wFn x) * (wDeriv x) ^ 2 + p18 a2pPolyZ (wFn x) * wDeriv2 x) x :=
    hasDerivAt_eq_d ((hasDerivAt_p18_w a2pPolyZ x).mul (hasDerivAt_wDeriv x))
      (fun _ => rfl) (by unfold a2ppPolyZ; ring)
  have hd1a := h2p.mul (hasDerivAt_pow 4 x)
  have hd1b := ((hasDerivAt_p18_w a2PolyZ x).const_mul 4).mul (hasDerivAt_pow 3 x)
  have hd1 : HasDerivAt (fun t => p18 a2pPolyZ (wFn t) * wDeriv t * t ^ 4 + 4 * p18 a2PolyZ (wFn t) * t ^ 3)
      ((p18 a2ppPolyZ (wFn x) * (wDeriv x) ^ 2 + p18 a2pPolyZ (wFn x) * wDeriv2 x) * x ^ 4 +
        8 * p18 a2pPolyZ (wFn x) * wDeriv x * x ^ 3 + 12 * p18 a2PolyZ (wFn x) * x ^ 2) x :=
    hasDerivAt_eq_d (hd1a.add hd1b) (fun _ => rfl) (by unfold a2pPolyZ; ring)
  have h0p : HasDerivAt (fun t => p18 a0pPolyZ (wFn t) * wDeriv t)
      (p18 a0ppPolyZ (wFn x) * (wDeriv x) ^ 2 + p18 a0pPolyZ (wFn x) * wDeriv2 x) x :=
    hasDerivAt_eq_d ((hasDerivAt_p18_w a0pPolyZ x).mul (hasDerivAt_wDeriv x))
      (fun _ => rfl) (by unfold a0ppPolyZ; ring)
  have hd2a := h0p.mul (hasDerivAt_pow 2 x)
  have hd2b := ((hasDerivAt_p18_w a0PolyZ x).const_mul 2).mul (hasDerivAt_id x)
  have hd2 : HasDerivAt (fun t => p18 a0pPolyZ (wFn t) * wDeriv t * t ^ 2 + 2 * p18 a0PolyZ (wFn t) * t)
      ((p18 a0ppPolyZ (wFn x) * (wDeriv x) ^ 2 + p18 a0pPolyZ (wFn x) * wDeriv2 x) * x ^ 2 +
        4 * p18 a0pPolyZ (wFn x) * wDeriv x * x + 2 * p18 a0PolyZ (wFn x)) x :=
    hasDerivAt_eq_d (hd2a.add hd2b) (fun _ => rfl) (by unfold a0pPolyZ; dsimp only [id_eq]; ring)
  have hd3 : HasDerivAt (fun t => p18 am2pPolyZ (wFn t) * wDeriv t)
      (p18 am2ppPolyZ (wFn x) * (wDeriv x) ^ 2 + p18 am2pPolyZ (wFn x) * wDeriv2 x) x :=
    hasDerivAt_eq_d ((hasDerivAt_p18_w am2pPolyZ x).mul (hasDerivAt_wDeriv x))
      (fun _ => rfl) (by unfold am2ppPolyZ; ring)
  exact hasDerivAt_eq_d ((hd1.add hd2).add hd3) (fun _ => by unfold gDefectDeriv; rfl) rfl

/-! ### Interval Evaluators for `gDefect` and `gDefectDeriv2` -/

def gDefectPtIv (x : Iv) : Iv :=
  forceIv x fun x =>
  forceIv (wPtIv x) fun w =>
  forceIv x.sqr fun x2 =>
  forceIv x2.sqr fun x4 =>
  ((polyEvalIvRev a2IvRev w).mul x4).add ((polyEvalIvRev a0IvRev w).mul x2) |>.add
    (polyEvalIvRev am2IvRev w)

def gDefectD2BoxIv (xa xb : Iv) : Iv :=
  forceIv xa fun xa =>
  forceIv xb fun xb =>
  forceIv ⟨xa.lo, xb.hi⟩ fun x =>
  forceIv (wPtIv xa) fun wa =>
  forceIv (wPtIv xb) fun wb =>
  forceIv ⟨wb.lo, wa.hi⟩ fun w =>
  forceIv x.sqr fun x2 =>
  forceIv (x2.mul x) fun x3 =>
  forceIv x2.sqr fun x4 =>
  forceIv ((x.invPos.sub x).mul w) fun wp =>
  forceIv ((x2.sub (Iv.ofInt 3)).mul w) fun wpp =>
  forceIv wp.sqr fun wp2 =>
  forceIv (polyEvalIvRev a2IvRev w) fun a2 =>
  forceIv (polyEvalIvRev a2pIvRev w) fun a2p =>
  forceIv (polyEvalIvRev a2ppIvRev w) fun a2pp =>
  forceIv (polyEvalIvRev a0IvRev w) fun a0 =>
  forceIv (polyEvalIvRev a0pIvRev w) fun a0p =>
  forceIv (polyEvalIvRev a0ppIvRev w) fun a0pp =>
  forceIv (polyEvalIvRev am2pIvRev w) fun amp =>
  forceIv (polyEvalIvRev am2ppIvRev w) fun ampp =>
  forceIv ((((a2pp.mul wp2).add (a2p.mul wpp)).mul x4).add
    (((a2p.mul wp).mul x3).mulInt 8) |>.add ((a2.mul x2).mulInt 12)) fun d2a2 =>
  forceIv ((((a0pp.mul wp2).add (a0p.mul wpp)).mul x2).add
    (((a0p.mul wp).mul x).mulInt 4) |>.add (a0.mulInt 2)) fun d2a0 =>
  forceIv ((ampp.mul wp2).add (amp.mul wpp)) fun d2am =>
  (d2a2.add d2a0).add d2am

lemma gDefectPtIv_contains {xIv : Iv} {x : ℝ} (hx : xIv.contains x)
    (hlo : 0 ≤ xIv.lo) (hhi : xIv.hi ≤ 6 * S_INT) :
    (gDefectPtIv xIv).contains (gDefect x) := by
  unfold gDefectPtIv; simp only [forceIv_eq]
  have hw := wPtIv_contains hx hlo hhi
  have hx2 := Iv.sqr_contains hx
  have hx4 : xIv.sqr.sqr.contains (x ^ 4) := by
    convert Iv.sqr_contains hx2 using 1; ring
  have ha2 := polyEvalIvRev_contains a2PolyZ (by decide : 0 < M18_ROW) defectCoeffs_eq.1 hw
  have ha0 := polyEvalIvRev_contains a0PolyZ (by decide : 0 < M18_ROW) defectCoeffs_eq.2.2.2.1 hw
  have ham := polyEvalIvRev_contains am2PolyZ (by decide : 0 < M18_ROW) defectCoeffs_eq.2.2.2.2.2.2.1 hw
  exact Iv.add_contains (Iv.add_contains (Iv.mul_contains ha2 hx4) (Iv.mul_contains ha0 hx2)) ham

lemma gDefectD2BoxIv_contains {xa xb : Iv} {a b x : ℝ}
    (ha : xa.contains a) (hb : xb.contains b) (hxa : a ≤ x) (hxb : x ≤ b)
    (ha1 : S_INT ≤ xa.lo) (ha6 : xa.hi ≤ 6 * S_INT) (hb0 : 0 ≤ xb.lo) (hb6 : xb.hi ≤ 6 * S_INT) :
    (gDefectD2BoxIv xa xb).contains (gDefectDeriv2 x) := by
  unfold gDefectD2BoxIv; simp only [forceIv_eq]
  have ha_ge1 : 1 ≤ a := by
    have h1 : ivVal S_INT ≤ ivVal xa.lo := ivVal_mono ha1
    have hS1 : ivVal S_INT = 1 := by
      unfold ivVal; have hEq : (S_INT : ℝ) = (S_NAT : ℝ) := rfl; rw [hEq, div_self S_REAL_pos.ne']
    linarith [ha.1]
  have hx_ge1 : 1 ≤ x := le_trans ha_ge1 hxa
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
  have hx_c : (Iv.mk xa.lo xb.hi).contains x := ⟨le_trans ha.1 hxa, le_trans hxb hb.2⟩
  have hwa := wPtIv_contains ha (le_trans (by decide : (0 : Int) ≤ S_INT) ha1) ha6
  have hwb := wPtIv_contains hb hb0 hb6
  have hwx_ge : wFn b ≤ wFn x := by
    rcases eq_or_lt_of_le hxb with rfl | hlt
    · exact le_rfl
    · exact (wFn_strictAntiOn hx_ge1 (le_trans hx_ge1 hxb) hlt).le
  have hwx_le : wFn x ≤ wFn a := by
    rcases eq_or_lt_of_le hxa with rfl | hlt
    · exact le_rfl
    · exact (wFn_strictAntiOn ha_ge1 hx_ge1 hlt).le
  have hw_c : (Iv.mk (wPtIv xb).lo (wPtIv xa).hi).contains (wFn x) :=
    ⟨le_trans hwb.1 hwx_ge, le_trans hwx_le hwa.2⟩
  have hx2 := Iv.sqr_contains hx_c
  have hx3 : ((Iv.mk xa.lo xb.hi).sqr.mul (Iv.mk xa.lo xb.hi)).contains (x ^ 3) := by
    convert Iv.mul_contains hx2 hx_c using 1; ring
  have hx4 : (Iv.mk xa.lo xb.hi).sqr.sqr.contains (x ^ 4) := by
    convert Iv.sqr_contains hx2 using 1; ring
  have hwp : (((Iv.mk xa.lo xb.hi).invPos.sub (Iv.mk xa.lo xb.hi)).mul
      ⟨(wPtIv xb).lo, (wPtIv xa).hi⟩).contains (wDeriv x) := by
    rw [wDeriv_eq hx_pos.ne']
    exact Iv.mul_contains (Iv.sub_contains (Iv.invPos_contains hx_c (lt_of_lt_of_le (by decide : (0 : Int) < S_INT) ha1)) hx_c) hw_c
  have hwpp : (((Iv.mk xa.lo xb.hi).sqr.sub (Iv.ofInt 3)).mul
      ⟨(wPtIv xb).lo, (wPtIv xa).hi⟩).contains (wDeriv2 x) :=
    Iv.mul_contains (Iv.sub_contains hx2 (Iv.ofInt_contains 3)) hw_c
  have hwp2 := Iv.sqr_contains hwp
  have ha2 := polyEvalIvRev_contains a2PolyZ (by decide : 0 < M18_ROW) defectCoeffs_eq.1 hw_c
  have ha2p := polyEvalIvRev_contains a2pPolyZ (by decide : 0 < M18_ROW) defectCoeffs_eq.2.1 hw_c
  have ha2pp := polyEvalIvRev_contains a2ppPolyZ (by decide : 0 < M18_ROW) defectCoeffs_eq.2.2.1 hw_c
  have ha0 := polyEvalIvRev_contains a0PolyZ (by decide : 0 < M18_ROW) defectCoeffs_eq.2.2.2.1 hw_c
  have ha0p := polyEvalIvRev_contains a0pPolyZ (by decide : 0 < M18_ROW) defectCoeffs_eq.2.2.2.2.1 hw_c
  have ha0pp := polyEvalIvRev_contains a0ppPolyZ (by decide : 0 < M18_ROW) defectCoeffs_eq.2.2.2.2.2.1 hw_c
  have hamp := polyEvalIvRev_contains am2pPolyZ (by decide : 0 < M18_ROW) defectCoeffs_eq.2.2.2.2.2.2.2.1 hw_c
  have hampp := polyEvalIvRev_contains am2ppPolyZ (by decide : 0 < M18_ROW) defectCoeffs_eq.2.2.2.2.2.2.2.2 hw_c
  have hd1 := Iv.add_contains
    (Iv.add_contains (Iv.mul_contains (Iv.add_contains (Iv.mul_contains ha2pp hwp2) (Iv.mul_contains ha2p hwpp)) hx4)
      (Iv.mulInt_contains (Iv.mul_contains (Iv.mul_contains ha2p hwp) hx3) 8))
    (Iv.mulInt_contains (Iv.mul_contains ha2 hx2) 12)
  have hd2 := Iv.add_contains
    (Iv.add_contains (Iv.mul_contains (Iv.add_contains (Iv.mul_contains ha0pp hwp2) (Iv.mul_contains ha0p hwpp)) hx2)
      (Iv.mulInt_contains (Iv.mul_contains (Iv.mul_contains ha0p hwp) hx_c) 4))
    (Iv.mulInt_contains ha0 2)
  have hd3 := Iv.add_contains (Iv.mul_contains hampp hwp2) (Iv.mul_contains hamp hwpp)
  have htot := Iv.add_contains (Iv.add_contains hd1 hd2) hd3
  have heq :
      ((evalPolyZ a2ppPolyZ (wFn x) / (M18_ROW : ℝ) * wDeriv x ^ 2 +
          evalPolyZ a2pPolyZ (wFn x) / (M18_ROW : ℝ) * wDeriv2 x) * x ^ 4 +
        evalPolyZ a2pPolyZ (wFn x) / (M18_ROW : ℝ) * wDeriv x * x ^ 3 * (8 : Int) +
        evalPolyZ a2PolyZ (wFn x) / (M18_ROW : ℝ) * x ^ 2 * (12 : Int)) +
      ((evalPolyZ a0ppPolyZ (wFn x) / (M18_ROW : ℝ) * wDeriv x ^ 2 +
          evalPolyZ a0pPolyZ (wFn x) / (M18_ROW : ℝ) * wDeriv2 x) * x ^ 2 +
        evalPolyZ a0pPolyZ (wFn x) / (M18_ROW : ℝ) * wDeriv x * x * (4 : Int) +
        evalPolyZ a0PolyZ (wFn x) / (M18_ROW : ℝ) * (2 : Int)) +
      (evalPolyZ am2ppPolyZ (wFn x) / (M18_ROW : ℝ) * wDeriv x ^ 2 +
        evalPolyZ am2pPolyZ (wFn x) / (M18_ROW : ℝ) * wDeriv2 x) = gDefectDeriv2 x := by
    unfold gDefectDeriv2 p18; push_cast; ring
  rwa [heq] at htot

/-! ### Module 2b: 10 Macro-Intervals + 145 Hermite Subintervals on `[x₁, 4]` -/

def checkHermiteSub (M2 : Int) (a b : PosRat) : Bool :=
  forceIv (posRatIv a) fun aIv =>
  forceIv (posRatIv b) fun bIv =>
  forceIv (gDefectPtIv aIv) fun ga =>
  forceIv (gDefectPtIv bIv) fun gb =>
  forceIv (Iv.ofRat (b.num * Int.ofNat a.den - a.num * Int.ofNat b.den) (a.den * b.den)) fun hIv =>
  forceIv (((Iv.mk M2 M2).mul hIv.sqr).divPosNat 8) fun pen =>
  decide (0 < a.den) && decide (0 < b.den) &&
  decide (0 ≤ aIv.lo) && decide (aIv.hi ≤ 6 * S_INT) &&
  decide (0 ≤ bIv.lo) && decide (bIv.hi ≤ 6 * S_INT) &&
  decide (a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den) &&
  decide (pen.hi < ga.lo) && decide (pen.hi < gb.lo)

def checkHermiteChain (M2 : Int) : List PosRat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => checkHermiteSub M2 a b && checkHermiteChain M2 (b :: rest)

def checkOneMacro (m : MacroSpec) : Bool :=
  forceIv (posRatIv m.u) fun uIv =>
  forceIv (posRatIv m.v) fun vIv =>
  forceIv (gDefectD2BoxIv uIv vIv) fun d2Iv =>
  forceInt (max 0 d2Iv.hi) fun M2 =>
  decide (0 < m.u.den) && decide (0 < m.v.den) &&
  decide (S_INT ≤ uIv.lo) && decide (uIv.hi ≤ 6 * S_INT) &&
  decide (0 ≤ vIv.lo) && decide (vIv.hi ≤ 6 * S_INT) &&
  decide (m.u.num * Int.ofNat m.v.den ≤ m.v.num * Int.ofNat m.u.den) &&
  (m.knots.head? == some m.u) && (m.knots.getLast? == some m.v) &&
  decide (2 ≤ m.knots.length) && checkHermiteChain M2 m.knots

def checkMacroList : List MacroSpec → Bool
  | [] => true
  | [m] => checkOneMacro m
  | m1 :: m2 :: rest => (m1.v == m2.u) && checkOneMacro m1 && checkMacroList (m2 :: rest)

private lemma checkMacroList_append (xs ys : List MacroSpec)
    (hx : checkMacroList xs = true) (hy : checkMacroList ys = true)
    (hlink : (match xs.getLast?, ys.head? with | some m1, some m2 => m1.v == m2.u | _, _ => true) = true) :
    checkMacroList (xs ++ ys) = true := by
  induction xs with
  | nil => simpa using hy
  | cons m rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => simpa using hx
      | cons y ys' =>
        simp only [List.singleton_append, checkMacroList, Bool.and_eq_true]
        simp only [List.getLast?_singleton, List.head?_cons] at hlink
        exact ⟨⟨hlink, hx⟩, hy⟩
    | cons m2 ms2 =>
      simp only [checkMacroList, Bool.and_eq_true] at hx
      simp only [List.cons_append, checkMacroList, Bool.and_eq_true]
      have hlast : (m2 :: ms2).getLast? = (m :: m2 :: ms2).getLast? := by
        simp [List.getLast?_cons]
      rw [← hlast] at hlink
      exact ⟨hx.1, ih hx.2 hlink⟩

private lemma mod2b_shard0 : checkMacroList (defectMacros.take 2) = true := by decide
private lemma mod2b_shard1 : checkMacroList ((defectMacros.drop 2).take 1) = true := by decide
private lemma mod2b_shard2 : checkMacroList ((defectMacros.drop 3).take 3) = true := by decide
private lemma mod2b_shard3 : checkMacroList (defectMacros.drop 6) = true := by decide

lemma mod2b_defect_ok :
    (defectMacros.head?.map (·.u) = some ⟨x1Num, x1Den⟩) ∧
    (defectMacros.getLast?.map (·.v) = some ⟨4, 1⟩) ∧
    checkMacroList defectMacros = true := by
  refine ⟨by decide, by decide, ?_⟩
  have h23 : checkMacroList (defectMacros.drop 3) = true := by
    have hsplit : (defectMacros.drop 3).take 3 ++ defectMacros.drop 6 = defectMacros.drop 3 := by
      have hd : (defectMacros.drop 3).drop 3 = defectMacros.drop 6 := by rw [List.drop_drop]
      rw [← hd]; exact List.take_append_drop 3 _
    rw [← hsplit]
    exact checkMacroList_append _ _ mod2b_shard2 mod2b_shard3 (by decide)
  have h123 : checkMacroList (defectMacros.drop 2) = true := by
    have hsplit : (defectMacros.drop 2).take 1 ++ defectMacros.drop 3 = defectMacros.drop 2 := by
      have hd : (defectMacros.drop 2).drop 1 = defectMacros.drop 3 := by rw [List.drop_drop]
      rw [← hd]; exact List.take_append_drop 1 _
    rw [← hsplit]
    exact checkMacroList_append _ _ mod2b_shard1 h23 (by decide)
  rw [← List.take_append_drop 2 defectMacros]
  exact checkMacroList_append _ _ mod2b_shard0 h123 (by decide)

private lemma checkHermiteChain_sound {M2 : Int} (hM2 : 0 ≤ M2) {u v : ℝ}
    (hd2 : ∀ x ∈ Set.Icc u v, gDefectDeriv2 x ≤ ivVal M2) :
    ∀ (ks : List PosRat) (a b : PosRat),
      ks.head? = some a → ks.getLast? = some b → 2 ≤ ks.length →
      u ≤ posRatVal a → posRatVal b ≤ v →
      checkHermiteChain M2 ks = true →
      ∀ x : ℝ, posRatVal a ≤ x → x ≤ posRatVal b → 0 < gDefect x := by
  intro ks
  induction ks with
  | nil => intro _ _ _ _ hlen; simp at hlen
  | cons p rest ih =>
    cases rest with
    | nil => intro _ _ _ _ hlen; simp at hlen
    | cons q qs =>
      intro a b ha hb _ hua hbv hch x hxa hxb
      simp only [List.head?_cons, Option.some.injEq] at ha
      subst p
      simp only [checkHermiteChain, Bool.and_eq_true] at hch
      have hsub := hch.1
      unfold checkHermiteSub at hsub
      simp only [forceIv_eq, Bool.and_eq_true, decide_eq_true_eq] at hsub
      rcases hsub with ⟨⟨⟨⟨⟨⟨⟨⟨haD, hqD⟩, ha0⟩, ha6⟩, hq0⟩, hq6⟩, haq⟩, hpena⟩, hpenq⟩
      have haqR : posRatVal a ≤ posRatVal q := by
        unfold posRatVal
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr haD) (Nat.cast_pos.mpr hqD)]
        exact_mod_cast haq
      by_cases hxq : x ≤ posRatVal q
      · -- Apply Hermite lower bound on `[a, q]`
        have hq_le_v : posRatVal q ≤ v := by
          cases qs with
          | nil =>
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hb
            subst hb; exact hbv
          | cons r rs =>
            -- Since every subsequent step has `a_i ≤ b_i`, `posRatVal q ≤ posRatVal b ≤ v`!
            have hmono_chain : ∀ (ls : List PosRat) (s t : PosRat),
                ls.head? = some s → ls.getLast? = some t →
                checkHermiteChain M2 ls = true → posRatVal s ≤ posRatVal t := by
              intro ls; induction ls with
              | nil => intro _ _ h; simp at h
              | cons c cs ihc =>
                cases cs with
                | nil =>
                  intro s t hs ht _
                  simp only [List.head?_cons, Option.some.injEq] at hs
                  simp only [List.getLast?_singleton, Option.some.injEq] at ht
                  subst hs ht; exact le_rfl
                | cons d ds =>
                  intro s t hs ht hck
                  simp only [List.head?_cons, Option.some.injEq] at hs; subst hs
                  simp only [checkHermiteChain, Bool.and_eq_true] at hck
                  have hcd := hck.1; unfold checkHermiteSub at hcd
                  simp only [forceIv_eq, Bool.and_eq_true, decide_eq_true_eq] at hcd
                  have hcdR : posRatVal c ≤ posRatVal d := by
                    unfold posRatVal
                    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hcd.1.1.1.1.1.1.1.1) (Nat.cast_pos.mpr hcd.1.1.1.1.1.1.1.2)]
                    exact_mod_cast hcd.1.1.2
                  have hd_last : (d :: ds).getLast? = some t := by simpa [List.getLast?_cons] using ht
                  exact le_trans hcdR (ihc d t rfl hd_last hck.2)
            have hql : (q :: r :: rs).getLast? = some b := by simpa [List.getLast?_cons] using hb
            exact le_trans (hmono_chain (q :: r :: rs) q b rfl hql hch.2) hbv
        have hM2R : 0 ≤ ivVal M2 := div_nonneg (by exact_mod_cast hM2) S_REAL_pos.le
        have hherm := hermite_lower_bound haqR hM2R
          (fun t _ => hasDerivAt_gDefect t) (fun t _ => hasDerivAt_gDefectDeriv t)
          (fun t ht => hd2 t ⟨le_trans hua ht.1, le_trans ht.2 hq_le_v⟩) x ⟨hxa, hxq⟩
        have hga := gDefectPtIv_contains (posRatIv_contains a haD) ha0 ha6
        have hgb := gDefectPtIv_contains (posRatIv_contains q hqD) hq0 hq6
        have hdiff_eq : posRatVal q - posRatVal a =
            ((q.num * Int.ofNat a.den - a.num * Int.ofNat q.den : Int) : ℝ) / ((a.den * q.den : Nat) : ℝ) := by
          unfold posRatVal
          have haD' : (a.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr haD).ne'
          have hqD' : (q.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hqD).ne'
          simp only [Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
          field_simp [haD', hqD']
        have hhIv := Iv.ofRat_contains (q.num * Int.ofNat a.den - a.num * Int.ofNat q.den) (Nat.mul_pos haD hqD)
        rw [← hdiff_eq] at hhIv
        have hpen_c := Iv.divPosNat_contains (Iv.mul_contains (⟨le_rfl, le_rfl⟩ : (Iv.mk M2 M2).contains (ivVal M2))
          (Iv.sqr_contains hhIv)) (by decide : 0 < 8)
        have h1 : ivVal (((Iv.mk M2 M2).mul (Iv.ofRat (q.num * Int.ofNat a.den - a.num * Int.ofNat q.den)
            (a.den * q.den)).sqr).divPosNat 8).hi < gDefect (posRatVal a) :=
          lt_of_lt_of_le (div_lt_div_of_pos_right (Int.cast_lt.mpr hpena) S_REAL_pos) hga.1
        have h2 : ivVal (((Iv.mk M2 M2).mul (Iv.ofRat (q.num * Int.ofNat a.den - a.num * Int.ofNat q.den)
            (a.den * q.den)).sqr).divPosNat 8).hi < gDefect (posRatVal q) :=
          lt_of_lt_of_le (div_lt_div_of_pos_right (Int.cast_lt.mpr hpenq) S_REAL_pos) hgb.1
        have hmin : ivVal M2 * (posRatVal q - posRatVal a) ^ 2 / 8 <
            min (gDefect (posRatVal a)) (gDefect (posRatVal q)) := by
          have h3 : ivVal M2 * (posRatVal q - posRatVal a) ^ 2 / (8 : Nat) ≤
              ivVal (((Iv.mk M2 M2).mul (Iv.ofRat (q.num * Int.ofNat a.den - a.num * Int.ofNat q.den)
                (a.den * q.den)).sqr).divPosNat 8).hi := hpen_c.2
          norm_num at h3
          exact lt_min (lt_of_le_of_lt h3 h1) (lt_of_le_of_lt h3 h2)
        linarith
      · have hql : (q :: qs).getLast? = some b := by simpa [List.getLast?_cons] using hb
        cases qs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hql
          subst hql; linarith
        | cons r rs =>
          exact ih q b rfl hql (by simp) (le_trans hua haqR) hbv hch.2 x (le_of_not_ge hxq) hxb

private lemma checkOneMacro_sound {m : MacroSpec} (hm : checkOneMacro m = true)
    {x : ℝ} (hxu : posRatVal m.u ≤ x) (hxv : x ≤ posRatVal m.v) : 0 < gDefect x := by
  unfold checkOneMacro at hm
  simp only [forceIv_eq, forceInt_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨huD, hvD⟩, hu1⟩, hu6⟩, hv0⟩, hv6⟩, huv⟩, hhead⟩, hlast⟩, hlen⟩, hchain⟩
  have hd2 : ∀ t ∈ Set.Icc (posRatVal m.u) (posRatVal m.v),
      gDefectDeriv2 t ≤ ivVal (max 0 (gDefectD2BoxIv (posRatIv m.u) (posRatIv m.v)).hi) := by
    intro t ht
    have hc := gDefectD2BoxIv_contains (posRatIv_contains m.u huD) (posRatIv_contains m.v hvD)
      ht.1 ht.2 hu1 hu6 hv0 hv6
    exact le_trans hc.2 (ivVal_mono (le_max_right 0 _))
  exact checkHermiteChain_sound (le_max_left 0 _) hd2 m.knots m.u m.v hhead hlast hlen le_rfl le_rfl hchain x hxu hxv

lemma checkMacroList_sound : ∀ (ms : List MacroSpec) (a b : PosRat),
    ms.head?.map (·.u) = some a → ms.getLast?.map (·.v) = some b →
    checkMacroList ms = true →
    ∀ x : ℝ, posRatVal a ≤ x → x ≤ posRatVal b → 0 < gDefect x := by
  intro ms
  induction ms with
  | nil => intro _ _ h; simp at h
  | cons m rest ih =>
    cases rest with
    | nil =>
      intro a b ha hb hck x hxa hxb
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at ha
      simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hb
      subst ha hb
      exact checkOneMacro_sound hck hxa hxb
    | cons m2 ms2 =>
      intro a b ha hb hck x hxa hxb
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at ha
      simp only [checkMacroList, Bool.and_eq_true, beq_iff_eq] at hck
      by_cases hxm : x ≤ posRatVal m.v
      · exact checkOneMacro_sound hck.1.2 (ha ▸ hxa) hxm
      · have hlast : (m2 :: ms2).getLast?.map (·.v) = some b := by
          simpa [List.getLast?_cons] using hb
        exact ih m2.u b rfl hlast hck.2 x (hck.1.1 ▸ le_of_not_ge hxm) hxb

end C10c
