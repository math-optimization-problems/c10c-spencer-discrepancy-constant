module

public import Spencer.PolyArith
public import Spencer.ExpArith
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Spencer.RowPotentialDef

Definition and exact calculus identities for the `C^2` rational-Gaussian row potential `rowF`
on `(0, ∞)`:
- `w(x) = A x exp(-x² / 2)`, `D(w) = 1 - ∑ c_k w^{p_k}`, `F_hi(x) = w(x) / D(w(x))` on `[x₁, ∞)`,
- `C²` cubic inverse-gluing `F_lo(x)` on `(0, x₁]`,
- Exact cleared polynomial identity `10¹⁸ x² D(w)⁴ (ψ - F_hi''(1 - F_hi)) = w² (A₂ x⁴ + A₀ x² + A_{-2})`,
- Hermite second-order concavity lower bound on `[a, b]`.
-/

@[expose] public section

namespace C10c

def M6_ROW : Nat := 1000000
def M6_ROW_Z : Int := 1000000
def M18_ROW : Nat := 1000000000000000000

/-- Exact rational parameters of the row potential `F`. -/
def fANum : Int := 225297
def fADen : Nat := 200000
def x1Num : Int := 138551
def x1Den : Nat := 100000
def g3Num : Int := 2000

noncomputable def fAVal : ℝ := (fANum : ℝ) / (fADen : ℝ)
noncomputable def x1Val : ℝ := (x1Num : ℝ) / (x1Den : ℝ)
noncomputable def g3Val : ℝ := (g3Num : ℝ)

lemma fAVal_pos : 0 < fAVal := by unfold fAVal fANum fADen; norm_num
lemma x1Val_gt_one : 1 < x1Val := by unfold x1Val x1Num x1Den; norm_num
lemma x1Val_pos : 0 < x1Val := lt_trans zero_lt_one x1Val_gt_one
lemma g3Val_pos : 0 < g3Val := by unfold g3Val g3Num; norm_num

/-- Scaled integer denominator polynomial `10⁶ D(w) = 10⁶ - ∑ c_k w^{p_k}` (degree 20). -/
def dPolyZ : List Int :=
  [1000000, -495503, -129931, -97759, -152243, -32968, -75110, -87214, -216786,
   0, -570675, 0, -985311, 0, -2065947, 0, -2228458, 0, -2713372, 0, -2813900]

def dDerivZ : List Int := polyDerivZ dPolyZ
def dDeriv2Z : List Int := polyDerivZ dDerivZ
def negDDerivZ : List Int := polyScaleZ (-1) dDerivZ
def negDDeriv2Z : List Int := polyScaleZ (-1) dDeriv2Z

/-- `10⁶ M₁(w) = 10⁶ (D(w) - w D'(w))`. -/
def m1PolyZ : List Int := polySubZ dPolyZ (0 :: dDerivZ)

/-- `10¹² M₂(w) = 10¹² (-w D''(w) D(w) - 2 M₁(w) D'(w))`. -/
def m2PolyZ : List Int :=
  polySubZ (polyScaleZ (-1) (polyMulZ (0 :: dDeriv2Z) dPolyZ))
    (polyScaleZ 2 (polyMulZ m1PolyZ dDerivZ))

def dmWPolyZ : List Int := polySubZ dPolyZ [0, M6_ROW_Z]
def d2PolyZ : List Int := polyMulZ dPolyZ dPolyZ
def d3PolyZ : List Int := polyMulZ d2PolyZ dPolyZ
def termM2W2Z : List Int := 0 :: 0 :: m2PolyZ
def termDM1WZ : List Int := 0 :: polyMulZ dPolyZ m1PolyZ

/-- Cleared integer polynomials `10¹⁸ Q₂, Q₀, Q_{-2}` satisfying
`10¹⁸ x² D⁴ (ψ - F_hi''(1 - F_hi)) = Q₂ x⁴ + Q₀ x² + Q_{-2}`. -/
def q2PolyZ : List Int :=
  polySubZ (polyMulZ (0 :: d2PolyZ) m1PolyZ)
    (polyMulZ dmWPolyZ (polyAddZ termM2W2Z termDM1WZ))

def q0PolyZ : List Int :=
  polySubZ
    (polySubZ (polyScaleZ (-1) (polyMulZ (0 :: d2PolyZ) m1PolyZ))
      (polyScaleZ 2 (0 :: d3PolyZ)))
    (polyMulZ dmWPolyZ (polyAddZ (polyScaleZ (-2) termM2W2Z) (polyScaleZ (-3) termDM1WZ)))

def qm2PolyZ : List Int :=
  polyScaleZ (-1) (polyMulZ dmWPolyZ termM2W2Z)

/-- Exact divisibility by `w²` (zero-cancellation of `w⁰` and `w¹`). -/
lemma q_div_w2 :
    q2PolyZ.getD 0 0 = 0 ∧ q2PolyZ.getD 1 0 = 0 ∧
    q0PolyZ.getD 0 0 = 0 ∧ q0PolyZ.getD 1 0 = 0 ∧
    qm2PolyZ.getD 0 0 = 0 ∧ qm2PolyZ.getD 1 0 = 0 := by decide

def a2PolyZ : List Int := q2PolyZ.drop 2
def a0PolyZ : List Int := q0PolyZ.drop 2
def am2PolyZ : List Int := qm2PolyZ.drop 2

/-- Gaussian carrier `w(x) = A x exp(-x² / 2)`. -/
noncomputable def wFn (x : ℝ) : ℝ := fAVal * x * Real.exp (-(x ^ 2) / 2)
noncomputable def wDeriv (x : ℝ) : ℝ := (1 - x ^ 2) * fAVal * Real.exp (-(x ^ 2) / 2)
noncomputable def wDeriv2 (x : ℝ) : ℝ := (x ^ 2 - 3) * wFn x

lemma wFn_pos {x : ℝ} (hx : 0 < x) : 0 < wFn x := by
  unfold wFn; exact mul_pos (mul_pos fAVal_pos hx) (Real.exp_pos _)

private lemma hasDerivAt_eq {f g : ℝ → ℝ} {a b x : ℝ}
    (h : HasDerivAt f a x) (hf : ∀ t, g t = f t) (hd : b = a) : HasDerivAt g b x := by
  have hfun : g = f := funext hf
  rw [hfun, hd]; exact h

lemma hasDerivAt_wFn (x : ℝ) : HasDerivAt wFn (wDeriv x) x := by
  have h1 : HasDerivAt (fun t : ℝ => fAVal * t) fAVal x := by
    simpa using (hasDerivAt_id x).const_mul fAVal
  have harg : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
    have hs : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact hasDerivAt_eq (hs.neg.div_const 2) (fun t => rfl) (by ring)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / 2))
      (Real.exp (-(x ^ 2) / 2) * (-x)) x := harg.exp
  exact hasDerivAt_eq (h1.mul hexp) (fun t => by unfold wFn; rfl) (by unfold wDeriv; ring)

lemma wDeriv_eq {x : ℝ} (hx : x ≠ 0) : wDeriv x = (1 / x - x) * wFn x := by
  unfold wDeriv wFn; field_simp

lemma hasDerivAt_wDeriv (x : ℝ) : HasDerivAt wDeriv (wDeriv2 x) x := by
  have h1 : HasDerivAt (fun t : ℝ => (1 - t ^ 2) * fAVal) ((-2 * x) * fAVal) x := by
    have hs : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact hasDerivAt_eq ((hs.const_sub (1 : ℝ)).mul_const fAVal) (fun t => rfl) (by ring)
  have harg : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
    have hs : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact hasDerivAt_eq (hs.neg.div_const 2) (fun t => rfl) (by ring)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / 2))
      (Real.exp (-(x ^ 2) / 2) * (-x)) x := harg.exp
  exact hasDerivAt_eq (h1.mul hexp) (fun t => by unfold wDeriv; rfl) (by unfold wDeriv2 wFn; ring)

lemma wFn_strictAntiOn : StrictAntiOn wFn (Set.Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 1)
  · exact fun x _ => (hasDerivAt_wFn x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_wFn x).deriv]
    unfold wDeriv
    have h1 : 1 - x ^ 2 < 0 := by nlinarith [Set.mem_Ioi.mp hx]
    have h2 : 0 < fAVal * Real.exp (-(x ^ 2) / 2) := mul_pos fAVal_pos (Real.exp_pos _)
    nlinarith

/-- Denominator `D(w)` and its `w`-derivatives. -/
noncomputable def dVal (w : ℝ) : ℝ := evalPolyZ dPolyZ w / (M6_ROW : ℝ)
noncomputable def dDerivVal (w : ℝ) : ℝ := evalPolyZ dDerivZ w / (M6_ROW : ℝ)
noncomputable def dDeriv2Val (w : ℝ) : ℝ := evalPolyZ dDeriv2Z w / (M6_ROW : ℝ)
noncomputable def m1Val (w : ℝ) : ℝ := dVal w - w * dDerivVal w
noncomputable def m2Val (w : ℝ) : ℝ := -w * dDeriv2Val w * dVal w - 2 * m1Val w * dDerivVal w

lemma hasDerivAt_dVal (w : ℝ) : HasDerivAt dVal (dDerivVal w) w :=
  (hasDerivAt_evalPolyZ dPolyZ w).div_const (M6_ROW : ℝ)

lemma hasDerivAt_dDerivVal (w : ℝ) : HasDerivAt dDerivVal (dDeriv2Val w) w :=
  (hasDerivAt_evalPolyZ dDerivZ w).div_const (M6_ROW : ℝ)

lemma m1Val_eq_poly (w : ℝ) : m1Val w = evalPolyZ m1PolyZ w / (M6_ROW : ℝ) := by
  unfold m1Val m1PolyZ dVal dDerivVal
  rw [evalPolyZ_sub]
  simp only [evalPolyZ, Int.cast_zero, zero_add]
  ring

lemma m2Val_eq_poly (w : ℝ) : m2Val w = evalPolyZ m2PolyZ w / ((M6_ROW : ℝ) ^ 2) := by
  unfold m2Val m2PolyZ
  rw [m1Val_eq_poly]
  unfold dVal dDerivVal dDeriv2Val
  rw [evalPolyZ_sub, evalPolyZ_scale, evalPolyZ_mul, evalPolyZ_scale, evalPolyZ_mul]
  simp only [evalPolyZ, Int.cast_zero, zero_add]
  push_cast; ring

/-- Upper branch `F_hi(x) = w(x) / D(w(x))` and its first two derivatives. -/
noncomputable def fHi (x : ℝ) : ℝ := wFn x / dVal (wFn x)

noncomputable def fHiDeriv (x : ℝ) : ℝ :=
  (m1Val (wFn x) / (dVal (wFn x)) ^ 2) * wDeriv x

noncomputable def fHiDeriv2 (x : ℝ) : ℝ :=
  (m2Val (wFn x) / (dVal (wFn x)) ^ 3) * (wDeriv x) ^ 2 +
  (m1Val (wFn x) / (dVal (wFn x)) ^ 2) * wDeriv2 x

lemma hasDerivAt_fHi {x : ℝ} (hD : dVal (wFn x) ≠ 0) :
    HasDerivAt fHi (fHiDeriv x) x := by
  have hw := hasDerivAt_wFn x
  have hd : HasDerivAt (fun t => dVal (wFn t)) (dDerivVal (wFn x) * wDeriv x) x :=
    (hasDerivAt_dVal (wFn x)).comp x hw
  exact hasDerivAt_eq (hw.div hd hD) (fun t => by unfold fHi; rfl)
    (by unfold fHiDeriv m1Val; rw [div_mul_eq_mul_div]; congr 1; ring)

lemma hasDerivAt_fHiDeriv {x : ℝ} (hD : dVal (wFn x) ≠ 0) :
    HasDerivAt fHiDeriv (fHiDeriv2 x) x := by
  have hw := hasDerivAt_wFn x
  have hwp := hasDerivAt_wDeriv x
  have hd : HasDerivAt (fun t => dVal (wFn t)) (dDerivVal (wFn x) * wDeriv x) x :=
    (hasDerivAt_dVal (wFn x)).comp x hw
  have hdp : HasDerivAt (fun t => dDerivVal (wFn t)) (dDeriv2Val (wFn x) * wDeriv x) x :=
    (hasDerivAt_dDerivVal (wFn x)).comp x hw
  have hm1 : HasDerivAt (fun t => m1Val (wFn t))
      ((dDerivVal (wFn x) * wDeriv x) - (wDeriv x * dDerivVal (wFn x) +
        wFn x * (dDeriv2Val (wFn x) * wDeriv x))) x :=
    hasDerivAt_eq (hd.sub (hw.mul hdp)) (fun t => by unfold m1Val; rfl) rfl
  have hd2 : HasDerivAt (fun t => (dVal (wFn t)) ^ 2)
      (2 * dVal (wFn x) * (dDerivVal (wFn x) * wDeriv x)) x :=
    hasDerivAt_eq ((hasDerivAt_pow 2 (dVal (wFn x))).comp x hd) (fun t => rfl) (by ring)
  have hq := hm1.div hd2 (pow_ne_zero 2 hD)
  exact hasDerivAt_eq (hq.mul hwp) (fun t => by unfold fHiDeriv; rfl)
    (by
      dsimp only [Pi.div_apply]
      unfold fHiDeriv2 m2Val
      congr 1
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_eq_div_iff (pow_ne_zero 3 hD) (pow_ne_zero 2 (pow_ne_zero 2 hD))]
      ring)

/-- Cleared defect function `gDefect(x) = (A₂(w) x⁴ + A₀(w) x² + A_{-2}(w)) / 10¹⁸`. -/
noncomputable def gDefect (x : ℝ) : ℝ :=
  (evalPolyZ a2PolyZ (wFn x) / (M18_ROW : ℝ)) * x ^ 4 +
  (evalPolyZ a0PolyZ (wFn x) / (M18_ROW : ℝ)) * x ^ 2 +
  (evalPolyZ am2PolyZ (wFn x) / (M18_ROW : ℝ))

/-- Exact cleared polynomial identity linking `ψ(x) - F_hi''(x)(1 - F_hi(x))` to `gDefect(x)`. -/
lemma cleared_defect_identity {x : ℝ} (hx : x ≠ 0) (hD : dVal (wFn x) ≠ 0) :
    x ^ 2 * (dVal (wFn x)) ^ 4 *
      ((-x * fHiDeriv x - 2 * fHi x) - fHiDeriv2 x * (1 - fHi x)) =
    (wFn x) ^ 2 * gDefect x := by
  set w := wFn x
  have hwp : wDeriv x = (1 / x - x) * w := wDeriv_eq hx
  have hwpp : wDeriv2 x = (x ^ 2 - 3) * w := rfl
  have hM : (M6_ROW : ℝ) ≠ 0 := by unfold M6_ROW; norm_num
  have hM18 : (M18_ROW : ℝ) = (M6_ROW : ℝ) ^ 3 := by unfold M18_ROW M6_ROW; norm_num
  have hq2 := evalPolyZ_drop2 q_div_w2.1 q_div_w2.2.1 w
  have hq0 := evalPolyZ_drop2 q_div_w2.2.2.1 q_div_w2.2.2.2.1 w
  have hqm := evalPolyZ_drop2 q_div_w2.2.2.2.2.1 q_div_w2.2.2.2.2.2 w
  have hEq6 : (M6_ROW_Z : ℝ) = (M6_ROW : ℝ) := rfl
  have hD_eq : evalPolyZ dPolyZ w = (M6_ROW : ℝ) * dVal w := by unfold dVal; field_simp
  have hm1_eq : evalPolyZ m1PolyZ w = (M6_ROW : ℝ) * m1Val w := by rw [m1Val_eq_poly]; field_simp
  have hm2_eq : evalPolyZ m2PolyZ w = (M6_ROW : ℝ) ^ 2 * m2Val w := by rw [m2Val_eq_poly]; field_simp
  have hEvalQ2 : evalPolyZ q2PolyZ w =
      (M6_ROW : ℝ) ^ 3 * (dVal w ^ 2 * w * m1Val w -
        (dVal w - w) * (m2Val w * w ^ 2 + dVal w * m1Val w * w)) := by
    unfold q2PolyZ dmWPolyZ d2PolyZ termM2W2Z termDM1WZ
    simp only [evalPolyZ_sub, evalPolyZ_mul, evalPolyZ_add, evalPolyZ, Int.cast_zero, zero_add,
      mul_zero, add_zero, hEq6, hD_eq, hm1_eq, hm2_eq]
    ring
  have hEvalQ0 : evalPolyZ q0PolyZ w =
      (M6_ROW : ℝ) ^ 3 * (-(dVal w ^ 2 * w * m1Val w) - 2 * dVal w ^ 3 * w -
        (dVal w - w) * (-2 * m2Val w * w ^ 2 - 3 * dVal w * m1Val w * w)) := by
    unfold q0PolyZ dmWPolyZ d3PolyZ d2PolyZ termM2W2Z termDM1WZ
    simp only [evalPolyZ_sub, evalPolyZ_mul, evalPolyZ_add, evalPolyZ_scale, evalPolyZ,
      Int.cast_zero, zero_add, mul_zero, add_zero, hEq6, hD_eq, hm1_eq, hm2_eq]
    push_cast; ring
  have hEvalQm : evalPolyZ qm2PolyZ w =
      (M6_ROW : ℝ) ^ 3 * (-(dVal w - w) * (m2Val w * w ^ 2)) := by
    unfold qm2PolyZ dmWPolyZ termM2W2Z
    simp only [evalPolyZ_scale, evalPolyZ_mul, evalPolyZ_sub, evalPolyZ,
      Int.cast_zero, zero_add, mul_zero, add_zero, hEq6, hD_eq, hm2_eq]
    push_cast; ring
  unfold gDefect a2PolyZ a0PolyZ am2PolyZ
  rw [hM18]
  have hrhs : w ^ 2 * (evalPolyZ (q2PolyZ.drop 2) w / (M6_ROW : ℝ) ^ 3 * x ^ 4 +
      evalPolyZ (q0PolyZ.drop 2) w / (M6_ROW : ℝ) ^ 3 * x ^ 2 +
      evalPolyZ (qm2PolyZ.drop 2) w / (M6_ROW : ℝ) ^ 3) =
      (evalPolyZ q2PolyZ w * x ^ 4 + evalPolyZ q0PolyZ w * x ^ 2 + evalPolyZ qm2PolyZ w) /
        (M6_ROW : ℝ) ^ 3 := by
    rw [hq2, hq0, hqm]; ring
  rw [hrhs, hEvalQ2, hEvalQ0, hEvalQm]
  unfold fHi fHiDeriv fHiDeriv2
  change x ^ 2 * dVal w ^ 4 *
      ((-x * (m1Val w / dVal w ^ 2 * wDeriv x) - 2 * (w / dVal w)) -
        (m2Val w / dVal w ^ 3 * wDeriv x ^ 2 + m1Val w / dVal w ^ 2 * wDeriv2 x) *
          (1 - w / dVal w)) = _
  rw [hwp, hwpp]
  field_simp [hD, hx, hM]
  ring

/-- Exact `C²` cubic inverse-gluing branch `F_lo(x)` on `(0, x₁]`. -/
noncomputable def b0Val : ℝ := fHi x1Val
noncomputable def b1Val : ℝ := -fHiDeriv x1Val
noncomputable def b2Val : ℝ := fHiDeriv2 x1Val / 2

noncomputable def fLo (x : ℝ) : ℝ :=
  b0Val + b1Val * (x1Val - x) + b2Val * (x1Val - x) ^ 2 + g3Val * (x1Val / x - 1) ^ 3

noncomputable def fLoDeriv (x : ℝ) : ℝ :=
  -b1Val - 2 * b2Val * (x1Val - x) - 3 * g3Val * (x1Val / x - 1) ^ 2 * (x1Val / x ^ 2)

noncomputable def fLoDeriv2 (x : ℝ) : ℝ :=
  2 * b2Val + 6 * g3Val * (x1Val / x - 1) * (x1Val ^ 2 / x ^ 4) +
  6 * g3Val * (x1Val / x - 1) ^ 2 * (x1Val / x ^ 3)

/-- Global `C²` row potential `rowF : ℝ → ℝ` glued at `x₁`. -/
noncomputable def rowF (x : ℝ) : ℝ := if x ≤ x1Val then fLo x else fHi x
noncomputable def rowFDeriv (x : ℝ) : ℝ := if x ≤ x1Val then fLoDeriv x else fHiDeriv x
noncomputable def rowFDeriv2 (x : ℝ) : ℝ := if x ≤ x1Val then fLoDeriv2 x else fHiDeriv2 x

lemma hasDerivAt_fLo {x : ℝ} (hx : x ≠ 0) : HasDerivAt fLo (fLoDeriv x) x := by
  have hxm : HasDerivAt (fun t : ℝ => x1Val - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub x1Val
  have h1 : HasDerivAt (fun t : ℝ => b1Val * (x1Val - t)) (-b1Val) x :=
    hasDerivAt_eq (hxm.const_mul b1Val) (fun _ => rfl) (by ring)
  have h2 : HasDerivAt (fun t : ℝ => b2Val * (x1Val - t) ^ 2) (-2 * b2Val * (x1Val - x)) x :=
    hasDerivAt_eq (((hasDerivAt_pow 2 (x1Val - x)).comp x hxm).const_mul b2Val) (fun _ => rfl) (by ring)
  have hinv : HasDerivAt (fun t : ℝ => x1Val / t - 1) (-x1Val / x ^ 2) x := by
    have hq := (hasDerivAt_const x x1Val).div (hasDerivAt_id x) hx
    exact hasDerivAt_eq (hq.sub_const (1 : ℝ)) (fun _ => rfl) (by dsimp only [id_eq]; ring)
  have h3 : HasDerivAt (fun t : ℝ => g3Val * (x1Val / t - 1) ^ 3)
      (-3 * g3Val * (x1Val / x - 1) ^ 2 * (x1Val / x ^ 2)) x :=
    hasDerivAt_eq (((hasDerivAt_pow 3 (x1Val / x - 1)).comp x hinv).const_mul g3Val) (fun _ => rfl) (by ring)
  exact hasDerivAt_eq ((((hasDerivAt_const x b0Val).add h1).add h2).add h3)
    (fun _ => by unfold fLo; rfl) (by unfold fLoDeriv; ring)

lemma hasDerivAt_fLoDeriv {x : ℝ} (hx : x ≠ 0) : HasDerivAt fLoDeriv (fLoDeriv2 x) x := by
  have hxm : HasDerivAt (fun t : ℝ => x1Val - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub x1Val
  have hlin : HasDerivAt (fun t : ℝ => -b1Val - 2 * b2Val * (x1Val - t)) (2 * b2Val) x :=
    hasDerivAt_eq ((hxm.const_mul (2 * b2Val)).const_sub (-b1Val)) (fun _ => rfl) (by ring)
  have hinv : HasDerivAt (fun t : ℝ => x1Val / t - 1) (-x1Val / x ^ 2) x := by
    have hq := (hasDerivAt_const x x1Val).div (hasDerivAt_id x) hx
    exact hasDerivAt_eq (hq.sub_const (1 : ℝ)) (fun _ => rfl) (by dsimp only [id_eq]; ring)
  have hsq : HasDerivAt (fun t : ℝ => (x1Val / t - 1) ^ 2)
      (2 * (x1Val / x - 1) * (-x1Val / x ^ 2)) x :=
    hasDerivAt_eq ((hasDerivAt_pow 2 (x1Val / x - 1)).comp x hinv) (fun _ => rfl) (by ring)
  have hx2 : HasDerivAt (fun t : ℝ => x1Val / t ^ 2) (-2 * x1Val / x ^ 3) x := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hq := (hasDerivAt_const x x1Val).div hp (pow_ne_zero 2 hx)
    exact hasDerivAt_eq hq (fun _ => rfl) (by field_simp; ring)
  have hprod := (hsq.const_mul (3 * g3Val)).mul hx2
  exact hasDerivAt_eq (hlin.sub hprod) (fun _ => by unfold fLoDeriv; rfl)
    (by unfold fLoDeriv2; field_simp; ring)

lemma hasDerivAt_piecewise_glue {gLo gHi : ℝ → ℝ} {c v : ℝ}
    (hval : gLo c = gHi c) (hLo : HasDerivAt gLo v c) (hHi : HasDerivAt gHi v c) :
    HasDerivAt (fun x => if x ≤ c then gLo x else gHi x) v c := by
  have hL : HasDerivWithinAt (fun x => if x ≤ c then gLo x else gHi x) v (Set.Iic c) c :=
    hLo.hasDerivWithinAt.congr (fun x hx => by simp [Set.mem_Iic.mp hx]) (by simp)
  have hR : HasDerivWithinAt (fun x => if x ≤ c then gLo x else gHi x) v (Set.Ici c) c :=
    hHi.hasDerivWithinAt.congr (fun x hx => by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hlt
      · simp [hval]
      · simp [not_le.mpr hlt]) (by simp [hval])
  simpa [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR

lemma hasDerivAt_rowF {x : ℝ} (hx : 0 < x)
    (hD : ∀ t, x1Val ≤ t → dVal (wFn t) ≠ 0) :
    HasDerivAt rowF (rowFDeriv x) x := by
  rcases lt_trichotomy x x1Val with hlt | rfl | hgt
  · have hev : rowF =ᶠ[nhds x] fLo :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht => by simp [rowF, le_of_lt ht]
    have hderiv := (hasDerivAt_fLo hx.ne').congr_of_eventuallyEq hev
    simpa [rowFDeriv, le_of_lt hlt] using hderiv
  · have hval : fLo x1Val = fHi x1Val := by
      unfold fLo b0Val; rw [sub_self, div_self x1Val_pos.ne']; ring
    have hdv : fLoDeriv x1Val = fHiDeriv x1Val := by
      unfold fLoDeriv b1Val; rw [sub_self, div_self x1Val_pos.ne']; ring
    have hglue := hasDerivAt_piecewise_glue hval
      (hdv ▸ hasDerivAt_fLo x1Val_pos.ne') (hasDerivAt_fHi (hD x1Val le_rfl))
    exact hasDerivAt_eq hglue (fun _ => by unfold rowF; rfl) (by simp [rowFDeriv, hdv])
  · have hev : rowF =ᶠ[nhds x] fHi :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht => by simp [rowF, not_le.mpr ht]
    have hderiv := (hasDerivAt_fHi (hD x hgt.le)).congr_of_eventuallyEq hev
    simpa [rowFDeriv, not_le.mpr hgt] using hderiv

lemma hasDerivAt_rowFDeriv {x : ℝ} (hx : 0 < x)
    (hD : ∀ t, x1Val ≤ t → dVal (wFn t) ≠ 0) :
    HasDerivAt rowFDeriv (rowFDeriv2 x) x := by
  rcases lt_trichotomy x x1Val with hlt | rfl | hgt
  · have hev : rowFDeriv =ᶠ[nhds x] fLoDeriv :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht => by simp [rowFDeriv, le_of_lt ht]
    have hderiv := (hasDerivAt_fLoDeriv hx.ne').congr_of_eventuallyEq hev
    simpa [rowFDeriv2, le_of_lt hlt] using hderiv
  · have hval : fLoDeriv x1Val = fHiDeriv x1Val := by
      unfold fLoDeriv b1Val; rw [sub_self, div_self x1Val_pos.ne']; ring
    have hdv : fLoDeriv2 x1Val = fHiDeriv2 x1Val := by
      unfold fLoDeriv2 b2Val; rw [div_self x1Val_pos.ne']; ring
    have hglue := hasDerivAt_piecewise_glue hval
      (hdv ▸ hasDerivAt_fLoDeriv x1Val_pos.ne') (hasDerivAt_fHiDeriv (hD x1Val le_rfl))
    exact hasDerivAt_eq hglue (fun _ => by unfold rowFDeriv; rfl) (by simp [rowFDeriv2, hdv])
  · have hev : rowFDeriv =ᶠ[nhds x] fHiDeriv :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht => by simp [rowFDeriv, not_le.mpr ht]
    have hderiv := (hasDerivAt_fHiDeriv (hD x hgt.le)).congr_of_eventuallyEq hev
    simpa [rowFDeriv2, not_le.mpr hgt] using hderiv

end C10c
