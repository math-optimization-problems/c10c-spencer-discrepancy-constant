module

public import Spencer.PolyArith
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic.NormNum

/-!
# Spencer.BarrierCert

Module 1 of the `C_{10c}` upper bound: exact even degree-12 coordinate barrier
`ρ(u) = ρ₀ - ∑_{m=1}^6 a_m u^{2m}` on `[-1, 1]`, with Bernstein-basis positivity
certificates (degrees 5, 5, 6, 38) for `-ρ''(u) > 0`, `0 ≤ ρ(u) ≤ ρ₀ < 1`,
`(-ρ''(u))(1 - ρ(u)) ≥ 2γ`, and the exact Karamata rounding check `ρ(u_lo) ≥ 1 + δ - 2 ρ₀`.
-/

@[expose] public section

namespace C10c

def M6_NAT : Nat := 1000000
def M6_INT : Int := 1000000
def M12_INT : Int := 1000000000000

/-- Exact rational parameters of the coordinate barrier (common scale `10^6`). -/
def rho0Num : Int := 447266
def gammaNum : Int := 277680
def deltaNum : Int := 243470
def uLoNum : Int := 448758

def aPolyScaled : List Int := [502423, -76317, 33153, -18587, 8503, -1909]

noncomputable def rho0Val : ℝ := (rho0Num : ℝ) / (M6_NAT : ℝ)
noncomputable def gammaVal : ℝ := (gammaNum : ℝ) / (M6_NAT : ℝ)
noncomputable def deltaVal : ℝ := (deltaNum : ℝ) / (M6_NAT : ℝ)
noncomputable def uLoVal : ℝ := (uLoNum : ℝ) / (M6_NAT : ℝ)

/-- Karamata stopping floor `k = ⌊(1 + δ) / ρ₀⌋ = 2`. -/
def kStop : Nat := 2

/-- Certified Karamata rounding constant `B_kar = 2 + (1 - u_lo)`. -/
noncomputable def bKarVal : ℝ := (kStop : ℝ) + (1 - uLoVal)

/-- Scaled integer polynomials in `t = u²`:
- `rhoPolyZ`: `10⁶ ρ(√t)` (degree 6)
- `qPolyZ`: `10⁶ ρ(√t) / (1 - t)` (degree 5)
- `oneMinusRhoZ`: `10⁶ (1 - ρ(√t))` (degree 6)
- `nrppPolyZ`: `10⁶ (-ρ''(√t))` (degree 5)
- `budPolyZ`: `10¹² ((-ρ''(√t))(1 - ρ(√t)) - 2γ)` (degree 11). -/
def rhoPolyZ : List Int :=
  [447266, -502423, 76317, -33153, 18587, -8503, 1909]

def qPolyZ : List Int :=
  [447266, -55157, 21160, -11993, 6594, -1909]

def oneMinusRhoZ : List Int :=
  polySubZ [M6_INT] rhoPolyZ

def nrppPolyZ : List Int :=
  [1004846, -915804, 994590, -1040872, 765270, -251988]

def budPolyZ : List Int :=
  polySubZ (polyMulZ nrppPolyZ oneMinusRhoZ) [2 * gammaNum * M6_INT]

/-- Even degree-12 coordinate barrier `ρ(u) = evalPolyZ rhoPolyZ (u²) / 10⁶`. -/
noncomputable def rho (u : ℝ) : ℝ :=
  evalPolyZ rhoPolyZ (u ^ 2) / (M6_NAT : ℝ)

/-- First derivative `ρ'(u) = 2u · evalPolyZ (polyDerivZ rhoPolyZ) (u²) / 10⁶`. -/
noncomputable def rhoDeriv (u : ℝ) : ℝ :=
  2 * u * evalPolyZ (polyDerivZ rhoPolyZ) (u ^ 2) / (M6_NAT : ℝ)

/-- Second derivative `ρ''(u) = -evalPolyZ nrppPolyZ (u²) / 10⁶`. -/
noncomputable def rhoDeriv2 (u : ℝ) : ℝ :=
  -(evalPolyZ nrppPolyZ (u ^ 2) / (M6_NAT : ℝ))

private lemma rho_factored_poly :
    polyMulZ [1, -1] qPolyZ = rhoPolyZ := by decide

private lemma nrpp_poly_ident :
    polyAddZ (polyScaleZ 2 (polyDerivZ rhoPolyZ))
      (0 :: polyScaleZ 4 (polyDerivZ (polyDerivZ rhoPolyZ))) =
    polyScaleZ (-1) nrppPolyZ := by decide

private lemma nrpp_bern_ok :
    (monoToBernZ 5 nrppPolyZ).length = 6 ∧
    (monoToBernZ 5 nrppPolyZ).all (fun c => decide (0 < c)) = true := by decide

private lemma q_bern_ok :
    (monoToBernZ 5 qPolyZ).length = 6 ∧
    (monoToBernZ 5 qPolyZ).all (fun c => decide (0 < c)) = true := by decide

private lemma oneMinusRho_bern_ok :
    (monoToBernZ 6 oneMinusRhoZ).length = 7 ∧
    (monoToBernZ 6 oneMinusRhoZ).all (fun c => decide (0 < c)) = true := by decide

private lemma bud_bern_ok :
    (monoToBernZ 38 budPolyZ).length = 39 ∧
    (monoToBernZ 38 budPolyZ).all (fun c => decide (0 < c)) = true := by decide

lemma rho0Val_pos : 0 < rho0Val := by unfold rho0Val rho0Num M6_NAT; norm_num
lemma rho0Val_lt_one : rho0Val < 1 := by unfold rho0Val rho0Num M6_NAT; norm_num
lemma gammaVal_pos : 0 < gammaVal := by unfold gammaVal gammaNum M6_NAT; norm_num
lemma deltaVal_pos : 0 < deltaVal := by unfold deltaVal deltaNum M6_NAT; norm_num
lemma uLoVal_bounds : 0 ≤ uLoVal ∧ uLoVal ≤ 1 := by
  unfold uLoVal uLoNum M6_NAT; constructor <;> norm_num

lemma rho_even (u : ℝ) : rho (-u) = rho u := by
  simp [rho]

lemma rho_zero : rho 0 = rho0Val := by
  simp [rho, rhoPolyZ, evalPolyZ, rho0Val, rho0Num]

lemma rho_one : rho 1 = 0 := by
  unfold rho rhoPolyZ M6_NAT
  simp only [evalPolyZ]
  norm_num

lemma rho_neg_one : rho (-1) = 0 := by
  rw [rho_even, rho_one]

lemma rhoDeriv_zero : rhoDeriv 0 = 0 := by
  simp [rhoDeriv]

lemma hasDerivAt_rho (u : ℝ) : HasDerivAt rho (rhoDeriv u) u := by
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have hcomp := HasDerivAt.comp u (hasDerivAt_evalPolyZ rhoPolyZ (u ^ 2)) hsq
  have hcomp' : HasDerivAt (fun x : ℝ => evalPolyZ rhoPolyZ (x ^ 2))
      (evalPolyZ (polyDerivZ rhoPolyZ) (u ^ 2) * (2 * u)) u := hcomp
  have hdiv : HasDerivAt rho (evalPolyZ (polyDerivZ rhoPolyZ) (u ^ 2) * (2 * u) / (M6_NAT : ℝ)) u :=
    hcomp'.div_const (M6_NAT : ℝ)
  convert hdiv using 1
  unfold rhoDeriv; ring

lemma hasDerivAt_rhoDeriv (u : ℝ) : HasDerivAt rhoDeriv (rhoDeriv2 u) u := by
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have h2u : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have hcomp := HasDerivAt.comp u (hasDerivAt_evalPolyZ (polyDerivZ rhoPolyZ) (u ^ 2)) hsq
  have hcomp' : HasDerivAt (fun x : ℝ => evalPolyZ (polyDerivZ rhoPolyZ) (x ^ 2))
      (evalPolyZ (polyDerivZ (polyDerivZ rhoPolyZ)) (u ^ 2) * (2 * u)) u := hcomp
  have hmul : HasDerivAt (fun x : ℝ => 2 * x * evalPolyZ (polyDerivZ rhoPolyZ) (x ^ 2))
      (2 * evalPolyZ (polyDerivZ rhoPolyZ) (u ^ 2) +
        2 * u * (evalPolyZ (polyDerivZ (polyDerivZ rhoPolyZ)) (u ^ 2) * (2 * u))) u :=
    h2u.mul hcomp'
  have hdiv : HasDerivAt rhoDeriv
      ((2 * evalPolyZ (polyDerivZ rhoPolyZ) (u ^ 2) +
        2 * u * (evalPolyZ (polyDerivZ (polyDerivZ rhoPolyZ)) (u ^ 2) * (2 * u))) / (M6_NAT : ℝ)) u :=
    hmul.div_const (M6_NAT : ℝ)
  convert hdiv using 1
  have hid := congrArg (fun p => evalPolyZ p (u ^ 2)) nrpp_poly_ident
  simp only [evalPolyZ_add, evalPolyZ_scale, evalPolyZ, Int.cast_zero, zero_add] at hid
  push_cast at hid
  unfold rhoDeriv2
  have hnum : 2 * evalPolyZ (polyDerivZ rhoPolyZ) (u ^ 2) +
      2 * u * (evalPolyZ (polyDerivZ (polyDerivZ rhoPolyZ)) (u ^ 2) * (2 * u)) =
      -evalPolyZ nrppPolyZ (u ^ 2) := by
    linarith
  rw [hnum, neg_div]

lemma neg_rhoDeriv2_pos {u : ℝ} (hu : |u| ≤ 1) : 0 < -rhoDeriv2 u := by
  have ht0 : 0 ≤ u ^ 2 := sq_nonneg u
  have ht1 : u ^ 2 ≤ 1 := by nlinarith [abs_le.mp hu]
  have hp : 0 < evalPolyZ nrppPolyZ (u ^ 2) :=
    evalPolyZ_pos_on_unit_of_bern (by decide) nrpp_bern_ok.1 nrpp_bern_ok.2 ht0 ht1
  unfold rhoDeriv2
  rw [neg_neg]
  exact div_pos hp (by unfold M6_NAT; norm_num)

lemma rho_nonneg {u : ℝ} (hu : |u| ≤ 1) : 0 ≤ rho u := by
  have ht0 : 0 ≤ u ^ 2 := sq_nonneg u
  have ht1 : u ^ 2 ≤ 1 := by nlinarith [abs_le.mp hu]
  have hq : 0 < evalPolyZ qPolyZ (u ^ 2) :=
    evalPolyZ_pos_on_unit_of_bern (by decide) q_bern_ok.1 q_bern_ok.2 ht0 ht1
  have hfac := congrArg (fun p => evalPolyZ p (u ^ 2)) rho_factored_poly
  rw [evalPolyZ_mul] at hfac
  have h1mt : evalPolyZ [1, -1] (u ^ 2) = 1 - u ^ 2 := by
    simp [evalPolyZ]; ring
  rw [h1mt] at hfac
  unfold rho
  rw [← hfac]
  exact div_nonneg (mul_nonneg (by linarith) hq.le) (by unfold M6_NAT; norm_num)

lemma rho_pos_of_abs_lt_one {u : ℝ} (hu : |u| < 1) : 0 < rho u := by
  have ht0 : 0 ≤ u ^ 2 := sq_nonneg u
  have ht1 : u ^ 2 < 1 := by nlinarith [abs_lt.mp hu]
  have hq : 0 < evalPolyZ qPolyZ (u ^ 2) :=
    evalPolyZ_pos_on_unit_of_bern (by decide) q_bern_ok.1 q_bern_ok.2 ht0 ht1.le
  have hfac := congrArg (fun p => evalPolyZ p (u ^ 2)) rho_factored_poly
  rw [evalPolyZ_mul] at hfac
  have h1mt : evalPolyZ [1, -1] (u ^ 2) = 1 - u ^ 2 := by
    simp [evalPolyZ]; ring
  rw [h1mt] at hfac
  unfold rho
  rw [← hfac]
  exact div_pos (mul_pos (by linarith) hq) (by unfold M6_NAT; norm_num)

lemma rho_lt_one {u : ℝ} (hu : |u| ≤ 1) : rho u < 1 := by
  have ht0 : 0 ≤ u ^ 2 := sq_nonneg u
  have ht1 : u ^ 2 ≤ 1 := by nlinarith [abs_le.mp hu]
  have h1 : 0 < evalPolyZ oneMinusRhoZ (u ^ 2) :=
    evalPolyZ_pos_on_unit_of_bern (by decide) oneMinusRho_bern_ok.1 oneMinusRho_bern_ok.2 ht0 ht1
  unfold oneMinusRhoZ at h1
  rw [evalPolyZ_sub] at h1
  simp only [evalPolyZ, mul_zero, add_zero] at h1
  unfold rho
  have hM : (0 : ℝ) < (M6_NAT : ℝ) := by unfold M6_NAT; norm_num
  have hEq : (M6_INT : ℝ) = (M6_NAT : ℝ) := rfl
  rw [div_lt_one hM, ← hEq]
  linarith

lemma rho_budget {u : ℝ} (hu : |u| ≤ 1) :
    2 * gammaVal ≤ (-rhoDeriv2 u) * (1 - rho u) := by
  have ht0 : 0 ≤ u ^ 2 := sq_nonneg u
  have ht1 : u ^ 2 ≤ 1 := by nlinarith [abs_le.mp hu]
  have hbud : 0 < evalPolyZ budPolyZ (u ^ 2) :=
    evalPolyZ_pos_on_unit_of_bern (by decide) bud_bern_ok.1 bud_bern_ok.2 ht0 ht1
  unfold budPolyZ oneMinusRhoZ at hbud
  rw [evalPolyZ_sub, evalPolyZ_mul, evalPolyZ_sub] at hbud
  simp only [evalPolyZ, mul_zero, add_zero] at hbud
  unfold gammaVal rhoDeriv2 rho
  rw [neg_neg]
  have hM : (0 : ℝ) < (M6_NAT : ℝ) := by unfold M6_NAT; norm_num
  have hEq : (M6_INT : ℝ) = (M6_NAT : ℝ) := rfl
  have hmul : 2 * (gammaNum : ℝ) * (M6_NAT : ℝ) <
      evalPolyZ nrppPolyZ (u ^ 2) * ((M6_NAT : ℝ) - evalPolyZ rhoPolyZ (u ^ 2)) := by
    push_cast at hbud
    rw [hEq] at hbud
    linarith
  have hdiv : 2 * (gammaNum : ℝ) / (M6_NAT : ℝ) ≤
      evalPolyZ nrppPolyZ (u ^ 2) / (M6_NAT : ℝ) * (1 - evalPolyZ rhoPolyZ (u ^ 2) / (M6_NAT : ℝ)) := by
    have hM2 : (0 : ℝ) < (M6_NAT : ℝ) * (M6_NAT : ℝ) := mul_pos hM hM
    rw [show evalPolyZ nrppPolyZ (u ^ 2) / (M6_NAT : ℝ) *
        (1 - evalPolyZ rhoPolyZ (u ^ 2) / (M6_NAT : ℝ)) =
        evalPolyZ nrppPolyZ (u ^ 2) * ((M6_NAT : ℝ) - evalPolyZ rhoPolyZ (u ^ 2)) /
        ((M6_NAT : ℝ) * (M6_NAT : ℝ)) by field_simp]
    rw [show 2 * (gammaNum : ℝ) / (M6_NAT : ℝ) =
        2 * (gammaNum : ℝ) * (M6_NAT : ℝ) / ((M6_NAT : ℝ) * (M6_NAT : ℝ)) by field_simp]
    exact div_le_div_of_nonneg_right hmul.le hM2.le
  rw [mul_div_assoc] at hdiv
  exact hdiv

lemma rho_strictAntiOn_unit : StrictAntiOn rho (Set.Icc 0 1) := by
  have hderiv_neg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, rhoDeriv x < 0 := by
    intro x hx
    have hanti : StrictAntiOn rhoDeriv (Set.Icc 0 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      · exact fun y _ => (hasDerivAt_rhoDeriv y).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        rw [(hasDerivAt_rhoDeriv y).deriv]
        have hpos := neg_rhoDeriv2_pos (u := y) (by rw [abs_of_nonneg hy.1.le]; exact hy.2.le)
        linarith
    have := hanti ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    simpa [rhoDeriv_zero] using this
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
  · exact fun y _ => (hasDerivAt_rho y).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    rw [(hasDerivAt_rho y).deriv]
    exact hderiv_neg y hy

lemma rho_concaveOn_unit : ConcaveOn ℝ (Set.Icc 0 1) rho := by
  have hd1 : deriv rho = rhoDeriv := funext fun t => (hasDerivAt_rho t).deriv
  apply concaveOn_of_deriv2_nonpos (convex_Icc 0 1)
  · exact fun y _ => (hasDerivAt_rho y).continuousAt.continuousWithinAt
  · exact fun y _ => (hasDerivAt_rho y).differentiableAt.differentiableWithinAt
  · rw [hd1]; exact fun y _ => (hasDerivAt_rhoDeriv y).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    rw [Function.iterate_succ_apply', Function.iterate_one, hd1, (hasDerivAt_rhoDeriv y).deriv]
    have hpos := neg_rhoDeriv2_pos (u := y) (by rw [abs_of_nonneg hy.1.le]; exact hy.2.le)
    linarith

lemma rho_le_rho0 {u : ℝ} (hu : |u| ≤ 1) : rho u ≤ rho0Val := by
  have h1 : rho |u| ≤ rho 0 := by
    rcases eq_or_lt_of_le (abs_nonneg u) with h0 | hpos
    · rw [← h0]
    · exact (rho_strictAntiOn_unit ⟨le_rfl, zero_le_one⟩ ⟨abs_nonneg u, hu⟩ hpos).le
  have heq : rho |u| = rho u := by
    rcases le_or_gt 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, rho_even]
  rw [heq, rho_zero] at h1
  exact h1

/-- Exact rational Karamata check: `1 + δ - 2 ρ₀ ≤ ρ(u_lo)` and `0 ≤ 1 + δ - 2 ρ₀ < ρ₀`. -/
lemma karamata_check :
    1 + deltaVal - (kStop : ℝ) * rho0Val ≤ rho uLoVal ∧
    1 + deltaVal - (kStop : ℝ) * rho0Val < rho0Val := by
  unfold deltaVal rho0Val rho uLoVal rhoPolyZ kStop
    deltaNum rho0Num uLoNum M6_NAT
  simp only [evalPolyZ]
  constructor <;> norm_num

end C10c
