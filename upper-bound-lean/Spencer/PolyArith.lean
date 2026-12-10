module

public import Spencer.IntervalArith
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Spencer.PolyArith

Pure `List Int` polynomial algebra (low-to-high coefficient representation), interval Horner
evaluation, formal differentiation over `ℝ`, and a Bernstein-basis positivity engine on `[0, 1]`.
-/

@[expose] public section

namespace C10c

/-- Horner evaluation of a low-to-high integer polynomial `[c₀, c₁, …]` at `x : ℝ`. -/
def evalPolyZ : List Int → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * evalPolyZ cs x

def polyAddZ : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAddZ as bs

def polyScaleZ (k : Int) (p : List Int) : List Int :=
  p.map (fun c => k * c)

def polySubZ (p q : List Int) : List Int :=
  polyAddZ p (polyScaleZ (-1) q)

def polyMulZ : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q => polyAddZ (polyScaleZ a q) (0 :: polyMulZ as q)

def polyDerivAux : Nat → List Int → List Int
  | _, [] => []
  | k, c :: cs => (c * Int.ofNat k) :: polyDerivAux (k + 1) cs

/-- Formal derivative of a low-to-high integer polynomial. -/
def polyDerivZ : List Int → List Int
  | [] => []
  | _ :: cs => polyDerivAux 1 cs

lemma evalPolyZ_add (p q : List Int) (x : ℝ) :
    evalPolyZ (polyAddZ p q) x = evalPolyZ p x + evalPolyZ q x := by
  induction p generalizing q with
  | nil => simp [polyAddZ, evalPolyZ]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddZ, evalPolyZ]
    | cons b bs =>
      simp only [polyAddZ, evalPolyZ, Int.cast_add, ih bs]
      ring

lemma evalPolyZ_scale (k : Int) (p : List Int) (x : ℝ) :
    evalPolyZ (polyScaleZ k p) x = (k : ℝ) * evalPolyZ p x := by
  induction p with
  | nil => simp [polyScaleZ, evalPolyZ]
  | cons a as ih =>
    unfold polyScaleZ at ih ⊢
    simp only [List.map_cons, evalPolyZ, Int.cast_mul, ih]
    ring

lemma evalPolyZ_sub (p q : List Int) (x : ℝ) :
    evalPolyZ (polySubZ p q) x = evalPolyZ p x - evalPolyZ q x := by
  unfold polySubZ
  rw [evalPolyZ_add, evalPolyZ_scale]
  push_cast; ring

lemma evalPolyZ_mul (p q : List Int) (x : ℝ) :
    evalPolyZ (polyMulZ p q) x = evalPolyZ p x * evalPolyZ q x := by
  induction p with
  | nil => simp [polyMulZ, evalPolyZ]
  | cons a as ih =>
    simp only [polyMulZ, evalPolyZ_add, evalPolyZ_scale, evalPolyZ, Int.cast_zero, zero_add, ih]
    ring

lemma evalPolyZ_drop2 {p : List Int} (h0 : p.getD 0 0 = 0) (h1 : p.getD 1 0 = 0) (x : ℝ) :
    evalPolyZ p x = x ^ 2 * evalPolyZ (p.drop 2) x := by
  cases p with
  | nil => simp [evalPolyZ]
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [List.getD_cons_zero] at h0
      simp [evalPolyZ, h0]
    | cons b bs =>
      simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1
      simp only [evalPolyZ, List.drop_succ_cons, List.drop_zero, h0, h1, Int.cast_zero, zero_add]
      ring

private lemma evalPolyZ_derivAux (p : List Int) (k : Nat) (x : ℝ) :
    evalPolyZ (polyDerivAux (k + 1) p) x =
      evalPolyZ (polyDerivAux k p) x + evalPolyZ p x := by
  induction p generalizing k with
  | nil => simp [polyDerivAux, evalPolyZ]
  | cons c cs ih =>
    simp only [polyDerivAux, evalPolyZ, Int.ofNat_eq_natCast, ih (k + 1)]
    push_cast; ring

lemma hasDerivAt_evalPolyZ (p : List Int) (x : ℝ) :
    HasDerivAt (evalPolyZ p) (evalPolyZ (polyDerivZ p) x) x := by
  induction p with
  | nil =>
    simpa [evalPolyZ, polyDerivZ] using hasDerivAt_const x (0 : ℝ)
  | cons c cs ih =>
    have hmul : HasDerivAt (fun t => t * evalPolyZ cs t)
        (1 * evalPolyZ cs x + x * evalPolyZ (polyDerivZ cs) x) x :=
      (hasDerivAt_id x).mul ih
    have hadd : HasDerivAt (fun t => (c : ℝ) + t * evalPolyZ cs t)
        (0 + (1 * evalPolyZ cs x + x * evalPolyZ (polyDerivZ cs) x)) x :=
      (hasDerivAt_const x (c : ℝ)).add hmul
    have hval : evalPolyZ (polyDerivZ (c :: cs)) x =
        0 + (1 * evalPolyZ cs x + x * evalPolyZ (polyDerivZ cs) x) := by
      cases cs with
      | nil => simp [polyDerivZ, polyDerivAux, evalPolyZ]
      | cons d ds =>
        simp only [polyDerivZ, polyDerivAux, evalPolyZ]
        rw [evalPolyZ_derivAux ds 1 x]
        push_cast; ring
    rw [hval]
    exact hadd

/-- Interval Horner evaluation of a low-to-high interval polynomial. -/
def polyEvalIv : List Iv → Iv → Iv
  | [], _ => Iv.zero
  | c :: cs, w =>
    forceIv w fun w =>
      forceIv (polyEvalIv cs w) fun r =>
        c.add (w.mul r)

/-- Convert a scaled integer polynomial `p / den` into an interval polynomial. -/
def scalePolyIv (p : List Int) (den : Nat) : List Iv :=
  p.map (fun c => Iv.ofRat c den)

lemma polyEvalIv_contains (p : List Int) {den : Nat} (hden : 0 < den) {w : Iv} {x : ℝ}
    (hw : w.contains x) :
    (polyEvalIv (scalePolyIv p den) w).contains (evalPolyZ p x / (den : ℝ)) := by
  induction p with
  | nil =>
    simpa [scalePolyIv, polyEvalIv, evalPolyZ] using Iv.zero_contains
  | cons c cs ih =>
    simp only [scalePolyIv, List.map_cons, polyEvalIv, forceIv_eq, evalPolyZ]
    have hstep : (c : ℝ) / (den : ℝ) + x * (evalPolyZ cs x / (den : ℝ)) =
        ((c : ℝ) + x * evalPolyZ cs x) / (den : ℝ) := by
      have hd : (den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hden).ne'
      field_simp
    rw [← hstep]
    exact Iv.add_contains (Iv.ofRat_contains c hden) (Iv.mul_contains hw ih)

/-! ### Bernstein Basis Positivity Engine on `[0, 1]` -/

/-- Evaluate a Bernstein-weighted coefficient list `∑_{k=0}^D b_k t^k (1 - t)^{D - k}`. -/
def evalBernZ : Nat → List Int → ℝ → ℝ
  | _, [], _ => 0
  | D, b :: bs, t => (b : ℝ) * (1 - t) ^ D + t * evalBernZ (D - 1) bs t

/-- Degree elevation by 1 in the unnormalized Bernstein basis `t^k (1 - t)^{D - k}`. -/
def elevateBern1 (bs : List Int) : List Int :=
  polyAddZ bs (0 :: bs)

def elevateBernN : Nat → List Int → List Int
  | 0, bs => bs
  | n + 1, bs => elevateBernN n (elevateBern1 bs)

/-- Convert a monomial integer polynomial of degree `≤ D` to unnormalized Bernstein degree `D`. -/
def monoToBernZ : Nat → List Int → List Int
  | _, [] => []
  | 0, c :: _ => [c]
  | d + 1, c :: cs => polyAddZ (elevateBernN (d + 1) [c]) (0 :: monoToBernZ d cs)

lemma evalBernZ_add (D : Nat) (p q : List Int) (t : ℝ) :
    evalBernZ D (polyAddZ p q) t = evalBernZ D p t + evalBernZ D q t := by
  induction p generalizing D q with
  | nil => simp [polyAddZ, evalBernZ]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddZ, evalBernZ]
    | cons b bs =>
      simp only [polyAddZ, evalBernZ, Int.cast_add, ih (D - 1) bs]
      ring

private lemma polyAddZ_length (p q : List Int) :
    (polyAddZ p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyAddZ]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddZ]
    | cons b bs => simp [polyAddZ, ih bs, Nat.succ_max_succ]

lemma evalBernZ_succ (D : Nat) (bs : List Int) (hlen : bs.length ≤ D + 1) (t : ℝ) :
    evalBernZ (D + 1) bs t = (1 - t) * evalBernZ D bs t := by
  induction bs generalizing D with
  | nil => simp [evalBernZ]
  | cons a as ih =>
    cases D with
    | zero =>
      cases as with
      | nil => simp [evalBernZ]; ring
      | cons _ _ => simp at hlen
    | succ d =>
      simp only [evalBernZ, Nat.add_sub_cancel]
      have hlen' : as.length ≤ d + 1 := by simp at hlen; omega
      rw [ih d hlen']
      ring

lemma evalBernZ_elevate1 (D : Nat) (bs : List Int) (hlen : bs.length ≤ D + 1) (t : ℝ) :
    evalBernZ (D + 1) (elevateBern1 bs) t = evalBernZ D bs t := by
  unfold elevateBern1
  rw [evalBernZ_add, evalBernZ_succ D bs hlen]
  simp only [evalBernZ, Nat.add_sub_cancel, Int.cast_zero, zero_mul, zero_add]
  ring

lemma evalBernZ_elevateN (n D : Nat) (bs : List Int) (hlen : bs.length ≤ D + 1) (t : ℝ) :
    evalBernZ (D + n) (elevateBernN n bs) t = evalBernZ D bs t := by
  induction n generalizing D bs with
  | zero => simp [elevateBernN]
  | succ k ih =>
    simp only [elevateBernN]
    have hlen1 : (elevateBern1 bs).length ≤ (D + 1) + 1 := by
      unfold elevateBern1; rw [polyAddZ_length]; simp; omega
    have hstep := ih (D + 1) (elevateBern1 bs) hlen1
    have hadd : D + (k + 1) = (D + 1) + k := by omega
    rw [hadd, hstep, evalBernZ_elevate1 D bs hlen]

lemma evalBernZ_monoToBernZ (D : Nat) (p : List Int) (hlen : p.length ≤ D + 1) (t : ℝ) :
    evalBernZ D (monoToBernZ D p) t = evalPolyZ p t := by
  induction D generalizing p with
  | zero =>
    cases p with
    | nil => simp [monoToBernZ, evalBernZ, evalPolyZ]
    | cons c cs =>
      cases cs with
      | nil => simp [monoToBernZ, evalBernZ, evalPolyZ]
      | cons _ _ => simp at hlen
  | succ d ih =>
    cases p with
    | nil => simp [monoToBernZ, evalBernZ, evalPolyZ]
    | cons c cs =>
      simp only [monoToBernZ, evalPolyZ]
      rw [evalBernZ_add]
      have hconst := evalBernZ_elevateN (d + 1) 0 [c] (by simp) t
      simp only [zero_add, evalBernZ, pow_zero, mul_one, mul_zero, add_zero] at hconst
      rw [hconst]
      simp only [evalBernZ, Nat.add_sub_cancel, Int.cast_zero, zero_mul, zero_add]
      have hlen' : cs.length ≤ d + 1 := by simp at hlen; omega
      rw [ih cs hlen']

lemma evalBernZ_pos_of_all_pos (D : Nat) (bs : List Int) (hlen : bs.length = D + 1)
    (hpos : ∀ b ∈ bs, (0 : Int) < b) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < evalBernZ D bs t := by
  induction D generalizing bs with
  | zero =>
    cases bs with
    | nil => simp at hlen
    | cons b rest =>
      cases rest with
      | nil =>
        simp only [evalBernZ, pow_zero, mul_one, mul_zero, add_zero]
        exact Int.cast_pos.mpr (hpos b (by simp))
      | cons _ _ => simp at hlen
  | succ d ih =>
    cases bs with
    | nil => simp at hlen
    | cons b rest =>
      simp only [evalBernZ, Nat.add_sub_cancel]
      have hb : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr (hpos b (by simp))
      have hrest : 0 < evalBernZ d rest t :=
        ih rest (by simp at hlen; omega) (fun x hx => hpos x (by simp [hx]))
      have h1mt : 0 ≤ 1 - t := by linarith
      have hterm1 : 0 ≤ (b : ℝ) * (1 - t) ^ (d + 1) := by positivity
      have hterm2 : 0 ≤ t * evalBernZ d rest t := mul_nonneg ht0 hrest.le
      rcases eq_or_lt_of_le ht0 with rfl | htpos
      · simp only [sub_zero, one_pow, mul_one, zero_mul, add_zero]; exact hb
      · linarith [mul_pos htpos hrest]

lemma evalPolyZ_pos_on_unit_of_bern {D : Nat} {p : List Int} (hlen : p.length ≤ D + 1)
    (hb_len : (monoToBernZ D p).length = D + 1)
    (hb_pos : (monoToBernZ D p).all (fun c => decide (0 < c)) = true)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < evalPolyZ p t := by
  rw [← evalBernZ_monoToBernZ D p hlen t]
  apply evalBernZ_pos_of_all_pos D (monoToBernZ D p) hb_len _ ht0 ht1
  intro b hb
  have h := List.all_eq_true.mp hb_pos b hb
  exact of_decide_eq_true h

end C10c
