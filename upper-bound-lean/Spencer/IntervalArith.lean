module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Spencer.IntervalArith

Self-contained 52-bit fixed-point integer interval arithmetic (`S = 2^52`) using native `Nat.div`
and pure `List Int` polynomial algebra, with soundness lemmas over `ℝ` for `exp(-z)` and Horner
evaluation.
-/

@[expose] public section

namespace C10c

def S_NAT : Nat := 4503599627370496
def S_INT : Int := 4503599627370496

lemma S_NAT_pos : 0 < S_NAT := by decide

lemma S_REAL_pos : (0 : ℝ) < (S_NAT : ℝ) := Nat.cast_pos.mpr S_NAT_pos

/-- Floor division `⌊a / d⌋` toward `-∞` for `d > 0` using native `Nat.div`. -/
@[inline] def floorDivNat (a : Int) (d : Nat) : Int :=
  match a with
  | Int.ofNat m => Int.ofNat (m / d)
  | Int.negSucc m => Int.negSucc (m / d)

/-- Ceiling division `⌈a / d⌉ = -⌊(-a) / d⌋` toward `+∞` for `d > 0`. -/
@[inline] def ceilDivNat (a : Int) (d : Nat) : Int :=
  -floorDivNat (-a) d

private lemma floorDivNat_mul_le (a : Int) {d : Nat} (hd : 0 < d) :
    floorDivNat a d * (d : Int) ≤ a := by
  cases a with
  | ofNat m =>
    simp only [floorDivNat, Int.ofNat_eq_natCast]
    exact_mod_cast Nat.div_mul_le_self m d
  | negSucc m =>
    simp only [floorDivNat, Int.negSucc_eq]
    have hdm : d * (m / d) + m % d = m := Nat.div_add_mod m d
    have hmod : m % d < d := Nat.mod_lt m hd
    have hle : m + 1 ≤ (m / d + 1) * d := by nlinarith
    have hleZ : ((m + 1 : Nat) : Int) ≤ (((m / d + 1) * d : Nat) : Int) := by exact_mod_cast hle
    simp only [Int.natCast_add, Int.natCast_mul, Nat.cast_one] at hleZ
    linarith

lemma floorDivNat_le (a : Int) {d : Nat} (hd : 0 < d) :
    (floorDivNat a d : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hdr : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [le_div_iff₀ hdr]
  have hm : ((floorDivNat a d * (d : Int) : Int) : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast floorDivNat_mul_le a hd
  simpa using hm

lemma le_ceilDivNat (a : Int) {d : Nat} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (ceilDivNat a d : ℝ) := by
  unfold ceilDivNat
  have hfl := floorDivNat_le (-a) hd
  push_cast at hfl ⊢
  rw [neg_div] at hfl
  linarith

private lemma lt_floorDivNat_succ_mul (a : Int) {d : Nat} (hd : 0 < d) :
    a < (floorDivNat a d + 1) * (d : Int) := by
  cases a with
  | ofNat m =>
    simp only [floorDivNat, Int.ofNat_eq_natCast]
    have hdm : d * (m / d) + m % d = m := Nat.div_add_mod m d
    have hmod : m % d < d := Nat.mod_lt m hd
    have hlt : m < (m / d + 1) * d := by nlinarith
    have hltZ : (m : Int) < (((m / d + 1) * d : Nat) : Int) := by exact_mod_cast hlt
    simp only [Int.natCast_mul, Int.natCast_add, Nat.cast_one] at hltZ
    exact hltZ
  | negSucc m =>
    simp only [floorDivNat, Int.negSucc_eq]
    have hle : m / d * d ≤ m := Nat.div_mul_le_self m d
    have hleZ : (((m / d * d : Nat) : Int)) ≤ (m : Int) := by exact_mod_cast hle
    simp only [Int.natCast_mul] at hleZ
    linarith

lemma ceilDivNat_le_of_le_mul {a b : Int} {d : Nat} (hd : 0 < d) (h : a ≤ b * (d : Int)) :
    ceilDivNat a d ≤ b := by
  unfold ceilDivNat
  have hlt := lt_floorDivNat_succ_mul (-a) hd
  have hdZ : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hd
  nlinarith

/-- Closed dyadic interval `[lo / 2^52, hi / 2^52]`. -/
structure Iv where
  lo : Int
  hi : Int
deriving Repr, DecidableEq, Inhabited

/-- Kernel-strict forcing combinators eliminating call-by-name thunk duplication in `decide`. -/
def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | Nat.succ m => k (Nat.succ m)

def forceInt {α : Type} (z : Int) (k : Int → α) : α :=
  match z with
  | Int.ofNat n => forceNat n fun n' => k (Int.ofNat n')
  | Int.negSucc n => forceNat n fun n' => k (Int.negSucc n')

def forceIv {α : Type} (a : Iv) (k : Iv → α) : α :=
  forceInt a.lo fun lo => forceInt a.hi fun hi => k ⟨lo, hi⟩

@[simp] lemma forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

@[simp] lemma forceInt_eq {α : Type} (z : Int) (k : Int → α) : forceInt z k = k z := by
  cases z <;> simp [forceInt]

@[simp] lemma forceIv_eq {α : Type} (a : Iv) (k : Iv → α) : forceIv a k = k a := by
  cases a; simp [forceIv]

/-- Real value `n / 2^52`. -/
noncomputable def ivVal (n : Int) : ℝ :=
  (n : ℝ) / (S_NAT : ℝ)

/-- Interval containment predicate `x ∈ [iv.lo / 2^52, iv.hi / 2^52]`. -/
def Iv.contains (iv : Iv) (x : ℝ) : Prop :=
  ivVal iv.lo ≤ x ∧ x ≤ ivVal iv.hi

@[inline] def Iv.zero : Iv := ⟨0, 0⟩
@[inline] def Iv.one : Iv := ⟨S_INT, S_INT⟩

@[inline] def Iv.ofInt (k : Int) : Iv := ⟨k * S_INT, k * S_INT⟩

@[inline] def Iv.ofRat (p : Int) (q : Nat) : Iv :=
  let sc := p * S_INT
  ⟨floorDivNat sc q, ceilDivNat sc q⟩

@[inline] def Iv.neg (a : Iv) : Iv := ⟨-a.hi, -a.lo⟩
@[inline] def Iv.add (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩
@[inline] def Iv.sub (a b : Iv) : Iv := ⟨a.lo - b.hi, a.hi - b.lo⟩

@[inline] def Iv.mul (a b : Iv) : Iv :=
  forceIv a fun a => forceIv b fun b =>
    let p1 := a.lo * b.lo
    let p2 := a.lo * b.hi
    let p3 := a.hi * b.lo
    let p4 := a.hi * b.hi
    let mn := min (min p1 p2) (min p3 p4)
    let mx := max (max p1 p2) (max p3 p4)
    ⟨floorDivNat mn S_NAT, ceilDivNat mx S_NAT⟩

@[inline] def Iv.sqr (a : Iv) : Iv :=
  forceIv a fun a =>
    if 0 ≤ a.lo then
      ⟨floorDivNat (a.lo * a.lo) S_NAT, ceilDivNat (a.hi * a.hi) S_NAT⟩
    else if a.hi ≤ 0 then
      ⟨floorDivNat (a.hi * a.hi) S_NAT, ceilDivNat (a.lo * a.lo) S_NAT⟩
    else
      let m := max (-a.lo) a.hi
      ⟨0, ceilDivNat (m * m) S_NAT⟩

@[inline] def Iv.mulInt (a : Iv) (k : Int) : Iv :=
  if 0 ≤ k then ⟨a.lo * k, a.hi * k⟩ else ⟨a.hi * k, a.lo * k⟩

@[inline] def Iv.divPosNat (a : Iv) (k : Nat) : Iv :=
  ⟨floorDivNat a.lo k, ceilDivNat a.hi k⟩

@[inline] def Iv.invPos (a : Iv) : Iv :=
  forceIv a fun a =>
    let s2 := S_INT * S_INT
    ⟨floorDivNat s2 a.hi.toNat, ceilDivNat s2 a.lo.toNat⟩

@[inline] def Iv.join (a b : Iv) : Iv :=
  ⟨min a.lo b.lo, max a.hi b.hi⟩

lemma ivVal_mono {a b : Int} (h : a ≤ b) : ivVal a ≤ ivVal b := by
  unfold ivVal
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr h) S_REAL_pos.le

lemma Iv.zero_contains : Iv.zero.contains 0 := by
  simp [Iv.contains, Iv.zero, ivVal]

lemma Iv.one_contains : Iv.one.contains 1 := by
  have hS : (S_NAT : ℝ) ≠ 0 := S_REAL_pos.ne'
  have hEq : (S_INT : ℝ) = (S_NAT : ℝ) := rfl
  simp [Iv.contains, Iv.one, ivVal, hEq, div_self hS]

lemma Iv.ofInt_contains (k : Int) : (Iv.ofInt k).contains (k : ℝ) := by
  have hS : (S_NAT : ℝ) ≠ 0 := S_REAL_pos.ne'
  have hEq : (S_INT : ℝ) = (S_NAT : ℝ) := rfl
  simp [Iv.contains, Iv.ofInt, ivVal, hEq, mul_div_cancel_right₀ _ hS]

lemma Iv.ofRat_contains (p : Int) {q : Nat} (hq : 0 < q) :
    (Iv.ofRat p q).contains ((p : ℝ) / (q : ℝ)) := by
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_REAL_pos
  have hEq : (S_INT : ℝ) = (S_NAT : ℝ) := rfl
  constructor
  · unfold Iv.ofRat ivVal
    rw [div_le_iff₀ hS]
    have hfl := floorDivNat_le (p * S_INT) hq
    push_cast at hfl
    rw [hEq, mul_div_right_comm] at hfl
    exact hfl
  · unfold Iv.ofRat ivVal
    rw [le_div_iff₀ hS]
    have hcl := le_ceilDivNat (p * S_INT) hq
    push_cast at hcl
    rw [hEq, mul_div_right_comm] at hcl
    exact hcl

lemma Iv.neg_contains {a : Iv} {x : ℝ} (ha : a.contains x) : a.neg.contains (-x) := by
  rcases ha with ⟨h1, h2⟩
  simp only [Iv.contains, Iv.neg, ivVal, Int.cast_neg, neg_div]
  exact ⟨neg_le_neg h2, neg_le_neg h1⟩

lemma Iv.add_contains {a b : Iv} {x y : ℝ} (ha : a.contains x) (hb : b.contains y) :
    (a.add b).contains (x + y) := by
  rcases ha with ⟨h1, h2⟩; rcases hb with ⟨h3, h4⟩
  simp only [Iv.contains, Iv.add, ivVal, Int.cast_add, add_div]
  exact ⟨add_le_add h1 h3, add_le_add h2 h4⟩

lemma Iv.sub_contains {a b : Iv} {x y : ℝ} (ha : a.contains x) (hb : b.contains y) :
    (a.sub b).contains (x - y) := by
  rcases ha with ⟨h1, h2⟩; rcases hb with ⟨h3, h4⟩
  simp only [Iv.contains, Iv.sub, ivVal, Int.cast_sub, sub_div]
  exact ⟨sub_le_sub h1 h4, sub_le_sub h2 h3⟩

lemma Iv.mul_contains {a b : Iv} {x y : ℝ} (ha : a.contains x) (hb : b.contains y) :
    (a.mul b).contains (x * y) := by
  rcases ha with ⟨hx1, hx2⟩; rcases hb with ⟨hy1, hy2⟩
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_REAL_pos
  have hS2 : (0 : ℝ) < (S_NAT : ℝ) * (S_NAT : ℝ) := mul_pos hS hS
  have hseg : ∀ (u1 u2 u v : ℝ), u1 ≤ u → u ≤ u2 →
      min (u1 * v) (u2 * v) ≤ u * v ∧ u * v ≤ max (u1 * v) (u2 * v) := by
    intro u1 u2 u v h1 h2
    by_cases hv : 0 ≤ v
    · exact ⟨le_trans (min_le_left _ _) (by nlinarith), le_trans (by nlinarith) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (by nlinarith), le_trans (by nlinarith) (le_max_left _ _)⟩
  have hxy := hseg (ivVal a.lo) (ivVal a.hi) x y hx1 hx2
  have halo := hseg (ivVal b.lo) (ivVal b.hi) y (ivVal a.lo) hy1 hy2
  have hahi := hseg (ivVal b.lo) (ivVal b.hi) y (ivVal a.hi) hy1 hy2
  set p1 := a.lo * b.lo
  set p2 := a.lo * b.hi
  set p3 := a.hi * b.lo
  set p4 := a.hi * b.hi
  set mn := min (min p1 p2) (min p3 p4)
  set mx := max (max p1 p2) (max p3 p4)
  have hcast : ∀ u v : Int, ((u * v : Int) : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ)) = ivVal u * ivVal v := by
    intro u v; unfold ivVal; push_cast; ring
  have hmn_le : ∀ u v : Int, mn ≤ u * v →
      ((mn : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ))) ≤ ivVal u * ivVal v := by
    intro u v hle
    rw [← hcast u v]
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr hle) hS2.le
  have hle_mx : ∀ u v : Int, u * v ≤ mx →
      ivVal u * ivVal v ≤ ((mx : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ))) := by
    intro u v hle
    rw [← hcast u v]
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr hle) hS2.le
  have hmn1 : ((mn : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ))) ≤ ivVal a.lo * ivVal b.lo :=
    hmn_le _ _ (le_trans (min_le_left _ _) (min_le_left _ _))
  have hmn2 : ((mn : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ))) ≤ ivVal a.lo * ivVal b.hi :=
    hmn_le _ _ (le_trans (min_le_left _ _) (min_le_right _ _))
  have hmn3 : ((mn : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ))) ≤ ivVal a.hi * ivVal b.lo :=
    hmn_le _ _ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hmn4 : ((mn : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ))) ≤ ivVal a.hi * ivVal b.hi :=
    hmn_le _ _ (le_trans (min_le_right _ _) (min_le_right _ _))
  have hmx1 : ivVal a.lo * ivVal b.lo ≤ ((mx : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ))) :=
    hle_mx _ _ (le_trans (le_max_left _ _) (le_max_left _ _))
  have hmx2 : ivVal a.lo * ivVal b.hi ≤ ((mx : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ))) :=
    hle_mx _ _ (le_trans (le_max_right _ _) (le_max_left _ _))
  have hmx3 : ivVal a.hi * ivVal b.lo ≤ ((mx : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ))) :=
    hle_mx _ _ (le_trans (le_max_left _ _) (le_max_right _ _))
  have hmx4 : ivVal a.hi * ivVal b.hi ≤ ((mx : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ))) :=
    hle_mx _ _ (le_trans (le_max_right _ _) (le_max_right _ _))
  have hlo_xy : ((mn : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ))) ≤ x * y := by
    have h1 : ((mn : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ))) ≤ ivVal a.lo * y := by
      have : min (ivVal b.lo * ivVal a.lo) (ivVal b.hi * ivVal a.lo) ≤ y * ivVal a.lo := halo.1
      rw [mul_comm y (ivVal a.lo), mul_comm (ivVal b.lo), mul_comm (ivVal b.hi)] at this
      exact le_trans (le_min hmn1 hmn2) this
    have h2 : ((mn : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ))) ≤ ivVal a.hi * y := by
      have : min (ivVal b.lo * ivVal a.hi) (ivVal b.hi * ivVal a.hi) ≤ y * ivVal a.hi := hahi.1
      rw [mul_comm y (ivVal a.hi), mul_comm (ivVal b.lo), mul_comm (ivVal b.hi)] at this
      exact le_trans (le_min hmn3 hmn4) this
    exact le_trans (le_min h1 h2) hxy.1
  have hhi_xy : x * y ≤ ((mx : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ))) := by
    have h1 : ivVal a.lo * y ≤ ((mx : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ))) := by
      have : y * ivVal a.lo ≤ max (ivVal b.lo * ivVal a.lo) (ivVal b.hi * ivVal a.lo) := halo.2
      rw [mul_comm y (ivVal a.lo), mul_comm (ivVal b.lo), mul_comm (ivVal b.hi)] at this
      exact le_trans this (max_le hmx1 hmx2)
    have h2 : ivVal a.hi * y ≤ ((mx : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ))) := by
      have : y * ivVal a.hi ≤ max (ivVal b.lo * ivVal a.hi) (ivVal b.hi * ivVal a.hi) := hahi.2
      rw [mul_comm y (ivVal a.hi), mul_comm (ivVal b.lo), mul_comm (ivVal b.hi)] at this
      exact le_trans this (max_le hmx3 hmx4)
    exact le_trans hxy.2 (max_le h1 h2)
  constructor
  · unfold Iv.mul ivVal; simp only [forceIv_eq]
    calc (floorDivNat mn S_NAT : ℝ) / (S_NAT : ℝ)
        ≤ ((mn : ℝ) / (S_NAT : ℝ)) / (S_NAT : ℝ) :=
          div_le_div_of_nonneg_right (floorDivNat_le _ S_NAT_pos) hS.le
      _ = (mn : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ)) := by rw [div_div]
      _ ≤ x * y := hlo_xy
  · unfold Iv.mul ivVal; simp only [forceIv_eq]
    calc x * y
        ≤ (mx : ℝ) / ((S_NAT : ℝ) * (S_NAT : ℝ)) := hhi_xy
      _ = ((mx : ℝ) / (S_NAT : ℝ)) / (S_NAT : ℝ) := by rw [div_div]
      _ ≤ (ceilDivNat mx S_NAT : ℝ) / (S_NAT : ℝ) :=
          div_le_div_of_nonneg_right (le_ceilDivNat _ S_NAT_pos) hS.le

lemma Iv.sqr_contains {a : Iv} {x : ℝ} (ha : a.contains x) : a.sqr.contains (x ^ 2) := by
  rcases ha with ⟨hx1, hx2⟩
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_REAL_pos
  have hS2 : (0 : ℝ) < (S_NAT : ℝ) * (S_NAT : ℝ) := mul_pos hS hS
  unfold Iv.sqr; simp only [forceIv_eq]
  split_ifs with h1 h2
  · have hlo : 0 ≤ ivVal a.lo := div_nonneg (by exact_mod_cast h1) hS.le
    constructor
    · unfold ivVal
      calc (floorDivNat (a.lo * a.lo) S_NAT : ℝ) / (S_NAT : ℝ)
          ≤ (((a.lo * a.lo : Int) : ℝ) / (S_NAT : ℝ)) / (S_NAT : ℝ) :=
            div_le_div_of_nonneg_right (floorDivNat_le _ S_NAT_pos) hS.le
        _ = (ivVal a.lo) ^ 2 := by unfold ivVal; push_cast; field_simp
        _ ≤ x ^ 2 := by nlinarith
    · unfold ivVal
      calc x ^ 2 ≤ (ivVal a.hi) ^ 2 := by nlinarith
        _ = (((a.hi * a.hi : Int) : ℝ) / (S_NAT : ℝ)) / (S_NAT : ℝ) := by unfold ivVal; push_cast; field_simp
        _ ≤ (ceilDivNat (a.hi * a.hi) S_NAT : ℝ) / (S_NAT : ℝ) :=
            div_le_div_of_nonneg_right (le_ceilDivNat _ S_NAT_pos) hS.le
  · have hhi : ivVal a.hi ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) hS.le
    constructor
    · unfold ivVal
      calc (floorDivNat (a.hi * a.hi) S_NAT : ℝ) / (S_NAT : ℝ)
          ≤ (((a.hi * a.hi : Int) : ℝ) / (S_NAT : ℝ)) / (S_NAT : ℝ) :=
            div_le_div_of_nonneg_right (floorDivNat_le _ S_NAT_pos) hS.le
        _ = (ivVal a.hi) ^ 2 := by unfold ivVal; push_cast; field_simp
        _ ≤ x ^ 2 := by nlinarith
    · unfold ivVal
      calc x ^ 2 ≤ (ivVal a.lo) ^ 2 := by nlinarith
        _ = (((a.lo * a.lo : Int) : ℝ) / (S_NAT : ℝ)) / (S_NAT : ℝ) := by unfold ivVal; push_cast; field_simp
        _ ≤ (ceilDivNat (a.lo * a.lo) S_NAT : ℝ) / (S_NAT : ℝ) :=
            div_le_div_of_nonneg_right (le_ceilDivNat _ S_NAT_pos) hS.le
  · set m := max (-a.lo) a.hi
    have hm1 : -ivVal a.lo ≤ ivVal m := by
      have : -a.lo ≤ m := le_max_left _ _
      simpa [ivVal, neg_div] using ivVal_mono this
    have hm2 : ivVal a.hi ≤ ivVal m := ivVal_mono (le_max_right _ _)
    constructor
    · simp only [ivVal, Int.cast_zero, zero_div]; positivity
    · unfold ivVal
      calc x ^ 2 ≤ (ivVal m) ^ 2 := by nlinarith
        _ = (((m * m : Int) : ℝ) / (S_NAT : ℝ)) / (S_NAT : ℝ) := by unfold ivVal; push_cast; field_simp
        _ ≤ (ceilDivNat (m * m) S_NAT : ℝ) / (S_NAT : ℝ) :=
            div_le_div_of_nonneg_right (le_ceilDivNat _ S_NAT_pos) hS.le

lemma Iv.mulInt_contains {a : Iv} {x : ℝ} (ha : a.contains x) (k : Int) :
    (a.mulInt k).contains (x * (k : ℝ)) := by
  rcases ha with ⟨hx1, hx2⟩
  unfold Iv.mulInt
  split_ifs with hk
  · have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [Iv.contains, ivVal, Int.cast_mul, mul_div_right_comm]
    exact ⟨mul_le_mul_of_nonneg_right hx1 hkr, mul_le_mul_of_nonneg_right hx2 hkr⟩
  · have hkr : (k : ℝ) ≤ 0 := by
      have hk' : k ≤ 0 := le_of_not_ge hk
      exact_mod_cast hk'
    simp only [Iv.contains, ivVal, Int.cast_mul, mul_div_right_comm]
    exact ⟨mul_le_mul_of_nonpos_right hx2 hkr, mul_le_mul_of_nonpos_right hx1 hkr⟩

lemma Iv.divPosNat_contains {a : Iv} {x : ℝ} (ha : a.contains x) {k : Nat} (hk : 0 < k) :
    (a.divPosNat k).contains (x / (k : ℝ)) := by
  rcases ha with ⟨hx1, hx2⟩
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_REAL_pos
  have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  constructor
  · unfold Iv.divPosNat ivVal
    calc (floorDivNat a.lo k : ℝ) / (S_NAT : ℝ)
        ≤ ((a.lo : ℝ) / (k : ℝ)) / (S_NAT : ℝ) := div_le_div_of_nonneg_right (floorDivNat_le _ hk) hS.le
      _ = ivVal a.lo / (k : ℝ) := by unfold ivVal; rw [div_right_comm]
      _ ≤ x / (k : ℝ) := div_le_div_of_nonneg_right hx1 hkr.le
  · unfold Iv.divPosNat ivVal
    calc x / (k : ℝ)
        ≤ ivVal a.hi / (k : ℝ) := div_le_div_of_nonneg_right hx2 hkr.le
      _ = ((a.hi : ℝ) / (k : ℝ)) / (S_NAT : ℝ) := by unfold ivVal; rw [div_right_comm]
      _ ≤ (ceilDivNat a.hi k : ℝ) / (S_NAT : ℝ) := div_le_div_of_nonneg_right (le_ceilDivNat _ hk) hS.le

lemma Iv.invPos_contains {a : Iv} {x : ℝ} (ha : a.contains x) (hpos : 0 < a.lo) :
    a.invPos.contains (1 / x) := by
  rcases ha with ⟨hx1, hx2⟩
  have hS : (0 : ℝ) < (S_NAT : ℝ) := S_REAL_pos
  have hlo_le_hi : a.lo ≤ a.hi := by
    have : ivVal a.lo ≤ ivVal a.hi := le_trans hx1 hx2
    unfold ivVal at this
    exact Int.cast_le.mp ((div_le_div_iff_of_pos_right hS).mp this)
  have hhi_pos : 0 < a.hi := lt_of_lt_of_le hpos hlo_le_hi
  have hloN : 0 < a.lo.toNat := by omega
  have hhiN : 0 < a.hi.toNat := by omega
  have hloCast : ((a.lo.toNat : Nat) : ℝ) = (a.lo : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hpos.le
  have hhiCast : ((a.hi.toNat : Nat) : ℝ) = (a.hi : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hhi_pos.le
  have hloR : (0 : ℝ) < ivVal a.lo := div_pos (Int.cast_pos.mpr hpos) hS
  have hxR : (0 : ℝ) < x := lt_of_lt_of_le hloR hx1
  have hhiR : (0 : ℝ) < ivVal a.hi := lt_of_lt_of_le hxR hx2
  have hEq : (S_INT : ℝ) = (S_NAT : ℝ) := rfl
  constructor
  · unfold Iv.invPos ivVal; simp only [forceIv_eq]
    calc (floorDivNat (S_INT * S_INT) a.hi.toNat : ℝ) / (S_NAT : ℝ)
        ≤ (((S_INT * S_INT : Int) : ℝ) / ((a.hi.toNat : Nat) : ℝ)) / (S_NAT : ℝ) :=
          div_le_div_of_nonneg_right (floorDivNat_le _ hhiN) hS.le
      _ = 1 / ivVal a.hi := by unfold ivVal; push_cast; rw [hhiCast, hEq]; field_simp
      _ ≤ 1 / x := one_div_le_one_div_of_le hxR hx2
  · unfold Iv.invPos ivVal; simp only [forceIv_eq]
    calc 1 / x ≤ 1 / ivVal a.lo := one_div_le_one_div_of_le hloR hx1
      _ = (((S_INT * S_INT : Int) : ℝ) / ((a.lo.toNat : Nat) : ℝ)) / (S_NAT : ℝ) := by
          unfold ivVal; push_cast; rw [hloCast, hEq]; field_simp
      _ ≤ (ceilDivNat (S_INT * S_INT) a.lo.toNat : ℝ) / (S_NAT : ℝ) :=
          div_le_div_of_nonneg_right (le_ceilDivNat _ hloN) hS.le

lemma floorDivNat_nonneg {a : Int} (ha : 0 ≤ a) (d : Nat) : 0 ≤ floorDivNat a d := by
  cases a with
  | ofNat m => exact Int.natCast_nonneg (m / d)
  | negSucc m => omega

lemma iv_lo_le_hi_of_contains {a : Iv} {x : ℝ} (ha : a.contains x) : a.lo ≤ a.hi := by
  have h : ivVal a.lo ≤ ivVal a.hi := le_trans ha.1 ha.2
  unfold ivVal at h
  exact Int.cast_le.mp ((div_le_div_iff_of_pos_right S_REAL_pos).mp h)

lemma Iv.join_contains_left {a b : Iv} {x : ℝ} (ha : a.contains x) : (a.join b).contains x := by
  exact ⟨le_trans (ivVal_mono (min_le_left _ _)) ha.1,
         le_trans ha.2 (ivVal_mono (le_max_left _ _))⟩

lemma Iv.join_contains_right {a b : Iv} {x : ℝ} (hb : b.contains x) : (a.join b).contains x := by
  exact ⟨le_trans (ivVal_mono (min_le_right _ _)) hb.1,
         le_trans hb.2 (ivVal_mono (le_max_right _ _))⟩

end C10c
