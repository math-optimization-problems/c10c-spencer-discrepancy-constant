module

public import Spencer.IntervalArith
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Spencer.ExpArith

Certified 52-bit interval enclosures for `exp(z)` and `exp(-z)` on `z ∈ [0, 32]` via halving
by `64`, 15-term Taylor series with Mathlib's `Real.exp_bound`, and six squarings.
-/

@[expose] public section

namespace C10c

def expTaylorLoop (t : Iv) : Nat → Nat → Iv → Iv → Iv × Iv
  | 0, _, acc, term => (acc, term)
  | rem + 1, k, acc, term =>
    forceIv ((term.mul t).divPosNat k) fun term' =>
      forceIv (acc.add term') fun acc' =>
        expTaylorLoop t rem (k + 1) acc' term'

/-- Certified enclosure of `exp(z)` for `z ∈ [0, 32]` via halving by `64` and 15-term Taylor. -/
def expPosIv (z : Iv) : Iv :=
  forceIv (z.divPosNat 64) fun t =>
    let p := expTaylorLoop t 14 1 Iv.one Iv.one
    forceIv p.1 fun acc =>
      forceIv p.2 fun term =>
        forceIv (((term.mul t).divPosNat 15).mulInt 2) fun rem =>
          forceIv ⟨acc.lo, acc.hi + rem.hi⟩ fun r0 =>
            forceIv r0.sqr fun r1 =>
              forceIv r1.sqr fun r2 =>
                forceIv r2.sqr fun r3 =>
                  forceIv r3.sqr fun r4 =>
                    forceIv r4.sqr fun r5 =>
                      r5.sqr

/-- Certified enclosure of `exp(-z)` for `z ≥ 0` via monotonicity of `x ↦ exp(-x)`. -/
def expNegIv (z : Iv) : Iv :=
  forceIv z fun z =>
    forceIv (expPosIv ⟨z.lo, z.lo⟩) fun eLo =>
      forceIv (expPosIv ⟨z.hi, z.hi⟩) fun eHi =>
        ⟨eHi.invPos.lo, eLo.invPos.hi⟩

private lemma expTaylorLoop_contains (t : Iv) {u : ℝ} (ht : t.contains u) :
    ∀ (steps k : Nat) (acc term : Iv) (s v : ℝ),
      acc.contains s → term.contains v →
      v = u ^ (k - 1) / ((k - 1).factorial : ℝ) → 1 ≤ k →
      (expTaylorLoop t steps k acc term).1.contains
        (s + ∑ j ∈ Finset.range steps, u ^ (k + j) / ((k + j).factorial : ℝ)) ∧
      (expTaylorLoop t steps k acc term).2.contains
        (u ^ (k + steps - 1) / ((k + steps - 1).factorial : ℝ)) := by
  intro steps
  induction steps with
  | zero =>
    intro k acc term s v hacc hterm hv _
    simp only [expTaylorLoop, Finset.range_zero, Finset.sum_empty, add_zero]
    exact ⟨hacc, hv ▸ hterm⟩
  | succ m ih =>
    intro k acc term s v hacc hterm hv hk
    simp only [expTaylorLoop, forceIv_eq]
    have hkpos : 0 < k := hk
    have hv' : v * u / (k : ℝ) = u ^ k / (k.factorial : ℝ) := by
      rw [hv]
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
        have hnat : k.factorial = k * (k - 1).factorial := by
          conv_lhs => rw [← hk1]
          rw [Nat.factorial_succ, hk1]
        exact_mod_cast hnat
      rw [hfac, ← hk1, pow_succ]
      have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfne : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have heq1 : k - 1 + 1 - 1 = k - 1 := by omega
      field_simp [hkne, hfne]
      rw [heq1]; ring
    have hterm' : ((term.mul t).divPosNat k).contains (u ^ k / (k.factorial : ℝ)) := by
      rw [← hv']
      exact Iv.divPosNat_contains (Iv.mul_contains hterm ht) hkpos
    have hacc' : (acc.add ((term.mul t).divPosNat k)).contains (s + u ^ k / (k.factorial : ℝ)) :=
      Iv.add_contains hacc hterm'
    have hrec := ih (k + 1) (acc.add ((term.mul t).divPosNat k)) ((term.mul t).divPosNat k)
      (s + u ^ k / (k.factorial : ℝ)) (u ^ k / (k.factorial : ℝ)) hacc' hterm'
      (by simp) (by omega)
    constructor
    · convert hrec.1 using 1
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [add_assoc]
      congr 1
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have : k + (j + 1) = k + 1 + j := by omega
      rw [this]
    · have hidx : k + 1 + m - 1 = k + (m + 1) - 1 := by omega
      simpa only [hidx] using hrec.2

private lemma mul_lo_nonneg {a b : Iv} (ha0 : 0 ≤ a.lo) (ha : a.lo ≤ a.hi)
    (hb0 : 0 ≤ b.lo) (hb : b.lo ≤ b.hi) : 0 ≤ (a.mul b).lo := by
  unfold Iv.mul; simp only [forceIv_eq]
  apply floorDivNat_nonneg
  have h1 : 0 ≤ a.lo * b.lo := mul_nonneg ha0 hb0
  have h2 : 0 ≤ a.lo * b.hi := mul_nonneg ha0 (le_trans hb0 hb)
  have h3 : 0 ≤ a.hi * b.lo := mul_nonneg (le_trans ha0 ha) hb0
  have h4 : 0 ≤ a.hi * b.hi := mul_nonneg (le_trans ha0 ha) (le_trans hb0 hb)
  omega

private lemma expTaylorLoop_lo_ge (t : Iv) (ht0 : 0 ≤ t.lo) (htle : t.lo ≤ t.hi) :
    ∀ (steps k : Nat) (acc term : Iv),
      0 ≤ term.lo → term.lo ≤ term.hi → 0 < k →
      acc.lo ≤ (expTaylorLoop t steps k acc term).1.lo := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ _; exact le_rfl
  | succ m ih =>
    intro k acc term hterm0 htermle hk
    simp only [expTaylorLoop, forceIv_eq]
    have hm0 : 0 ≤ (term.mul t).lo := mul_lo_nonneg hterm0 htermle ht0 htle
    have hmul_le : (term.mul t).lo ≤ (term.mul t).hi := by
      have hterm_c : term.contains (ivVal term.lo) := ⟨le_rfl, ivVal_mono htermle⟩
      have ht_c : t.contains (ivVal t.lo) := ⟨le_rfl, ivVal_mono htle⟩
      exact iv_lo_le_hi_of_contains (Iv.mul_contains hterm_c ht_c)
    have hdiv0 : 0 ≤ ((term.mul t).divPosNat k).lo := floorDivNat_nonneg hm0 k
    have hdiv_le : ((term.mul t).divPosNat k).lo ≤ ((term.mul t).divPosNat k).hi := by
      have hm_c : (term.mul t).contains (ivVal (term.mul t).lo) := ⟨le_rfl, ivVal_mono hmul_le⟩
      exact iv_lo_le_hi_of_contains (Iv.divPosNat_contains hm_c hk)
    have hrec := ih (k + 1) (acc.add ((term.mul t).divPosNat k)) ((term.mul t).divPosNat k)
      hdiv0 hdiv_le (by omega)
    have hadd : acc.lo ≤ (acc.add ((term.mul t).divPosNat k)).lo := by
      simp only [Iv.add]; omega
    exact le_trans hadd hrec

private lemma sqr_lo_ge_S {a : Iv} (ha : S_INT ≤ a.lo) : S_INT ≤ a.sqr.lo := by
  unfold Iv.sqr; simp only [forceIv_eq]
  have h0 : 0 ≤ a.lo := le_trans (by decide : (0 : Int) ≤ S_INT) ha
  simp only [h0, ↓reduceIte]
  have hmul : S_INT * S_INT ≤ a.lo * a.lo := mul_le_mul ha ha (by decide) h0
  cases h : a.lo * a.lo with
  | negSucc m =>
    have hnn : 0 ≤ a.lo * a.lo := mul_nonneg h0 h0
    rw [h] at hnn; omega
  | ofNat m =>
    simp only [floorDivNat]
    have hS : S_NAT * S_NAT ≤ m := by
      have h' : (S_INT * S_INT : Int) ≤ Int.ofNat m := h ▸ hmul
      change ((S_NAT * S_NAT : Nat) : Int) ≤ (m : Int) at h'
      exact_mod_cast h'
    have hdiv : S_NAT ≤ m / S_NAT := (Nat.le_div_iff_mul_le S_NAT_pos).mpr hS
    change (S_NAT : Int) ≤ ((m / S_NAT : Nat) : Int)
    exact_mod_cast hdiv

lemma expPosIv_lo_pos {z : Iv} (hz0 : 0 ≤ z.lo) (hzle : z.lo ≤ z.hi) : 0 < (expPosIv z).lo := by
  unfold expPosIv; simp only [forceIv_eq]
  set t := z.divPosNat 64
  have ht0 : 0 ≤ t.lo := floorDivNat_nonneg hz0 64
  have htle : t.lo ≤ t.hi := by
    have hzc : z.contains (ivVal z.lo) := ⟨le_rfl, ivVal_mono hzle⟩
    exact iv_lo_le_hi_of_contains (Iv.divPosNat_contains hzc (by decide))
  have hacc : S_INT ≤ (expTaylorLoop t 14 1 Iv.one Iv.one).1.lo :=
    expTaylorLoop_lo_ge t ht0 htle 14 1 Iv.one Iv.one (by decide) le_rfl (by decide)
  have hr0 : S_INT ≤ (⟨(expTaylorLoop t 14 1 Iv.one Iv.one).1.lo,
      (expTaylorLoop t 14 1 Iv.one Iv.one).1.hi +
      (((expTaylorLoop t 14 1 Iv.one Iv.one).2.mul t).divPosNat 15 |>.mulInt 2).hi⟩ : Iv).lo := hacc
  have hr6 := sqr_lo_ge_S (sqr_lo_ge_S (sqr_lo_ge_S (sqr_lo_ge_S (sqr_lo_ge_S (sqr_lo_ge_S hr0)))))
  exact lt_of_lt_of_le (by decide : (0 : Int) < S_INT) hr6

lemma expPosIv_contains {z : Iv} {x : ℝ} (hz : z.contains x)
    (hz0 : 0 ≤ z.lo) (hzhi : z.hi ≤ 32 * S_INT) :
    (expPosIv z).contains (Real.exp x) := by
  set u := x / (64 : ℝ)
  have ht : (z.divPosNat 64).contains u := Iv.divPosNat_contains hz (by decide)
  have hx0 : 0 ≤ x := le_trans (div_nonneg (by exact_mod_cast hz0) S_REAL_pos.le) hz.1
  have hu0 : 0 ≤ u := div_nonneg hx0 (by norm_num)
  have hxle : x ≤ 32 := by
    have h1 : ivVal z.hi ≤ 32 := by
      unfold ivVal
      have h2 : (z.hi : ℝ) ≤ (32 * S_INT : Int) := Int.cast_le.mpr hzhi
      have hEq : (S_INT : ℝ) = (S_NAT : ℝ) := rfl
      push_cast at h2; rw [hEq] at h2
      exact (div_le_iff₀ S_REAL_pos).mpr h2
    exact le_trans hz.2 h1
  have hu1 : |u| ≤ 1 := by
    rw [abs_of_nonneg hu0]; unfold u; linarith
  have hloop := expTaylorLoop_contains (z.divPosNat 64) ht 14 1 Iv.one Iv.one 1 1
    Iv.one_contains Iv.one_contains (by simp) (by decide)
  set loopRes := expTaylorLoop (z.divPosNat 64) 14 1 Iv.one Iv.one
  have hsum_eq :
      (1 : ℝ) + ∑ j ∈ Finset.range 14, u ^ (1 + j) / ((1 + j).factorial : ℝ) =
      ∑ m ∈ Finset.range 15, u ^ m / (m.factorial : ℝ) := by
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [add_comm]
    have hcongr : ∑ j ∈ Finset.range 14, u ^ (1 + j) / ((1 + j).factorial : ℝ) =
        ∑ j ∈ Finset.range 14, u ^ (j + 1) / ((j + 1).factorial : ℝ) :=
      Finset.sum_congr rfl fun j _ => by rw [add_comm 1 j]
    rw [hcongr]
  have hacc_c : loopRes.1.contains (∑ m ∈ Finset.range 15, u ^ m / (m.factorial : ℝ)) := by
    rw [← hsum_eq]; exact hloop.1
  have hterm_c : loopRes.2.contains (u ^ 14 / ((14 : Nat).factorial : ℝ)) := hloop.2
  have hrem_eq : u ^ 14 / ((14 : Nat).factorial : ℝ) * u / (15 : ℝ) * (2 : ℝ) =
      2 * (u ^ 15 / ((15 : Nat).factorial : ℝ)) := by
    have h15 : ((15 : Nat).factorial : ℝ) = 15 * ((14 : Nat).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ 14
    rw [h15]; ring
  have hrem_c : (((loopRes.2.mul (z.divPosNat 64)).divPosNat 15).mulInt 2).contains
      (2 * (u ^ 15 / ((15 : Nat).factorial : ℝ))) := by
    rw [← hrem_eq]
    have h1 := Iv.divPosNat_contains (Iv.mul_contains hterm_c ht) (by decide : 0 < 15)
    have h2 := Iv.mulInt_contains h1 2
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using h2
  have hexp_lo : ∑ m ∈ Finset.range 15, u ^ m / (m.factorial : ℝ) ≤ Real.exp u :=
    Real.sum_le_exp_of_nonneg hu0 15
  have hexp_hi : Real.exp u ≤ (∑ m ∈ Finset.range 15, u ^ m / (m.factorial : ℝ)) +
      2 * (u ^ 15 / ((15 : Nat).factorial : ℝ)) := by
    have hb := Real.exp_bound hu1 (by decide : 0 < 15)
    have hsub := (abs_le.mp hb).2
    rw [abs_of_nonneg hu0] at hsub
    have hcoef : (((15 : Nat).succ : ℝ) / (((15 : Nat).factorial : ℝ) * (15 : ℝ))) ≤
        2 / ((15 : Nat).factorial : ℝ) := by
      have hf : (0 : ℝ) < ((15 : Nat).factorial : ℝ) := by positivity
      rw [div_le_div_iff₀ (by positivity) hf]
      norm_num
    have hpow : 0 ≤ u ^ 15 := pow_nonneg hu0 15
    have hmul : u ^ 15 * (((15 : Nat).succ : ℝ) / (((15 : Nat).factorial : ℝ) * (15 : ℝ))) ≤
        2 * (u ^ 15 / ((15 : Nat).factorial : ℝ)) := by
      calc u ^ 15 * (((15 : Nat).succ : ℝ) / (((15 : Nat).factorial : ℝ) * (15 : ℝ)))
          ≤ u ^ 15 * (2 / ((15 : Nat).factorial : ℝ)) := mul_le_mul_of_nonneg_left hcoef hpow
        _ = 2 * (u ^ 15 / ((15 : Nat).factorial : ℝ)) := by ring
    linarith
  have hr0_c : (⟨loopRes.1.lo, loopRes.1.hi +
      (((loopRes.2.mul (z.divPosNat 64)).divPosNat 15).mulInt 2).hi⟩ : Iv).contains (Real.exp u) := by
    constructor
    · exact le_trans hacc_c.1 hexp_lo
    · have hhi_add : ivVal (loopRes.1.hi +
          (((loopRes.2.mul (z.divPosNat 64)).divPosNat 15).mulInt 2).hi) =
          ivVal loopRes.1.hi +
          ivVal (((loopRes.2.mul (z.divPosNat 64)).divPosNat 15).mulInt 2).hi := by
        unfold ivVal; push_cast; ring
      rw [hhi_add]
      exact le_trans hexp_hi (add_le_add hacc_c.2 hrem_c.2)
  have hr6_c := Iv.sqr_contains (Iv.sqr_contains (Iv.sqr_contains
      (Iv.sqr_contains (Iv.sqr_contains (Iv.sqr_contains hr0_c)))))
  have hpow64 : ((((((Real.exp u) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = Real.exp x := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; unfold u; ring
  unfold expPosIv; simp only [forceIv_eq]
  rw [← hpow64]
  exact hr6_c

lemma expNegIv_contains {z : Iv} {x : ℝ} (hz : z.contains x)
    (hz0 : 0 ≤ z.lo) (hzhi : z.hi ≤ 32 * S_INT) :
    (expNegIv z).contains (Real.exp (-x)) := by
  unfold expNegIv; simp only [forceIv_eq]
  have hzle : z.lo ≤ z.hi := iv_lo_le_hi_of_contains hz
  have heLo_c : (expPosIv ⟨z.lo, z.lo⟩).contains (Real.exp (ivVal z.lo)) :=
    expPosIv_contains ⟨le_rfl, le_rfl⟩ hz0 (le_trans hzle hzhi)
  have heHi_c : (expPosIv ⟨z.hi, z.hi⟩).contains (Real.exp (ivVal z.hi)) :=
    expPosIv_contains ⟨le_rfl, le_rfl⟩ (le_trans hz0 hzle) hzhi
  have heLo_pos : 0 < (expPosIv ⟨z.lo, z.lo⟩).lo := expPosIv_lo_pos hz0 le_rfl
  have heHi_pos : 0 < (expPosIv ⟨z.hi, z.hi⟩).lo := expPosIv_lo_pos (le_trans hz0 hzle) le_rfl
  have hinvLo := Iv.invPos_contains heLo_c heLo_pos
  have hinvHi := Iv.invPos_contains heHi_c heHi_pos
  have hmono1 : 1 / Real.exp (ivVal z.hi) ≤ Real.exp (-x) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos x) (Real.exp_le_exp.mpr hz.2)
  have hmono2 : Real.exp (-x) ≤ 1 / Real.exp (ivVal z.lo) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hz.1)
  exact ⟨le_trans hinvHi.1 hmono1, le_trans hmono2 hinvLo.2⟩

end C10c
