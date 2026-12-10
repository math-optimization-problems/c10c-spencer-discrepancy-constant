module

public import Spencer.MarginBound

/-!
# Spencer.AllNBound

Module 5 chunked verification (`9 ≤ n ≤ 500`), trivial small-`n` bound (`n ≤ 8`),
and infinite tail (`n ≥ 501`) establishing `all_n_spencer_bound`.
-/

@[expose] public section

namespace C10c

/-- Check one `n`-chunk `[na, nb]` with STRICT `F(xc).hi < y_{na}.lo`! -/
def checkOneChunk (ch : NChunk) : Bool :=
  forceIv (posRatIv ch.xc) fun xcIv =>
  forceIv (wPtIv xcIv) fun wXc =>
  forceIv (polyEvalIv dPolyIv wXc) fun dXc =>
  forceIv (wXc.mul dXc.invPos) fun fXc =>
  let yNum : Int := Int.ofNat ch.na * rho0Num - M6_INT
  let yDen : Nat := 2 * ch.na * M6_NAT
  forceIv (Iv.ofRat yNum yDen) fun yIv =>
  let prefLhs := ch.prefHi.num * ch.prefHi.num * Int.ofNat ch.nb * gammaNum
  let prefRhs := (Int.ofNat ch.nb * rho0Num - M6_INT) * Int.ofNat (ch.prefHi.den * ch.prefHi.den)
  let invLhs := ch.invSqHi.num * ch.invSqHi.num * Int.ofNat ch.na
  let invRhs := Int.ofNat (ch.invSqHi.den * ch.invSqHi.den)
  let p1Num := ch.prefHi.num * ch.xc.num
  let p1Den := ch.prefHi.den * ch.xc.den
  let p2Num := netAddHiRat.num * ch.invSqHi.num
  let p2Den := netAddHiRat.den * ch.invSqHi.den
  let sumNum := p1Num * Int.ofNat p2Den + p2Num * Int.ofNat p1Den
  let sumDen := p1Den * p2Den
  decide (9 ≤ ch.na) && decide (ch.na ≤ ch.nb) &&
  decide (0 < ch.xc.den) && decide (0 < ch.prefHi.den) && decide (0 < ch.invSqHi.den) &&
  decide (0 < ch.xc.num) && decide (0 ≤ ch.prefHi.num) && decide (0 ≤ ch.invSqHi.num) &&
  decide (x1Num * Int.ofNat ch.xc.den ≤ ch.xc.num * Int.ofNat x1Den) &&
  decide (0 ≤ xcIv.lo) && decide (xcIv.hi ≤ 6 * S_INT) && decide (0 < dXc.lo) &&
  decide (fXc.hi < yIv.lo) &&
  decide (prefRhs ≤ prefLhs) && decide (invRhs ≤ invLhs) &&
  ratLe sumNum sumDen 1157 400

def checkChunkList : List NChunk → Bool
  | [] => true
  | [c] => checkOneChunk c
  | c1 :: c2 :: rest => decide (c1.nb + 1 = c2.na) && checkOneChunk c1 && checkChunkList (c2 :: rest)

private lemma checkChunkList_append (xs ys : List NChunk)
    (hx : checkChunkList xs = true) (hy : checkChunkList ys = true)
    (hlink : (match xs.getLast?, ys.head? with | some c1, some c2 => decide (c1.nb + 1 = c2.na) | _, _ => true) = true) :
    checkChunkList (xs ++ ys) = true := by
  induction xs with
  | nil => simpa using hy
  | cons c rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => simpa using hx
      | cons y ys' =>
        simp only [List.singleton_append, checkChunkList, Bool.and_eq_true]
        simp only [List.getLast?_singleton, List.head?_cons] at hlink
        exact ⟨⟨hlink, hx⟩, hy⟩
    | cons c2 cs2 =>
      simp only [checkChunkList, Bool.and_eq_true] at hx
      simp only [List.cons_append, checkChunkList, Bool.and_eq_true]
      have hlast : (c2 :: cs2).getLast? = (c :: c2 :: cs2).getLast? := by
        simp [List.getLast?_cons]
      rw [← hlast] at hlink
      exact ⟨hx.1, ih hx.2 hlink⟩

private lemma mod5_chunks_s1 : checkChunkList (nChunks.take 32) = true := by decide
private lemma mod5_chunks_s2 : checkChunkList (nChunks.drop 32) = true := by decide

lemma mod5_chunks_ok :
    (nChunks.head?.map (·.na) = some 9) ∧
    (nChunks.getLast?.map (·.nb) = some 500) ∧
    checkChunkList nChunks = true := by
  refine ⟨by decide, by decide, ?_⟩
  rw [← List.take_append_drop 32 nChunks]
  exact checkChunkList_append _ _ mod5_chunks_s1 mod5_chunks_s2 (by decide)

/-- Module 5c: Infinite tail `n ≥ 501` with STRICT `F(x_tail).hi < y_{500}.lo`! -/
def mod5TailBool : Bool :=
  forceIv (posRatIv xTailRat) fun xtIv =>
  forceIv (wPtIv xtIv) fun wXt =>
  forceIv (polyEvalIv dPolyIv wXt) fun dXt =>
  forceIv (wXt.mul dXt.invPos) fun fXt =>
  let y500Num : Int := 500 * rho0Num - M6_INT
  let y500Den : Nat := 1000 * M6_NAT
  forceIv (Iv.ofRat y500Num y500Den) fun y500Iv =>
  let prefLhs := prefInfRat.num * prefInfRat.num * gammaNum
  let prefRhs := rho0Num * Int.ofNat (prefInfRat.den * prefInfRat.den)
  let invLhs := invSq501Rat.num * invSq501Rat.num * 501
  let invRhs := Int.ofNat (invSq501Rat.den * invSq501Rat.den)
  let p1Num := prefInfRat.num * xTailRat.num
  let p1Den := prefInfRat.den * xTailRat.den
  let p2Num := netAddHiRat.num * invSq501Rat.num
  let p2Den := netAddHiRat.den * invSq501Rat.den
  let sumNum := p1Num * Int.ofNat p2Den + p2Num * Int.ofNat p1Den
  let sumDen := p1Den * p2Den
  decide (0 < xTailRat.den) && decide (0 < prefInfRat.den) && decide (0 < invSq501Rat.den) &&
  decide (0 < xTailRat.num) && decide (0 ≤ prefInfRat.num) && decide (0 ≤ invSq501Rat.num) &&
  decide (x1Num * Int.ofNat xTailRat.den ≤ xTailRat.num * Int.ofNat x1Den) &&
  decide (0 ≤ xtIv.lo) && decide (xtIv.hi ≤ 6 * S_INT) && decide (0 < dXt.lo) &&
  decide (fXt.hi < y500Iv.lo) &&
  decide (prefRhs ≤ prefLhs) && decide (invRhs ≤ invLhs) &&
  ratLe sumNum sumDen 1157 400

lemma mod5_tail_ok : mod5TailBool = true := by decide

private lemma checkOneChunk_sound {ch : NChunk} (hok : checkOneChunk ch = true)
    {n : ℕ} (hna : ch.na ≤ n) (hnb : n ≤ ch.nb) {A : Fin n → Fin n → ℝ} (hA : IsUnitMatrix n A) :
    ∃ x : Fin n → ℝ, IsSignVector n x ∧ ∀ i : Fin n, |rowSum n A x i| ≤ spencerUB * Real.sqrt n := by
  unfold checkOneChunk at hok
  simp only [forceIv_eq, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h9, hnab⟩, hxcD⟩, hpfD⟩, hiqD⟩, hxcN⟩, hpfN⟩, hiqN⟩, hx1⟩,
    hlo⟩, hhi⟩, hdPos⟩, hFltIv⟩, hprefZ⟩, hinvZ⟩, hsumZ⟩
  have hna_pos : (0 : ℝ) < (ch.na : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnb_pos : (0 : ℝ) < (ch.nb : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hna_le_n : (ch.na : ℝ) ≤ (n : ℝ) := by exact_mod_cast hna
  have hn_le_nb : (n : ℝ) ≤ (ch.nb : ℝ) := by exact_mod_cast hnb
  have hM6 : (0 : ℝ) < (M6_NAT : ℝ) := by unfold M6_NAT; norm_num
  have hf_c := fHiPtIv_contains_rowF hxcD hx1 hlo hhi hdPos
  have hy_c := Iv.ofRat_contains (Int.ofNat ch.na * rho0Num - M6_INT)
    (Nat.mul_pos (by omega : 0 < 2 * ch.na) (by decide : 0 < M6_NAT))
  have hFlt_na : rowF (posRatVal ch.xc) < ((ch.na : ℝ) * rho0Val - 1) / (2 * (ch.na : ℝ)) := by
    have hlt := lt_of_le_of_lt hf_c.2 (lt_of_lt_of_le
      (div_lt_div_of_pos_right (Int.cast_lt.mpr hFltIv) S_REAL_pos) hy_c.1)
    have heq : ((Int.ofNat ch.na * rho0Num - M6_INT : Int) : ℝ) / ((2 * ch.na * M6_NAT : Nat) : ℝ) =
        ((ch.na : ℝ) * rho0Val - 1) / (2 * (ch.na : ℝ)) := by
      unfold rho0Val; have hEq : (M6_INT : ℝ) = (M6_NAT : ℝ) := rfl
      simp only [Int.ofNat_eq_natCast]; push_cast; rw [hEq]; field_simp [hM6.ne', hna_pos.ne']
    linarith
  have hy_mono : ((ch.na : ℝ) * rho0Val - 1) / (2 * (ch.na : ℝ)) ≤ ((n : ℝ) * rho0Val - 1) / (2 * (n : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hpref : ((n : ℝ) * rho0Val - 1) / ((n : ℝ) * gammaVal) ≤ (posRatVal ch.prefHi) ^ 2 := by
    have hmono : ((n : ℝ) * rho0Val - 1) / ((n : ℝ) * gammaVal) ≤
        ((ch.nb : ℝ) * rho0Val - 1) / ((ch.nb : ℝ) * gammaVal) := by
      rw [div_le_div_iff₀ (mul_pos hn_pos gammaVal_pos) (mul_pos hnb_pos gammaVal_pos)]
      nlinarith [gammaVal_pos]
    have hnb_bd : ((ch.nb : ℝ) * rho0Val - 1) / ((ch.nb : ℝ) * gammaVal) ≤ (posRatVal ch.prefHi) ^ 2 := by
      unfold posRatVal rho0Val gammaVal
      have hcast : (((Int.ofNat ch.nb * rho0Num - M6_INT) * Int.ofNat (ch.prefHi.den * ch.prefHi.den) : Int) : ℝ) ≤
          ((ch.prefHi.num * ch.prefHi.num * Int.ofNat ch.nb * gammaNum : Int) : ℝ) := Int.cast_le.mpr hprefZ
      have hEq : (M6_INT : ℝ) = (M6_NAT : ℝ) := rfl
      simp only [Int.ofNat_eq_natCast] at hcast
      push_cast at hcast; rw [hEq] at hcast
      have hpfD' : (0 : ℝ) < (ch.prefHi.den : ℝ) := Nat.cast_pos.mpr hpfD
      have hgam : (0 : ℝ) < (gammaNum : ℝ) := by unfold gammaNum; norm_num
      rw [div_pow, show ((ch.nb : ℝ) * ((rho0Num : ℝ) / (M6_NAT : ℝ)) - 1) /
          ((ch.nb : ℝ) * ((gammaNum : ℝ) / (M6_NAT : ℝ))) =
          ((ch.nb : ℝ) * (rho0Num : ℝ) - (M6_NAT : ℝ)) / ((ch.nb : ℝ) * (gammaNum : ℝ)) by
          field_simp [hM6.ne', hnb_pos.ne', hgam.ne']]
      rw [div_le_div_iff₀ (mul_pos hnb_pos hgam) (pow_pos hpfD' 2)]
      linarith
    exact le_trans hmono hnb_bd
  have hinvSq : 1 ≤ (posRatVal ch.invSqHi) ^ 2 * (n : ℝ) := by
    have h1 : 1 ≤ (posRatVal ch.invSqHi) ^ 2 * (ch.na : ℝ) := by
      unfold posRatVal
      have hcast : ((Int.ofNat (ch.invSqHi.den * ch.invSqHi.den) : Int) : ℝ) ≤
          ((ch.invSqHi.num * ch.invSqHi.num * Int.ofNat ch.na : Int) : ℝ) := Int.cast_le.mpr hinvZ
      simp only [Int.ofNat_eq_natCast] at hcast
      push_cast at hcast
      have hiqD' : (0 : ℝ) < (ch.invSqHi.den : ℝ) := Nat.cast_pos.mpr hiqD
      rw [div_pow, div_mul_eq_mul_div, one_le_div (pow_pos hiqD' 2)]
      linarith
    nlinarith [sq_nonneg (posRatVal ch.invSqHi)]
  have hsum : posRatVal ch.prefHi * posRatVal ch.xc + posRatVal netAddHiRat * posRatVal ch.invSqHi ≤ spencerUB := by
    unfold ratLe at hsumZ
    simp only [decide_eq_true_eq] at hsumZ
    have hnaD : (0 : ℝ) < (netAddHiRat.den : ℝ) := Nat.cast_pos.mpr (by decide)
    have hcast : (((ch.prefHi.num * ch.xc.num * Int.ofNat (netAddHiRat.den * ch.invSqHi.den) +
        netAddHiRat.num * ch.invSqHi.num * Int.ofNat (ch.prefHi.den * ch.xc.den)) * Int.ofNat 400 : Int) : ℝ) ≤
        ((1157 * Int.ofNat (ch.prefHi.den * ch.xc.den * (netAddHiRat.den * ch.invSqHi.den)) : Int) : ℝ) :=
      Int.cast_le.mpr hsumZ
    simp only [Int.ofNat_eq_natCast] at hcast
    push_cast at hcast
    unfold posRatVal spencerUB
    have hd1 : (0 : ℝ) < (ch.prefHi.den : ℝ) := Nat.cast_pos.mpr hpfD
    have hd2 : (0 : ℝ) < (ch.xc.den : ℝ) := Nat.cast_pos.mpr hxcD
    have hd3 : (0 : ℝ) < (ch.invSqHi.den : ℝ) := Nat.cast_pos.mpr hiqD
    rw [show (ch.prefHi.num : ℝ) / (ch.prefHi.den : ℝ) * ((ch.xc.num : ℝ) / (ch.xc.den : ℝ)) +
        (netAddHiRat.num : ℝ) / (netAddHiRat.den : ℝ) * ((ch.invSqHi.num : ℝ) / (ch.invSqHi.den : ℝ)) =
        ((ch.prefHi.num : ℝ) * (ch.xc.num : ℝ) * ((netAddHiRat.den : ℝ) * (ch.invSqHi.den : ℝ)) +
         (netAddHiRat.num : ℝ) * (ch.invSqHi.num : ℝ) * ((ch.prefHi.den : ℝ) * (ch.xc.den : ℝ))) /
        ((ch.prefHi.den : ℝ) * (ch.xc.den : ℝ) * ((netAddHiRat.den : ℝ) * (ch.invSqHi.den : ℝ))) by
        field_simp [hd1.ne', hd2.ne', hnaD.ne', hd3.ne']]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 400)]
    linarith
  exact spencer_of_ge9 (by omega) hA hxcD hpfD hiqD hxcN hpfN hiqN
    (lt_of_lt_of_le hFlt_na hy_mono) hpref hinvSq hsum

private lemma checkChunkList_sound : ∀ (cs : List NChunk) (a b : Nat),
    cs.head?.map (·.na) = some a → cs.getLast?.map (·.nb) = some b →
    checkChunkList cs = true →
    ∀ {n : ℕ}, a ≤ n → n ≤ b → ∀ {A : Fin n → Fin n → ℝ}, IsUnitMatrix n A →
      ∃ x : Fin n → ℝ, IsSignVector n x ∧ ∀ i : Fin n, |rowSum n A x i| ≤ spencerUB * Real.sqrt n := by
  intro cs
  induction cs with
  | nil => intro _ _ h; simp at h
  | cons c rest ih =>
    cases rest with
    | nil =>
      intro a b ha hb hck n hna hnb A hA
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at ha
      simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hb
      exact checkOneChunk_sound hck (ha ▸ hna) (hb ▸ hnb) hA
    | cons c2 cs2 =>
      intro a b ha hb hck n hna hnb A hA
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at ha
      simp only [checkChunkList, Bool.and_eq_true, decide_eq_true_eq] at hck
      by_cases hle : n ≤ c.nb
      · exact checkOneChunk_sound hck.1.2 (ha ▸ hna) hle hA
      · have hlast : (c2 :: cs2).getLast?.map (·.nb) = some b := by
          simpa [List.getLast?_cons] using hb
        exact ih c2.na b rfl hlast hck.2 (by omega) hnb hA

/-- Unconditional all-`n` Spencer discrepancy upper bound `C_{10c} ≤ 1157 / 400`. -/
theorem all_n_spencer_bound : IsValidSpencerConst spencerUB := by
  intro n A hA
  by_cases hn8 : n ≤ 8
  · -- Trivial bound `1 ≤ n ≤ 8` (and vacuous `n = 0`): pick `x = (1, …, 1)`
    refine ⟨fun _ => 1, fun _ => Or.inl rfl, fun i => ?_⟩
    have hsum : |rowSum n A (fun _ => 1) i| ≤ (n : ℝ) := by
      unfold rowSum
      calc |∑ j : Fin n, A i j * 1|
          ≤ ∑ j : Fin n, |A i j * 1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by simpa using hA i j
        _ = (n : ℝ) := by simp
    have hsq_le : (n : ℝ) ≤ spencerUB * Real.sqrt n := by
      have hnR : (n : ℝ) ≤ 8 := by exact_mod_cast hn8
      have hsq : Real.sqrt n ≤ spencerUB := by
        have h8 : (n : ℝ) ≤ spencerUB ^ 2 := by unfold spencerUB; nlinarith
        have h := Real.sqrt_le_sqrt h8
        rwa [Real.sqrt_sq (by unfold spencerUB; norm_num : (0 : ℝ) ≤ spencerUB)] at h
      have hmul := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg n)
      rwa [Real.mul_self_sqrt (Nat.cast_nonneg n)] at hmul
    exact le_trans hsum hsq_le
  · by_cases hn500 : n ≤ 500
    · exact checkChunkList_sound nChunks 9 500
        mod5_chunks_ok.1 mod5_chunks_ok.2.1 mod5_chunks_ok.2.2 (by omega) hn500 hA
    · -- Infinite tail `n ≥ 501`
      have hn501 : 501 ≤ n := by omega
      have hck := mod5_tail_ok
      unfold mod5TailBool at hck
      simp only [forceIv_eq, Bool.and_eq_true, decide_eq_true_eq] at hck
      rcases hck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hxtD, hpfD⟩, hiqD⟩, hxtN⟩, hpfN⟩, hiqN⟩, hx1⟩,
        hlo⟩, hhi⟩, hdPos⟩, hFltIv⟩, hprefZ⟩, hinvZ⟩, hsumZ⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnR501 : (501 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn501
      have hM6 : (0 : ℝ) < (M6_NAT : ℝ) := by unfold M6_NAT; norm_num
      have hf_c := fHiPtIv_contains_rowF hxtD hx1 hlo hhi hdPos
      have hy500_c := Iv.ofRat_contains (500 * rho0Num - M6_INT) (by decide : 0 < 1000 * M6_NAT)
      have hFlt_500 : rowF (posRatVal xTailRat) < ((500 : ℝ) * rho0Val - 1) / (1000 : ℝ) := by
        have hlt := lt_of_le_of_lt hf_c.2 (lt_of_lt_of_le
          (div_lt_div_of_pos_right (Int.cast_lt.mpr hFltIv) S_REAL_pos) hy500_c.1)
        have heq : ((500 * rho0Num - M6_INT : Int) : ℝ) / ((1000 * M6_NAT : Nat) : ℝ) =
            ((500 : ℝ) * rho0Val - 1) / (1000 : ℝ) := by
          unfold rho0Val; have hEq : (M6_INT : ℝ) = (M6_NAT : ℝ) := rfl
          push_cast; rw [hEq]; field_simp [hM6.ne']
        linarith
      have hy_mono : ((500 : ℝ) * rho0Val - 1) / (1000 : ℝ) ≤ ((n : ℝ) * rho0Val - 1) / (2 * (n : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      have hpref : ((n : ℝ) * rho0Val - 1) / ((n : ℝ) * gammaVal) ≤ (posRatVal prefInfRat) ^ 2 := by
        have h1 : ((n : ℝ) * rho0Val - 1) / ((n : ℝ) * gammaVal) ≤ rho0Val / gammaVal := by
          rw [div_le_div_iff₀ (mul_pos hn_pos gammaVal_pos) gammaVal_pos]
          nlinarith [gammaVal_pos]
        have h2 : rho0Val / gammaVal ≤ (posRatVal prefInfRat) ^ 2 := by
          unfold posRatVal rho0Val gammaVal
          have hcast : ((rho0Num * Int.ofNat (prefInfRat.den * prefInfRat.den) : Int) : ℝ) ≤
              ((prefInfRat.num * prefInfRat.num * gammaNum : Int) : ℝ) := Int.cast_le.mpr hprefZ
          simp only [Int.ofNat_eq_natCast] at hcast
          push_cast at hcast
          have hpfD' : (0 : ℝ) < (prefInfRat.den : ℝ) := Nat.cast_pos.mpr hpfD
          have hgam : (0 : ℝ) < (gammaNum : ℝ) := by unfold gammaNum; norm_num
          rw [div_div_div_cancel_right₀ hM6.ne', div_pow, div_le_div_iff₀ hgam (pow_pos hpfD' 2)]
          linarith
        exact le_trans h1 h2
      have hinvSq : 1 ≤ (posRatVal invSq501Rat) ^ 2 * (n : ℝ) := by
        have h1 : 1 ≤ (posRatVal invSq501Rat) ^ 2 * (501 : ℝ) := by
          unfold posRatVal
          have hcast : ((Int.ofNat (invSq501Rat.den * invSq501Rat.den) : Int) : ℝ) ≤
              ((invSq501Rat.num * invSq501Rat.num * 501 : Int) : ℝ) := Int.cast_le.mpr hinvZ
          simp only [Int.ofNat_eq_natCast] at hcast
          push_cast at hcast
          have hiqD' : (0 : ℝ) < (invSq501Rat.den : ℝ) := Nat.cast_pos.mpr hiqD
          rw [div_pow, div_mul_eq_mul_div, one_le_div (pow_pos hiqD' 2)]
          linarith
        nlinarith [sq_nonneg (posRatVal invSq501Rat)]
      have hsum : posRatVal prefInfRat * posRatVal xTailRat +
          posRatVal netAddHiRat * posRatVal invSq501Rat ≤ spencerUB := by
        unfold ratLe at hsumZ; simp only [decide_eq_true_eq] at hsumZ
        have hnaD : (0 : ℝ) < (netAddHiRat.den : ℝ) := Nat.cast_pos.mpr (by decide)
        have hcast : (((prefInfRat.num * xTailRat.num * Int.ofNat (netAddHiRat.den * invSq501Rat.den) +
            netAddHiRat.num * invSq501Rat.num * Int.ofNat (prefInfRat.den * xTailRat.den)) * Int.ofNat 400 : Int) : ℝ) ≤
            ((1157 * Int.ofNat (prefInfRat.den * xTailRat.den * (netAddHiRat.den * invSq501Rat.den)) : Int) : ℝ) :=
          Int.cast_le.mpr hsumZ
        simp only [Int.ofNat_eq_natCast] at hcast
        push_cast at hcast
        unfold posRatVal spencerUB
        have hd1 : (0 : ℝ) < (prefInfRat.den : ℝ) := Nat.cast_pos.mpr hpfD
        have hd2 : (0 : ℝ) < (xTailRat.den : ℝ) := Nat.cast_pos.mpr hxtD
        have hd3 : (0 : ℝ) < (invSq501Rat.den : ℝ) := Nat.cast_pos.mpr hiqD
        rw [show (prefInfRat.num : ℝ) / (prefInfRat.den : ℝ) * ((xTailRat.num : ℝ) / (xTailRat.den : ℝ)) +
            (netAddHiRat.num : ℝ) / (netAddHiRat.den : ℝ) * ((invSq501Rat.num : ℝ) / (invSq501Rat.den : ℝ)) =
            ((prefInfRat.num : ℝ) * (xTailRat.num : ℝ) * ((netAddHiRat.den : ℝ) * (invSq501Rat.den : ℝ)) +
             (netAddHiRat.num : ℝ) * (invSq501Rat.num : ℝ) * ((prefInfRat.den : ℝ) * (xTailRat.den : ℝ))) /
            ((prefInfRat.den : ℝ) * (xTailRat.den : ℝ) * ((netAddHiRat.den : ℝ) * (invSq501Rat.den : ℝ))) by
            field_simp [hd1.ne', hd2.ne', hnaD.ne', hd3.ne']]
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 400)]
        linarith
      exact spencer_of_ge9 (by omega) hA hxtD hpfD hiqD hxtN hpfN hiqN
        (lt_of_lt_of_le hFlt_500 hy_mono) hpref hinvSq hsum

end C10c
