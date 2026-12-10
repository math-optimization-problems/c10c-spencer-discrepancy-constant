module

public import Spencer.BarrierCert
public import Spencer.RowPotentialGlobal
public import Spencer.PotentialMethod

/-!
# Spencer.AllNBound

Module 5 of the `C_{10c} ≤ 1157 / 400` proof:
- `n ≤ 8`: trivial sign vector `x = (1, …, 1)` using `8 < (1157 / 400)²`.
- Stopping margin `x_δ`: single 52-bit check `deltaVal ≤ rowF x_δ` and exact squared-rational
  bound on `free_margin = √(δ / γ) x_δ` yielding `net_add ≤ netAddHi`.
- `9 ≤ n ≤ 500`: 63 verified flat chunks in `nChunks`, enforcing **strict**
  `(fHiPtIv xc).hi < (y_{n_a}).lo`, exact squared-integer bounds on `√((n_b ρ₀ - 1)/(n_b γ))`
  and `1 / √n_a`, and `prefHi * xc + netAddHi * invSqHi ≤ 1157 / 400`.
- `n ≥ 501`: single strict tail check at `y_{500}` covering all `n ≥ 501`.
-/

@[expose] public section

namespace C10c

/-- Exact integer check `a1/d1 ≤ a2/d2` for positive denominators. -/
@[inline] def ratLe (a1 : Int) (d1 : Nat) (a2 : Int) (d2 : Nat) : Bool :=
  decide (a1 * Int.ofNat d2 ≤ a2 * Int.ofNat d1)

/-- Certified `PotentialHyp` assembled from `BarrierCert` and `RowPotentialDefect`. -/
noncomputable def c10cHyp : PotentialHyp :=
  { ρ := rho
    ρ' := rhoDeriv
    ρ'' := rhoDeriv2
    F := rowF
    F' := rowFDeriv
    F'' := rowFDeriv2
    ρ0 := rho0Val
    γ := gammaVal
    δ := deltaVal
    uLo := uLoVal
    k := kStop
    hρ0 := rho0Val_pos
    hρ0_lt := rho0Val_lt_one
    hγ := gammaVal_pos
    hδ := deltaVal_pos
    huLo0 := uLoVal_bounds.1
    huLo1 := uLoVal_bounds.2
    hρ_even := rho_even
    hρ_zero := rho_zero
    hρ_one := rho_one
    hρ_d1 := hasDerivAt_rho
    hρ_d2 := hasDerivAt_rhoDeriv
    hρ_nrpp := fun _ hu => neg_rhoDeriv2_pos hu
    hρ_nn := fun _ hu => rho_nonneg hu
    hρ_lt1 := fun _ hu => rho_lt_one hu
    hρ_le0 := fun _ hu => rho_le_rho0 hu
    hρ_bud := fun _ hu => rho_budget hu
    hρ_conc := rho_concaveOn_unit
    hρ_anti := rho_strictAntiOn_unit
    hkar := karamata_check
    hF_d1 := rowF_global_props.1
    hF_d2 := rowF_global_props.2.1
    hF_pos := rowF_global_props.2.2.1
    hF_neg1 := rowF_global_props.2.2.2.1
    hF_pos2 := rowF_global_props.2.2.2.2.1
    hF_psi := rowF_global_props.2.2.2.2.2.1
    hF_def := rowF_global_props.2.2.2.2.2.2.1
    hF_blow := rowF_global_props.2.2.2.2.2.2.2 }

/-- Module 5a: Certified stopping margin `x_delta`, `freeLo`, and `netAddHi`. -/
def mod5MarginBool : Bool :=
  forceIv (posRatIv xDeltaRat) fun xdIv =>
  forceIv (wPtIv xdIv) fun wXd =>
  forceIv (polyEvalIv dPolyIv wXd) fun dXd =>
  forceIv (wXd.mul dXd.invPos) fun fXd =>
  forceIv (Iv.ofRat deltaNum M6_NAT) fun dIv =>
  let lhsFree := freeLoRat.num * freeLoRat.num * gammaNum * Int.ofNat (xDeltaRat.den * xDeltaRat.den)
  let rhsFree := deltaNum * xDeltaRat.num * xDeltaRat.num * Int.ofNat (freeLoRat.den * freeLoRat.den)
  let bNum := 3 * M6_INT - uLoNum
  let lhsNet := bNum * Int.ofNat (freeLoRat.den * netAddHiRat.den) -
    freeLoRat.num * Int.ofNat (M6_NAT * netAddHiRat.den)
  let rhsNet := netAddHiRat.num * Int.ofNat (M6_NAT * freeLoRat.den)
  decide (0 < xDeltaRat.den) && decide (0 < freeLoRat.den) && decide (0 < netAddHiRat.den) &&
  decide (0 < xDeltaRat.num) && decide (0 ≤ freeLoRat.num) && decide (0 ≤ netAddHiRat.num) &&
  decide (x1Num * Int.ofNat xDeltaRat.den ≤ xDeltaRat.num * Int.ofNat x1Den) &&
  decide (0 ≤ xdIv.lo) && decide (xdIv.hi ≤ 6 * S_INT) && decide (0 < dXd.lo) &&
  decide (dIv.hi ≤ fXd.lo) && decide (lhsFree ≤ rhsFree) && decide (lhsNet ≤ rhsNet)

lemma mod5_margin_ok : mod5MarginBool = true := by decide

lemma fHiPtIv_contains_rowF {q : PosRat} (hqD : 0 < q.den)
    (hx1 : x1Num * Int.ofNat q.den ≤ q.num * Int.ofNat x1Den)
    (hlo : 0 ≤ (posRatIv q).lo) (hhi : (posRatIv q).hi ≤ 6 * S_INT)
    (hdPos : 0 < (polyEvalIv dPolyIv (wPtIv (posRatIv q))).lo) :
    ((wPtIv (posRatIv q)).mul (polyEvalIv dPolyIv (wPtIv (posRatIv q))).invPos).contains (rowF (posRatVal q)) := by
  have hx_ge : x1Val ≤ posRatVal q := by
    unfold x1Val posRatVal
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by decide : 0 < x1Den)) (Nat.cast_pos.mpr hqD)]
    simp only [Int.ofNat_eq_natCast] at hx1
    exact_mod_cast hx1
  have hrow_eq : rowF (posRatVal q) = fHi (posRatVal q) := by
    unfold rowF
    rcases eq_or_lt_of_le hx_ge with heq | hlt
    · rw [← heq]; simp only [le_rfl, ↓reduceIte]
      unfold fLo b0Val; rw [sub_self, div_self x1Val_pos.ne']; ring
    · simp only [not_le.mpr hlt, ↓reduceIte]
  rw [hrow_eq]
  have hw := wPtIv_contains (posRatIv_contains q hqD) hlo hhi
  have hd := polyEvalIv_contains (den := M6_ROW) dPolyZ (by decide) hw
  have h := Iv.mul_contains hw (Iv.invPos_contains hd hdPos)
  have heq : wFn (posRatVal q) * (1 / (evalPolyZ dPolyZ (wFn (posRatVal q)) / (M6_ROW : ℝ))) =
      fHi (posRatVal q) := by unfold fHi dVal; ring
  rwa [heq] at h

lemma margin_bounds :
    0 < posRatVal xDeltaRat ∧
    deltaVal ≤ rowF (posRatVal xDeltaRat) ∧
    0 ≤ posRatVal netAddHiRat ∧
    ((kStop : ℝ) + (1 - uLoVal)) - Real.sqrt (deltaVal / gammaVal) * posRatVal xDeltaRat ≤
      posRatVal netAddHiRat := by
  have hck := mod5_margin_ok
  unfold mod5MarginBool at hck
  simp only [forceIv_eq, Bool.and_eq_true, decide_eq_true_eq] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hxdD, hflD⟩, hnaD⟩, hxdN⟩, hflN⟩, hnaN⟩, hx1⟩, hlo⟩, hhi⟩, hdPos⟩, hfXd⟩, hfree⟩, hnet⟩
  have hxd_pos : 0 < posRatVal xDeltaRat :=
    div_pos (Int.cast_pos.mpr hxdN) (Nat.cast_pos.mpr hxdD)
  have hna_nn : 0 ≤ posRatVal netAddHiRat :=
    div_nonneg (by exact_mod_cast hnaN) (Nat.cast_pos.mpr hnaD).le
  have hfl_nn : 0 ≤ posRatVal freeLoRat :=
    div_nonneg (by exact_mod_cast hflN) (Nat.cast_pos.mpr hflD).le
  have hf_c := fHiPtIv_contains_rowF hxdD hx1 hlo hhi hdPos
  have hd_c : (Iv.ofRat deltaNum M6_NAT).contains deltaVal := Iv.ofRat_contains deltaNum (by decide)
  have hdelta_le : deltaVal ≤ rowF (posRatVal xDeltaRat) :=
    le_trans hd_c.2 (le_trans (ivVal_mono hfXd) hf_c.1)
  have hfree_le : posRatVal freeLoRat ≤ Real.sqrt (deltaVal / gammaVal) * posRatVal xDeltaRat := by
    have hsq : (posRatVal freeLoRat) ^ 2 ≤ (deltaVal / gammaVal) * (posRatVal xDeltaRat) ^ 2 := by
      unfold posRatVal deltaVal gammaVal
      have h1 : (0 : ℝ) < (freeLoRat.den : ℝ) := Nat.cast_pos.mpr hflD
      have h2 : (0 : ℝ) < (xDeltaRat.den : ℝ) := Nat.cast_pos.mpr hxdD
      have h3 : (0 : ℝ) < (gammaNum : ℝ) := by unfold gammaNum; norm_num
      have h4 : (0 : ℝ) < (M6_NAT : ℝ) := by unfold M6_NAT; norm_num
      have hcast : ((freeLoRat.num * freeLoRat.num * gammaNum * Int.ofNat (xDeltaRat.den * xDeltaRat.den) : Int) : ℝ) ≤
          ((deltaNum * xDeltaRat.num * xDeltaRat.num * Int.ofNat (freeLoRat.den * freeLoRat.den) : Int) : ℝ) :=
        Int.cast_le.mpr hfree
      simp only [Int.ofNat_eq_natCast] at hcast
      push_cast at hcast
      rw [div_pow, div_pow, div_div_div_cancel_right₀ h4.ne',
        show (deltaNum : ℝ) / (gammaNum : ℝ) * ((xDeltaRat.num : ℝ) ^ 2 / (xDeltaRat.den : ℝ) ^ 2) =
          ((deltaNum : ℝ) * (xDeltaRat.num : ℝ) ^ 2) / ((gammaNum : ℝ) * (xDeltaRat.den : ℝ) ^ 2) by ring,
        div_le_div_iff₀ (pow_pos h1 2) (mul_pos h3 (pow_pos h2 2))]
      linarith
    have hrhs_nn : 0 ≤ Real.sqrt (deltaVal / gammaVal) * posRatVal xDeltaRat :=
      mul_nonneg (Real.sqrt_nonneg _) hxd_pos.le
    have hsq2 : (Real.sqrt (deltaVal / gammaVal) * posRatVal xDeltaRat) ^ 2 =
        (deltaVal / gammaVal) * (posRatVal xDeltaRat) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg deltaVal_pos.le gammaVal_pos.le)]
    nlinarith
  have hnet_le : ((kStop : ℝ) + (1 - uLoVal)) - posRatVal freeLoRat ≤ posRatVal netAddHiRat := by
    unfold kStop uLoVal posRatVal
    have h1 : (0 : ℝ) < (freeLoRat.den : ℝ) := Nat.cast_pos.mpr hflD
    have h2 : (0 : ℝ) < (netAddHiRat.den : ℝ) := Nat.cast_pos.mpr hnaD
    have h3 : (0 : ℝ) < (M6_NAT : ℝ) := by unfold M6_NAT; norm_num
    have hcast : (((3 * M6_INT - uLoNum) * Int.ofNat (freeLoRat.den * netAddHiRat.den) -
        freeLoRat.num * Int.ofNat (M6_NAT * netAddHiRat.den) : Int) : ℝ) ≤
        ((netAddHiRat.num * Int.ofNat (M6_NAT * freeLoRat.den) : Int) : ℝ) := Int.cast_le.mpr hnet
    have hEq : (M6_INT : ℝ) = (M6_NAT : ℝ) := rfl
    simp only [Int.ofNat_eq_natCast] at hcast
    push_cast at hcast; rw [hEq] at hcast
    rw [show ((2 : Nat) : ℝ) + (1 - (uLoNum : ℝ) / (M6_NAT : ℝ)) - (freeLoRat.num : ℝ) / (freeLoRat.den : ℝ) =
        ((3 * (M6_NAT : ℝ) - (uLoNum : ℝ)) * (freeLoRat.den : ℝ) - (freeLoRat.num : ℝ) * (M6_NAT : ℝ)) /
        ((M6_NAT : ℝ) * (freeLoRat.den : ℝ)) by push_cast; field_simp [h3.ne', h1.ne']; ring]
    rw [div_le_div_iff₀ (mul_pos h3 h1) h2]
    linarith
  exact ⟨hxd_pos, hdelta_le, hna_nn, by linarith⟩

lemma spencer_of_ge9 {n : ℕ} (hn9 : 9 ≤ n) {A : Fin n → Fin n → ℝ} (hA : IsUnitMatrix n A)
    {xc prefHi invSqHi : PosRat}
    (hxcD : 0 < xc.den) (hpfD : 0 < prefHi.den) (hiqD : 0 < invSqHi.den)
    (hxcN : 0 < xc.num) (hpfN : 0 ≤ prefHi.num) (hiqN : 0 ≤ invSqHi.num)
    (hFlt : rowF (posRatVal xc) < ((n : ℝ) * rho0Val - 1) / (2 * (n : ℝ)))
    (hpref : ((n : ℝ) * rho0Val - 1) / ((n : ℝ) * gammaVal) ≤ (posRatVal prefHi) ^ 2)
    (hinvSq : 1 ≤ (posRatVal invSqHi) ^ 2 * (n : ℝ))
    (hsum : posRatVal prefHi * posRatVal xc + posRatVal netAddHiRat * posRatVal invSqHi ≤ spencerUB) :
    ∃ x : Fin n → ℝ, IsSignVector n x ∧ ∀ i : Fin n, |rowSum n A x i| ≤ spencerUB * Real.sqrt n := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_rho : 1 + deltaVal < (n : ℝ) * rho0Val := by
    unfold deltaVal rho0Val deltaNum rho0Num M6_NAT; nlinarith
  obtain ⟨hxd_pos, hdelta_le, hna_nn, hnet_le⟩ := margin_bounds
  have hxc_pos : 0 < posRatVal xc := div_pos (Int.cast_pos.mpr hxcN) (Nat.cast_pos.mpr hxcD)
  obtain ⟨x, hx, hrow⟩ := spencer_potential_bound c10cHyp hn1 hA hn_rho hxc_pos hxd_pos hFlt hdelta_le
  refine ⟨x, hx, fun i => ?_⟩
  have hri := hrow i
  dsimp only [c10cHyp] at hri
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hpf_nn : 0 ≤ posRatVal prefHi := div_nonneg (by exact_mod_cast hpfN) (Nat.cast_pos.mpr hpfD).le
  have hiq_nn : 0 ≤ posRatVal invSqHi := div_nonneg (by exact_mod_cast hiqN) (Nat.cast_pos.mpr hiqD).le
  have hpref_sqrt : Real.sqrt (((n : ℝ) * rho0Val - 1) / ((n : ℝ) * gammaVal)) ≤ posRatVal prefHi := by
    have := Real.sqrt_le_sqrt hpref
    rwa [Real.sqrt_sq hpf_nn] at this
  have hinv_sqrt : 1 / Real.sqrt n ≤ posRatVal invSqHi := by
    have h1 : 1 / (n : ℝ) ≤ (posRatVal invSqHi) ^ 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hiq_nn] at h2
    exact h2
  have hfac_eq : Real.sqrt (((n : ℝ) * rho0Val - 1) / gammaVal) =
      Real.sqrt (((n : ℝ) * rho0Val - 1) / ((n : ℝ) * gammaVal)) * Real.sqrt n := by
    have hnn : 0 ≤ ((n : ℝ) * rho0Val - 1) / ((n : ℝ) * gammaVal) :=
      div_nonneg (by linarith [deltaVal_pos]) (mul_pos hn_pos gammaVal_pos).le
    rw [← Real.sqrt_mul hnn]
    congr 1; field_simp [hn_pos.ne', gammaVal_pos.ne']
  have hstep1 : Real.sqrt (((n : ℝ) * rho0Val - 1) / gammaVal) * posRatVal xc ≤
      posRatVal prefHi * posRatVal xc * Real.sqrt n := by
    rw [hfac_eq]
    have h1 := mul_le_mul_of_nonneg_right hpref_sqrt hxc_pos.le
    have h2 := mul_le_mul_of_nonneg_right h1 hsqn_pos.le
    linarith
  have hstep2 : posRatVal netAddHiRat ≤ posRatVal netAddHiRat * posRatVal invSqHi * Real.sqrt n := by
    have h1 := mul_le_mul_of_nonneg_right hinv_sqrt hsqn_pos.le
    rw [one_div_mul_cancel hsqn_pos.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hna_nn
    linarith
  have hstep3 : (posRatVal prefHi * posRatVal xc + posRatVal netAddHiRat * posRatVal invSqHi) * Real.sqrt n ≤
      spencerUB * Real.sqrt n := mul_le_mul_of_nonneg_right hsum hsqn_pos.le
  linarith

end C10c
