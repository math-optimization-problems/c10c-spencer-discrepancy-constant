module

public import Spencer.MainProof

@[expose] public section

namespace C10c

/-- Unconditional upper bound for the Spencer discrepancy constant `C_{10c}`:
`C_{10c} ≤ 1157 / 400 = 2.8925` for all `n` and every `A ∈ [-1, 1]^{n × n}`. -/
theorem c10c_spencer_upper_bound :
    IsValidSpencerConst spencerUB ∧ spencerConst ≤ spencerUB ∧
    ∀ (n : ℕ) (A : Fin n → Fin n → ℝ), (∀ i j : Fin n, |A i j| ≤ 1) →
      ∃ x : Fin n → ℝ, (∀ j : Fin n, x j = 1 ∨ x j = -1) ∧
        ∀ i : Fin n, |∑ j : Fin n, A i j * x j| ≤ (1157 : ℝ) / 400 * Real.sqrt n :=
  c10c_spencer_upper_bound_proof

end C10c
