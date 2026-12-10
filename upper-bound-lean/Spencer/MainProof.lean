module

public import Spencer.AllNBound

/-!
# Spencer.MainProof

Final assembly of the unconditional upper bound `C_{10c} ≤ 1157 / 400 = 2.8925` for the
Spencer discrepancy constant across all `n : ℕ` and all `A ∈ [-1, 1]^{n × n}`.
-/

@[expose] public section

namespace C10c

theorem c10c_spencer_upper_bound_proof :
    IsValidSpencerConst spencerUB ∧ spencerConst ≤ spencerUB ∧
    ∀ (n : ℕ) (A : Fin n → Fin n → ℝ), (∀ i j : Fin n, |A i j| ≤ 1) →
      ∃ x : Fin n → ℝ, (∀ j : Fin n, x j = 1 ∨ x j = -1) ∧
        ∀ i : Fin n, |∑ j : Fin n, A i j * x j| ≤ (1157 : ℝ) / 400 * Real.sqrt n := by
  have hvalid : IsValidSpencerConst spencerUB := all_n_spencer_bound
  exact ⟨hvalid, spencerConst_le_of_valid hvalid, hvalid⟩

end C10c
