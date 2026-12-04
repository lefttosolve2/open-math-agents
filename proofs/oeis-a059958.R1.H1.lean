import OMAReductions.R_oeis_a059958_R1

open OMA.S_oeis_a059958

private theorem leastAt (P : ℕ → Prop) (v : ℕ) (hv : P v)
    (before : ∀ j : Fin v, ¬ P j.val) : sInf {x | P x} = v := by
  have hmem : v ∈ {x | P x} := hv
  apply le_antisymm (Nat.sInf_le hmem)
  by_contra! h
  exact before ⟨_, h⟩ (Nat.sInf_mem ⟨v, hmem⟩)

private theorem compareAt (n m : ℕ)
    (ha : 1 ≤ m ∧ n ≤ (m * (m + 1)).primeFactors.card)
    (hb : 2 ≤ m + 1 ∧ (m + 1).primeFactors.card + m.primeFactors.card = n)
    (ha' : ∀ j : Fin m, ¬ (1 ≤ j.val ∧ n ≤ (j.val * (j.val + 1)).primeFactors.card))
    (hb' : ∀ j : Fin (m + 1), ¬ (2 ≤ j.val ∧ j.val.primeFactors.card +
        (j.val - 1).primeFactors.card = n)) : a n = base n - 1 := by
  have h₁ : a n = m := leastAt _ m ha ha'
  have h₂ : base n = m + 1 := leastAt _ (m + 1) (by simpa using hb) hb'
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a059958_R1.H1 := by
  intro n hn htop
  interval_cases n
  · apply compareAt 1 1 <;> decide +kernel
  · apply compareAt 2 2 <;> decide +kernel
  · apply compareAt 3 5 <;> decide +kernel
  · apply compareAt 4 14 <;> decide +kernel
  · apply compareAt 5 65 <;> decide +kernel
  · apply compareAt 6 209 <;> decide +kernel
  · apply compareAt 7 714 <;> decide +kernel
