import OMAStatements.S_oeis_a336035
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a336035.main) := by
  rintro ⟨a, ha, -, hr⟩
  have hm : (10^10 : ℕ) ∈ Set.range a := by
    rw [hr]
    exact Set.mem_Ioi.mpr (by norm_num)
  obtain ⟨n, hn⟩ := hm
  have h : 0 < OMA.S_oeis_a336035.leadingDigit (a (n+1)) ∧
      OMA.S_oeis_a336035.leadingDigit (a (n+1)) < 10 ∧
      (OMA.S_oeis_a336035.precedingDigits a (n+1))[OMA.S_oeis_a336035.leadingDigit (a (n+1))]?
        = some (OMA.S_oeis_a336035.leadingDigit (a (n+1))) := ha.2.2.2 n
  obtain ⟨h0, h1, h2⟩ := h
  have hd : Nat.digits 10 (10^10) = [0,0,0,0,0,0,0,0,0,0,1] := by norm_num
  simp only [OMA.S_oeis_a336035.precedingDigits, hn, hd] at h2
  generalize OMA.S_oeis_a336035.leadingDigit (a (n+1)) = d at h0 h1 h2
  interval_cases d <;> simp at h2
