import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1

-- Credit: @NathanNT
open Finset

-- For a fixed base b the numbers b * q^e form a chain, even for q = 0.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q K S h anti
  classical
  let base (d : ℕ) := if hd : d ∈ S then (h d hd).choose else 0
  have spec (d : ℕ) (hd : d ∈ S) : base d ≤ K ∧ ∃ e : ℕ, d = base d * q ^ e := by
    simpa only [base, dif_pos hd] using (h d hd).choose_spec
  calc
    S.card ≤ (range (K + 1)).card := by
      refine card_le_card_of_injOn base (fun d hd => mem_range.mpr (Nat.lt_succ_of_le
        (spec d hd).1)) ?_
      intro x hx y hy he
      obtain ⟨i, hi⟩ := (spec x hx).2
      obtain ⟨j, hj⟩ := (spec y hy).2
      rw [he] at hi
      by_contra hne
      rcases le_total i j with hij | hji
      · apply anti hx hy hne
        rw [hj, hi]
        exact mul_dvd_mul_left _ (pow_dvd_pow q hij)
      · apply anti hy hx (Ne.symm hne)
        rw [hj, hi]
        exact mul_dvd_mul_left _ (pow_dvd_pow q hji)
    _ = K + 1 := card_range _
