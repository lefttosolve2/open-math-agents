import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1

open Finset

namespace OMA396A

lemma step (p n : ℕ) (hp2 : p ≠ 2) :
    (n+1).centralBinom.factorization p + (n+1).factorization p =
      (2*n+1).factorization p + n.centralBinom.factorization p := by
  have h := congrArg (fun m => m.factorization p) (Nat.succ_mul_centralBinom_succ n)
  have c1 := Nat.centralBinom_ne_zero (n+1)
  have c0 := Nat.centralBinom_ne_zero n
  rw [Nat.factorization_mul (by omega) c1, Nat.factorization_mul (by omega) c0,
    Nat.factorization_mul (by omega) (by omega)] at h
  simp only [Finsupp.add_apply] at h
  have h2 : (2:ℕ).factorization p = 0 := by
    rw [Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hp2)]
  omega

end OMA396A

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1.H1 := by
  intro a L p e hp hL
  by_cases hex : ∃ i0 ∈ range L, p ∣ a+i0+1
  · obtain ⟨i0, hi0, hdvd⟩ := hex
    rw [mem_range] at hi0
    have hk : ∀ j < L, j ≠ i0 → (a+j+1).factorization p = 0 := by
      intro j hj hne
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hj'
      rcases lt_or_gt_of_ne hne with h | h
      · have hd := Nat.dvd_sub hdvd hj'
        rw [show a+i0+1 - (a+j+1) = i0 - j by omega] at hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      · have hd := Nat.dvd_sub hj' hdvd
        rw [show a+j+1 - (a+i0+1) = j - i0 by omega] at hd
        have := Nat.le_of_dvd (by omega) hd
        omega
    have hp2 : p ≠ 2 := by omega
    have hodd : ∀ j ≤ i0, ¬ p ∣ 2*(a+j)+1 := by
      intro j hj h
      have hd := Nat.dvd_sub (Dvd.dvd.mul_left hdvd 2) h
      rw [show 2*(a+i0+1) - (2*(a+j)+1) = 2*(i0-j)+1 by omega] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hform : ∀ i ≤ i0, (a+i+1).centralBinom.factorization p +
        ∑ j ∈ range (i+1), (a+j+1).factorization p = a.centralBinom.factorization p := by
      intro i
      induction i with
      | zero =>
        intro _
        have hs := OMA396A.step p a hp2
        have h0 := Nat.factorization_eq_zero_of_not_dvd (hodd 0 (Nat.zero_le _))
        simp only [add_zero, zero_add, sum_range_one] at h0 ⊢
        omega
      | succ i ih =>
        intro hi
        have hs := OMA396A.step p (a+i+1) hp2
        have h0 := Nat.factorization_eq_zero_of_not_dvd (hodd (i+1) hi)
        have ih' := ih (by omega)
        rw [sum_range_succ, show a+(i+1)+1 = a+i+1+1 by ring]
        rw [show 2*(a+(i+1))+1 = 2*(a+i+1)+1 by ring] at h0
        omega
    have hsum1 : ∑ j ∈ range (i0+1), (a+j+1).factorization p = (a+i0+1).factorization p := by
      rw [sum_eq_single i0]
      · intro j hj hne
        exact hk j (by rw [mem_range] at hj; omega) hne
      · intro h; simp at h
    have hsum2 : ∑ i ∈ range L, (e i + 1) * (a+i+1).factorization p =
        (e i0 + 1) * (a+i0+1).factorization p := by
      rw [sum_eq_single i0]
      · intro j hj hne
        rw [hk j (mem_range.1 hj) hne, mul_zero]
      · intro h; exact absurd (mem_range.2 hi0) h
    have hf := hform i0 le_rfl
    rw [hsum1] at hf
    rw [hsum2, add_mul, one_mul]
    constructor
    · intro h
      have := h i0 (mem_range.2 hi0)
      omega
    · intro h i hi
      by_cases hii : i = i0
      · subst hii
        omega
      · rw [hk i (mem_range.1 hi) hii, mul_zero]
        exact Nat.zero_le _
  · push Not at hex
    have hz : ∀ i ∈ range L, (a+i+1).factorization p = 0 :=
      fun i hi => Nat.factorization_eq_zero_of_not_dvd (hex i hi)
    constructor
    · intro _
      rw [sum_eq_zero (fun i hi => by rw [hz i hi, mul_zero])]
      exact Nat.zero_le _
    · intro _ i hi
      rw [hz i hi, mul_zero]
      exact Nat.zero_le _

