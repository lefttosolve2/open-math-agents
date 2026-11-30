import OMAStatements.S_arxiv_2401_09497
import Mathlib

open OMA.S_arxiv_2401_09497

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_09497.main := by
  intro p hp
  have hp2 := hp.two_le
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi ⊢
    unfold oneInversion
    split_ifs <;> omega
  · intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    unfold oneInversion at hab
    split_ifs at hab <;> omega
  · intro y hy
    simp only [Finset.coe_Icc, Set.mem_Icc] at hy
    by_cases h1 : y = 1
    · refine ⟨p - 1, ?_, ?_⟩
      · simp only [Finset.coe_Icc, Set.mem_Icc]; omega
      · simp [oneInversion, h1]
    · refine ⟨y - 1, ?_, ?_⟩
      · simp only [Finset.coe_Icc, Set.mem_Icc]; omega
      · unfold oneInversion
        split_ifs <;> omega
  · intro i hi j hj m hmi hmij
    simp only [Finset.mem_Icc] at hi hj
    unfold oneInversion at hmi ⊢
    by_cases hik : i = p - 1
    · rw [if_pos hik] at hmi
      exact dvd_trans hmi (by simp)
    rw [if_neg hik] at hmi
    by_cases hjk : j = p - 1
    · rw [if_pos hjk]
      have hmp : m ∣ (p : ℤ) := by
        have := dvd_sub hmi hmij
        have e : ((i + 1 : ℕ) : ℤ) - ((i : ℤ) - (j : ℤ)) = (p : ℤ) := by
          push_cast; omega
        rwa [e] at this
      have hcop : Nat.Coprime p (i + 1) :=
        (Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      have hic : IsCoprime (p : ℤ) ((i + 1 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      exact (hic.isUnit_of_dvd' hmp hmi).dvd
    · rw [if_neg hjk]
      have := dvd_sub hmi hmij
      have e : ((i + 1 : ℕ) : ℤ) - ((i : ℤ) - (j : ℤ)) = ((j + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rwa [e] at this
