import OMAStatements.S_mo_129263
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_129263.main := by
  open OMA.S_mo_129263 Finset in
  intro i hi j hj hij
  have hI : ({i} : Finset ℕ) ⊆ U := singleton_subset_iff.2 hi
  have hIJ : ({i,j} : Finset ℕ) ⊆ U := insert_subset hi (singleton_subset_iff.2 hj)
  have h₁ := card_filter_powersetCard_subset {i} U 33 hI (by simp)
  have h₂ := card_filter_powersetCard_subset {i,j} U 33 hIJ (by simp [hij])
  simp only [singleton_subset_iff,insert_subset_iff,card_singleton,card_insert_of_notMem
    (show i ∉ ({j} : Finset ℕ) by simpa using hij),U,card_range] at h₁ h₂
  have hC₀ : (100 : ℕ).choose 33 = 294692427022540894366527900 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    norm_num [Nat.factorial]
  have hC₁ : (99 : ℕ).choose 32 = 97248500917438495140954207 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    norm_num [Nat.factorial]
  have hC₂ : (98 : ℕ).choose 31 = 31433858882404362065762976 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    norm_num [Nat.factorial]
  have hi' : i < 100 := mem_range.mp hi
  have hj' : j < 100 := mem_range.mp hj
  norm_num [prob,hi',hj',h₁,h₂,U,card_powersetCard,hC₀,hC₁,hC₂]
