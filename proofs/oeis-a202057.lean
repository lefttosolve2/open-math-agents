import OMAStatements.S_oeis_a202057
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a202057.main) := by
  intro h
  have hns : ¬ ∃ t : ℕ, t ^ 2 = 3 := by
    rintro ⟨t, ht⟩
    have : t ≤ 2 := by nlinarith
    interval_cases t <;> omega
  have hm : OMA.S_oeis_a202057.mordellExtension 3 := by
    refine ⟨5, by norm_num, ⟨2, 0⟩, ⟨0, 1⟩, ?_, Or.inr (by norm_num)⟩
    ext <;> simp [pow_three, sq, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] <;> norm_num
  have hl := (h 3 (by norm_num) hns).mp hm
  have := hl.2 3 Nat.prime_three dvd_rfl
  omega
