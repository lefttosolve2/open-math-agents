import OMAStatements.S_mo_65799
open Finset

theorem OMA.key65799 : ∀ m ∈ Icc (-6 : ℤ) 6, ∀ n ∈ Icc (-6 : ℤ) 6,
    ∀ p ∈ Icc (-6 : ℤ) 6, ¬ (p ^ 2 + (m ^ 2 + n ^ 2) = 37 ∧
      ({|2 * m * p|, |2 * n * p|, |p ^ 2 - (m ^ 2 + n ^ 2)|} : Multiset ℤ) = {3, 8, 36}) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_65799.main := by
  refine ⟨fun m n p => by ring, fun m n p q => by ring, by norm_num, ?_⟩
  rintro ⟨m, n, p, h1, h2⟩
  have hm : m ∈ Icc (-6 : ℤ) 6 := by
    rw [mem_Icc]
    constructor <;> nlinarith [sq_nonneg n, sq_nonneg p]
  have hn : n ∈ Icc (-6 : ℤ) 6 := by
    rw [mem_Icc]
    constructor <;> nlinarith [sq_nonneg m, sq_nonneg p]
  have hp : p ∈ Icc (-6 : ℤ) 6 := by
    rw [mem_Icc]
    constructor <;> nlinarith [sq_nonneg m, sq_nonneg n]
  exact OMA.key65799 m hm n hn p hp ⟨h1, h2⟩
