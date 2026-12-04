import OMAStatements.S_arxiv_2310_06742

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_06742.main := by
  classical
  intro X M Y A _ _ _ _ π Q W d _ _ _ _ _
  let cost (y : Y) (a : A) := ∑ x, d x a * W (Q x) y * π x
  have he (y : Y) : ∃ a : A, univ.inf' univ_nonempty (cost y) = cost y a := by
    obtain ⟨a, _, ha⟩ := exists_mem_eq_inf' (s := (univ : Finset A)) univ_nonempty (cost y)
    exact ⟨a, ha⟩
  choose g hg using he
  constructor
  · exact ⟨g, by simp [cost, ← hg]⟩
  · rintro z ⟨f, rfl⟩
    apply sum_le_sum
    intro y _
    exact inf'_le (cost y) (mem_univ (f y))
