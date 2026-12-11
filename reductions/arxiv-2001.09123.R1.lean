import OMAStatements.S_arxiv_2001_09123

namespace OMA.R_arxiv_2001_09123_R1

open OMA.S_arxiv_2001_09123

/-- The proposed greatest value belongs to the defining set. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → (if Odd n then (n - 1).factorial else n * (n - 2).factorial) ∈ {k : ℕ | ∃ w v : Fin n → ℝ, w ≠ 0 ∧ Function.Injective v ∧ ∑ i, v i ≠ 0 ∧ k = cnt n w v}

/-- Every element of the defining set has the proposed greatest value as its bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ m ∈ {k : ℕ | ∃ w v : Fin n → ℝ, w ≠ 0 ∧ Function.Injective v ∧ ∑ i, v i ≠ 0 ∧ k = cnt n w v}, m ≤ (if Odd n then (n - 1).factorial else n * (n - 2).factorial)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2001_09123.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_arxiv_2001_09123_R1
