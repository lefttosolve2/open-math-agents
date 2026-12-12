import OMAReductions.R_Arxiv_0912_2382_curling_number_conjecture_R1

-- Reduction Arxiv.0912.2382.curling_number_conjecture.R1.H2.R2 of step Arxiv.0912.2382.curling_number_conjecture.R1.H2
-- Credit: @para1lel

namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1_H2_R2

open Arxiv.«0912.2382»

/-- If one letter ceases to be appended, restart on a nonempty seed without it,
preserving the future outputs and using only letters of the original orbit. -/
def H1 : Prop := ∀ (L : List ℤ) (c : ℤ) (N : ℕ), L ≠ [] →
    (∀ m ≥ N, (k (S L m) : ℤ) ≠ c) → ∃ (j : ℕ) (T : List ℤ), T ≠ [] ∧
    (∀ m, k (S T m) = k (S L (j+m))) ∧
    (∀ m x, x ∈ S T m → x ≠ c ∧ x ∈ S L (j+m))

/-- Remaining case: every letter in the finite orbit alphabet is an integer at
least two and is appended arbitrarily late. -/
def H2 : Prop := ∀ (L : List ℤ) (A : Finset ℤ), L ≠ [] →
    (∀ m x, x ∈ S L m → x ∈ A) → (∀ x ∈ A, (2 : ℤ) ≤ x) →
    (∀ x ∈ A, ∀ N : ℕ, ∃ m ≥ N, (k (S L m) : ℤ) = x) → ∃ m, k (S L m) = 1

theorem main : H1 → H2 → OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1.H2 := by
  intro shrink recur L hL hp
  have cover (m : ℕ) : ∀ x ∈ S L m, x ∈ L.toFinset := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact ih _ h
      · have hx := List.mem_singleton.mp h
        subst x; exact ih _ (hp m)
  suffices general : ∀ d (A : Finset ℤ) (T : List ℤ), A.card = d → T ≠ [] →
      (∀ m x, x ∈ S T m → x ∈ A) → ∃ m, k (S T m) = 1 by
    exact general _ _ L rfl hL cover
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro A T hcard hT hA
    by_contra! bad
    by_cases often : ∀ x ∈ A, ∀ N : ℕ, ∃ m ≥ N, (k (S T m) : ℤ) = x
    · have high (x : ℤ) (hx : x ∈ A) : 2 ≤ x := by
        obtain ⟨m,_,rfl⟩ := often x hx 0
        have := one_le_k (S_ne_nil hT m)
        have := bad m
        omega
      obtain ⟨m,hm⟩ := recur T A hT hA high often
      exact bad m hm
    · push Not at often
      obtain ⟨x,hx,N,hn⟩ := often
      obtain ⟨j,U,hU,hk,hmem⟩ := shrink T x N hT hn
      have hlt : (A.erase x).card < d := hcard ▸ Finset.card_erase_lt_of_mem hx
      obtain ⟨m,hm⟩ := ih _ hlt (A.erase x) U rfl hU (fun m y hy =>
        Finset.mem_erase.mpr ⟨(hmem m y hy).1,hA _ _ (hmem m y hy).2⟩)
      exact bad (j+m) ((hk m).symm.trans hm)

end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R1_H2_R2
