import OMAStatements.S_arxiv_2512_16500

open OMA.S_arxiv_2512_16500

namespace OMA.P_arxiv_2512_16500
end OMA.P_arxiv_2512_16500

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_16500.main := by
  intro X X' Y _ _ _ _ _ _ _ x₀ x₀' y₀ k hk s
  ext v
  show (∀ n < s, ∀ p : Fin n → X, _ = _) ↔ (∀ n < s, ∀ p : Fin n → X', _ = _)
  have key : ∀ (n : ℕ) (p' : Fin n → X'),
      (Finsupp.mapDomain (precompose k) v).mapDomain
          (fun (f : BasedMap x₀' y₀) i => f.val (p' i)) =
        v.mapDomain (fun (f : BasedMap x₀ y₀) i => f.val (k.val (p' i))) := by
    intro n p'
    rw [← Finsupp.mapDomain_comp]
    rfl
  constructor
  · intro h n hn p'
    rw [key]
    exact h n hn _
  · intro h n hn p
    choose p' hp' using fun i => hk (p i)
    have h2 := h n hn p'
    rw [key] at h2
    simpa only [hp'] using h2
