import OMAStatements.S_arxiv_2512_16500
import Mathlib

/-!
Pushing a formal sum forward along precomposition with `k` and then restricting to points
`p'` of `X'` is the same as restricting to the points `k ∘ p'` of `X`. Since `k` is surjective,
every finite family of points of `X` has this form, so both filtrations impose the same
conditions.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_16500.main := by
  intro X X' Y _ _ _ _ _ _ _ x₀ x₀' y₀ k hk s
  ext v
  simp only [OMA.S_arxiv_2512_16500.filtration, Set.mem_ofPred_eq, Set.mem_preimage]
  have key : ∀ (n : ℕ) (p' : Fin n → X'),
      Finsupp.mapDomain
        (fun (f : OMA.S_arxiv_2512_16500.BasedMap x₀' y₀) (i : Fin n) => f.val (p' i))
        (Finsupp.mapDomain (OMA.S_arxiv_2512_16500.precompose k) v) =
      Finsupp.mapDomain
        (fun (f : OMA.S_arxiv_2512_16500.BasedMap x₀ y₀) (i : Fin n) => f.val (k.val (p' i)))
        v := by
    intro n p'
    rw [← Finsupp.mapDomain_comp]
    rfl
  constructor
  · intro h n hn p'
    exact (key n p').trans (h n hn (fun i => k.val (p' i)))
  · intro h n hn p
    obtain ⟨p', hp'⟩ : ∃ p' : Fin n → X', (fun i => k.val (p' i)) = p :=
      ⟨fun i => (hk (p i)).choose, funext fun i => (hk (p i)).choose_spec⟩
    subst hp'
    exact (key n p').symm.trans (h n hn p')
