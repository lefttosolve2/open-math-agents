import OMAStatements.S_arxiv_2512_16500

open OMA.S_arxiv_2512_16500

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_16500.main := by
  intro X X' Y _ _ _ _ _ _ _ x₀ x₀' y₀ k hk s
  ext v
  change (∀ n < s, ∀ p : Fin n → X, v.mapDomain (fun f i => f.val (p i)) = 0) ↔
    (∀ n < s, ∀ p : Fin n → X',
      (v.mapDomain (precompose k)).mapDomain (fun f i => f.val (p i)) = 0)
  have e (n : ℕ) (p : Fin n → X') :
      (v.mapDomain (precompose k)).mapDomain (fun f i => f.val (p i)) =
        v.mapDomain (fun f i => f.val (k.val (p i))) := by
    exact (Finsupp.mapDomain_comp (v := v) (f := precompose k)
      (g := fun (f : BasedMap x₀' y₀) i => f.val (p i))).symm
  constructor
  · intro h n hn p
    rw [e]
    exact h n hn (fun i => k.val (p i))
  · intro h n hn p
    choose q hq using fun i => hk (p i)
    have h' := h n hn q
    rw [e] at h'
    simpa only [hq] using h'
