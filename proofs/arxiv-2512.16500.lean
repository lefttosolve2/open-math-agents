import OMAStatements.S_arxiv_2512_16500

-- Problem: arxiv-2512.16500 (statement written in this run, statements/arxiv-2512.16500.lean)
-- Credit: @julianibarz

open OMA.S_arxiv_2512_16500

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_16500.main := by
  intro X X' Y _ _ _ _ _ _ _ x₀ x₀' y₀ k hk s
  ext v
  have restrict_precompose (n : ℕ) (q : Fin n → X') :
      (v.mapDomain (precompose k)).mapDomain (fun f i => f.val (q i)) =
        v.mapDomain (fun f i => f.val ((k.val ∘ q) i)) :=
    Finsupp.mapDomain_comp.symm
  constructor
  · intro hv n hn q
    exact (restrict_precompose n q).trans (hv n hn (k.val ∘ q))
  · intro hv n hn p
    let q : Fin n → X' := fun i => Function.surjInv hk (p i)
    have hq : k.val ∘ q = p := funext fun i => Function.surjInv_eq hk (p i)
    have h := (restrict_precompose n q).symm.trans (hv n hn q)
    simpa only [hq] using h
