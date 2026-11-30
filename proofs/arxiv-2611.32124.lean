import OMAStatements.S_arxiv_2611_32124

/-!
# arxiv-2611.32124, Proposition 1: commutativity of partial-difference convolution

(⇐) If `b ↦ d a b` maps `Iic a` to itself and is involutive there, it is a permutation `σ` of
`Iic a`. Reindexing `∑ᶠ b, g b · f (d a b)` along `σ` (`finsum_comp_equiv`) gives
`∑ᶠ b, g (d a b) · f b`, which is `conv d f g a`.
(⇒) Test with indicator functions: for `f = δ_b`, `g = δ_c` with `c = d a b`, `conv d f g a = 1`.
`conv d g f a` is `0` unless `c ≤ a`, and then it equals `[d a c = b]`. Since `1 ≠ 0` in `R`,
`c ≤ a` and `d a c = b`.
-/

-- Problem: arXiv 2611.32124, Proposition 1 (commutativity of partial-difference convolution)
-- Credit: @SulkBash

open OMA.S_arxiv_2611_32124

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32124.main := by
  intro P R _ _ _ d
  classical
  constructor
  · intro hcomm a b
    set c : P := d a b with hcdef
    let f : P → R := fun x => if x = (b : P) then 1 else 0
    let g : P → R := fun x => if x = c then 1 else 0
    have hf : LocallyFiniteSupport f := fun a' =>
      (Set.finite_singleton (b : P)).subset fun x hx => by
        by_contra hne
        exact hx.2 (if_neg hne)
    have hg : LocallyFiniteSupport g := fun a' =>
      (Set.finite_singleton c).subset fun x hx => by
        by_contra hne
        exact hx.2 (if_neg hne)
    have h1 : conv d f g a = 1 := by
      unfold conv
      rw [finsum_eq_single _ b]
      · simp [f, g, hcdef]
      · intro x hx
        have : (x : P) ≠ (b : P) := fun h => hx (Subtype.ext h)
        simp [f, this]
    have h2 := hcomm f g hf hg a
    rw [h1] at h2
    by_cases hc : c ≤ a
    · refine ⟨hc, ?_⟩
      have h3 : conv d g f a = if d a ⟨c, hc⟩ = (b : P) then 1 else 0 := by
        unfold conv
        rw [finsum_eq_single _ ⟨c, hc⟩]
        · simp [g, f]
        · intro x hx
          have : (x : P) ≠ c := fun h => hx (Subtype.ext h)
          simp [g, this]
      rw [h3] at h2
      by_contra hne
      rw [if_neg hne] at h2
      exact one_ne_zero h2
    · exfalso
      have h3 : conv d g f a = 0 := by
        unfold conv
        apply finsum_eq_zero_of_forall_eq_zero
        intro x
        have : (x : P) ≠ c := fun h => hc (h ▸ x.2)
        simp [g, this]
      rw [h3] at h2
      exact one_ne_zero h2
  · intro hinv f g _ _ a
    let σ : Set.Iic a → Set.Iic a := fun b => ⟨d a b, (hinv a b).1⟩
    have hσ : Function.Involutive σ := fun b => Subtype.ext (hinv a b).2
    unfold conv
    rw [← finsum_comp_equiv (Function.Involutive.toPerm σ hσ)]
    congr 1
    funext b
    simp only [Function.Involutive.coe_toPerm, σ]
    rw [(hinv a b).2, mul_comm]
