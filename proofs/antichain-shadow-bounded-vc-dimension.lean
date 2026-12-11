import OMAStatements.S_antichain_shadow_bounded_vc_dimension

/-!
The formal statement is false. Its equality case asks that `𝒜` be the full layer of `r`-subsets
of the whole ground set `Fin n` with `r + d = n`, but the source (Zhao–Ge, Conjecture 4.1) allows
the layer `(Q choose r)` of any `Q ⊆ [n]` with `|Q| = r + d`, and such a layer need not use all
of `[n]`.

Counterexample: `n = 4`, `d = 1`, `𝒜 = {{0,1}, {0,2}, {1,2}}` (all pairs of `Q = {0,1,2}`).
It is an antichain of sets of size `2`, it shatters no pair, and its `1`-shadow
`{{0}, {1}, {2}}` has `3 = |𝒜|` elements. The statement would then force `𝒜` to be the layer of
all `3`-subsets of `Fin 4`, which it is not.
-/

theorem OMA.disproof :
    ¬ (type_of% @OMA.S_antichain_shadow_bounded_vc_dimension.main) := by
  intro h
  have hvc : ∀ S : Finset (Fin 4), OMA.S_antichain_shadow_bounded_vc_dimension.Shattered 4
      ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 4))) S → S.card ≤ 1 := by
    unfold OMA.S_antichain_shadow_bounded_vc_dimension.Shattered
    decide
  obtain ⟨r, hr, h1, h2⟩ :=
    (h 4 1 le_rfl {{0, 1}, {0, 2}, {1, 2}} (by decide) (by decide) hvc (by decide)).2
      (by decide)
  obtain rfl : r = 3 := by omega
  exact absurd hr (by decide)
