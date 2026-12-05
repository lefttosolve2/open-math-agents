import OMAStatements.S_mo_354901

/-!
Proof. Because the hermitian form is anisotropic, every totally isotropic subspace
`W` is zero: for `x ∈ W` we have `h x x = 0`, hence `x = 0`. So every isotropic flag
consists of zero subspaces, and a linear automorphism `g` satisfies
`g x = 0 ↔ x = 0`; thus the stabilizer of any isotropic flag is the whole unitary
group. The empty flag realizes `⊤`, so `parabolics h = {⊤}`: there are no proper
rational parabolics. The Iwasawa-type decomposition `P K = G` is then immediate:
`P = ⊤` and every `g` equals `g * 1` with `1 ∈ K`.
-/

open scoped Pointwise

namespace OMA.S_mo_354901

theorem stab_top {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (h : V → V → E) (anis : ∀ x, h x x = 0 → x = 0) (L : Set (Submodule E V))
    (hiso : ∀ W ∈ L, ∀ x ∈ W, ∀ y ∈ W, h x y = 0) : stabilizer h L = ⊤ := by
  rw [eq_top_iff]
  intro g _ W hW x
  have hbot : ∀ y, y ∈ W ↔ y = 0 := by
    intro y
    constructor
    · intro hy
      exact anis y (hiso W hW y hy y hy)
    · rintro rfl
      exact W.zero_mem
  rw [hbot, hbot]
  exact LinearEquiv.map_eq_zero_iff g.val

end OMA.S_mo_354901

theorem OMA.solution : type_of% @OMA.S_mo_354901.main := by
  intro F E V _ _ _ _ _ _ s _ _ _ _ h _ _ _ anis
  have hpar : OMA.S_mo_354901.parabolics h = {⊤} := by
    ext P
    constructor
    · rintro ⟨L, _, hiso, rfl⟩
      exact OMA.S_mo_354901.stab_top h anis L hiso
    · intro hP
      rw [Set.mem_singleton_iff] at hP
      subst hP
      refine ⟨∅, by intro a ha; exact absurd ha (Set.notMem_empty a), ?_, ?_⟩
      · intro W hW
        exact absurd hW (Set.notMem_empty W)
      · exact (OMA.S_mo_354901.stab_top h anis ∅ (fun W hW => absurd hW (Set.notMem_empty W))).symm
  refine ⟨hpar, ?_⟩
  intro _ _ K _ _ P hP
  rw [hpar, Set.mem_singleton_iff] at hP
  subst hP
  apply Set.eq_univ_of_forall
  intro g
  exact Set.mem_mul.2 ⟨g, trivial, 1, K.one_mem, mul_one g⟩
