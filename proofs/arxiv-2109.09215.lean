import OMAStatements.S_arxiv_2109_09215

namespace D8Lattice

lemma separator {L : Type*} [Lattice L] [Finite L] (x y : L) (hxy : ¬ x ≤ y) :
    ∃ p : L,p ≤ x ∧ ¬ p ≤ y ∧ SupIrred p := by
  classical
  obtain ⟨p,hp,hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun z : L => z ≤ x ∧ ¬ z ≤ y) ⟨x,le_rfl,hxy⟩
  have hir : SupIrred p := by
    constructor
    · intro hglobal
      have hpi : p ≤ p ⊓ y := hglobal inf_le_left
      exact hp.2 (hpi.trans inf_le_right)
    · intro u v huv
      have hup : u ≤ p := by rw [← huv]; exact le_sup_left
      have hvp : v ≤ p := by rw [← huv]; exact le_sup_right
      by_cases hue : u=p
      · exact Or.inl hue
      · have huy : u ≤ y := by
          by_contra h
          have hpu : p ≤ u := hmin ⟨hup.trans hp.1,h⟩ hup
          exact hue (le_antisymm hup hpu)
        by_cases hvy : v ≤ y
        · have hpy : p ≤ y := by rw [← huv]; exact sup_le huy hvy
          exact (hp.2 hpy).elim
        · have hpv : p ≤ v := hmin ⟨hvp.trans hp.1,hvy⟩ hvp
          exact Or.inr (le_antisymm hvp hpv)
  exact ⟨p,hp.1,hp.2,hir⟩

lemma whole : ∀ (L : Type) [Lattice L] [Finite L],
    (∃ a b c : L,a ⊓ (b ⊔ c) ≠ (a ⊓ b) ⊔ (a ⊓ c)) →
    ∃ p : L,SupIrred p ∧ ¬ SupPrime p := by
  rintro L _ _ ⟨a,b,c,hne⟩
  have hyx : (a ⊓ b) ⊔ (a ⊓ c) ≤ a ⊓ (b ⊔ c) :=
    sup_le (le_inf inf_le_left (inf_le_right.trans le_sup_left))
      (le_inf inf_le_left (inf_le_right.trans le_sup_right))
  have hxy : ¬ a ⊓ (b ⊔ c) ≤ (a ⊓ b) ⊔ (a ⊓ c) :=
    fun h => hne (le_antisymm h hyx)
  obtain ⟨p,hpx,hpy,hir⟩ := separator _ _ hxy
  refine ⟨p,hir,?_⟩
  intro hprime
  rcases hprime.2 (hpx.trans inf_le_right) with hpb | hpc
  · exact hpy ((le_inf (hpx.trans inf_le_left) hpb).trans le_sup_left)
  · exact hpy ((le_inf (hpx.trans inf_le_left) hpc).trans le_sup_right)

end D8Lattice

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09215.main := D8Lattice.whole
