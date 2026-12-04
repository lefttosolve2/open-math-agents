import OMAStatements.S_mo_219896

open OMA.S_mo_219896 groupHomology
namespace OMA.X_mo_219896
private theorem bound {G : Type} [Group G] [Finite G] (A : Rep.{0} ℤ G) [Finite A] :
    Finite (H1 A) ∧ Nat.card (H1 A) ≤ Nat.card A ^ (Nat.card G - 1) := by
  classical
  let C := {x : cycles₁ A // x.val 1 = 0}
  let π : C → H1 A := fun x => H1π A x.val
  let j : C → ({g : G // g ≠ 1} → A) := fun x g => x.val.val g
  have hj : Function.Injective j := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    ext g
    by_cases hg : g = 1
    · subst g
      exact x.property.trans y.property.symm
    · exact congrFun he ⟨g,hg⟩
  letI : Finite C := Finite.of_injective j hj
  have hπ : Function.Surjective π := by
    intro z
    induction z using H1_induction_on with
    | h x =>
      let b := Finsupp.single (1 : G) (x.val 1)
      have hb : b ∈ boundaries₁ A := single_one_mem_boundaries₁ _
      let y : cycles₁ A := ⟨x.val - b, (cycles₁ A).sub_mem x.property (mem_cycles₁_of_mem_boundaries₁ _ hb)⟩
      refine ⟨⟨y, by simp [y,b]⟩, ?_⟩
      apply (H1π_eq_iff _ _).2
      change x.val - b - x.val ∈ boundaries₁ A
      rw [show x.val - b - x.val = -b by abel]
      exact (boundaries₁ A).neg_mem hb
  refine ⟨Finite.of_surjective π hπ, (Nat.card_le_card_of_surjective π hπ).trans ?_⟩
  apply (Nat.card_le_card_of_injective j hj).trans_eq
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite A
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
end OMA.X_mo_219896
open OMA.X_mo_219896
theorem OMA.solution : type_of% @OMA.S_mo_219896.main := by
  intro G _ _ p _ _ N _
  let A := Rep.of (conjRep N)
  let B := Rep.of (quotientConjRep N)
  letI : Finite A := inferInstanceAs (Finite (Additive (Abelianization N)))
  letI : Finite B := inferInstanceAs (Finite (Additive (Abelianization N)))
  exact ⟨(bound A).1, (bound B).1, (bound A).2, (bound B).2⟩
