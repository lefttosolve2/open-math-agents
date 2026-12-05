import OMAStatements.S_mo_212332


namespace D8PLR
open MulAction
open scoped Pointwise

lemma unique_two : ∀ a b : Multiplicative (ZMod 2), a ≠ 1 → b ≠ 1 → a=b := by
  decide +kernel
lemma center_three : ∀ a : Equiv.Perm (Fin 3), (∀ b, a*b=b*a) → a=1 := by
  decide +kernel

lemma subgroup_obstruction {G : Type*} [Group G] (A B : Subgroup G) (hle : A ≤ B)
    (hconj : ∀ g : B, ∀ a : A, MulAut.conj g.val a.val ∈ A)
    (eA : A ≃* Multiplicative (ZMod 2)) (eB : B ≃* Equiv.Perm (Fin 3)) : False := by
  let a : A := eA.symm (Multiplicative.ofAdd (1 : ZMod 2))
  have ha : a ≠ 1 := by
    intro h
    have hh := congrArg eA h
    have hn : (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) ≠ 1 := by decide +kernel
    exact hn (by simpa [a] using hh)
  have hone (b : A) (hb : b ≠ 1) : b=a := by
    apply eA.injective
    apply unique_two
    · intro he
      apply hb
      apply eA.injective
      simpa using he
    · intro he
      apply ha
      apply eA.injective
      simpa using he
  have hcentral (g : B) : g.val*a.val=a.val*g.val := by
    let b : A := ⟨MulAut.conj g.val a.val,hconj g a⟩
    have hb : b ≠ 1 := by
      intro h
      have hv : MulAut.conj g.val a.val=1 := congrArg Subtype.val h
      have hav : a.val=1 := (MulAut.conj g.val).injective (by simpa using hv)
      exact ha (Subtype.ext hav)
    have he := congrArg Subtype.val (hone b hb)
    have hh := congrArg (fun x : G => x*g.val) he
    simpa only [b,MulAut.conj_apply,mul_assoc,inv_mul_cancel,mul_one] using hh
  let aB : B := ⟨a.val,hle a.property⟩
  have hp : eB aB=1 := by
    apply center_three
    intro b
    obtain ⟨g,rfl⟩ := eB.surjective b
    have hc : aB*g=g*aB := Subtype.ext (hcentral g).symm
    simpa only [map_mul] using congrArg eB hc
  apply ha
  apply Subtype.ext
  have hh : aB=1 := eB.injective (by simpa using hp)
  exact congrArg (fun b : B => b.val) hh

lemma iInf_eq_fix {G ι α : Type*} [Group G] [MulAction G α] (b : ι → α) :
    (⨅ i, stabilizer G (b i)) = fixingSubgroup G (Set.range b) := by
  ext g
  simp only [Subgroup.mem_iInf,mem_stabilizer_iff,mem_fixingSubgroup_iff,Set.forall_mem_range]

lemma action_obstruction {G α : Type*} [Group G] [MulAction G α] (S C : Set α) :
    ¬ (Nonempty (↥(fixingSubgroup G S ⊓ stabilizer G C) ≃* Multiplicative (ZMod 2)) ∧
       Nonempty (↥(stabilizer G S ⊓ stabilizer G C) ≃* Equiv.Perm (Fin 3))) := by
  rintro ⟨⟨eA⟩,⟨eB⟩⟩
  apply subgroup_obstruction (G := G) (fixingSubgroup G S ⊓ stabilizer G C)
    (stabilizer G S ⊓ stabilizer G C) _ _ eA eB
  · intro g hg
    exact ⟨fixingSubgroup_le_stabilizer G S hg.1,hg.2⟩
  · intro g a
    constructor
    · exact Set.conj_mem_fixingSubgroup (mem_stabilizer_iff.mp g.property.1) a.property.1
    · change g.val*a.val*g.val⁻¹ ∈ stabilizer G C
      exact (stabilizer G C).mul_mem
        ((stabilizer G C).mul_mem g.property.2 a.property.2)
        ((stabilizer G C).inv_mem g.property.2)

end D8PLR

namespace D8PLR
open OMA.S_mo_212332
open scoped Pointwise
lemma full : ¬ (∃ m : ℕ, IsLeast
      {w : ℕ | ∃ (r s n : ℕ) (L : Fin r → Fin s → Option (Fin n)),
        IsPLR L ∧
        Nonempty (autotopismGroup L ≃* Multiplicative (ZMod 2)) ∧
        Nonempty (autoparatopismGroup L ≃* Equiv.Perm (Fin 3)) ∧
        weight L = w} m) := by
  rintro ⟨m,hm⟩
  rcases hm.1 with ⟨r,s,n,L,hL,hA,hB,hw⟩
  have hf := iInf_eq_fix (G := Equiv.Perm (Idx r s n))
    (fun t : Fin 3 => (blk (r := r) (s := s) (n := n) t : Set (Idx r s n)))
  change (⨅ t : Fin 3, MulAction.stabilizer (Equiv.Perm (Idx r s n)) (blk t)) =
    fixingSubgroup (Equiv.Perm (Idx r s n)) (blocks r s n) at hf
  unfold autotopismGroup at hA
  rw [hf] at hA
  unfold autoparatopismGroup at hB
  exact action_obstruction (G := Equiv.Perm (Idx r s n)) (blocks r s n) (cells L) ⟨hA,hB⟩
end D8PLR

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212332.main) := by
  exact D8PLR.full
