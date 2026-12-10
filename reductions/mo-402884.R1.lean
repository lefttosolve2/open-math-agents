import OMAStatements.S_mo_402884

/-!
A finitely generated group isomorphic to its direct square has trivial
finite images. Two commuting embedded copies with trivial intersection
and finite-index joint image suffice as soon as finite images are trivial.
For perfect groups, it is enough to establish solvability of finite quotients.
-/

namespace OMA.R_mo_402884_R1

private theorem finiteHom (G Q : Type) [Group G] [Group Q] [Group.FG G] [Finite Q] :
    Finite (G →* Q) := by
  obtain ⟨S, hS, finiteS⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let _ : Finite S := finiteS
  exact Finite.of_injective (fun f : G →* Q => fun x : S => f x) fun f g h =>
    MonoidHom.eq_of_eqOn_dense hS (fun x hx => congrFun h ⟨x, hx⟩)

/-- All finite images of a finitely generated group isomorphic to its square are trivial. -/
theorem finite_hom_eq_one {G Q : Type} [Group G] [Group Q] [Group.FG G] [Finite Q]
    (e : G ≃* G × G) (f : G →* Q) : f = 1 := by
  let _ := finiteHom G Q
  let fst : G →* G := (MonoidHom.fst G G).comp e.toMonoidHom
  let snd : G →* G := (MonoidHom.snd G G).comp e.toMonoidHom
  have onto : Function.Surjective fst := fun x => ⟨e.symm (x, 1), by simp [fst]⟩
  have inj : Function.Injective (fun h : G →* Q => h.comp fst) := by
    intro h k eq
    ext x
    obtain ⟨y, rfl⟩ := onto x
    exact DFunLike.congr_fun eq y
  obtain ⟨h, hh⟩ := Finite.surjective_of_injective inj (f.comp snd)
  ext x
  have hx := DFunLike.congr_fun hh (e.symm (1, x))
  simpa [fst, snd] using hx.symm

private theorem multiplication_injective {G : Type} [Group G] (f g : G →* G)
    (comm : ∀ x y, Commute (f x) (g y)) (hf : Function.Injective f)
    (hg : Function.Injective g) (separate : f.range ⊓ g.range = ⊥) :
    Function.Injective (f.noncommCoprod g comm) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  rintro ⟨x, y⟩ h
  change f x * g y = 1 at h
  have eq : f x = (g y)⁻¹ := eq_inv_of_mul_eq_one_left h
  have hx : f x ∈ f.range ⊓ g.range :=
    ⟨⟨x, rfl⟩, ⟨y⁻¹, by rw [map_inv, eq]⟩⟩
  have fx : f x = 1 := by rwa [separate, Subgroup.mem_bot] at hx
  have gx : g y = 1 := by simpa [fx] using h
  exact Prod.ext (hf (fx.trans f.map_one.symm)) (hg (gx.trans g.map_one.symm))

private theorem finiteIndex_eq_top {G : Type} [Group G]
    (noImage : ∀ (Q : Type) [Group Q] [Finite Q] (f : G →* Q), f = 1)
    (H : Subgroup G) [H.FiniteIndex] : H = ⊤ := by
  apply top_unique
  intro x _
  let N := H.normalCore
  let _ : N.Normal := H.normalCore_normal
  let _ : N.FiniteIndex := inferInstanceAs H.normalCore.FiniteIndex
  have h := DFunLike.congr_fun (noImage (G ⧸ N) (QuotientGroup.mk' N)) x
  exact H.normalCore_le ((QuotientGroup.eq_one_iff x).mp h)

private theorem trivial_image_of_perfect_solvable {G Q : Type} [Group G] [Group Q]
    [Group.IsPerfect G] (f : G →* Q) (solv : Group.IsSolvable f.range) : f = 1 := by
  let _ : Group.IsPerfect f.range := Group.IsPerfect.range f
  have hs : Subsingleton f.range := not_nontrivial_iff_subsingleton.mp fun hn =>
    Group.IsPerfect.not_isSolvable f.range solv
  ext x
  exact congrArg Subtype.val (hs.elim (f.rangeRestrict x) 1)

/-- With trivial finite images, a finite-index product of two commuting and
faithfully embedded copies is the entire group. -/
theorem square_of_finiteIndex {G : Type} [Group G]
    (noImage : ∀ (Q : Type) [Group Q] [Finite Q] (q : G →* Q), q = 1)
    (f g : G →* G) (hf : Function.Injective f) (hg : Function.Injective g)
    (comm : ∀ x y, Commute (f x) (g y)) (sep : f.range ⊓ g.range = ⊥)
    (index : (f.range ⊔ g.range).FiniteIndex) : Nonempty (G ≃* G × G) := by
  let p := f.noncommCoprod g comm
  have rp : p.range = f.range ⊔ g.range := MonoidHom.noncommCoprod_range _ _ _
  let _ : p.range.FiniteIndex := rp.symm ▸ index
  have hs := MonoidHom.range_eq_top.mp (finiteIndex_eq_top noImage p.range)
  exact ⟨(MulEquiv.ofBijective p ⟨multiplication_injective f g comm hf hg sep, hs⟩).symm⟩

/-- Find a nontrivial finitely presented perfect group with a finite-index
subgroup formed by two commuting, disjoint copies of itself. -/
def H1 : Prop :=
  ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ Nontrivial G ∧ Group.IsPerfect G ∧
    ∃ f g : G →* G, Function.Injective f ∧ Function.Injective g ∧
      (∀ x y, Commute (f x) (g y)) ∧ f.range ⊓ g.range = ⊥ ∧
      (f.range ⊔ g.range).FiniteIndex

/-- Exclude nonsolvable finite images for finitely presented perfect groups
admitting such a finite-index product of two copies. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], Group.IsFinitelyPresented G → Group.IsPerfect G →
    (∃ f g : G →* G, Function.Injective f ∧ Function.Injective g ∧
      (∀ x y, Commute (f x) (g y)) ∧ f.range ⊓ g.range = ⊥ ∧
      (f.range ⊔ g.range).FiniteIndex) →
    ∀ (Q : Type) [Group Q] [Finite Q] (q : G →* Q), Group.IsSolvable q.range

theorem main : H1 → H2 → type_of% @OMA.S_mo_402884.main := by
  rintro ⟨G, groupG, fp, nontrivial, perfect, f, g, hf, hg, comm, sep, index⟩ finiteImages
  have noImage (Q : Type) [Group Q] [Finite Q] (q : G →* Q) : q = 1 :=
    trivial_image_of_perfect_solvable q
      (finiteImages G fp perfect ⟨f, g, hf, hg, comm, sep, index⟩ Q q)
  exact ⟨G, groupG, fp, nontrivial, square_of_finiteIndex noImage f g hf hg comm sep index⟩

end OMA.R_mo_402884_R1
