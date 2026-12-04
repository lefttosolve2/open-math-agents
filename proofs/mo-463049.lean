import OMAStatements.S_mo_463049
namespace OMA.X_mo_463049
open OMA.S_mo_463049

variable {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]

abbrev Γ (G H X Y : Type*) [Group G] [Group H] [MulAction G X] [MulAction H Y] :=
  PermImage G X × PermImage H Y

theorem inv_ok (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f))
    (p : Γ G H X Y) (f : X → Y) (hf : P f) :
    P (fun x => (p.2 : Equiv.Perm Y) (f ((p.1 : Equiv.Perm X)⁻¹ x))) := by
  obtain ⟨⟨σ, g, hg⟩, ⟨τ, h, hh⟩⟩ := p
  subst hg; subst hh
  have := hP g h f hf
  convert this using 1
  funext x
  rfl

def act (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f)) :
    MulAction (Γ G H X Y) {f : X → Y // P f} where
  smul p f := ⟨fun x => (p.2 : Equiv.Perm Y) (f.1 ((p.1 : Equiv.Perm X)⁻¹ x)), inv_ok P hP p f.1 f.2⟩
  one_smul f := by
    apply Subtype.ext; funext x
    change (1 : Equiv.Perm Y) (f.1 ((1 : Equiv.Perm X)⁻¹ x)) = f.1 x
    simp
  mul_smul p q f := by
    apply Subtype.ext; funext x
    change ((p.2 : Equiv.Perm Y) * q.2) (f.1 (((p.1 : Equiv.Perm X) * q.1)⁻¹ x)) =
      (p.2 : Equiv.Perm Y) ((q.2 : Equiv.Perm Y) (f.1 ((q.1 : Equiv.Perm X)⁻¹ ((p.1 : Equiv.Perm X)⁻¹ x))))
    simp [mul_inv_rev, Equiv.Perm.mul_apply]


theorem burnside_nat (M α : Type*) [Group M] [MulAction M α] [Fintype M] [Finite α] :
    (∑ m : M, Nat.card (MulAction.fixedBy α m)) =
      Nat.card (MulAction.orbitRel.Quotient M α) * Nat.card M := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  letI : Fintype (MulAction.orbitRel.Quotient M α) := Fintype.ofFinite _
  have := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group M α
  simp only [Nat.card_eq_fintype_card]
  convert this

theorem fixed_card (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f)) (p : Γ G H X Y) :
    letI := act P hP
    Nat.card (MulAction.fixedBy {f : X → Y // P f} p) =
      Nat.card {f : X → Y // P f ∧ ∀ x, f (p.1.val x) = p.2.val (f x)} := by
  letI := act P hP
  apply Nat.card_congr
  refine
    { toFun := fun f => ⟨f.1.1, f.1.2, fun x => ?_⟩
      invFun := fun f => ⟨⟨f.1, f.2.1⟩, ?_⟩
      left_inv := fun f => rfl
      right_inv := fun f => rfl }
  · have hf := f.2
    have h1 := congrArg (fun z : {f : X → Y // P f} => z.1 ((p.1 : Equiv.Perm X) x)) hf
    change (p.2 : Equiv.Perm Y) (f.1.1 ((p.1 : Equiv.Perm X)⁻¹ ((p.1 : Equiv.Perm X) x))) =
      f.1.1 ((p.1 : Equiv.Perm X) x) at h1
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1
    exact h1.symm
  · change (⟨_, _⟩ : {f : X → Y // P f}) = _
    apply Subtype.ext; funext x
    change (p.2 : Equiv.Perm Y) (f.1 ((p.1 : Equiv.Perm X)⁻¹ x)) = f.1 x
    rw [← f.2.2, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

theorem orbit_iff (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f)) (a b : {f : X → Y // P f}) :
    (letI := admissibleAction P hP; MulAction.orbitRel (G × H) {f : X → Y // P f}) a b ↔
    (letI := act P hP; MulAction.orbitRel (Γ G H X Y) {f : X → Y // P f}) a b := by
  constructor
  · rintro ⟨⟨g, h⟩, hgh⟩
    refine ⟨(⟨MulAction.toPermHom G X g, g, rfl⟩, ⟨MulAction.toPermHom H Y h, h, rfl⟩), ?_⟩
    rw [← hgh]; rfl
  · rintro ⟨⟨⟨σ, g, hg⟩, ⟨τ, h, hh⟩⟩, hgh⟩
    subst hg; subst hh
    refine ⟨(g, h), ?_⟩
    rw [← hgh]; rfl

end OMA.X_mo_463049

open OMA.X_mo_463049 in
theorem OMA.solution : type_of% @OMA.S_mo_463049.main := by
  intro G H X Y _ _ _ _ _ _ P hP
  classical
  letI := act P hP
  letI : Fintype (Γ G H X Y) := Fintype.ofFinite _
  have e : OMA.S_mo_463049.admissibleOrbits P hP ≃
      MulAction.orbitRel.Quotient (Γ G H X Y) {f : X → Y // P f} :=
    Quotient.congr (Equiv.refl _) (orbit_iff P hP)
  have hb := burnside_nat (Γ G H X Y) {f : X → Y // P f}
  simp only [fixed_card P hP] at hb
  have hpos : 0 < Nat.card (Γ G H X Y) := Nat.card_pos
  unfold OMA.S_mo_463049.orbitCountFormula
  rw [Nat.card_congr e]
  symm
  apply Nat.div_eq_of_eq_mul_left hpos
  convert hb
