import OMAStatements.S_mo_463049
import Mathlib

namespace OMA463049

open OMA.S_mo_463049

theorem burnside {Γ S : Type*} [Group Γ] [MulAction Γ S] [Finite S] [Fintype Γ] :
    (∑ p : Γ, Nat.card (MulAction.fixedBy S p)) / Nat.card Γ =
      Nat.card (MulAction.orbitRel.Quotient Γ S) := by
  classical
  haveI : Fintype S := Fintype.ofFinite S
  haveI : ∀ p : Γ, Fintype (MulAction.fixedBy S p) := fun p => Fintype.ofFinite _
  haveI : Fintype (Quotient (MulAction.orbitRel Γ S)) := Fintype.ofFinite _
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group Γ S
  have h2 : (∑ p : Γ, Nat.card (MulAction.fixedBy S p)) =
      Nat.card (MulAction.orbitRel.Quotient Γ S) * Nat.card Γ := by
    simp only [Nat.card_eq_fintype_card]
    exact h
  rw [h2]
  exact Nat.mul_div_cancel _ Nat.card_pos

variable {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]

def permAction (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f)) :
    MulAction (PermImage G X × PermImage H Y) {f : X → Y // P f} where
  smul p f := ⟨fun x => p.2.val (f.val (p.1.val⁻¹ x)), by
    obtain ⟨g, hg⟩ := p.1.property
    obtain ⟨h, hh⟩ := p.2.property
    have : (fun x => p.2.val (f.val (p.1.val⁻¹ x))) = relabel g h f.val := by
      funext x
      rw [← hg, ← hh]
      rfl
    rw [this]
    exact hP g h f.val f.property⟩
  one_smul f := by
    apply Subtype.ext
    funext x
    rfl
  mul_smul p q f := by
    apply Subtype.ext
    funext x
    change (p.2.val * q.2.val) (f.val ((p.1.val * q.1.val)⁻¹ x)) =
      p.2.val (q.2.val (f.val (q.1.val⁻¹ (p.1.val⁻¹ x))))
    simp [mul_inv_rev]

theorem orbit_card_eq (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f)) :
    Nat.card (admissibleOrbits P hP) =
      Nat.card (@MulAction.orbitRel.Quotient (PermImage G X × PermImage H Y)
        {f : X → Y // P f} _ (permAction P hP)) := by
  letI := admissibleAction P hP
  letI := permAction P hP
  apply Nat.card_congr
  refine Quotient.congr (Equiv.refl _) ?_
  intro a b
  simp only [Equiv.refl_apply]
  rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
    MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, h⟩, e⟩
    refine ⟨(⟨MulAction.toPermHom G X g, ⟨g, rfl⟩⟩, ⟨MulAction.toPermHom H Y h, ⟨h, rfl⟩⟩), ?_⟩
    rw [← e]
    apply Subtype.ext
    funext x
    rfl
  · rintro ⟨⟨⟨σ, g, hg⟩, ⟨τ, h, hh⟩⟩, e⟩
    refine ⟨(g, h), ?_⟩
    rw [← e]
    subst hg
    subst hh
    apply Subtype.ext
    funext x
    rfl

theorem fixed_card (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f))
    (p : PermImage G X × PermImage H Y) :
    Nat.card {f : X → Y // P f ∧ ∀ x, f (p.1.val x) = p.2.val (f x)} =
      Nat.card (@MulAction.fixedBy _ {f : X → Y // P f} _ (permAction P hP) p) := by
  letI := permAction P hP
  apply Nat.card_congr
  refine ⟨fun f => ⟨⟨f.1, f.2.1⟩, ?_⟩, fun f => ⟨f.1.1, f.1.2, ?_⟩, ?_, ?_⟩
  · rw [MulAction.mem_fixedBy]
    apply Subtype.ext
    funext x
    change p.2.val (f.1 (p.1.val⁻¹ x)) = f.1 x
    rw [← f.2.2]
    simp
  · intro x
    have h1 := f.2
    rw [MulAction.mem_fixedBy] at h1
    have h2 := congrArg (fun k => k.val (p.1.val x)) h1
    change p.2.val (f.1.1 (p.1.val⁻¹ (p.1.val x))) = f.1.1 (p.1.val x) at h2
    rw [← h2]
    simp
  · intro f; rfl
  · intro f; rfl

end OMA463049

theorem OMA.solution : type_of% @OMA.S_mo_463049.main := by
  intro G H X Y _ _ _ _ _ _ P hP
  rw [OMA463049.orbit_card_eq P hP]
  unfold OMA.S_mo_463049.orbitCountFormula
  letI := OMA463049.permAction P hP
  simp only [OMA463049.fixed_card P hP]
  exact (@OMA463049.burnside _ _ _ _ inferInstance (_)).symm
