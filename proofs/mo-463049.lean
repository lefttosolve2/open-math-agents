import OMAStatements.S_mo_463049
import Mathlib

namespace Mo463049

open OMA.S_mo_463049

theorem perm_inv_apply {G X : Type*} [Group G] [MulAction G X] (g : G) (x : X) :
    (MulAction.toPermHom G X g)⁻¹ x = g⁻¹ • x := by
  rw [← map_inv]
  rfl

theorem kact_mem {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f))
    (p : PermImage G X × PermImage H Y) (f : X → Y) (hf : P f) :
    P (fun x => p.2.val (f (p.1.val⁻¹ x))) := by
  obtain ⟨g, hg⟩ := p.1.property
  obtain ⟨h, hh⟩ := p.2.property
  have h1 := hP g h f hf
  have h2 : relabel g h f = fun x => p.2.val (f (p.1.val⁻¹ x)) := by
    funext x
    show h • f (g⁻¹ • x) = p.2.val (f (p.1.val⁻¹ x))
    rw [← hg, ← hh, perm_inv_apply]
    rfl
  rw [← h2]
  exact h1

def kact {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f)) :
    MulAction (PermImage G X × PermImage H Y) {f : X → Y // P f} where
  smul p f := ⟨fun x => p.2.val (f.val (p.1.val⁻¹ x)), kact_mem P hP p f.val f.property⟩
  one_smul f := by
    apply Subtype.ext
    funext x
    show ((1 : PermImage G X × PermImage H Y).2.val)
      (f.val ((1 : PermImage G X × PermImage H Y).1.val⁻¹ x)) = f.val x
    simp
  mul_smul p q f := by
    apply Subtype.ext
    funext x
    show (p * q).2.val (f.val ((p * q).1.val⁻¹ x))
      = p.2.val (q.2.val (f.val (q.1.val⁻¹ (p.1.val⁻¹ x))))
    simp [mul_inv_rev]

theorem setoid_eq {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f)) :
    @MulAction.orbitRel (G × H) {f : X → Y // P f} _ (admissibleAction P hP)
      = @MulAction.orbitRel (PermImage G X × PermImage H Y) {f : X → Y // P f} _ (kact P hP) := by
  ext f₁ f₂
  constructor
  · rintro ⟨⟨g, h⟩, hgh⟩
    refine ⟨(⟨MulAction.toPermHom G X g, ⟨g, rfl⟩⟩, ⟨MulAction.toPermHom H Y h, ⟨h, rfl⟩⟩), ?_⟩
    rw [← hgh]
    apply Subtype.ext
    funext x
    show (MulAction.toPermHom H Y h) (f₂.val ((MulAction.toPermHom G X g)⁻¹ x))
      = h • f₂.val (g⁻¹ • x)
    rw [perm_inv_apply]
    rfl
  · rintro ⟨⟨σ, τ⟩, hst⟩
    obtain ⟨g, hg⟩ := σ.property
    obtain ⟨h, hh⟩ := τ.property
    refine ⟨(g, h), ?_⟩
    rw [← hst]
    apply Subtype.ext
    funext x
    show h • f₂.val (g⁻¹ • x) = τ.val (f₂.val (σ.val⁻¹ x))
    rw [← hg, ← hh, perm_inv_apply]
    rfl

theorem main' (G H X Y : Type*) [Group G] [Group H]
    [Fintype X] [Fintype Y] [MulAction G X] [MulAction H Y]
    (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f)) :
    Nat.card (admissibleOrbits P hP) = orbitCountFormula G H P := by
  classical
  have hcard1 : Nat.card (admissibleOrbits P hP)
      = Nat.card (Quotient (@MulAction.orbitRel (PermImage G X × PermImage H Y)
        {f : X → Y // P f} _ (kact P hP))) := by
    show Nat.card (Quotient (@MulAction.orbitRel (G × H) {f : X → Y // P f} _
      (admissibleAction P hP))) = _
    rw [setoid_eq P hP]
  rw [hcard1]
  letI := kact P hP
  letI : Fintype (PermImage G X × PermImage H Y) := Fintype.ofFinite _
  letI : Fintype {f : X → Y // P f} := Fintype.ofFinite _
  letI : ∀ k : PermImage G X × PermImage H Y,
      Fintype (MulAction.fixedBy {f : X → Y // P f} k) := fun k => Fintype.ofFinite _
  letI : Fintype (Quotient (MulAction.orbitRel (PermImage G X × PermImage H Y)
      {f : X → Y // P f})) := Fintype.ofFinite _
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (PermImage G X × PermImage H Y) {f : X → Y // P f}
  have hfix : ∀ k : PermImage G X × PermImage H Y,
      Nat.card {f : X → Y // P f ∧ ∀ x, f (k.1.val x) = k.2.val (f x)}
        = Fintype.card (MulAction.fixedBy {f : X → Y // P f} k) := by
    intro k
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    refine
      { toFun := fun f => ⟨⟨f.val, f.property.1⟩, ?_⟩
        invFun := fun f => ⟨f.val.val, f.val.property, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · apply Subtype.ext
      funext y
      show k.2.val (f.val (k.1.val⁻¹ y)) = f.val y
      rw [← f.property.2 (k.1.val⁻¹ y)]
      simp
    · intro x
      have h1 : k • f.val = f.val := f.property
      have h2 := congrFun (congrArg Subtype.val h1) (k.1.val x)
      have h3 : k.2.val (f.val.val (k.1.val⁻¹ (k.1.val x))) = f.val.val (k.1.val x) := h2
      rw [← h3]
      simp
  unfold orbitCountFormula
  simp only [hfix]
  rw [hb, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.mul_div_cancel _ Fintype.card_pos]

end Mo463049

theorem OMA.solution : type_of% @OMA.S_mo_463049.main := fun G H X Y _ _ _ _ _ _ P hP => Mo463049.main' G H X Y P hP
