import OMAStatements.S_mo_355093

noncomputable section

namespace Mo355093Proof

open OMA.S_mo_355093 Topology

private abbrev UI : Type := unitInterval

/-! ### Section 1: Genus-2 surface group, automorphisms, and its 15 index-2 subgroups -/

private def a₁ : GenusTwoGroup := PresentedGroup.of 0
private def b₁ : GenusTwoGroup := PresentedGroup.of 1
private def a₂ : GenusTwoGroup := PresentedGroup.of 2
private def b₂ : GenusTwoGroup := PresentedGroup.of 3

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by
  revert x; decide

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

private lemma multZMod2_eq_one_or_ofAdd_one (z : Multiplicative (ZMod 2)) :
    z = 1 ∨ z = Multiplicative.ofAdd (1 : ZMod 2) := by
  rcases zmod2_eq_zero_or_one (Multiplicative.toAdd z) with h0 | h1
  · left; exact Multiplicative.toAdd.injective (by simpa using h0)
  · right; exact Multiplicative.toAdd.injective (by simpa using h1)

private lemma genusTwo_rel :
    a₁ * b₁ * a₁⁻¹ * b₁⁻¹ * (a₂ * b₂ * a₂⁻¹ * b₂⁻¹) = 1 := by
  let R : Set (FreeGroup (Fin 4)) := {genusTwoRelator}
  have h1 : PresentedGroup.mk R genusTwoRelator = 1 :=
    (PresentedGroup.mk_eq_one_iff).2 (Subgroup.subset_normalClosure (Set.mem_singleton _))
  change PresentedGroup.mk R (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
    (FreeGroup.of 1)⁻¹ * (FreeGroup.of 2 * FreeGroup.of 3 * (FreeGroup.of 2)⁻¹ *
    (FreeGroup.of 3)⁻¹)) = 1 at h1
  dsimp only [a₁, b₁, a₂, b₂, PresentedGroup.of]
  simpa only [map_mul, map_inv] using h1

private lemma genusTwo_rel_swap :
    a₂ * b₂ * a₂⁻¹ * b₂⁻¹ * (a₁ * b₁ * a₁⁻¹ * b₁⁻¹) = 1 := by
  have hinv : a₂ * b₂ * a₂⁻¹ * b₂⁻¹ = (a₁ * b₁ * a₁⁻¹ * b₁⁻¹)⁻¹ :=
    eq_inv_of_mul_eq_one_right genusTwo_rel
  rw [hinv, inv_mul_cancel]

private def mkG2Hom {G : Type*} [Group G] (x₀ x₁ x₂ x₃ : G)
    (hrel : x₀ * x₁ * x₀⁻¹ * x₁⁻¹ * (x₂ * x₃ * x₂⁻¹ * x₃⁻¹) = 1) :
    GenusTwoGroup →* G :=
  PresentedGroup.toGroup (f := fun i : Fin 4 =>
    match i with
    | 0 => x₀
    | 1 => x₁
    | 2 => x₂
    | 3 => x₃) (by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    simpa [genusTwoRelator, map_mul, map_inv, FreeGroup.lift_apply_of] using hrel)

@[simp] private lemma mkG2Hom_a₁ {G : Type*} [Group G] (x₀ x₁ x₂ x₃ : G) (h) :
    mkG2Hom x₀ x₁ x₂ x₃ h a₁ = x₀ := by
  simp [mkG2Hom, a₁, PresentedGroup.toGroup.of]

@[simp] private lemma mkG2Hom_b₁ {G : Type*} [Group G] (x₀ x₁ x₂ x₃ : G) (h) :
    mkG2Hom x₀ x₁ x₂ x₃ h b₁ = x₁ := by
  simp [mkG2Hom, b₁, PresentedGroup.toGroup.of]

@[simp] private lemma mkG2Hom_a₂ {G : Type*} [Group G] (x₀ x₁ x₂ x₃ : G) (h) :
    mkG2Hom x₀ x₁ x₂ x₃ h a₂ = x₂ := by
  simp [mkG2Hom, a₂, PresentedGroup.toGroup.of]

@[simp] private lemma mkG2Hom_b₂ {G : Type*} [Group G] (x₀ x₁ x₂ x₃ : G) (h) :
    mkG2Hom x₀ x₁ x₂ x₃ h b₂ = x₃ := by
  simp [mkG2Hom, b₂, PresentedGroup.toGroup.of]

private lemma g2Hom_ext {G : Type*} [Group G] {f g : GenusTwoGroup →* G}
    (h0 : f a₁ = g a₁) (h1 : f b₁ = g b₁) (h2 : f a₂ = g a₂) (h3 : f b₂ = g b₂) :
    f = g := by
  apply PresentedGroup.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private def mkG2Aut (f g : GenusTwoGroup →* GenusTwoGroup)
    (hfg0 : f (g a₁) = a₁) (hfg1 : f (g b₁) = b₁) (hfg2 : f (g a₂) = a₂) (hfg3 : f (g b₂) = b₂)
    (hgf0 : g (f a₁) = a₁) (hgf1 : g (f b₁) = b₁) (hgf2 : g (f a₂) = a₂) (hgf3 : g (f b₂) = b₂) :
    GenusTwoGroup ≃* GenusTwoGroup where
  toFun := f
  invFun := g
  left_inv x := by
    have h : g.comp f = MonoidHom.id GenusTwoGroup := g2Hom_ext hgf0 hgf1 hgf2 hgf3
    exact congr_fun (congr_arg DFunLike.coe h) x
  right_inv x := by
    have h : f.comp g = MonoidHom.id GenusTwoGroup := g2Hom_ext hfg0 hfg1 hfg2 hfg3
    exact congr_fun (congr_arg DFunLike.coe h) x
  map_mul' := f.map_mul

private def autT₁ : GenusTwoGroup ≃* GenusTwoGroup :=
  mkG2Aut
    (mkG2Hom (a₁ * b₁) b₁ a₂ b₂ (by
      have h : (a₁ * b₁) * b₁ * (a₁ * b₁)⁻¹ * b₁⁻¹ = a₁ * b₁ * a₁⁻¹ * b₁⁻¹ := by group
      rw [h]; exact genusTwo_rel))
    (mkG2Hom (a₁ * b₁⁻¹) b₁ a₂ b₂ (by
      have h : (a₁ * b₁⁻¹) * b₁ * (a₁ * b₁⁻¹)⁻¹ * b₁⁻¹ = a₁ * b₁ * a₁⁻¹ * b₁⁻¹ := by group
      rw [h]; exact genusTwo_rel))
    (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)

private def autS₁ : GenusTwoGroup ≃* GenusTwoGroup :=
  mkG2Aut
    (mkG2Hom a₁ (b₁ * a₁) a₂ b₂ (by
      have h : a₁ * (b₁ * a₁) * a₁⁻¹ * (b₁ * a₁)⁻¹ = a₁ * b₁ * a₁⁻¹ * b₁⁻¹ := by group
      rw [h]; exact genusTwo_rel))
    (mkG2Hom a₁ (b₁ * a₁⁻¹) a₂ b₂ (by
      have h : a₁ * (b₁ * a₁⁻¹) * a₁⁻¹ * (b₁ * a₁⁻¹)⁻¹ = a₁ * b₁ * a₁⁻¹ * b₁⁻¹ := by group
      rw [h]; exact genusTwo_rel))
    (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)

private def autT₂ : GenusTwoGroup ≃* GenusTwoGroup :=
  mkG2Aut
    (mkG2Hom a₁ b₁ (a₂ * b₂) b₂ (by
      have h : (a₂ * b₂) * b₂ * (a₂ * b₂)⁻¹ * b₂⁻¹ = a₂ * b₂ * a₂⁻¹ * b₂⁻¹ := by group
      rw [h]; exact genusTwo_rel))
    (mkG2Hom a₁ b₁ (a₂ * b₂⁻¹) b₂ (by
      have h : (a₂ * b₂⁻¹) * b₂ * (a₂ * b₂⁻¹)⁻¹ * b₂⁻¹ = a₂ * b₂ * a₂⁻¹ * b₂⁻¹ := by group
      rw [h]; exact genusTwo_rel))
    (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)

private def autS₂ : GenusTwoGroup ≃* GenusTwoGroup :=
  mkG2Aut
    (mkG2Hom a₁ b₁ a₂ (b₂ * a₂) (by
      have h : a₂ * (b₂ * a₂) * a₂⁻¹ * (b₂ * a₂)⁻¹ = a₂ * b₂ * a₂⁻¹ * b₂⁻¹ := by group
      rw [h]; exact genusTwo_rel))
    (mkG2Hom a₁ b₁ a₂ (b₂ * a₂⁻¹) (by
      have h : a₂ * (b₂ * a₂⁻¹) * a₂⁻¹ * (b₂ * a₂⁻¹)⁻¹ = a₂ * b₂ * a₂⁻¹ * b₂⁻¹ := by group
      rw [h]; exact genusTwo_rel))
    (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)

private def autW : GenusTwoGroup ≃* GenusTwoGroup :=
  mkG2Aut
    (mkG2Hom a₂ b₂ a₁ b₁ genusTwo_rel_swap)
    (mkG2Hom a₂ b₂ a₁ b₁ genusTwo_rel_swap)
    (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)

private def cTwist : GenusTwoGroup := b₁⁻¹ * a₂ * b₂ * a₂⁻¹

private def autC : GenusTwoGroup ≃* GenusTwoGroup :=
  let f := mkG2Hom (a₁ * cTwist) (cTwist⁻¹ * b₁ * cTwist) (cTwist⁻¹ * a₂) b₂ (by
    have h : (a₁ * cTwist) * (cTwist⁻¹ * b₁ * cTwist) * (a₁ * cTwist)⁻¹ *
        (cTwist⁻¹ * b₁ * cTwist)⁻¹ *
        ((cTwist⁻¹ * a₂) * b₂ * (cTwist⁻¹ * a₂)⁻¹ * b₂⁻¹) =
        a₁ * b₁ * a₁⁻¹ * b₁⁻¹ * (a₂ * b₂ * a₂⁻¹ * b₂⁻¹) := by
      simp only [cTwist]; group
    rw [h]; exact genusTwo_rel)
  let g := mkG2Hom (a₁ * cTwist⁻¹) (cTwist * b₁ * cTwist⁻¹) (cTwist * a₂) b₂ (by
    have h : (a₁ * cTwist⁻¹) * (cTwist * b₁ * cTwist⁻¹) * (a₁ * cTwist⁻¹)⁻¹ *
        (cTwist * b₁ * cTwist⁻¹)⁻¹ *
        ((cTwist * a₂) * b₂ * (cTwist * a₂)⁻¹ * b₂⁻¹) =
        a₁ * b₁ * a₁⁻¹ * b₁⁻¹ * (a₂ * b₂ * a₂⁻¹ * b₂⁻¹) := by
      simp only [cTwist]; group
    rw [h]; exact genusTwo_rel)
  mkG2Aut f g
    (by simp only [f, g, cTwist, map_mul, map_inv, mkG2Hom_a₁, mkG2Hom_b₁, mkG2Hom_a₂, mkG2Hom_b₂]
        group)
    (by simp only [f, g, cTwist, map_mul, map_inv, mkG2Hom_b₁, mkG2Hom_a₂, mkG2Hom_b₂]; group)
    (by simp only [f, g, cTwist, map_mul, map_inv, mkG2Hom_b₁, mkG2Hom_a₂, mkG2Hom_b₂]; group)
    (by simp only [f, g, mkG2Hom_b₂])
    (by simp only [f, g, cTwist, map_mul, map_inv, mkG2Hom_a₁, mkG2Hom_b₁, mkG2Hom_a₂, mkG2Hom_b₂]
        group)
    (by simp only [f, g, cTwist, map_mul, map_inv, mkG2Hom_b₁, mkG2Hom_a₂, mkG2Hom_b₂]; group)
    (by simp only [f, g, cTwist, map_mul, map_inv, mkG2Hom_b₁, mkG2Hom_a₂, mkG2Hom_b₂]; group)
    (by simp only [f, g, mkG2Hom_b₂])

private def homZMod2OfVec (v : Fin 4 → ZMod 2) : GenusTwoGroup →* Multiplicative (ZMod 2) :=
  mkG2Hom (Multiplicative.ofAdd (v 0)) (Multiplicative.ofAdd (v 1))
    (Multiplicative.ofAdd (v 2)) (Multiplicative.ofAdd (v 3)) (by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_one]
      ring)

private def vecOfHomZMod2 (φ : GenusTwoGroup →* Multiplicative (ZMod 2)) : Fin 4 → ZMod 2 :=
  fun i => Multiplicative.toAdd (φ (PresentedGroup.of i))

private lemma vecOfHomZMod2_0 (φ : GenusTwoGroup →* Multiplicative (ZMod 2)) :
    vecOfHomZMod2 φ 0 = Multiplicative.toAdd (φ a₁) := rfl
private lemma vecOfHomZMod2_1 (φ : GenusTwoGroup →* Multiplicative (ZMod 2)) :
    vecOfHomZMod2 φ 1 = Multiplicative.toAdd (φ b₁) := rfl
private lemma vecOfHomZMod2_2 (φ : GenusTwoGroup →* Multiplicative (ZMod 2)) :
    vecOfHomZMod2 φ 2 = Multiplicative.toAdd (φ a₂) := rfl
private lemma vecOfHomZMod2_3 (φ : GenusTwoGroup →* Multiplicative (ZMod 2)) :
    vecOfHomZMod2 φ 3 = Multiplicative.toAdd (φ b₂) := rfl

private lemma homZMod2_left_inv (v : Fin 4 → ZMod 2) :
    vecOfHomZMod2 (homZMod2OfVec v) = v := by
  funext i
  match i with
  | 0 => rw [vecOfHomZMod2_0]; simp [homZMod2OfVec]
  | 1 => rw [vecOfHomZMod2_1]; simp [homZMod2OfVec]
  | 2 => rw [vecOfHomZMod2_2]; simp [homZMod2OfVec]
  | 3 => rw [vecOfHomZMod2_3]; simp [homZMod2OfVec]

private lemma homZMod2_right_inv (φ : GenusTwoGroup →* Multiplicative (ZMod 2)) :
    homZMod2OfVec (vecOfHomZMod2 φ) = φ := by
  apply g2Hom_ext
  · simp [homZMod2OfVec, vecOfHomZMod2_0]
  · simp [homZMod2OfVec, vecOfHomZMod2_1]
  · simp [homZMod2OfVec, vecOfHomZMod2_2]
  · simp [homZMod2OfVec, vecOfHomZMod2_3]

private lemma homZMod2_surjective_iff (φ : GenusTwoGroup →* Multiplicative (ZMod 2)) :
    Function.Surjective φ ↔ vecOfHomZMod2 φ ≠ 0 := by
  constructor
  · intro hsurj hzero
    have hφ1 : φ = 1 := by
      rw [← homZMod2_right_inv φ, hzero]
      apply g2Hom_ext <;> simp [homZMod2OfVec]
    obtain ⟨g, hg⟩ := hsurj (Multiplicative.ofAdd (1 : ZMod 2))
    rw [hφ1] at hg
    have : (0 : ZMod 2) = 1 := by simpa using congr_arg Multiplicative.toAdd hg
    exact (zero_ne_one : (0 : ZMod 2) ≠ 1) this
  · intro hne y
    have hne' : ∃ i : Fin 4, vecOfHomZMod2 φ i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hne'
    have hi1 : vecOfHomZMod2 φ i = 1 :=
      (zmod2_eq_zero_or_one _).resolve_left hi
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd y) with hy0 | hy1
    · refine ⟨1, ?_⟩
      apply Multiplicative.toAdd.injective
      simp [hy0]
    · refine ⟨PresentedGroup.of i, ?_⟩
      apply Multiplicative.toAdd.injective
      change vecOfHomZMod2 φ i = Multiplicative.toAdd y
      rw [hi1, hy1]

private def φ₀ : GenusTwoGroup →* Multiplicative (ZMod 2) :=
  homZMod2OfVec ![1, 0, 0, 0]

private def H₀ : Subgroup GenusTwoGroup := φ₀.ker

private instance : H₀.Normal := MonoidHom.normal_ker φ₀

private lemma existsUnique_homZMod2_of_index_two {G : Type*} [Group G]
    (H : Subgroup G) (hH : H.index = 2) :
    ∃! φ : G →* Multiplicative (ZMod 2), Function.Surjective φ ∧ φ.ker = H := by
  classical
  have : H.Normal := Subgroup.normal_of_index_eq_two hH
  have hcard : Nat.card (G ⧸ H) = 2 := by simpa [Subgroup.index] using hH
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite (G ⧸ H)
  have hfcard : Fintype.card (G ⧸ H) = 2 := by
    rw [← Nat.card_eq_fintype_card]; exact hcard
  have hne_one : ∃ q : G ⧸ H, q ≠ 1 := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton (G ⧸ H) := ⟨fun x y => by rw [hall x, hall y]⟩
    have : Fintype.card (G ⧸ H) ≤ 1 := Fintype.card_le_one_iff_subsingleton.2 hsub
    omega
  obtain ⟨q₀, hq₀⟩ := hne_one
  have hq_cases : ∀ q : G ⧸ H, q = 1 ∨ q = q₀ := by
    intro q
    by_contra h
    push Not at h
    have h3 : ({1, q₀, q} : Finset (G ⧸ H)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using h.2.symm
      · simp [hq₀.symm, h.1.symm]
    have hle : ({1, q₀, q} : Finset (G ⧸ H)).card ≤ Fintype.card (G ⧸ H) := Finset.card_le_univ _
    omega
  have hq₀_sq : q₀ * q₀ = 1 := by
    rcases hq_cases (q₀ * q₀) with h | h
    · exact h
    · exfalso
      have : q₀ = 1 := by simpa using mul_left_cancel (a := q₀) (h.trans (mul_one q₀).symm)
      exact hq₀ this
  let ψ : (G ⧸ H) →* Multiplicative (ZMod 2) :=
    { toFun := fun q => if q = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
      map_one' := by simp
      map_mul' := fun x y => by
        rcases hq_cases x with rfl | rfl <;> rcases hq_cases y with rfl | rfl
        · simp
        · simp [hq₀]
        · simp [hq₀]
        · simp only [hq₀, ↓reduceIte, hq₀_sq]
          apply Multiplicative.toAdd.injective
          simp [zmod2_add_self] }
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    rcases hq_cases x with rfl | rfl <;> rcases hq_cases y with rfl | rfl
    · rfl
    · simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte, hq₀] at hxy
      exfalso
      exact (zero_ne_one : (0 : ZMod 2) ≠ 1) (by simpa using congr_arg Multiplicative.toAdd hxy)
    · simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte, hq₀] at hxy
      exfalso
      exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congr_arg Multiplicative.toAdd hxy)
    · rfl
  have hψ_surj : Function.Surjective ψ := by
    intro y
    rcases multZMod2_eq_one_or_ofAdd_one y with rfl | rfl
    · exact ⟨1, by simp [ψ]⟩
    · exact ⟨q₀, by simp [ψ, hq₀]⟩
  let φ := ψ.comp (QuotientGroup.mk' H)
  refine ⟨φ, ⟨hψ_surj.comp QuotientGroup.mk_surjective, ?_⟩, ?_⟩
  · ext g
    simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    constructor
    · intro h
      have h1 : (QuotientGroup.mk g : G ⧸ H) = 1 := hψ_inj (by simpa using h)
      exact (QuotientGroup.eq_one_iff g).1 h1
    · intro hg
      rw [(QuotientGroup.eq_one_iff g).2 hg, map_one]
  · intro φ' ⟨_, hker'⟩
    ext g
    by_cases hg : g ∈ H
    · have h1 : φ g = 1 := by
        simp only [φ, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
        rw [(QuotientGroup.eq_one_iff g).2 hg, map_one]
      have h2 : φ' g = 1 := by rwa [← MonoidHom.mem_ker, hker']
      rw [h1, h2]
    · have h1 : φ g ≠ 1 := by
        intro heq
        have : (QuotientGroup.mk g : G ⧸ H) = 1 := hψ_inj (by simpa [φ] using heq)
        exact hg ((QuotientGroup.eq_one_iff g).1 this)
      have h2 : φ' g ≠ 1 := by
        intro heq
        exact hg (hker' ▸ (MonoidHom.mem_ker.2 heq))
      rw [(multZMod2_eq_one_or_ofAdd_one (φ g)).resolve_left h1,
          (multZMod2_eq_one_or_ofAdd_one (φ' g)).resolve_left h2]

private lemma index_ker_of_surj_zmod2 {G : Type*} [Group G]
    (φ : G →* Multiplicative (ZMod 2)) (hsurj : Function.Surjective φ) :
    φ.ker.index = 2 := by
  have e : (G ⧸ φ.ker) ≃* Multiplicative (ZMod 2) :=
    QuotientGroup.quotientKerEquivOfSurjective φ hsurj
  change Nat.card (G ⧸ φ.ker) = 2
  rw [Nat.card_congr e.toEquiv]
  simp [Nat.card_eq_fintype_card]

private lemma card_index_two_genusTwo :
    Nat.card { H : Subgroup GenusTwoGroup // H.index = 2 } = 15 := by
  let e1 : { H : Subgroup GenusTwoGroup // H.index = 2 } ≃
      { φ : GenusTwoGroup →* Multiplicative (ZMod 2) // Function.Surjective φ } :=
    { toFun := fun H =>
        ⟨(existsUnique_homZMod2_of_index_two H.1 H.2).choose,
          (existsUnique_homZMod2_of_index_two H.1 H.2).choose_spec.1.1⟩
      invFun := fun φ => ⟨φ.1.ker, index_ker_of_surj_zmod2 φ.1 φ.2⟩
      left_inv := fun H => by
        apply Subtype.ext
        exact (existsUnique_homZMod2_of_index_two H.1 H.2).choose_spec.1.2
      right_inv := fun φ => by
        apply Subtype.ext
        have huniq := (existsUnique_homZMod2_of_index_two φ.1.ker
          (index_ker_of_surj_zmod2 φ.1 φ.2)).choose_spec.2 φ.1 ⟨φ.2, rfl⟩
        exact huniq.symm }
  let e2 : { φ : GenusTwoGroup →* Multiplicative (ZMod 2) // Function.Surjective φ } ≃
      { v : Fin 4 → ZMod 2 // v ≠ 0 } :=
    { toFun := fun φ => ⟨vecOfHomZMod2 φ.1, (homZMod2_surjective_iff φ.1).1 φ.2⟩
      invFun := fun v => ⟨homZMod2OfVec v.1, (homZMod2_surjective_iff _).2 (by
        simpa [homZMod2_left_inv] using v.2)⟩
      left_inv := fun φ => Subtype.ext (homZMod2_right_inv φ.1)
      right_inv := fun v => Subtype.ext (homZMod2_left_inv v.1) }
  rw [Nat.card_congr (e1.trans e2), Nat.card_eq_fintype_card]
  decide

private lemma vec_comp_autT₁ (φ : GenusTwoGroup →* Multiplicative (ZMod 2)) :
    vecOfHomZMod2 (φ.comp autT₁.toMonoidHom) =
      ![vecOfHomZMod2 φ 0 + vecOfHomZMod2 φ 1, vecOfHomZMod2 φ 1,
        vecOfHomZMod2 φ 2, vecOfHomZMod2 φ 3] := by
  funext i; match i with
  | 0 => rw [vecOfHomZMod2_0]; simp [autT₁, mkG2Aut, vecOfHomZMod2_0, vecOfHomZMod2_1]
  | 1 => rw [vecOfHomZMod2_1]; simp [autT₁, mkG2Aut, vecOfHomZMod2_1]
  | 2 => rw [vecOfHomZMod2_2]; simp [autT₁, mkG2Aut, vecOfHomZMod2_2]
  | 3 => rw [vecOfHomZMod2_3]; simp [autT₁, mkG2Aut, vecOfHomZMod2_3]

private lemma vec_comp_autS₁ (φ : GenusTwoGroup →* Multiplicative (ZMod 2)) :
    vecOfHomZMod2 (φ.comp autS₁.toMonoidHom) =
      ![vecOfHomZMod2 φ 0, vecOfHomZMod2 φ 1 + vecOfHomZMod2 φ 0,
        vecOfHomZMod2 φ 2, vecOfHomZMod2 φ 3] := by
  funext i; match i with
  | 0 => rw [vecOfHomZMod2_0]; simp [autS₁, mkG2Aut, vecOfHomZMod2_0]
  | 1 => rw [vecOfHomZMod2_1]; simp [autS₁, mkG2Aut, vecOfHomZMod2_0, vecOfHomZMod2_1]
  | 2 => rw [vecOfHomZMod2_2]; simp [autS₁, mkG2Aut, vecOfHomZMod2_2]
  | 3 => rw [vecOfHomZMod2_3]; simp [autS₁, mkG2Aut, vecOfHomZMod2_3]

private lemma vec_comp_autT₂ (φ : GenusTwoGroup →* Multiplicative (ZMod 2)) :
    vecOfHomZMod2 (φ.comp autT₂.toMonoidHom) =
      ![vecOfHomZMod2 φ 0, vecOfHomZMod2 φ 1,
        vecOfHomZMod2 φ 2 + vecOfHomZMod2 φ 3, vecOfHomZMod2 φ 3] := by
  funext i; match i with
  | 0 => rw [vecOfHomZMod2_0]; simp [autT₂, mkG2Aut, vecOfHomZMod2_0]
  | 1 => rw [vecOfHomZMod2_1]; simp [autT₂, mkG2Aut, vecOfHomZMod2_1]
  | 2 => rw [vecOfHomZMod2_2]; simp [autT₂, mkG2Aut, vecOfHomZMod2_2, vecOfHomZMod2_3]
  | 3 => rw [vecOfHomZMod2_3]; simp [autT₂, mkG2Aut, vecOfHomZMod2_3]

private lemma vec_comp_autS₂ (φ : GenusTwoGroup →* Multiplicative (ZMod 2)) :
    vecOfHomZMod2 (φ.comp autS₂.toMonoidHom) =
      ![vecOfHomZMod2 φ 0, vecOfHomZMod2 φ 1,
        vecOfHomZMod2 φ 2, vecOfHomZMod2 φ 3 + vecOfHomZMod2 φ 2] := by
  funext i; match i with
  | 0 => rw [vecOfHomZMod2_0]; simp [autS₂, mkG2Aut, vecOfHomZMod2_0]
  | 1 => rw [vecOfHomZMod2_1]; simp [autS₂, mkG2Aut, vecOfHomZMod2_1]
  | 2 => rw [vecOfHomZMod2_2]; simp [autS₂, mkG2Aut, vecOfHomZMod2_2]
  | 3 => rw [vecOfHomZMod2_3]; simp [autS₂, mkG2Aut, vecOfHomZMod2_2, vecOfHomZMod2_3]

private lemma vec_comp_autW (φ : GenusTwoGroup →* Multiplicative (ZMod 2)) :
    vecOfHomZMod2 (φ.comp autW.toMonoidHom) =
      ![vecOfHomZMod2 φ 2, vecOfHomZMod2 φ 3,
        vecOfHomZMod2 φ 0, vecOfHomZMod2 φ 1] := by
  funext i; match i with
  | 0 =>
    rw [vecOfHomZMod2_0, vecOfHomZMod2_2]
    change Multiplicative.toAdd (φ (autW a₁)) = Multiplicative.toAdd (φ a₂)
    simp [autW, mkG2Aut]
  | 1 =>
    rw [vecOfHomZMod2_1, vecOfHomZMod2_3]
    change Multiplicative.toAdd (φ (autW b₁)) = Multiplicative.toAdd (φ b₂)
    simp [autW, mkG2Aut]
  | 2 =>
    rw [vecOfHomZMod2_2, vecOfHomZMod2_0]
    change Multiplicative.toAdd (φ (autW a₂)) = Multiplicative.toAdd (φ a₁)
    simp [autW, mkG2Aut]
  | 3 =>
    rw [vecOfHomZMod2_3, vecOfHomZMod2_1]
    change Multiplicative.toAdd (φ (autW b₂)) = Multiplicative.toAdd (φ b₁)
    simp [autW, mkG2Aut]

private lemma vec_comp_autC (φ : GenusTwoGroup →* Multiplicative (ZMod 2)) :
    vecOfHomZMod2 (φ.comp autC.toMonoidHom) =
      ![vecOfHomZMod2 φ 0 + vecOfHomZMod2 φ 1 + vecOfHomZMod2 φ 3,
        vecOfHomZMod2 φ 1,
        vecOfHomZMod2 φ 2 + vecOfHomZMod2 φ 1 + vecOfHomZMod2 φ 3,
        vecOfHomZMod2 φ 3] := by
  have hc : Multiplicative.toAdd (φ cTwist) = vecOfHomZMod2 φ 1 + vecOfHomZMod2 φ 3 := by
    simp only [cTwist, map_mul, map_inv, toAdd_mul, toAdd_inv]
    change -vecOfHomZMod2 φ 1 + vecOfHomZMod2 φ 2 + vecOfHomZMod2 φ 3 + -vecOfHomZMod2 φ 2 = _
    rw [zmod2_neg_eq]
    ring
  funext i; match i with
  | 0 =>
    have h : autC a₁ = a₁ * cTwist := by simp [autC, mkG2Aut]
    change Multiplicative.toAdd (φ (autC a₁)) =
      vecOfHomZMod2 φ 0 + vecOfHomZMod2 φ 1 + vecOfHomZMod2 φ 3
    rw [h, map_mul, toAdd_mul, hc]
    change vecOfHomZMod2 φ 0 + (vecOfHomZMod2 φ 1 + vecOfHomZMod2 φ 3) = _
    ring
  | 1 =>
    have h : autC b₁ = cTwist⁻¹ * b₁ * cTwist := by simp [autC, mkG2Aut]
    change Multiplicative.toAdd (φ (autC b₁)) = vecOfHomZMod2 φ 1
    rw [h, φ.map_mul, φ.map_mul, φ.map_inv, toAdd_mul, toAdd_mul, toAdd_inv]
    change -Multiplicative.toAdd (φ cTwist) + vecOfHomZMod2 φ 1 +
      Multiplicative.toAdd (φ cTwist) = _
    ring
  | 2 =>
    have h : autC a₂ = cTwist⁻¹ * a₂ := by simp [autC, mkG2Aut]
    change Multiplicative.toAdd (φ (autC a₂)) =
      vecOfHomZMod2 φ 2 + vecOfHomZMod2 φ 1 + vecOfHomZMod2 φ 3
    rw [h, φ.map_mul, φ.map_inv, toAdd_mul, toAdd_inv, hc, zmod2_neg_eq]
    change vecOfHomZMod2 φ 1 + vecOfHomZMod2 φ 3 + vecOfHomZMod2 φ 2 = _
    ring
  | 3 =>
    have h : autC b₂ = b₂ := by simp [autC, mkG2Aut]
    change Multiplicative.toAdd (φ (autC b₂)) = vecOfHomZMod2 φ 3
    rw [h]; rfl

private lemma exists_aut_comp_eq_φ₀ (φ : GenusTwoGroup →* Multiplicative (ZMod 2))
    (hsurj : Function.Surjective φ) :
    ∃ e : GenusTwoGroup ≃* GenusTwoGroup, φ.comp e.toMonoidHom = φ₀ := by
  have h1 : ∀ ψ : GenusTwoGroup →* Multiplicative (ZMod 2),
      ∃ e : GenusTwoGroup ≃* GenusTwoGroup,
        vecOfHomZMod2 (ψ.comp e.toMonoidHom) 0 = 0 ∧
        vecOfHomZMod2 (ψ.comp e.toMonoidHom) 2 = vecOfHomZMod2 ψ 2 ∧
        vecOfHomZMod2 (ψ.comp e.toMonoidHom) 3 = vecOfHomZMod2 ψ 3 := by
    intro ψ
    rcases zmod2_eq_zero_or_one (vecOfHomZMod2 ψ 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (vecOfHomZMod2 ψ 1) with h1 | h1
    · exact ⟨MulEquiv.refl _, by simp [h0], by simp, by simp⟩
    · exact ⟨MulEquiv.refl _, by simp [h0], by simp, by simp⟩
    · refine ⟨autT₁.trans autS₁, ?_, ?_, ?_⟩
      all_goals
        have hcomp : ψ.comp (autT₁.trans autS₁).toMonoidHom =
            (ψ.comp autS₁.toMonoidHom).comp autT₁.toMonoidHom := by ext; rfl
        rw [hcomp, vec_comp_autT₁, vec_comp_autS₁]
        simp [h0, h1, zmod2_add_self]
    · refine ⟨autT₁, ?_, ?_, ?_⟩
      all_goals rw [vec_comp_autT₁]; simp [h0, h1, zmod2_add_self]
  have h2 : ∀ ψ : GenusTwoGroup →* Multiplicative (ZMod 2),
      ∃ e : GenusTwoGroup ≃* GenusTwoGroup,
        vecOfHomZMod2 (ψ.comp e.toMonoidHom) 0 = vecOfHomZMod2 ψ 0 ∧
        vecOfHomZMod2 (ψ.comp e.toMonoidHom) 1 = vecOfHomZMod2 ψ 1 ∧
        vecOfHomZMod2 (ψ.comp e.toMonoidHom) 3 = 0 := by
    intro ψ
    rcases zmod2_eq_zero_or_one (vecOfHomZMod2 ψ 2) with h2 | h2 <;>
    rcases zmod2_eq_zero_or_one (vecOfHomZMod2 ψ 3) with h3 | h3
    · exact ⟨MulEquiv.refl _, by simp, by simp, by simp [h3]⟩
    · refine ⟨autS₂.trans autT₂, ?_, ?_, ?_⟩
      all_goals
        have hcomp : ψ.comp (autS₂.trans autT₂).toMonoidHom =
            (ψ.comp autT₂.toMonoidHom).comp autS₂.toMonoidHom := by ext; rfl
        rw [hcomp, vec_comp_autS₂, vec_comp_autT₂]
        simp [h2, h3, zmod2_add_self]
    · exact ⟨MulEquiv.refl _, by simp, by simp, by simp [h3]⟩
    · refine ⟨autS₂, ?_, ?_, ?_⟩
      all_goals rw [vec_comp_autS₂]; simp [h2, h3, zmod2_add_self]
  obtain ⟨e1, he1_0, _, _⟩ := h1 φ
  set ψ1 := φ.comp e1.toMonoidHom
  obtain ⟨e2, he2_0, _, he2_3⟩ := h2 ψ1
  set ψ2 := ψ1.comp e2.toMonoidHom
  have hψ2_0 : vecOfHomZMod2 ψ2 0 = 0 := he2_0.trans he1_0
  have hψ2_3 : vecOfHomZMod2 ψ2 3 = 0 := he2_3
  have hψ2_ne : vecOfHomZMod2 ψ2 ≠ 0 := by
    rw [← homZMod2_surjective_iff]
    exact (hsurj.comp e1.surjective).comp e2.surjective
  have hfinal : ∃ e3 : GenusTwoGroup ≃* GenusTwoGroup,
      vecOfHomZMod2 (ψ2.comp e3.toMonoidHom) = ![1, 0, 0, 0] := by
    rcases zmod2_eq_zero_or_one (vecOfHomZMod2 ψ2 1) with h1v | h1v <;>
    rcases zmod2_eq_zero_or_one (vecOfHomZMod2 ψ2 2) with h2v | h2v
    · exfalso; apply hψ2_ne; funext i; fin_cases i <;> simp [hψ2_0, h1v, h2v, hψ2_3]
    · refine ⟨autW, ?_⟩
      rw [vec_comp_autW]; funext i; fin_cases i <;> simp [hψ2_0, h1v, h2v, hψ2_3]
    · refine ⟨autS₁.trans autT₁, ?_⟩
      have hcomp : ψ2.comp (autS₁.trans autT₁).toMonoidHom =
          (ψ2.comp autT₁.toMonoidHom).comp autS₁.toMonoidHom := by ext; rfl
      rw [hcomp, vec_comp_autS₁, vec_comp_autT₁]
      funext i; fin_cases i <;> simp [hψ2_0, h1v, h2v, hψ2_3, zmod2_add_self]
    · refine ⟨autS₁.trans autC, ?_⟩
      have hcomp : ψ2.comp (autS₁.trans autC).toMonoidHom =
          (ψ2.comp autC.toMonoidHom).comp autS₁.toMonoidHom := by ext; rfl
      rw [hcomp, vec_comp_autS₁, vec_comp_autC]
      funext i; fin_cases i <;> simp [hψ2_0, h1v, h2v, hψ2_3, zmod2_add_self]
  obtain ⟨e3, he3⟩ := hfinal
  refine ⟨e3.trans (e2.trans e1), ?_⟩
  have hcomp : φ.comp (e3.trans (e2.trans e1)).toMonoidHom = ψ2.comp e3.toMonoidHom := by
    ext x; rfl
  rw [hcomp, ← homZMod2_right_inv (ψ2.comp e3.toMonoidHom), he3]; rfl

/-! ### Section 2: Exact computation of `Abelianization H₀` and `(conj_t - id) mod 2` -/

private def swap6 (x : Fin 6 → ℤ) : Fin 6 → ℤ := fun i =>
  match i with
  | 0 => x 0
  | 1 => x 1
  | 2 => x 4
  | 3 => x 5
  | 4 => x 2
  | 5 => x 3

private lemma swap6_add (x y : Fin 6 → ℤ) : swap6 (x + y) = swap6 x + swap6 y := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 => rfl

private lemma swap6_zero : swap6 0 = 0 := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 => rfl

private lemma swap6_neg (x : Fin 6 → ℤ) : swap6 (-x) = -swap6 x := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 => rfl

private lemma swap6_swap6 (x : Fin 6 → ℤ) : swap6 (swap6 x) = x := by
  funext i; match i with | 0 | 1 | 2 | 3 | 4 | 5 => rfl

private structure Semi6 where
  v : Fin 6 → ℤ
  s : Bool

private lemma Semi6.ext {x y : Semi6} (hv : x.v = y.v) (hs : x.s = y.s) : x = y := by
  cases x; cases y; congr

private def Semi6.one : Semi6 := ⟨0, false⟩
private def Semi6.mul (x y : Semi6) : Semi6 :=
  ⟨x.v + (if x.s then swap6 y.v else y.v), xor x.s y.s⟩
private def Semi6.inv (x : Semi6) : Semi6 :=
  ⟨if x.s then -swap6 x.v else -x.v, x.s⟩

private instance : Group Semi6 where
  one := Semi6.one
  mul := Semi6.mul
  inv := Semi6.inv
  mul_assoc x y z := by
    apply Semi6.ext
    · change (x.v + (if x.s then swap6 y.v else y.v)) +
        (if xor x.s y.s then swap6 z.v else z.v) =
        x.v + (if x.s then swap6 (y.v + (if y.s then swap6 z.v else z.v))
          else y.v + (if y.s then swap6 z.v else z.v))
      cases x.s <;> cases y.s <;> simp [swap6_add, swap6_swap6, add_assoc]
    · change xor (xor x.s y.s) z.s = xor x.s (xor y.s z.s)
      cases x.s <;> cases y.s <;> cases z.s <;> rfl
  one_mul x := by
    apply Semi6.ext
    · change 0 + (if false then swap6 x.v else x.v) = x.v; simp
    · change xor false x.s = x.s; cases x.s <;> rfl
  mul_one x := by
    apply Semi6.ext
    · change x.v + (if x.s then swap6 0 else 0) = x.v
      cases x.s <;> simp [swap6_zero]
    · change xor x.s false = x.s; cases x.s <;> rfl
  inv_mul_cancel x := by
    apply Semi6.ext
    · change (if x.s then -swap6 x.v else -x.v) + (if x.s then swap6 x.v else x.v) = 0
      cases x.s <;> simp
    · change xor x.s x.s = false; cases x.s <;> rfl

@[simp] private lemma Semi6.mul_v (x y : Semi6) :
    (x * y).v = x.v + (if x.s then swap6 y.v else y.v) := rfl
@[simp] private lemma Semi6.mul_s (x y : Semi6) : (x * y).s = xor x.s y.s := rfl
@[simp] private lemma Semi6.inv_v (x : Semi6) :
    (x⁻¹).v = if x.s then -swap6 x.v else -x.v := rfl
@[simp] private lemma Semi6.inv_s (x : Semi6) : (x⁻¹).s = x.s := rfl
@[simp] private lemma Semi6.one_v : (1 : Semi6).v = 0 := rfl
@[simp] private lemma Semi6.one_s : (1 : Semi6).s = false := rfl

private def e6 (k : Fin 6) : Fin 6 → ℤ := fun i => if i = k then 1 else 0

private def Θ : GenusTwoGroup →* Semi6 :=
  mkG2Hom ⟨e6 0, true⟩ ⟨e6 1, false⟩ ⟨e6 2, false⟩ ⟨e6 3, false⟩ (by
    apply Semi6.ext
    · funext i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 => simp [e6, swap6]
    · simp)

private lemma Θ_snd (g : GenusTwoGroup) :
    (Θ g).s = (Multiplicative.toAdd (φ₀ g) == (1 : ZMod 2)) := by
  let ψ : GenusTwoGroup →* Multiplicative (ZMod 2) :=
    { toFun := fun g => if (Θ g).s then Multiplicative.ofAdd (1 : ZMod 2) else 1
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [map_mul, Semi6.mul_s]
        cases (Θ x).s <;> cases (Θ y).s <;> decide }
  have hψ : ψ = φ₀ := by
    apply g2Hom_ext
    · change (if (Θ a₁).s then Multiplicative.ofAdd (1 : ZMod 2) else 1) = φ₀ a₁
      simp [Θ, φ₀, homZMod2OfVec]
    · change (if (Θ b₁).s then Multiplicative.ofAdd (1 : ZMod 2) else 1) = φ₀ b₁
      simp [Θ, φ₀, homZMod2OfVec]
    · change (if (Θ a₂).s then Multiplicative.ofAdd (1 : ZMod 2) else 1) = φ₀ a₂
      simp [Θ, φ₀, homZMod2OfVec]
    · change (if (Θ b₂).s then Multiplicative.ofAdd (1 : ZMod 2) else 1) = φ₀ b₂
      simp [Θ, φ₀, homZMod2OfVec]
  have h := congr_fun (congr_arg DFunLike.coe hψ) g
  dsimp [ψ] at h
  rw [← h]
  cases (Θ g).s <;> decide

private lemma Θ_v0_parity (g : GenusTwoGroup) :
    (Θ g).v 0 % 2 = if (Θ g).s then 1 else 0 := by
  let ψ : GenusTwoGroup →* Multiplicative (ZMod 2) :=
    { toFun := fun g => Multiplicative.ofAdd ((Θ g).v 0 : ZMod 2)
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [map_mul, Semi6.mul_v, Pi.add_apply]
        have h0 : (if (Θ x).s then swap6 (Θ y).v else (Θ y).v) 0 = (Θ y).v 0 := by
          cases (Θ x).s <;> rfl
        rw [h0, Int.cast_add, ofAdd_add] }
  have hψ : ψ = φ₀ := by
    apply g2Hom_ext
    · change Multiplicative.ofAdd ((Θ a₁).v 0 : ZMod 2) = φ₀ a₁
      simp [Θ, e6, φ₀, homZMod2OfVec]
    · change Multiplicative.ofAdd ((Θ b₁).v 0 : ZMod 2) = φ₀ b₁
      simp [Θ, e6, φ₀, homZMod2OfVec]
    · change Multiplicative.ofAdd ((Θ a₂).v 0 : ZMod 2) = φ₀ a₂
      simp [Θ, e6, φ₀, homZMod2OfVec]
    · change Multiplicative.ofAdd ((Θ b₂).v 0 : ZMod 2) = φ₀ b₂
      simp [Θ, e6, φ₀, homZMod2OfVec]
  have h1 := congr_fun (congr_arg DFunLike.coe hψ) g
  have h2 := Θ_snd g
  dsimp [ψ] at h1
  have hz : ((Θ g).v 0 : ZMod 2) = Multiplicative.toAdd (φ₀ g) := by
    simpa using congr_arg Multiplicative.toAdd h1
  rw [h2]
  rcases zmod2_eq_zero_or_one (Multiplicative.toAdd (φ₀ g)) with h0 | h1'
  · rw [h0] at hz ⊢
    have hne : ((0 : ZMod 2) == (1 : ZMod 2)) = false := by decide
    rw [hne]; simp
    have hdiv : (2 : ℤ) ∣ (Θ g).v 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hz
    omega
  · rw [h1'] at hz ⊢
    have hye : ((1 : ZMod 2) == (1 : ZMod 2)) = true := by decide
    rw [hye]; simp
    have hdiv : (2 : ℤ) ∣ ((Θ g).v 0 - 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by simp [hz])
    omega

private def u₁H : H₀ := ⟨a₁ * a₁, by
  change φ₀ (a₁ * a₁) = 1
  apply Multiplicative.toAdd.injective
  simp [φ₀, homZMod2OfVec, zmod2_add_self]⟩
private def v₁H : H₀ := ⟨b₁, by change φ₀ b₁ = 1; simp [φ₀, homZMod2OfVec]⟩
private def v₁'H : H₀ := ⟨a₁ * b₁ * a₁⁻¹, by
  change φ₀ (a₁ * b₁ * a₁⁻¹) = 1
  apply Multiplicative.toAdd.injective
  simp [φ₀, homZMod2OfVec]⟩
private def u₂H : H₀ := ⟨a₂, by change φ₀ a₂ = 1; simp [φ₀, homZMod2OfVec]⟩
private def w₂H : H₀ := ⟨b₂, by change φ₀ b₂ = 1; simp [φ₀, homZMod2OfVec]⟩
private def u₂'H : H₀ := ⟨a₁ * a₂ * a₁⁻¹, by
  change φ₀ (a₁ * a₂ * a₁⁻¹) = 1
  apply Multiplicative.toAdd.injective
  simp [φ₀, homZMod2OfVec]⟩
private def w₂'H : H₀ := ⟨a₁ * b₂ * a₁⁻¹, by
  change φ₀ (a₁ * b₂ * a₁⁻¹) = 1
  apply Multiplicative.toAdd.injective
  simp [φ₀, homZMod2OfVec]⟩

private lemma H₀_generated_by_schreier :
    Subgroup.closure ({u₁H, v₁H, v₁'H, u₂H, w₂H, u₂'H, w₂'H} : Set H₀) = ⊤ := by
  set K := Subgroup.closure ({u₁H, v₁H, v₁'H, u₂H, w₂H, u₂'H, w₂'H} : Set H₀)
  have hu₁ : u₁H ∈ K := Subgroup.subset_closure (by simp)
  have hv₁ : v₁H ∈ K := Subgroup.subset_closure (by simp)
  have hv₁' : v₁'H ∈ K := Subgroup.subset_closure (by simp)
  have hu₂ : u₂H ∈ K := Subgroup.subset_closure (by simp)
  have hw₂ : w₂H ∈ K := Subgroup.subset_closure (by simp)
  have hu₂' : u₂'H ∈ K := Subgroup.subset_closure (by simp)
  have hw₂' : w₂'H ∈ K := Subgroup.subset_closure (by simp)
  set K' : Subgroup GenusTwoGroup := K.map H₀.subtype
  have hK' : ∀ x : H₀, (x : GenusTwoGroup) ∈ K' ↔ x ∈ K := by
    intro x; simp [K', Subgroup.mem_map]
  have h_u1 : a₁ * a₁ ∈ K' := (hK' u₁H).2 hu₁
  have h_v1 : b₁ ∈ K' := (hK' v₁H).2 hv₁
  have h_v1' : a₁ * b₁ * a₁⁻¹ ∈ K' := (hK' v₁'H).2 hv₁'
  have h_u2 : a₂ ∈ K' := (hK' u₂H).2 hu₂
  have h_w2 : b₂ ∈ K' := (hK' w₂H).2 hw₂
  have h_u2' : a₁ * a₂ * a₁⁻¹ ∈ K' := (hK' u₂'H).2 hu₂'
  have h_w2' : a₁ * b₂ * a₁⁻¹ ∈ K' := (hK' w₂'H).2 hw₂'
  have h_conj : ∀ x ∈ K', a₁ * x * a₁⁻¹ ∈ K' := by
    intro x hx
    have hsub : K' ≤ Subgroup.comap (MulAut.conj a₁).toMonoidHom K' := by
      conv_lhs =>
        rw [show K' = Subgroup.closure ((H₀.subtype) '' {u₁H, v₁H, v₁'H, u₂H, w₂H, u₂'H, w₂'H})
          from by simp [K', K, MonoidHom.map_closure]]
      rw [Subgroup.closure_le]
      rintro _ ⟨y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      change a₁ * (y : GenusTwoGroup) * a₁⁻¹ ∈ K'
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have : a₁ * (a₁ * a₁) * a₁⁻¹ = a₁ * a₁ := by group
        simpa [u₁H, this] using h_u1
      · exact h_v1'
      · have : a₁ * (a₁ * b₁ * a₁⁻¹) * a₁⁻¹ = (a₁ * a₁) * b₁ * (a₁ * a₁)⁻¹ := by group
        rw [v₁'H, this]
        exact K'.mul_mem (K'.mul_mem h_u1 h_v1) (K'.inv_mem h_u1)
      · exact h_u2'
      · exact h_w2'
      · have : a₁ * (a₁ * a₂ * a₁⁻¹) * a₁⁻¹ = (a₁ * a₁) * a₂ * (a₁ * a₁)⁻¹ := by group
        rw [u₂'H, this]
        exact K'.mul_mem (K'.mul_mem h_u1 h_u2) (K'.inv_mem h_u1)
      · have : a₁ * (a₁ * b₂ * a₁⁻¹) * a₁⁻¹ = (a₁ * a₁) * b₂ * (a₁ * a₁)⁻¹ := by group
        rw [w₂'H, this]
        exact K'.mul_mem (K'.mul_mem h_u1 h_w2) (K'.inv_mem h_u1)
    exact hsub hx
  have h_conj_inv : ∀ x ∈ K', a₁⁻¹ * x * a₁ ∈ K' := by
    intro x hx
    have h1 := h_conj x hx
    have : a₁⁻¹ * x * a₁ = (a₁ * a₁)⁻¹ * (a₁ * x * a₁⁻¹) * (a₁ * a₁) := by group
    rw [this]
    exact K'.mul_mem (K'.mul_mem (K'.inv_mem h_u1) h1) h_u1
  let L : Subgroup GenusTwoGroup :=
    { carrier := { g | g ∈ K' ∨ a₁⁻¹ * g ∈ K' }
      one_mem' := Or.inl K'.one_mem
      mul_mem' := by
        intro x y hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact Or.inl (K'.mul_mem hx hy)
        · refine Or.inr ?_
          have : a₁⁻¹ * (x * y) = (a₁⁻¹ * x * a₁) * (a₁⁻¹ * y) := by group
          rw [this]
          exact K'.mul_mem (h_conj_inv x hx) hy
        · refine Or.inr ?_
          have : a₁⁻¹ * (x * y) = (a₁⁻¹ * x) * y := by group
          rw [this]
          exact K'.mul_mem hx hy
        · refine Or.inl ?_
          have : x * y = (a₁ * a₁) * (a₁⁻¹ * (a₁⁻¹ * x) * a₁) * (a₁⁻¹ * y) := by group
          rw [this]
          exact K'.mul_mem (K'.mul_mem h_u1 (h_conj_inv _ hx)) hy
      inv_mem' := by
        intro x hx
        rcases hx with hx | hx
        · exact Or.inl (K'.inv_mem hx)
        · refine Or.inr ?_
          have : a₁⁻¹ * x⁻¹ = (a₁ * a₁)⁻¹ * (a₁ * (a₁⁻¹ * x)⁻¹ * a₁⁻¹) := by group
          rw [this]
          exact K'.mul_mem (K'.inv_mem h_u1) (h_conj _ (K'.inv_mem hx)) }
  have hL_top : L = ⊤ := by
    rw [eq_top_iff]
    intro g _
    apply PresentedGroup.generated_by _ L
    intro j
    fin_cases j
    · exact Or.inr (by change a₁⁻¹ * a₁ ∈ K'; rw [inv_mul_cancel]; exact K'.one_mem)
    · exact Or.inl h_v1
    · exact Or.inl h_u2
    · exact Or.inl h_w2
  rw [eq_top_iff]
  intro x _
  have hxL : (x : GenusTwoGroup) ∈ L := by rw [hL_top]; trivial
  rcases hxL with hxK' | hxK'
  · exact (hK' x).1 hxK'
  · exfalso
    have hK'_le : K' ≤ H₀ := by rintro _ ⟨y, _, rfl⟩; exact y.2
    have h1 : a₁⁻¹ * (x : GenusTwoGroup) ∈ H₀ := hK'_le hxK'
    have h2 : (x : GenusTwoGroup) ∈ H₀ := x.2
    have h3 : a₁⁻¹ ∈ H₀ := by
      have : a₁⁻¹ = (a₁⁻¹ * (x : GenusTwoGroup)) * (x : GenusTwoGroup)⁻¹ := by group
      rw [this]; exact H₀.mul_mem h1 (H₀.inv_mem h2)
    have h4 : a₁ ∈ H₀ := by simpa using H₀.inv_mem h3
    change φ₀ a₁ = 1 at h4
    have : (1 : ZMod 2) = 0 := by
      simpa [φ₀, homZMod2OfVec] using congr_arg Multiplicative.toAdd h4
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0) this

private lemma ab_v₁'_eq_v₁ : Abelianization.of v₁'H = Abelianization.of v₁H := by
  have hrel : v₁'H * v₁H⁻¹ * (u₂H * w₂H * u₂H⁻¹ * w₂H⁻¹) = 1 := by
    apply Subtype.ext
    simpa [v₁'H, v₁H, u₂H, w₂H] using genusTwo_rel
  have hab := congr_arg (Abelianization.of : H₀ →* Abelianization H₀) hrel
  simp only [map_mul, map_inv, map_one] at hab
  have hcomm : Abelianization.of u₂H * Abelianization.of w₂H *
      (Abelianization.of u₂H)⁻¹ * (Abelianization.of w₂H)⁻¹ = 1 := by
    rw [mul_comm (Abelianization.of u₂H) (Abelianization.of w₂H)]
    group
  rw [hcomm, mul_one] at hab
  exact eq_of_mul_inv_eq_one hab

private def Φ₀ : Multiplicative (Fin 6 → ℤ) →* Abelianization H₀ where
  toFun z :=
    let x := Multiplicative.toAdd z
    Abelianization.of u₁H ^ x 0 * Abelianization.of v₁H ^ x 1 *
    Abelianization.of u₂H ^ x 2 * Abelianization.of w₂H ^ x 3 *
    Abelianization.of u₂'H ^ x 4 * Abelianization.of w₂'H ^ x 5
  map_one' := by simp
  map_mul' a b := by
    change (Abelianization.of u₁H ^ (Multiplicative.toAdd a 0 + Multiplicative.toAdd b 0) *
      Abelianization.of v₁H ^ (Multiplicative.toAdd a 1 + Multiplicative.toAdd b 1) *
      Abelianization.of u₂H ^ (Multiplicative.toAdd a 2 + Multiplicative.toAdd b 2) *
      Abelianization.of w₂H ^ (Multiplicative.toAdd a 3 + Multiplicative.toAdd b 3) *
      Abelianization.of u₂'H ^ (Multiplicative.toAdd a 4 + Multiplicative.toAdd b 4) *
      Abelianization.of w₂'H ^ (Multiplicative.toAdd a 5 + Multiplicative.toAdd b 5)) = _
    simp only [zpow_add]
    ac_rfl

private lemma Φ₀_surjective : Function.Surjective Φ₀ := by
  intro y
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
  have hh : h ∈ Subgroup.closure ({u₁H, v₁H, v₁'H, u₂H, w₂H, u₂'H, w₂'H} : Set H₀) := by
    rw [H₀_generated_by_schreier]; trivial
  have hsub : Subgroup.closure ({u₁H, v₁H, v₁'H, u₂H, w₂H, u₂'H, w₂'H} : Set H₀) ≤
      Φ₀.range.comap Abelianization.of := by
    rw [Subgroup.closure_le]
    rintro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    change Abelianization.of g ∈ Φ₀.range
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Multiplicative.ofAdd (e6 0), by simp [Φ₀, e6]⟩
    · exact ⟨Multiplicative.ofAdd (e6 1), by simp [Φ₀, e6]⟩
    · rw [ab_v₁'_eq_v₁]; exact ⟨Multiplicative.ofAdd (e6 1), by simp [Φ₀, e6]⟩
    · exact ⟨Multiplicative.ofAdd (e6 2), by simp [Φ₀, e6]⟩
    · exact ⟨Multiplicative.ofAdd (e6 3), by simp [Φ₀, e6]⟩
    · exact ⟨Multiplicative.ofAdd (e6 4), by simp [Φ₀, e6]⟩
    · exact ⟨Multiplicative.ofAdd (e6 5), by simp [Φ₀, e6]⟩
  exact hsub hh

private def Ψ₀_raw : H₀ →* Multiplicative (Fin 6 → ℤ) where
  toFun h := Multiplicative.ofAdd (fun i : Fin 6 =>
    if i = 0 then (Θ h.1).v 0 / 2 else (Θ h.1).v i)
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    simp
  map_mul' x y := by
    have hxs : (Θ x.1).s = false := by
      rw [Θ_snd]; have hx : φ₀ x.1 = 1 := x.2; rw [hx]; decide
    have hx0 : (2 : ℤ) ∣ (Θ x.1).v 0 := by
      have hp := Θ_v0_parity x.1; rw [hxs] at hp; simp at hp; omega
    apply Multiplicative.toAdd.injective
    funext i
    simp only [Subgroup.coe_mul, map_mul, Semi6.mul_v, Pi.add_apply, toAdd_ofAdd,
      toAdd_mul, hxs, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hi
    · exact Int.add_ediv_of_dvd_left hx0
    · rfl

private def Ψ₀ : Abelianization H₀ →* Multiplicative (Fin 6 → ℤ) :=
  Abelianization.lift Ψ₀_raw

private lemma Ψ₀_comp_Φ₀ (z : Multiplicative (Fin 6 → ℤ)) : Ψ₀ (Φ₀ z) = z := by
  have hu1 : Ψ₀ (Abelianization.of u₁H) = Multiplicative.ofAdd (e6 0) := by
    apply Multiplicative.toAdd.injective; funext i
    change (if i = 0 then (Θ (a₁ * a₁)).v 0 / 2 else (Θ (a₁ * a₁)).v i) = e6 0 i
    rw [map_mul]; fin_cases i <;> simp [Θ, e6, swap6]
  have hv1 : Ψ₀ (Abelianization.of v₁H) = Multiplicative.ofAdd (e6 1) := by
    apply Multiplicative.toAdd.injective; funext i
    change (if i = 0 then (Θ b₁).v 0 / 2 else (Θ b₁).v i) = e6 1 i
    fin_cases i <;> simp [Θ, e6]
  have hu2 : Ψ₀ (Abelianization.of u₂H) = Multiplicative.ofAdd (e6 2) := by
    apply Multiplicative.toAdd.injective; funext i
    change (if i = 0 then (Θ a₂).v 0 / 2 else (Θ a₂).v i) = e6 2 i
    fin_cases i <;> simp [Θ, e6]
  have hw2 : Ψ₀ (Abelianization.of w₂H) = Multiplicative.ofAdd (e6 3) := by
    apply Multiplicative.toAdd.injective; funext i
    change (if i = 0 then (Θ b₂).v 0 / 2 else (Θ b₂).v i) = e6 3 i
    fin_cases i <;> simp [Θ, e6]
  have hu2' : Ψ₀ (Abelianization.of u₂'H) = Multiplicative.ofAdd (e6 4) := by
    apply Multiplicative.toAdd.injective; funext i
    change (if i = 0 then (Θ (a₁ * a₂ * a₁⁻¹)).v 0 / 2
      else (Θ (a₁ * a₂ * a₁⁻¹)).v i) = e6 4 i
    rw [map_mul, map_mul, map_inv]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [Θ, e6, swap6]
  have hw2' : Ψ₀ (Abelianization.of w₂'H) = Multiplicative.ofAdd (e6 5) := by
    apply Multiplicative.toAdd.injective; funext i
    change (if i = 0 then (Θ (a₁ * b₂ * a₁⁻¹)).v 0 / 2
      else (Θ (a₁ * b₂ * a₁⁻¹)).v i) = e6 5 i
    rw [map_mul, map_mul, map_inv]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [Θ, e6, swap6]
  simp only [Φ₀, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_zpow,
    hu1, hv1, hu2, hw2, hu2', hw2']
  apply Multiplicative.toAdd.injective
  funext i
  fin_cases i <;> simp [e6]

private def abH₀Equiv : Multiplicative (Fin 6 → ℤ) ≃* Abelianization H₀ :=
  MulEquiv.ofBijective Φ₀ ⟨Function.LeftInverse.injective Ψ₀_comp_Φ₀, Φ₀_surjective⟩

private def conjSubgroupHom {G : Type*} [Group G] {H : Subgroup G} [H.Normal] (t : G) :
    H →* H where
  toFun h := ⟨t * h.1 * t⁻¹, Subgroup.Normal.conj_mem ‹_› h.1 h.2 t⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by
    change t * (x.1 * y.1) * t⁻¹ = (t * x.1 * t⁻¹) * (t * y.1 * t⁻¹)
    group)

private def deltaConjAb {G : Type*} [Group G] {H : Subgroup G} [H.Normal] (t : G) :
    Abelianization H →* Abelianization H where
  toFun x := Abelianization.map (conjSubgroupHom t) x * x⁻¹
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, mul_inv]
    ac_rfl

private lemma abH₀_conj_a₁ (x : Fin 6 → ℤ) :
    Abelianization.map (conjSubgroupHom (H := H₀) a₁) (abH₀Equiv (Multiplicative.ofAdd x)) =
      abH₀Equiv (Multiplicative.ofAdd (swap6 x)) := by
  apply abH₀Equiv.symm.injective
  have hsymm : abH₀Equiv.symm.toMonoidHom = Ψ₀ := by
    apply MonoidHom.ext; intro y
    obtain ⟨z, rfl⟩ := abH₀Equiv.surjective y
    change abH₀Equiv.symm (abH₀Equiv z) = Ψ₀ (Φ₀ z)
    rw [MulEquiv.symm_apply_apply, Ψ₀_comp_Φ₀]
  have hsymm_apply : ∀ y, abH₀Equiv.symm y = Ψ₀ y := fun y =>
    congr_fun (congr_arg DFunLike.coe hsymm) y
  rw [MulEquiv.symm_apply_apply, hsymm_apply]
  have hact : ∀ g : H₀,
      Ψ₀ (Abelianization.map (conjSubgroupHom (H := H₀) a₁) (Abelianization.of g)) =
        Multiplicative.ofAdd (swap6 (Multiplicative.toAdd (Ψ₀ (Abelianization.of g)))) := by
    intro g
    have hgs : (Θ g.1).s = false := by
      rw [Θ_snd]; have hg : φ₀ g.1 = 1 := g.2; rw [hg]; decide
    apply Multiplicative.toAdd.injective
    funext i
    change (if i = 0 then (Θ (a₁ * g.1 * a₁⁻¹)).v 0 / 2 else (Θ (a₁ * g.1 * a₁⁻¹)).v i) =
      swap6 (fun j => if j = 0 then (Θ g.1).v 0 / 2 else (Θ g.1).v j) i
    rw [map_mul, map_mul, map_inv]
    have hΘa : Θ a₁ = ⟨e6 0, true⟩ := by simp [Θ]
    rw [hΘa]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [e6, swap6, hgs]
  have hmap : ∀ y : Abelianization H₀,
      Ψ₀ (Abelianization.map (conjSubgroupHom (H := H₀) a₁) y) =
        Multiplicative.ofAdd (swap6 (Multiplicative.toAdd (Ψ₀ y))) := by
    intro y
    refine QuotientGroup.induction_on y fun g => hact g
  rw [hmap]
  change Multiplicative.ofAdd (swap6 (Multiplicative.toAdd (Ψ₀ (Φ₀ (Multiplicative.ofAdd x))))) = _
  rw [Ψ₀_comp_Φ₀]
  rfl

private def squaresSubgroup (A : Type*) [CommGroup A] : Subgroup A :=
  (powMonoidHom (α := A) 2).range

private lemma card_map_mulEquiv {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (S : Subgroup A) :
    Nat.card (S.map e.toMonoidHom) = Nat.card S := by
  let f : S → S.map e.toMonoidHom := fun x => ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
  have hf : Function.Bijective f :=
    ⟨fun a b h => Subtype.ext (e.injective (congr_arg Subtype.val h)),
     fun ⟨_, ⟨a, ha, rfl⟩⟩ => ⟨⟨a, ha⟩, rfl⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

private lemma card_image_deltaConjAb_H₀ :
    Nat.card (MonoidHom.range ((QuotientGroup.mk' (squaresSubgroup (Abelianization H₀))).comp
      (deltaConjAb (H := H₀) a₁))) = 4 := by
  let mod2 : Abelianization H₀ →* Multiplicative (Fin 6 → ZMod 2) :=
    { toFun := fun y =>
        Multiplicative.ofAdd (fun i => (Multiplicative.toAdd (abH₀Equiv.symm y) i : ZMod 2))
      map_one' := by
        apply Multiplicative.toAdd.injective; funext i; simp
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective; funext i; simp [map_mul] }
  have hmod2_surj : Function.Surjective mod2 := by
    intro z
    refine ⟨abH₀Equiv (Multiplicative.ofAdd (fun i => (Multiplicative.toAdd z i).val)), ?_⟩
    apply Multiplicative.toAdd.injective; funext i
    simp [mod2]
  have hmod2_ker : mod2.ker = squaresSubgroup (Abelianization H₀) := by
    ext y
    simp only [MonoidHom.mem_ker, squaresSubgroup, MonoidHom.mem_range, powMonoidHom_apply]
    constructor
    · intro hy
      have hdiv : ∀ i : Fin 6, (2 : ℤ) ∣ Multiplicative.toAdd (abH₀Equiv.symm y) i := by
        intro i
        have hi : (Multiplicative.toAdd (abH₀Equiv.symm y) i : ZMod 2) = 0 := by
          simpa [mod2] using congr_fun (congr_arg Multiplicative.toAdd hy) i
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hi
      refine ⟨abH₀Equiv (Multiplicative.ofAdd
        (fun i => Multiplicative.toAdd (abH₀Equiv.symm y) i / 2)), ?_⟩
      apply abH₀Equiv.symm.injective
      rw [map_pow, MulEquiv.symm_apply_apply]
      apply Multiplicative.toAdd.injective; funext i
      simp only [toAdd_pow, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, toAdd_ofAdd]
      exact Int.mul_ediv_cancel' (hdiv i)
    · rintro ⟨w, rfl⟩
      apply Multiplicative.toAdd.injective; funext i
      simp only [mod2, MonoidHom.coe_mk, OneHom.coe_mk, map_pow, toAdd_pow, Pi.smul_apply,
        nsmul_eq_mul, Nat.cast_ofNat, toAdd_ofAdd, toAdd_one, Pi.zero_apply]
      have : (2 : ZMod 2) = 0 := by decide
      rw [this, zero_mul]
  let eqQuot : (Abelianization H₀ ⧸ squaresSubgroup (Abelianization H₀)) ≃*
      Multiplicative (Fin 6 → ZMod 2) :=
    (QuotientGroup.quotientMulEquivOfEq hmod2_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective mod2 hmod2_surj)
  have hcomp : eqQuot.toMonoidHom.comp
      ((QuotientGroup.mk' (squaresSubgroup (Abelianization H₀))).comp (deltaConjAb (H := H₀) a₁)) =
      mod2.comp (deltaConjAb (H := H₀) a₁) := by
    ext y; rfl
  have hcard_eq : Nat.card (MonoidHom.range
      ((QuotientGroup.mk' (squaresSubgroup (Abelianization H₀))).comp (deltaConjAb (H := H₀) a₁))) =
      Nat.card (MonoidHom.range (mod2.comp (deltaConjAb (H := H₀) a₁))) := by
    rw [← hcomp, MonoidHom.range_comp eqQuot.toMonoidHom]
    exact (card_map_mulEquiv eqQuot _).symm
  rw [hcard_eq]
  let S : Set (Multiplicative (Fin 6 → ZMod 2)) :=
    { z | let v := Multiplicative.toAdd z
          v 0 = 0 ∧ v 1 = 0 ∧ v 4 = v 2 ∧ v 5 = v 3 }
  have hrange : (MonoidHom.range (mod2.comp (deltaConjAb (H := H₀) a₁)) : Set _) = S := by
    ext z
    simp only [SetLike.mem_coe, MonoidHom.mem_range, MonoidHom.comp_apply, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨w, rfl⟩ := abH₀Equiv.surjective y
      set x := Multiplicative.toAdd w
      have hδ : deltaConjAb (H := H₀) a₁ (abH₀Equiv (Multiplicative.ofAdd x)) =
          abH₀Equiv (Multiplicative.ofAdd (swap6 x - x)) := by
        change Abelianization.map (conjSubgroupHom (H := H₀) a₁) _ * _ = _
        rw [abH₀_conj_a₁, ← map_inv, ← map_mul]
        rfl
      have hw : w = Multiplicative.ofAdd x := rfl
      rw [hw, hδ]
      simp only [mod2, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.symm_apply_apply, toAdd_ofAdd,
        Pi.sub_apply, Int.cast_sub]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [swap6]
      · simp [swap6]
      · change (x 2 : ZMod 2) - (x 4 : ZMod 2) = (x 4 : ZMod 2) - (x 2 : ZMod 2)
        rcases zmod2_eq_zero_or_one (x 2 : ZMod 2) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (x 4 : ZMod 2) with hb | hb <;> simp [ha, hb]
      · change (x 3 : ZMod 2) - (x 5 : ZMod 2) = (x 5 : ZMod 2) - (x 3 : ZMod 2)
        rcases zmod2_eq_zero_or_one (x 3 : ZMod 2) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (x 5 : ZMod 2) with hb | hb <;> simp [ha, hb]
    · rintro ⟨h0, h1, h4, h5⟩
      let x : Fin 6 → ℤ := ![0, 0, 0, 0, ((Multiplicative.toAdd z 2).val : ℤ),
        ((Multiplicative.toAdd z 3).val : ℤ)]
      refine ⟨abH₀Equiv (Multiplicative.ofAdd x), ?_⟩
      have hδ : deltaConjAb (H := H₀) a₁ (abH₀Equiv (Multiplicative.ofAdd x)) =
          abH₀Equiv (Multiplicative.ofAdd (swap6 x - x)) := by
        change Abelianization.map (conjSubgroupHom (H := H₀) a₁) _ * _ = _
        rw [abH₀_conj_a₁, ← map_inv, ← map_mul]
        rfl
      rw [hδ]
      apply Multiplicative.toAdd.injective
      funext i
      simp only [mod2, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.symm_apply_apply, toAdd_ofAdd,
        Pi.sub_apply, Int.cast_sub]
      match i with
      | 0 => simp [x, swap6, h0]
      | 1 => simp [x, swap6, h1]
      | 2 => simp [x, swap6]
      | 3 => simp [x, swap6]
      | 4 =>
        change ((0 : ℤ) : ZMod 2) - (((Multiplicative.toAdd z 2).val : ℤ) : ZMod 2) =
          Multiplicative.toAdd z 4
        simp [h4]
      | 5 =>
        change ((0 : ℤ) : ZMod 2) - (((Multiplicative.toAdd z 3).val : ℤ) : ZMod 2) =
          Multiplicative.toAdd z 5
        simp [h5]
  have hS : Nat.card S = 4 := by
    let eS : S ≃ ZMod 2 × ZMod 2 :=
      { toFun := fun z => (Multiplicative.toAdd z.1 2, Multiplicative.toAdd z.1 3)
        invFun := fun p => ⟨Multiplicative.ofAdd ![0, 0, p.1, p.2, p.1, p.2], by simp [S]⟩
        left_inv := fun ⟨z, h0, h1, h4, h5⟩ => by
          apply Subtype.ext; apply Multiplicative.toAdd.injective; funext i
          fin_cases i <;> simp [h0, h1, h4, h5]
        right_inv := fun ⟨p1, p2⟩ => by simp }
    rw [Nat.card_congr eS, Nat.card_eq_fintype_card]
    decide
  exact (Nat.card_congr (Equiv.setCongr hrange)).trans hS

private lemma deltaConjAb_eq_of_not_mem {G : Type*} [Group G]
    (H : Subgroup G) [H.Normal] (hH : H.index = 2) {t₁ t₂ : G} (ht₁ : t₁ ∉ H) (ht₂ : t₂ ∉ H) :
    deltaConjAb (H := H) t₁ = deltaConjAb (H := H) t₂ := by
  obtain ⟨φ, ⟨_, hker⟩, _⟩ := existsUnique_homZMod2_of_index_two H hH
  have hprod : t₁⁻¹ * t₂ ∈ H := by
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv]
    have hne1 : φ t₁ ≠ 1 := fun h => ht₁ (hker ▸ MonoidHom.mem_ker.2 h)
    have hne2 : φ t₂ ≠ 1 := fun h => ht₂ (hker ▸ MonoidHom.mem_ker.2 h)
    rw [(multZMod2_eq_one_or_ofAdd_one (φ t₁)).resolve_left hne1,
        (multZMod2_eq_one_or_ofAdd_one (φ t₂)).resolve_left hne2, inv_mul_cancel]
  let h₀ : H := ⟨t₁⁻¹ * t₂, hprod⟩
  apply Abelianization.hom_ext
  ext g
  change Abelianization.of (conjSubgroupHom t₁ g) * (Abelianization.of g)⁻¹ =
    Abelianization.of (conjSubgroupHom t₂ g) * (Abelianization.of g)⁻¹
  congr 1
  have hconj : conjSubgroupHom t₂ g =
      conjSubgroupHom t₁ h₀ * conjSubgroupHom t₁ g * (conjSubgroupHom t₁ h₀)⁻¹ := by
    apply Subtype.ext
    change t₂ * g.1 * t₂⁻¹ =
      (t₁ * (t₁⁻¹ * t₂) * t₁⁻¹) * (t₁ * g.1 * t₁⁻¹) * (t₁ * (t₁⁻¹ * t₂) * t₁⁻¹)⁻¹
    group
  rw [hconj, map_mul, map_mul, map_inv]
  rw [mul_comm (Abelianization.of (conjSubgroupHom t₁ h₀))]
  group

private lemma card_image_deltaConjAb_any (H : Subgroup GenusTwoGroup) [H.Normal] (hH : H.index = 2)
    (t : GenusTwoGroup) (ht : t ∉ H) :
    Nat.card (MonoidHom.range ((QuotientGroup.mk' (squaresSubgroup (Abelianization H))).comp
      (deltaConjAb (H := H) t))) = 4 := by
  obtain ⟨φ, ⟨hsurj, hker⟩, _⟩ := existsUnique_homZMod2_of_index_two H hH
  obtain ⟨e, he⟩ := exists_aut_comp_eq_φ₀ φ hsurj
  have hmem : ∀ x : GenusTwoGroup, x ∈ H₀ ↔ e x ∈ H := by
    intro x
    rw [← hker]
    change φ₀ x = 1 ↔ φ (e x) = 1
    rw [← he]; rfl
  let eH : H₀ ≃* H :=
    { toFun := fun x => ⟨e x.1, (hmem x.1).1 x.2⟩
      invFun := fun y => ⟨e.symm y.1, (hmem (e.symm y.1)).2 (by simp [y.2])⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1) }
  have he_a₁ : e a₁ ∉ H := by
    rw [← hmem]
    intro h
    have : (1 : ZMod 2) = 0 := by
      simpa [H₀, φ₀, homZMod2OfVec] using congr_arg Multiplicative.toAdd h
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0) this
  rw [deltaConjAb_eq_of_not_mem H hH ht he_a₁]
  let eAb : Abelianization H₀ ≃* Abelianization H := eH.abelianizationCongr
  have hcomm : eAb.toMonoidHom.comp (deltaConjAb (H := H₀) a₁) =
      (deltaConjAb (H := H) (e a₁)).comp eAb.toMonoidHom := by
    apply Abelianization.hom_ext
    ext g
    change eAb (Abelianization.of (conjSubgroupHom a₁ g) * (Abelianization.of g)⁻¹) =
      Abelianization.of (conjSubgroupHom (e a₁) (eH g)) * (Abelianization.of (eH g))⁻¹
    rw [map_mul, map_inv]
    congr 1
    change Abelianization.of (eH (conjSubgroupHom a₁ g)) =
      Abelianization.of (conjSubgroupHom (e a₁) (eH g))
    congr 1
    apply Subtype.ext
    change e (a₁ * g.1 * a₁⁻¹) = e a₁ * e g.1 * (e a₁)⁻¹
    simp [map_mul, map_inv]
  have hsq : (squaresSubgroup (Abelianization H₀)).map eAb.toMonoidHom =
      squaresSubgroup (Abelianization H) := by
    ext y
    simp only [Subgroup.mem_map, squaresSubgroup, MonoidHom.mem_range, powMonoidHom_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨eAb x, by simp [map_pow]⟩
    · rintro ⟨w, rfl⟩
      exact ⟨(eAb.symm w) ^ 2, ⟨eAb.symm w, rfl⟩, by simp [map_pow]⟩
  let eQ : (Abelianization H₀ ⧸ squaresSubgroup (Abelianization H₀)) ≃*
      (Abelianization H ⧸ squaresSubgroup (Abelianization H)) :=
    QuotientGroup.congr (squaresSubgroup (Abelianization H₀))
      (squaresSubgroup (Abelianization H)) eAb hsq
  have hQcomm : ∀ x : Abelianization H₀,
      eQ (QuotientGroup.mk' (squaresSubgroup (Abelianization H₀))
        (deltaConjAb (H := H₀) a₁ x)) =
      QuotientGroup.mk' (squaresSubgroup (Abelianization H))
        (deltaConjAb (H := H) (e a₁) (eAb x)) := by
    intro x
    have hx : eAb (deltaConjAb (H := H₀) a₁ x) = deltaConjAb (H := H) (e a₁) (eAb x) :=
      congr_fun (congr_arg DFunLike.coe hcomm) x
    change QuotientGroup.mk (eAb (deltaConjAb (H := H₀) a₁ x)) =
      QuotientGroup.mk (deltaConjAb (H := H) (e a₁) (eAb x))
    rw [hx]
  have hrange_eq : MonoidHom.range
      ((QuotientGroup.mk' (squaresSubgroup (Abelianization H))).comp
        (deltaConjAb (H := H) (e a₁))) =
      (MonoidHom.range ((QuotientGroup.mk' (squaresSubgroup (Abelianization H₀))).comp
        (deltaConjAb (H := H₀) a₁))).map eQ.toMonoidHom := by
    ext q
    simp only [MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.mem_map]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := eAb.surjective y
      exact ⟨_, ⟨x, rfl⟩, hQcomm x⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨eAb x, (hQcomm x).symm⟩
  rw [hrange_eq, card_map_mulEquiv eQ]
  exact card_image_deltaConjAb_H₀

/-- General transport of `card_image_deltaConjAb_any` across any group isomorphism
`e : G ≃* GenusTwoGroup` and any abelianization isomorphism `ι : Abelianization H ≃* A`. -/
private lemma card_image_delta_transport {G H' A : Type*} [Group G] [Group H'] [CommGroup A]
    (e : G ≃* GenusTwoGroup)
    (i : H' →* G) (hi : Function.Injective i) (hidx : i.range.index = 2)
    (t : G) (ht : t ∉ i.range)
    (σStar : H' →* H') (hσStar : ∀ x : H', i (σStar x) = t * i x * t⁻¹)
    (ι : Abelianization H' ≃* A) :
    let δ : A →* A :=
      { toFun := fun a => ι (Abelianization.map σStar (ι.symm a)) * a⁻¹
        map_one' := by simp
        map_mul' := fun x y => by simp only [map_mul, mul_inv]; ac_rfl }
    Nat.card (MonoidHom.range ((QuotientGroup.mk' (squaresSubgroup A)).comp δ)) = 4 := by
  intro δ
  let H : Subgroup GenusTwoGroup := i.range.map e.toMonoidHom
  have hH_idx : H.index = 2 := by
    let eQ : (G ⧸ i.range) ≃ (GenusTwoGroup ⧸ H) :=
      { toFun := Quotient.lift (fun g => QuotientGroup.mk (e g)) (fun a b hab => by
          have hab' : a⁻¹ * b ∈ i.range := (QuotientGroup.leftRel_apply).1 hab
          apply Quotient.sound
          exact (QuotientGroup.leftRel_apply).2 ⟨a⁻¹ * b, hab', by simp [map_mul, map_inv]⟩)
        invFun := Quotient.lift (fun g => QuotientGroup.mk (e.symm g)) (fun a b hab => by
          have hab' : a⁻¹ * b ∈ H := (QuotientGroup.leftRel_apply).1 hab
          apply Quotient.sound
          apply (QuotientGroup.leftRel_apply).2
          rcases hab' with ⟨x, hx, hxe⟩
          have : (e.symm a)⁻¹ * e.symm b = x := by
            apply e.injective
            simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
            exact hxe.symm
          rwa [this])
        left_inv := fun q => Quotient.inductionOn q fun g => by
          change QuotientGroup.mk (e.symm (e g)) = QuotientGroup.mk g
          simp
        right_inv := fun q => Quotient.inductionOn q fun g => by
          change QuotientGroup.mk (e (e.symm g)) = QuotientGroup.mk g
          simp }
    change Nat.card (GenusTwoGroup ⧸ H) = 2
    rw [← Nat.card_congr eQ]; exact hidx
  have htH : e t ∉ H := by
    rintro ⟨x, hx, hxe⟩
    exact ht (e.injective hxe ▸ hx)
  have _ : H.Normal := Subgroup.normal_of_index_eq_two hH_idx
  let fH' : H' →* H :=
    { toFun := fun x => ⟨e (i x), ⟨i x, ⟨x, rfl⟩, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp) }
  let eH' : H' ≃* H :=
    MulEquiv.ofBijective fH'
      ⟨fun x y h => hi (e.injective (congr_arg Subtype.val h)),
       fun ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩⟩ => ⟨x, rfl⟩⟩
  let eA : Abelianization H ≃* A := eH'.symm.abelianizationCongr.trans ι
  have hcomm : eA.toMonoidHom.comp (deltaConjAb (H := H) (e t)) =
      δ.comp eA.toMonoidHom := by
    apply Abelianization.hom_ext
    ext h
    obtain ⟨x, rfl⟩ := eH'.surjective h
    change eA (Abelianization.of (conjSubgroupHom (e t) (eH' x)) *
      (Abelianization.of (eH' x))⁻¹) =
      ι (Abelianization.map σStar (ι.symm (eA (Abelianization.of (eH' x))))) *
      (eA (Abelianization.of (eH' x)))⁻¹
    rw [map_mul, map_inv]
    congr 1
    have hconj_eq : conjSubgroupHom (e t) (eH' x) = eH' (σStar x) := by
      apply Subtype.ext
      change e t * e (i x) * (e t)⁻¹ = e (i (σStar x))
      rw [hσStar x, map_mul, map_mul, map_inv]
    rw [hconj_eq]
    have h1 : eA (Abelianization.of (eH' (σStar x))) = ι (Abelianization.of (σStar x)) := by
      change ι (Abelianization.of (eH'.symm (eH' (σStar x)))) = _
      rw [MulEquiv.symm_apply_apply]
    have h2 : eA (Abelianization.of (eH' x)) = ι (Abelianization.of x) := by
      change ι (Abelianization.of (eH'.symm (eH' x))) = _
      rw [MulEquiv.symm_apply_apply]
    rw [h1, h2, MulEquiv.symm_apply_apply]
    rfl
  have hsq : (squaresSubgroup (Abelianization H)).map eA.toMonoidHom = squaresSubgroup A := by
    ext y
    simp only [Subgroup.mem_map, squaresSubgroup, MonoidHom.mem_range, powMonoidHom_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨eA x, by simp [map_pow]⟩
    · rintro ⟨w, rfl⟩; exact ⟨(eA.symm w) ^ 2, ⟨eA.symm w, rfl⟩, by simp [map_pow]⟩
  let eQ : (Abelianization H ⧸ squaresSubgroup (Abelianization H)) ≃* (A ⧸ squaresSubgroup A) :=
    QuotientGroup.congr _ _ eA hsq
  have hrange_eq : MonoidHom.range ((QuotientGroup.mk' (squaresSubgroup A)).comp δ) =
      (MonoidHom.range ((QuotientGroup.mk' (squaresSubgroup (Abelianization H))).comp
        (deltaConjAb (H := H) (e t)))).map eQ.toMonoidHom := by
    ext q
    simp only [MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.mem_map]
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨x, rfl⟩ := eA.surjective a
      refine ⟨_, ⟨x, rfl⟩, ?_⟩
      have hx : eA (deltaConjAb (H := H) (e t) x) = δ (eA x) :=
        congr_fun (congr_arg DFunLike.coe hcomm) x
      change QuotientGroup.mk (eA (deltaConjAb (H := H) (e t) x)) = QuotientGroup.mk (δ (eA x))
      rw [hx]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨eA x, ?_⟩
      have hx : eA (deltaConjAb (H := H) (e t) x) = δ (eA x) :=
        congr_fun (congr_arg DFunLike.coe hcomm) x
      change QuotientGroup.mk (δ (eA x)) = QuotientGroup.mk (eA (deltaConjAb (H := H) (e t) x))
      rw [hx]
  rw [hrange_eq, card_map_mulEquiv eQ]
  exact card_image_deltaConjAb_any H hH_idx (e t) htH

/-! ### Section 3: Covering-space topology for `p : Y₁ → Y₀` and deck involution `σ` -/

private lemma deck_involution_no_fixed_point {Y₀ Y₁ : Type*}
    [TopologicalSpace Y₀] [TopologicalSpace Y₁] [PathConnectedSpace Y₁]
    {p : Y₁ → Y₀} (hp : IsCoveringMap p)
    {σ : Y₁ ≃ₜ Y₁} (hσ_cov : ∀ P, p (σ P) = p P) (hσ_ne : σ ≠ Homeomorph.refl Y₁) (P : Y₁) :
    σ P ≠ P := by
  intro hfix
  have heq : ⇑σ = id :=
    hp.eq_of_comp_eq σ.continuous continuous_id (funext hσ_cov) P hfix
  apply hσ_ne
  ext Q
  exact congr_fun heq Q

private lemma fundamentalGroupMulEquivOfPath_symm_apply {X : Type*} [TopologicalSpace X]
    {x₀ x₁ : X} (γ₀ : Path x₀ x₁) (α : Path x₁ x₁) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ₀).symm (FundamentalGroup.fromPath ⟦α⟧) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ₀.trans (α.trans γ₀.symm))) := by
  rfl

private lemma double_cover_fundamentalGroup_data {Y₀ Y₁ : Type*}
    [TopologicalSpace Y₀] [TopologicalSpace Y₁] [PathConnectedSpace Y₁]
    {p : Y₁ → Y₀} (hp : IsCoveringMap p) (hdeg : ∀ y : Y₀, Nat.card (p ⁻¹' {y}) = 2)
    {σ : Y₁ ≃ₜ Y₁} (hσ_cov : ∀ P, p (σ P) = p P) (hσ_ne : σ ≠ Homeomorph.refl Y₁)
    (P₀ : Y₁) (γ₀ : Path P₀ (σ P₀)) :
    let pC : C(Y₁, Y₀) := ⟨p, hp.continuous⟩
    let pStar : FundamentalGroup Y₁ P₀ →* FundamentalGroup Y₀ (p P₀) := FundamentalGroup.map pC P₀
    let t₀ : FundamentalGroup Y₀ (p P₀) :=
      FundamentalGroup.fromPath ⟦(γ₀.map hp.continuous).cast rfl (hσ_cov P₀).symm⟧
    let σStar : FundamentalGroup Y₁ P₀ →* FundamentalGroup Y₁ P₀ :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ₀).symm.toMonoidHom.comp
        (FundamentalGroup.map ⟨σ, σ.continuous⟩ P₀)
    Function.Injective pStar ∧ pStar.range.index = 2 ∧ t₀ ∉ pStar.range ∧
    (∀ x : FundamentalGroup Y₁ P₀, pStar (σStar x) = t₀⁻¹ * pStar x * t₀) := by
  classical
  intro pC pStar t₀ σStar
  have hinj : Function.Injective pStar := by
    intro x y hxy
    exact hp.injective_path_homotopic_map P₀ P₀ hxy
  let eP₀ : p ⁻¹' {p P₀} := ⟨P₀, rfl⟩
  let eσP₀ : p ⁻¹' {p P₀} := ⟨σ P₀, hσ_cov P₀⟩
  have hne_fib : eσP₀ ≠ eP₀ := fun h =>
    deck_involution_no_fixed_point hp hσ_cov hσ_ne P₀ (congr_arg Subtype.val h)
  have hcard_fib : Nat.card (p ⁻¹' {p P₀}) = 2 := hdeg (p P₀)
  have hfib_fin : Finite (p ⁻¹' {p P₀}) := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite (p ⁻¹' {p P₀})
  have hfcard_fib : Fintype.card (p ⁻¹' {p P₀}) = 2 := by
    rw [← Nat.card_eq_fintype_card]; exact hcard_fib
  have hfib_cases : ∀ x : p ⁻¹' {p P₀}, x = eP₀ ∨ x = eσP₀ := by
    intro x
    by_contra h
    push Not at h
    have h3 : ({eP₀, eσP₀, x} : Finset (p ⁻¹' {p P₀})).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using h.2.symm
      · simp [hne_fib.symm, h.1.symm]
    have hle : ({eP₀, eσP₀, x} : Finset (p ⁻¹' {p P₀})).card ≤ Fintype.card (p ⁻¹' {p P₀}) :=
      Finset.card_le_univ _
    omega
  have hperm_eq_one_iff : ∀ π : Equiv.Perm (p ⁻¹' {p P₀}), π = 1 ↔ π eP₀ = eP₀ := by
    intro π
    constructor
    · rintro rfl; rfl
    · intro hfix
      apply Equiv.ext; intro x
      rcases hfib_cases x with rfl | rfl
      · exact hfix
      · rcases hfib_cases (π eσP₀) with h0 | h1
        · exfalso; exact hne_fib (π.injective (h0.trans hfix.symm))
        · exact h1
  have ht₀_mon : hp.monodromy t₀ eP₀ = eσP₀ := by
    refine hp.monodromy_eq_of_map_eq (⟦γ₀⟧) ?_
    rfl
  have hperm_surj : Function.Surjective (hp.monodromyPerm (p P₀)) := by
    intro π
    rcases hfib_cases (π eP₀) with h0 | h1
    · refine ⟨1, ?_⟩
      rw [map_one, eq_comm, hperm_eq_one_iff]; exact h0
    · refine ⟨t₀, ?_⟩
      apply Equiv.ext; intro x
      rcases hfib_cases x with rfl | rfl
      · exact ht₀_mon.trans h1.symm
      · have hπσ : π eσP₀ = eP₀ := by
          rcases hfib_cases (π eσP₀) with h | h
          · exact h
          · exfalso; exact hne_fib (π.injective (h.trans h1.symm))
        have htσ : hp.monodromy t₀ eσP₀ = eP₀ := by
          rcases hfib_cases (hp.monodromy t₀ eσP₀) with h | h
          · exact h
          · exfalso
            exact hne_fib ((hp.monodromy_bijective t₀).1 (h.trans ht₀_mon.symm))
        exact htσ.trans hπσ.symm
  have hker_eq : (hp.monodromyPerm (p P₀)).ker = pStar.range := by
    ext γ
    simp only [MonoidHom.mem_ker, MonoidHom.mem_range]
    constructor
    · intro hγ
      have hfix : hp.monodromy γ eP₀ = eP₀ := (hperm_eq_one_iff _).1 hγ
      let Γ : FundamentalGroup Y₁ P₀ :=
        FundamentalGroup.fromPath
          ((hp.liftPathQuotient γ eP₀).cast rfl (congr_arg Subtype.val hfix).symm)
      refine ⟨Γ, ?_⟩
      change Path.Homotopic.Quotient.map
        ((hp.liftPathQuotient γ eP₀).cast rfl (congr_arg Subtype.val hfix).symm) pC = γ
      rw [Path.Homotopic.Quotient.map_cast, hp.map_liftPathQuotient]
      obtain ⟨η⟩ := γ
      rfl
    · rintro ⟨η, rfl⟩
      rw [hperm_eq_one_iff]
      exact hp.monodromy_map η
  have hidx : pStar.range.index = 2 := by
    rw [← hker_eq]
    have e := QuotientGroup.quotientKerEquivOfSurjective (hp.monodromyPerm (p P₀)) hperm_surj
    change Nat.card (FundamentalGroup Y₀ (p P₀) ⧸ (hp.monodromyPerm (p P₀)).ker) = 2
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, hfcard_fib]
    decide
  have ht₀_not : t₀ ∉ pStar.range := by
    rw [← hker_eq, MonoidHom.mem_ker, hperm_eq_one_iff]
    change hp.monodromy t₀ eP₀ ≠ eP₀
    rw [ht₀_mon]
    exact hne_fib
  have hconj : ∀ x : FundamentalGroup Y₁ P₀, pStar (σStar x) = t₀⁻¹ * pStar x * t₀ := by
    intro x
    obtain ⟨γ⟩ := x
    change pStar ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ₀).symm
      (FundamentalGroup.fromPath ⟦γ.map σ.continuous⟧)) =
      t₀⁻¹ * FundamentalGroup.fromPath ⟦γ.map hp.continuous⟧ * t₀
    rw [fundamentalGroupMulEquivOfPath_symm_apply]
    have hpath_eq : (γ₀.trans ((γ.map σ.continuous).trans γ₀.symm)).map hp.continuous =
        ((γ₀.map hp.continuous).cast rfl (hσ_cov P₀).symm).trans
          ((γ.map hp.continuous).trans
            ((γ₀.map hp.continuous).cast rfl (hσ_cov P₀).symm).symm) := by
      ext s
      change p ((γ₀.trans ((γ.map σ.continuous).trans γ₀.symm)) s) =
        (((γ₀.map hp.continuous).cast rfl (hσ_cov P₀).symm).trans
          ((γ.map hp.continuous).trans
            ((γ₀.map hp.continuous).cast rfl (hσ_cov P₀).symm).symm)) s
      simp only [Path.trans_apply]
      split_ifs
      · rfl
      · exact hσ_cov _
      · rfl
    change Path.Homotopic.Quotient.mk
        ((γ₀.trans ((γ.map σ.continuous).trans γ₀.symm)).map hp.continuous) =
      Path.Homotopic.Quotient.mk (((γ₀.map hp.continuous).cast rfl (hσ_cov P₀).symm).trans
        ((γ.map hp.continuous).trans
          ((γ₀.map hp.continuous).cast rfl (hσ_cov P₀).symm).symm))
    rw [hpath_eq]
  exact ⟨hinj, hidx, ht₀_not, hconj⟩

/-! ### Section 4: Complex torus `J₁ = (Fin 3 → ℂ) ⧸ Λ₁`, displacement, and `[2]`-cover `g` -/

private abbrev V3 : Type := Fin 3 → ℂ

private lemma finrank_real_V3 : Module.finrank ℝ V3 = 6 := by
  rw [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  simp

private lemma isAddQuotientCoveringMap_torus (Λ₁ : Submodule ℤ V3) [DiscreteTopology Λ₁] :
    IsAddQuotientCoveringMap (QuotientAddGroup.mk (s := Λ₁.toAddSubgroup)) Λ₁.toAddSubgroup :=
  AddSubgroup.isAddQuotientCoveringMap_of_comm Λ₁.toAddSubgroup
    (isDiscrete_iff_discreteTopology.mpr inferInstance)

/-- Displacement of any loop `η : Path z z` in `ComplexTorus Λ₁` lifted to `V3`. -/
private def torusDisp (Λ₁ : Submodule ℤ V3) [DiscreteTopology Λ₁] {z : ComplexTorus Λ₁}
    (η : Path z z) : Λ₁.toAddSubgroup :=
  let v₀ : V3 := (QuotientAddGroup.mk_surjective z).choose
  let Γ := (isAddQuotientCoveringMap_torus Λ₁).isCoveringMap.liftPath η v₀
    (η.source.trans (QuotientAddGroup.mk_surjective z).choose_spec.symm)
  ⟨Γ 1 - Γ 0, by
    have hq := isAddQuotientCoveringMap_torus Λ₁
    have hv₀ : (QuotientAddGroup.mk v₀ : ComplexTorus Λ₁) = z :=
      (QuotientAddGroup.mk_surjective z).choose_spec
    have h1 : (QuotientAddGroup.mk (Γ 1) : ComplexTorus Λ₁) = z :=
      (congr_fun (hq.isCoveringMap.liftPath_lifts η v₀ (η.source.trans hv₀.symm)) 1).trans η.target
    have h0 : (QuotientAddGroup.mk (Γ 0) : ComplexTorus Λ₁) = z := by
      rw [hq.isCoveringMap.liftPath_zero]; exact hv₀
    have heq : (QuotientAddGroup.mk (Γ 0) : ComplexTorus Λ₁) = QuotientAddGroup.mk (Γ 1) :=
      h0.trans h1.symm
    have hmem : -Γ 0 + Γ 1 ∈ Λ₁.toAddSubgroup := (QuotientAddGroup.eq).1 heq
    rwa [neg_add_eq_sub] at hmem⟩

private lemma torusDisp_eq_of_lift (Λ₁ : Submodule ℤ V3) [DiscreteTopology Λ₁]
    {z : ComplexTorus Λ₁} (η : Path z z) (Γ : C(UI, V3))
    (hlift : ∀ s : UI, (QuotientAddGroup.mk (Γ s) : ComplexTorus Λ₁) = η s) :
    (torusDisp Λ₁ η : V3) = Γ 1 - Γ 0 := by
  have hq := isAddQuotientCoveringMap_torus Λ₁
  let v₀ : V3 := (QuotientAddGroup.mk_surjective z).choose
  have hv₀ : (QuotientAddGroup.mk v₀ : ComplexTorus Λ₁) = z :=
    (QuotientAddGroup.mk_surjective z).choose_spec
  let Γ₀ := hq.isCoveringMap.liftPath η v₀ (η.source.trans hv₀.symm)
  have hdiff : (QuotientAddGroup.mk (Γ 0) : ComplexTorus Λ₁) = QuotientAddGroup.mk v₀ := by
    rw [hlift 0, η.source, hv₀]
  have hmem : -Γ 0 + v₀ ∈ Λ₁.toAddSubgroup := (QuotientAddGroup.eq).1 hdiff
  let Γ' : C(UI, V3) := ⟨fun s => Γ s + (-Γ 0 + v₀), Γ.continuous.add continuous_const⟩
  have hΓ'_eq : Γ' = Γ₀ := by
    rw [hq.isCoveringMap.eq_liftPath_iff']
    refine ⟨funext fun s => ?_, ?_⟩
    · change (QuotientAddGroup.mk (Γ s + (-Γ 0 + v₀)) : ComplexTorus Λ₁) = η s
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).2 hmem, add_zero]
      exact hlift s
    · change Γ 0 + (-Γ 0 + v₀) = v₀; abel
  have h1 : Γ₀ 1 = Γ 1 + (-Γ 0 + v₀) := (congr_fun (congr_arg DFunLike.coe hΓ'_eq) 1).symm
  have h0 : Γ₀ 0 = v₀ := hq.isCoveringMap.liftPath_zero ..
  change Γ₀ 1 - Γ₀ 0 = Γ 1 - Γ 0
  rw [h1, h0]; abel

private lemma torusDisp_sub (Λ₁ : Submodule ℤ V3) [DiscreteTopology Λ₁]
    {z₁ z₂ : ComplexTorus Λ₁} (η₁ : Path z₁ z₁) (η₂ : Path z₂ z₂) :
    let η : Path (z₁ - z₂) (z₁ - z₂) :=
      ⟨⟨fun s => η₁ s - η₂ s, η₁.continuous.sub η₂.continuous⟩,
       by simp [η₁.source, η₂.source], by simp [η₁.target, η₂.target]⟩
    torusDisp Λ₁ η = torusDisp Λ₁ η₁ - torusDisp Λ₁ η₂ := by
  intro η
  have hq := isAddQuotientCoveringMap_torus Λ₁
  obtain ⟨v₁, hv₁⟩ := QuotientAddGroup.mk_surjective z₁
  obtain ⟨v₂, hv₂⟩ := QuotientAddGroup.mk_surjective z₂
  let Γ₁ := hq.isCoveringMap.liftPath η₁ v₁ (η₁.source.trans hv₁.symm)
  let Γ₂ := hq.isCoveringMap.liftPath η₂ v₂ (η₂.source.trans hv₂.symm)
  have hl₁ : ∀ s, (QuotientAddGroup.mk (Γ₁ s) : ComplexTorus Λ₁) = η₁ s := fun s =>
    congr_fun (hq.isCoveringMap.liftPath_lifts ..) s
  have hl₂ : ∀ s, (QuotientAddGroup.mk (Γ₂ s) : ComplexTorus Λ₁) = η₂ s := fun s =>
    congr_fun (hq.isCoveringMap.liftPath_lifts ..) s
  let Γ : C(UI, V3) := ⟨fun s => Γ₁ s - Γ₂ s, Γ₁.continuous.sub Γ₂.continuous⟩
  have hl : ∀ s, (QuotientAddGroup.mk (Γ s) : ComplexTorus Λ₁) = η s := fun s => by
    change QuotientAddGroup.mk (Γ₁ s - Γ₂ s) = η₁ s - η₂ s
    rw [QuotientAddGroup.mk_sub, hl₁ s, hl₂ s]
  apply Subtype.ext
  rw [AddSubgroup.coe_sub, torusDisp_eq_of_lift Λ₁ η Γ hl,
      torusDisp_eq_of_lift Λ₁ η₁ Γ₁ hl₁, torusDisp_eq_of_lift Λ₁ η₂ Γ₂ hl₂]
  change (Γ₁ 1 - Γ₂ 1) - (Γ₁ 0 - Γ₂ 0) = (Γ₁ 1 - Γ₁ 0) - (Γ₂ 1 - Γ₂ 0)
  abel

private lemma torusDisp_conj (Λ₁ : Submodule ℤ V3) [DiscreteTopology Λ₁]
    {z₁ z₂ : ComplexTorus Λ₁} (δ : Path z₁ z₂) (η : Path z₂ z₂) :
    torusDisp Λ₁ (δ.trans (η.trans δ.symm)) = torusDisp Λ₁ η := by
  have hq := isAddQuotientCoveringMap_torus Λ₁
  obtain ⟨v₁, hv₁⟩ := QuotientAddGroup.mk_surjective z₁
  let Γδ := hq.isCoveringMap.liftPath δ v₁ (δ.source.trans hv₁.symm)
  have hδ0 : Γδ 0 = v₁ := hq.isCoveringMap.liftPath_zero ..
  have hδ_lifts : ∀ s, (QuotientAddGroup.mk (Γδ s) : ComplexTorus Λ₁) = δ s := fun s =>
    congr_fun (hq.isCoveringMap.liftPath_lifts ..) s
  have hδ_end : (QuotientAddGroup.mk (Γδ 1) : ComplexTorus Λ₁) = z₂ :=
    (hδ_lifts 1).trans δ.target
  let Γη := hq.isCoveringMap.liftPath η (Γδ 1) (η.source.trans hδ_end.symm)
  have hη0 : Γη 0 = Γδ 1 := hq.isCoveringMap.liftPath_zero ..
  have hη_lifts : ∀ s, (QuotientAddGroup.mk (Γη s) : ComplexTorus Λ₁) = η s := fun s =>
    congr_fun (hq.isCoveringMap.liftPath_lifts ..) s
  have hη_end : (QuotientAddGroup.mk (Γη 1) : ComplexTorus Λ₁) = z₂ :=
    (hη_lifts 1).trans η.target
  have hmem : Γη 1 - Γδ 1 ∈ Λ₁.toAddSubgroup := by
    have heq : (QuotientAddGroup.mk (Γδ 1) : ComplexTorus Λ₁) = QuotientAddGroup.mk (Γη 1) :=
      hδ_end.trans hη_end.symm
    have h1 : -Γδ 1 + Γη 1 ∈ Λ₁.toAddSubgroup := (QuotientAddGroup.eq).1 heq
    rwa [neg_add_eq_sub] at h1
  let Pδ : Path v₁ (Γδ 1) := ⟨Γδ, hδ0, rfl⟩
  let Pη : Path (Γδ 1) (Γη 1) := ⟨Γη, hη0, rfl⟩
  let Pδ' : Path (Γη 1) (v₁ + (Γη 1 - Γδ 1)) :=
    ⟨⟨fun s => Γδ (unitInterval.symm s) + (Γη 1 - Γδ 1),
      (Γδ.continuous.comp unitInterval.continuous_symm).add continuous_const⟩,
     by dsimp only; rw [unitInterval.symm_zero]; abel,
     by dsimp only; rw [unitInterval.symm_one, hδ0]⟩
  let Pall : Path v₁ (v₁ + (Γη 1 - Γδ 1)) := Pδ.trans (Pη.trans Pδ')
  have hl_all : ∀ s, (QuotientAddGroup.mk (Pall s) : ComplexTorus Λ₁) =
      (δ.trans (η.trans δ.symm)) s := by
    intro s
    simp only [Pall, Path.trans_apply]
    split_ifs with h1 h2
    · exact hδ_lifts _
    · exact hη_lifts _
    · change QuotientAddGroup.mk (Γδ (unitInterval.symm _) + (Γη 1 - Γδ 1)) =
        δ (unitInterval.symm _)
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).2 hmem, add_zero]
      exact hδ_lifts _
  apply Subtype.ext
  rw [torusDisp_eq_of_lift Λ₁ _ Pall.toContinuousMap hl_all,
      torusDisp_eq_of_lift Λ₁ η Γη hη_lifts]
  change Pall 1 - Pall 0 = Γη 1 - Γη 0
  rw [Pall.target, Pall.source, hη0]
  abel

/-- Canonical isomorphism `FundamentalGroup (ComplexTorus Λ₁) 0 ≃* Multiplicative Λ₁`. -/
private def torusPi1Equiv (Λ₁ : Submodule ℤ V3) [DiscreteTopology Λ₁] :
    FundamentalGroup (ComplexTorus Λ₁) 0 ≃* Multiplicative Λ₁.toAddSubgroup :=
  ((isAddQuotientCoveringMap_torus Λ₁).fundamentalGroupEquiv ⟨0, rfl⟩).trans
    { toFun := MulOpposite.unop
      invFun := MulOpposite.op
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun x y => by
        change MulOpposite.unop y * MulOpposite.unop x = MulOpposite.unop x * MulOpposite.unop y
        exact mul_comm _ _ }

private lemma torusPi1Equiv_apply (Λ₁ : Submodule ℤ V3) [DiscreteTopology Λ₁]
    (η : Path (0 : ComplexTorus Λ₁) 0) :
    torusPi1Equiv Λ₁ (FundamentalGroup.fromPath ⟦η⟧) = Multiplicative.ofAdd (torusDisp Λ₁ η) := by
  have hq := isAddQuotientCoveringMap_torus Λ₁
  let Γ := hq.isCoveringMap.liftPath η 0 η.source
  have hl : ∀ s, (QuotientAddGroup.mk (Γ s) : ComplexTorus Λ₁) = η s := fun s =>
    congr_fun (hq.isCoveringMap.liftPath_lifts ..) s
  have hdisp : (torusDisp Λ₁ η : V3) = Γ 1 := by
    rw [torusDisp_eq_of_lift Λ₁ η Γ hl, hq.isCoveringMap.liftPath_zero, sub_zero]
  have hsmul : (hq.fundamentalGroupEquiv ⟨0, rfl⟩ (FundamentalGroup.fromPath ⟦η⟧)).unop • (0 : V3) =
      (hq.isCoveringMap.monodromy (FundamentalGroup.fromPath ⟦η⟧) ⟨0, rfl⟩).1 :=
    hq.unop_fundamentalGroupToMulOpposite_smul
  have hmon : (hq.isCoveringMap.monodromy (FundamentalGroup.fromPath ⟦η⟧) ⟨0, rfl⟩).1 = Γ 1 := rfl
  rw [hmon] at hsmul
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  change ((Multiplicative.toAdd (torusPi1Equiv Λ₁ (FundamentalGroup.fromPath ⟦η⟧)) :
      Λ₁.toAddSubgroup) : V3) = (torusDisp Λ₁ η : V3)
  rw [hdisp, ← hsmul]
  change ((Multiplicative.toAdd ((hq.fundamentalGroupEquiv ⟨0, rfl⟩
    (FundamentalGroup.fromPath ⟦η⟧)).unop) : Λ₁.toAddSubgroup) : V3) =
    ((Multiplicative.toAdd ((hq.fundamentalGroupEquiv ⟨0, rfl⟩
      (FundamentalGroup.fromPath ⟦η⟧)).unop) : Λ₁.toAddSubgroup) : V3) + 0
  rw [add_zero]

/-- Multiplication by 2 on `ComplexTorus Λ₁` as an `AddMonoidHom`. -/
private def mulTwoHom (Λ₁ : Submodule ℤ V3) : ComplexTorus Λ₁ →+ ComplexTorus Λ₁ where
  toFun z := z + z
  map_zero' := add_zero 0
  map_add' x y := by abel

/-- The half-lattice map `Λ₁ →+ (mulTwoHom Λ₁).ker` sending `λ ↦ q((1/2) • λ)`. -/
private def halfLatticeMap (Λ₁ : Submodule ℤ V3) :
    Λ₁.toAddSubgroup →+ (mulTwoHom Λ₁).ker where
  toFun v := ⟨QuotientAddGroup.mk ((2 : ℝ)⁻¹ • v.1), by
    change QuotientAddGroup.mk ((2 : ℝ)⁻¹ • v.1) + QuotientAddGroup.mk ((2 : ℝ)⁻¹ • v.1) = 0
    rw [← QuotientAddGroup.mk_add, ← add_smul]
    have h2 : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by norm_num
    rw [h2, one_smul]
    exact (QuotientAddGroup.eq_zero_iff _).2 v.2⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by
    change QuotientAddGroup.mk ((2 : ℝ)⁻¹ • (x.1 + y.1)) =
      QuotientAddGroup.mk ((2 : ℝ)⁻¹ • x.1) + QuotientAddGroup.mk ((2 : ℝ)⁻¹ • y.1)
    rw [smul_add, QuotientAddGroup.mk_add])

private lemma halfLatticeMap_surjective (Λ₁ : Submodule ℤ V3) :
    Function.Surjective (halfLatticeMap Λ₁) := by
  rintro ⟨z, hz⟩
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective z
  have h2v : v + v ∈ Λ₁.toAddSubgroup := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_add]
    exact hz
  refine ⟨⟨v + v, h2v⟩, Subtype.ext ?_⟩
  change QuotientAddGroup.mk ((2 : ℝ)⁻¹ • (v + v)) = QuotientAddGroup.mk v
  have : (2 : ℝ)⁻¹ • (v + v) = v := by
    rw [smul_add, ← two_smul ℝ, smul_smul]; norm_num
  rw [this]

private lemma halfLatticeMap_ker (Λ₁ : Submodule ℤ V3) :
    (halfLatticeMap Λ₁).ker = (AddMonoidHom.mk' (fun x : Λ₁.toAddSubgroup => x + x)
      (fun x y => by abel)).range := by
  ext v
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, AddMonoidHom.mk'_apply]
  constructor
  · intro hv
    have hmem : (2 : ℝ)⁻¹ • v.1 ∈ Λ₁.toAddSubgroup := by
      rw [← QuotientAddGroup.eq_zero_iff]
      exact congr_arg Subtype.val hv
    refine ⟨⟨(2 : ℝ)⁻¹ • v.1, hmem⟩, Subtype.ext ?_⟩
    change (2 : ℝ)⁻¹ • v.1 + (2 : ℝ)⁻¹ • v.1 = v.1
    rw [← add_smul]; norm_num
  · rintro ⟨w, rfl⟩
    apply Subtype.ext
    change QuotientAddGroup.mk ((2 : ℝ)⁻¹ • (w.1 + w.1)) = 0
    have : (2 : ℝ)⁻¹ • (w.1 + w.1) = w.1 := by
      rw [smul_add, ← two_smul ℝ, smul_smul]; norm_num
    rw [this]
    exact (QuotientAddGroup.eq_zero_iff _).2 w.2

private lemma card_mulTwo_ker (Λ₁ : Submodule ℤ V3) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁] :
    Nat.card (mulTwoHom Λ₁).ker = 64 := by
  have _ : Module.Finite ℤ Λ₁ := ZLattice.module_finite ℝ Λ₁
  have _ : Module.Free ℤ Λ₁ := ZLattice.module_free ℝ Λ₁
  have hrank : Module.finrank ℤ Λ₁ = 6 := (ZLattice.rank ℝ Λ₁).trans finrank_real_V3
  let b := Module.Free.chooseBasis ℤ Λ₁
  let eIdx : Module.Free.ChooseBasisIndex ℤ Λ₁ ≃ Fin 6 :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, ← Module.finrank_eq_card_chooseBasisIndex, hrank])
  let eFin : (Module.Free.ChooseBasisIndex ℤ Λ₁ → ℤ) ≃+ (Fin 6 → ℤ) :=
    { toFun := fun f i => f (eIdx.symm i)
      invFun := fun f j => f (eIdx j)
      left_inv := fun f => by funext j; simp
      right_inv := fun f => by funext i; simp
      map_add' := fun _ _ => rfl }
  let eL : Λ₁.toAddSubgroup ≃+ (Fin 6 → ℤ) :=
    (b.equivFun.toAddEquiv).trans eFin
  let ψ : Λ₁.toAddSubgroup →+ (Fin 6 → ZMod 2) :=
    { toFun := fun v i => (eL v i : ZMod 2)
      map_zero' := by funext i; simp
      map_add' := fun x y => by funext i; simp [map_add] }
  have hψ_surj : Function.Surjective ψ := by
    intro u
    refine ⟨eL.symm (fun i => (u i).val), ?_⟩
    funext i; simp [ψ]
  have hψ_ker : ψ.ker = (halfLatticeMap Λ₁).ker := by
    rw [halfLatticeMap_ker]
    ext v
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, AddMonoidHom.mk'_apply]
    constructor
    · intro hv
      have hdiv : ∀ i : Fin 6, (2 : ℤ) ∣ eL v i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (congr_fun hv i)
      refine ⟨eL.symm (fun i => eL v i / 2), ?_⟩
      apply eL.injective
      funext i
      simp only [map_add, Pi.add_apply, AddEquiv.apply_symm_apply]
      have := Int.mul_ediv_cancel' (hdiv i)
      omega
    · rintro ⟨w, rfl⟩
      funext i
      simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, Pi.add_apply,
        Pi.zero_apply, zmod2_add_self]
  let eq1 := QuotientAddGroup.quotientKerEquivOfSurjective (halfLatticeMap Λ₁)
    (halfLatticeMap_surjective Λ₁)
  let eq2 := QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj
  let eq3 := QuotientAddGroup.quotientAddEquivOfEq hψ_ker
  rw [← Nat.card_congr eq1.toEquiv, ← Nat.card_congr eq3.toEquiv, Nat.card_congr eq2.toEquiv,
      Nat.card_eq_fintype_card]
  decide

private lemma isAddQuotientCoveringMap_mulTwo (Λ₁ : Submodule ℤ V3) [DiscreteTopology Λ₁] :
    IsAddQuotientCoveringMap (mulTwoHom Λ₁) (mulTwoHom Λ₁).ker := by
  let q : V3 → ComplexTorus Λ₁ := QuotientAddGroup.mk
  have hq : IsAddQuotientCoveringMap q Λ₁.toAddSubgroup := isAddQuotientCoveringMap_torus Λ₁
  have hg_cont : Continuous (mulTwoHom Λ₁) := continuous_id.add continuous_id
  -- `g ∘ q = q ∘ (2 • ·)` is open and surjective, hence `g` is an open quotient map!
  let smul2 : V3 ≃ₜ V3 := Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)
  have hcomp : (mulTwoHom Λ₁) ∘ q = q ∘ smul2 := by
    funext v
    change QuotientAddGroup.mk v + QuotientAddGroup.mk v = QuotientAddGroup.mk ((2 : ℝ) • v)
    rw [← QuotientAddGroup.mk_add, two_smul]
  have hcomp_open : IsOpenMap ((mulTwoHom Λ₁) ∘ q) := by
    rw [hcomp]; exact hq.isOpenQuotientMap.isOpenMap.comp smul2.isOpenMap
  have hg_open : IsOpenMap (mulTwoHom Λ₁) := by
    intro U hU
    have hpre : IsOpen (q ⁻¹' U) := hU.preimage hq.isOpenQuotientMap.continuous
    have himg : (mulTwoHom Λ₁) '' U = ((mulTwoHom Λ₁) ∘ q) '' (q ⁻¹' U) := by
      rw [Set.image_comp, Set.image_preimage_eq U hq.surjective]
    rw [himg]; exact hcomp_open _ hpre
  have hg_surj : Function.Surjective (mulTwoHom Λ₁) := by
    intro z
    obtain ⟨v, rfl⟩ := hq.surjective z
    exact ⟨q ((2 : ℝ)⁻¹ • v), by
      change QuotientAddGroup.mk ((2 : ℝ)⁻¹ • v) + QuotientAddGroup.mk ((2 : ℝ)⁻¹ • v) = q v
      rw [← QuotientAddGroup.mk_add, ← add_smul]
      have h2 : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by norm_num
      rw [h2, one_smul]⟩
  have hg_quot : Topology.IsQuotientMap (mulTwoHom Λ₁) :=
    hg_open.isQuotientMap hg_cont hg_surj
  -- Prove `IsDiscrete ((mulTwoHom Λ₁).ker : Set (ComplexTorus Λ₁))`:
  have hdisc : IsDiscrete (((mulTwoHom Λ₁).ker : AddSubgroup (ComplexTorus Λ₁)) :
      Set (ComplexTorus Λ₁)) := by
    rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_isOpen_singleton]
    rintro ⟨t, ht⟩
    -- Use `hq.disjoint 0` to get an open ball around 0 disjoint from nonzero `Λ₁`:
    have h0_iso : IsOpen ({(0 : Λ₁)} : Set Λ₁) := isOpen_discrete _
    rw [isOpen_induced_iff] at h0_iso
    obtain ⟨W, hW_open, hW_eq⟩ := h0_iso
    have h0W : (0 : V3) ∈ W := by
      have : (0 : Λ₁) ∈ (Subtype.val : Λ₁ → V3) ⁻¹' W := by rw [hW_eq]; rfl
      exact this
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hW_open 0 h0W
    obtain ⟨v₀, rfl⟩ := hq.surjective t
    let U : Set (ComplexTorus Λ₁) := q '' Metric.ball v₀ (r / 4)
    have hU_open : IsOpen U := hq.isOpenQuotientMap.isOpenMap _ Metric.isOpen_ball
    rw [isOpen_induced_iff]
    refine ⟨U, hU_open, ?_⟩
    ext ⟨s, hs⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq, U, Set.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have h2diff : (2 : ℝ) • (v - v₀) ∈ Λ₁.toAddSubgroup := by
        rw [← QuotientAddGroup.eq_zero_iff]
        have : QuotientAddGroup.mk ((2 : ℝ) • (v - v₀)) =
            mulTwoHom Λ₁ (q v) - mulTwoHom Λ₁ (q v₀) := by
          change QuotientAddGroup.mk ((2 : ℝ) • (v - v₀)) =
            (QuotientAddGroup.mk v + QuotientAddGroup.mk v) -
            (QuotientAddGroup.mk v₀ + QuotientAddGroup.mk v₀)
          rw [two_smul, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub]
          abel
        rw [this, show mulTwoHom Λ₁ (q v) = 0 from hs, show mulTwoHom Λ₁ (q v₀) = 0 from ht,
            sub_zero]
      have hdist : dist ((2 : ℝ) • (v - v₀)) 0 < r := by
        rw [dist_zero_right, norm_smul, Real.norm_ofNat]
        have hv' : ‖v - v₀‖ < r / 4 := by rwa [Metric.mem_ball, dist_eq_norm] at hv
        linarith
      have hzero : (⟨(2 : ℝ) • (v - v₀), h2diff⟩ : Λ₁) = 0 := by
        have hmemW : (⟨(2 : ℝ) • (v - v₀), h2diff⟩ : Λ₁) ∈ (Subtype.val : Λ₁ → V3) ⁻¹' W :=
          hr_sub hdist
        rw [hW_eq] at hmemW
        exact hmemW
      have hv_eq : v = v₀ := by
        have h1 : (2 : ℝ) • (v - v₀) = 0 := congr_arg Subtype.val hzero
        have h2 : v - v₀ = 0 := (smul_eq_zero.1 h1).resolve_left (by norm_num)
        exact sub_eq_zero.1 h2
      rw [hv_eq]
    · rintro rfl
      exact ⟨v₀, Metric.mem_ball_self (by linarith), rfl⟩
  exact hg_quot.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom hdisc

/-- Monodromy of `mulTwoHom Λ₁` along a loop `η : Path z z` shifts any lift `w`
by `halfLatticeMap (torusDisp η)`. -/
private lemma mulTwo_liftPath_endpoint (Λ₁ : Submodule ℤ V3) [DiscreteTopology Λ₁]
    {z : ComplexTorus Λ₁} (η : Path z z) (w : ComplexTorus Λ₁) (hw : mulTwoHom Λ₁ w = z) :
    (isAddQuotientCoveringMap_mulTwo Λ₁).isCoveringMap.liftPath η w
      (η.source.trans hw.symm) 1 = w + (halfLatticeMap Λ₁ (torusDisp Λ₁ η)).1 := by
  have hq := isAddQuotientCoveringMap_torus Λ₁
  have hg := isAddQuotientCoveringMap_mulTwo Λ₁
  obtain ⟨v₀, rfl⟩ := QuotientAddGroup.mk_surjective w
  have hv₀2 : (QuotientAddGroup.mk ((2 : ℝ) • v₀) : ComplexTorus Λ₁) = z := by
    rw [two_smul, QuotientAddGroup.mk_add]; exact hw
  let Γ := hq.isCoveringMap.liftPath η ((2 : ℝ) • v₀) (η.source.trans hv₀2.symm)
  have hΓ_lifts : ∀ s, (QuotientAddGroup.mk (Γ s) : ComplexTorus Λ₁) = η s := fun s =>
    congr_fun (hq.isCoveringMap.liftPath_lifts ..) s
  have hΓ0 : Γ 0 = (2 : ℝ) • v₀ := hq.isCoveringMap.liftPath_zero ..
  let lift_g : C(UI, ComplexTorus Λ₁) :=
    ⟨fun s => QuotientAddGroup.mk ((2 : ℝ)⁻¹ • Γ s),
     hq.isOpenQuotientMap.continuous.comp (Γ.continuous.const_smul (2 : ℝ)⁻¹)⟩
  have hlift_eq : lift_g = hg.isCoveringMap.liftPath η (QuotientAddGroup.mk v₀)
      (η.source.trans hw.symm) := by
    rw [hg.isCoveringMap.eq_liftPath_iff']
    refine ⟨funext fun s => ?_, ?_⟩
    · change QuotientAddGroup.mk ((2 : ℝ)⁻¹ • Γ s) + QuotientAddGroup.mk ((2 : ℝ)⁻¹ • Γ s) = η s
      rw [← QuotientAddGroup.mk_add, ← add_smul]
      have : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by norm_num
      rw [this, one_smul]; exact hΓ_lifts s
    · change QuotientAddGroup.mk ((2 : ℝ)⁻¹ • Γ 0) = QuotientAddGroup.mk v₀
      rw [hΓ0, smul_smul]; norm_num
  rw [← hlift_eq]
  change QuotientAddGroup.mk ((2 : ℝ)⁻¹ • Γ 1) =
    QuotientAddGroup.mk v₀ + QuotientAddGroup.mk ((2 : ℝ)⁻¹ • (torusDisp Λ₁ η).1)
  rw [torusDisp_eq_of_lift Λ₁ η Γ hΓ_lifts, hΓ0, ← QuotientAddGroup.mk_add]
  congr 1
  rw [smul_sub, smul_smul]; norm_num

/-! ### Section 5: Pullback covering `FiberProd f g → Y₁`, components, and `d = 4` -/

private lemma isCoveringMap_pullback {Y₁ J₁ : Type*}
    [TopologicalSpace Y₁] [TopologicalSpace J₁]
    {f : Y₁ → J₁} {g : J₁ → J₁} (hf : Continuous f) (hg : IsCoveringMap g) :
    IsCoveringMap (fun x : FiberProd f g => x.1.1) := by
  intro P
  obtain ⟨hdisc, U, hfPU, hU_open, hgU_open, e, he⟩ := hg (f P)
  let V : Set Y₁ := f ⁻¹' U
  have hPV : P ∈ V := hfPU
  have hV_open : IsOpen V := hU_open.preimage hf
  let π : FiberProd f g → Y₁ := fun x => x.1.1
  have hπV_open : IsOpen (π ⁻¹' V) := hV_open.preimage (continuous_fst.comp continuous_subtype_val)
  let F := g ⁻¹' {f P}
  have _ : DiscreteTopology F := hdisc
  -- Build explicit homeomorphism `(π ⁻¹' V) ≃ₜ V × F`:
  let toF : ↥(π ⁻¹' V) → V × F := fun x =>
    (⟨x.1.1.1, x.2⟩, (e ⟨x.1.1.2, by change g x.1.1.2 ∈ U; rw [← x.1.2]; exact x.2⟩).2)
  let invF : V × F → ↥(π ⁻¹' V) := fun vi =>
    let z := (e.symm (⟨f vi.1.1, vi.1.2⟩, vi.2)).1
    have hz : g z = f vi.1.1 := by
      have h1 := he (e.symm (⟨f vi.1.1, vi.1.2⟩, vi.2))
      rw [e.apply_symm_apply] at h1
      exact h1.symm
    ⟨⟨(vi.1.1, z), hz.symm⟩, vi.1.2⟩
  let H : ↥(π ⁻¹' V) ≃ₜ V × F :=
    { toFun := toF
      invFun := invF
      left_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · rfl
        · dsimp only [invF, toF]
          have h1 : (⟨f x.1.1.1, x.2⟩ : U) =
              (e ⟨x.1.1.2, by change g x.1.1.2 ∈ U; rw [← x.1.2]; exact x.2⟩).1 := by
            apply Subtype.ext
            have hhe := he ⟨x.1.1.2, by change g x.1.1.2 ∈ U; rw [← x.1.2]; exact x.2⟩
            exact x.1.2.trans hhe.symm
          have hpair : (⟨f x.1.1.1, x.2⟩,
              (e ⟨x.1.1.2, by change g x.1.1.2 ∈ U; rw [← x.1.2]; exact x.2⟩).2) =
              e ⟨x.1.1.2, by change g x.1.1.2 ∈ U; rw [← x.1.2]; exact x.2⟩ :=
            Prod.ext h1 rfl
          rw [hpair, e.symm_apply_apply]
      right_inv := fun ⟨⟨Q, hQ⟩, i⟩ => by
        apply Prod.ext
        · rfl
        · dsimp only [toF, invF]
          exact congr_arg Prod.snd (e.apply_symm_apply (⟨f Q, hQ⟩, i))
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · exact (continuous_fst.comp
            (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
        · refine continuous_snd.comp (e.continuous.comp ?_)
          exact (continuous_snd.comp
            (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
        · exact continuous_subtype_val.comp continuous_fst
        · refine continuous_subtype_val.comp
            (e.symm.continuous.comp (Continuous.prodMk ?_ continuous_snd))
          exact (hf.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _ }
  have hEV : IsEvenlyCovered π P F :=
    ⟨hdisc, V, hPV, hV_open, hπV_open, H, fun _ => rfl⟩
  exact hEV.to_isEvenlyCovered_preimage

private lemma locallyPathConnectedSpace_of_isCoveringMap {E B : Type*}
    [TopologicalSpace E] [TopologicalSpace B] [LocallyPathConnectedSpace B]
    {π : E → B} (hπ : IsCoveringMap π) :
    LocallyPathConnectedSpace E := by
  refine ⟨fun x => ?_⟩
  obtain ⟨e, hxe, rfl⟩ := hπ.isLocalHomeomorph x
  refine ⟨fun s => ⟨fun hs => ?_, fun ⟨t, ⟨ht_nhds, _⟩, hts⟩ => Filter.mem_of_superset ht_nhds hts⟩⟩
  have h1 : e.source ∩ s ∈ 𝓝 x := Filter.inter_mem (e.open_source.mem_nhds hxe) hs
  have h2 : e '' (e.source ∩ s) ∈ 𝓝 (e x) := e.image_mem_nhds hxe h1
  obtain ⟨V, ⟨hV_nhds, hV_pc⟩, hV_sub⟩ := (path_connected_basis (e x)).mem_iff.1 h2
  have hV_tgt : V ⊆ e.target := hV_sub.trans (by
    rintro _ ⟨y, ⟨hy, _⟩, rfl⟩; exact e.map_source hy)
  refine ⟨e.symm '' V, ⟨?_, ?_⟩, ?_⟩
  · have hmem : e.symm ⁻¹' (e.symm '' V) ∈ 𝓝 (e x) :=
      Filter.mem_of_superset hV_nhds (fun y hy => ⟨y, hy, rfl⟩)
    have hcont : ContinuousAt e x := e.continuousAt hxe
    have hpre : e ⁻¹' (e.symm ⁻¹' (e.symm '' V)) ∩ e.source ⊆ e.symm '' V := by
      rintro y ⟨hy, hy_src⟩
      simpa [e.left_inv hy_src] using hy
    exact Filter.mem_of_superset
      (Filter.inter_mem (hcont.preimage_mem_nhds hmem) (e.open_source.mem_nhds hxe)) hpre
  · exact hV_pc.image' (e.continuousOn_symm.mono hV_tgt)
  · rintro _ ⟨y, hyV, rfl⟩
    obtain ⟨z, ⟨hz_src, hz_s⟩, rfl⟩ := hV_sub hyV
    rwa [e.left_inv hz_src]

private lemma isCoveringMap_connectedComponent {E B : Type*}
    [TopologicalSpace E] [TopologicalSpace B] [LocallyPathConnectedSpace B]
    {π : E → B} (hπ : IsCoveringMap π) (x₀ : E) :
    IsCoveringMap (fun y : connectedComponent x₀ => π y.1) := by
  have _ : LocallyPathConnectedSpace E := locallyPathConnectedSpace_of_isCoveringMap hπ
  intro P
  obtain ⟨hdisc, U, hPU, hU_open, hπU_open, e, he⟩ := hπ P
  -- Shrink `U` to an open path-connected neighborhood `V ⊆ U` of `P`:
  obtain ⟨V, ⟨hV_open, hPV, hV_pc⟩, hVU⟩ := (isOpen_isPathConnected_basis P).mem_iff.1
    (hU_open.mem_nhds hPU)
  let C : Set E := connectedComponent x₀
  let πC : ↥C → B := fun y => π y.1
  let F := π ⁻¹' {P}
  have _ : DiscreteTopology F := hdisc
  -- A sheet `i : F` over `V` is path-connected, so it is either ⊆ C or disjoint from C!
  let F_C : Set F := { i : F | (e.symm (⟨P, hPU⟩, i)).1 ∈ C }
  have _ : DiscreteTopology F_C := inferInstance
  have hsheet_mem : ∀ (Q : V) (i : F),
      (e.symm (⟨Q.1, hVU Q.2⟩, i)).1 ∈ C ↔ i ∈ F_C := by
    intro Q i
    have hpath : Joined (e.symm (⟨P, hPU⟩, i)).1 (e.symm (⟨Q.1, hVU Q.2⟩, i)).1 := by
      obtain ⟨γ, hγ⟩ := hV_pc.joinedIn P hPV Q.1 Q.2
      refine ⟨⟨⟨fun s => (e.symm (⟨γ s, hVU (hγ s)⟩, i)).1, ?_⟩, ?_, ?_⟩⟩
      · refine continuous_subtype_val.comp
          (e.symm.continuous.comp (Continuous.prodMk ?_ continuous_const))
        exact γ.continuous.subtype_mk _
      · simp [γ.source]
      · simp [γ.target]
    have hcomp : connectedComponent (e.symm (⟨P, hPU⟩, i)).1 =
        connectedComponent (e.symm (⟨Q.1, hVU Q.2⟩, i)).1 :=
      (connectedComponent_eq_iff_joined _ _).2 hpath
    constructor
    · intro hQ
      have h1 : C = connectedComponent (e.symm (⟨Q.1, hVU Q.2⟩, i)).1 :=
        connectedComponent_eq hQ
      change (e.symm (⟨P, hPU⟩, i)).1 ∈ C
      rw [h1, ← hcomp]
      exact mem_connectedComponent
    · intro hP
      have h1 : C = connectedComponent (e.symm (⟨P, hPU⟩, i)).1 :=
        connectedComponent_eq hP
      rw [h1, hcomp]
      exact mem_connectedComponent
  have hπCV_open : IsOpen (πC ⁻¹' V) := hV_open.preimage (hπ.continuous.comp continuous_subtype_val)
  let toFC : ↥(πC ⁻¹' V) → V × F_C := fun y =>
    let yU : ↥(π ⁻¹' U) := ⟨y.1.1, hVU y.2⟩
    let i : F := (e yU).2
    have hi : i ∈ F_C := by
      have he1 : (e yU).1 = ⟨π y.1.1, hVU y.2⟩ := by
        apply Subtype.ext; exact he yU
      have hback : (e.symm (⟨π y.1.1, hVU y.2⟩, i)).1 = y.1.1 := by
        have hp : (⟨π y.1.1, hVU y.2⟩, i) = e yU := Prod.ext he1.symm rfl
        rw [hp, e.symm_apply_apply]
      exact (hsheet_mem ⟨π y.1.1, y.2⟩ i).1 (hback.symm ▸ y.1.2)
    (⟨π y.1.1, y.2⟩, ⟨i, hi⟩)
  let invFC : V × F_C → ↥(πC ⁻¹' V) := fun vi =>
    let z := e.symm (⟨vi.1.1, hVU vi.1.2⟩, vi.2.1)
    have hzC : z.1 ∈ C := (hsheet_mem vi.1 vi.2.1).2 vi.2.2
    have hzV : π z.1 ∈ V := by
      have h1 := he z
      rw [e.apply_symm_apply] at h1
      have h2 : π z.1 = vi.1.1 := h1.symm
      rw [h2]; exact vi.1.2
    ⟨⟨z.1, hzC⟩, hzV⟩
  let HC : ↥(πC ⁻¹' V) ≃ₜ V × F_C :=
    { toFun := toFC
      invFun := invFC
      left_inv := fun y => by
        apply Subtype.ext; apply Subtype.ext
        dsimp only [invFC, toFC]
        let yU : ↥(π ⁻¹' U) := ⟨y.1.1, hVU y.2⟩
        have he1 : (⟨π y.1.1, hVU y.2⟩ : U) = (e yU).1 := by
          apply Subtype.ext; exact (he yU).symm
        have hp : (⟨π y.1.1, hVU y.2⟩, (e yU).2) = e yU := Prod.ext he1 rfl
        rw [hp, e.symm_apply_apply]
      right_inv := fun ⟨⟨Q, hQ⟩, ⟨i, hi⟩⟩ => by
        apply Prod.ext
        · apply Subtype.ext
          dsimp only [toFC, invFC]
          have h1 := he (e.symm (⟨Q, hVU hQ⟩, i))
          rw [e.apply_symm_apply] at h1
          exact h1.symm
        · apply Subtype.ext
          dsimp only [toFC, invFC]
          exact congr_arg Prod.snd (e.apply_symm_apply (⟨Q, hVU hQ⟩, i))
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · exact (hπ.continuous.comp
            (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
        · refine (continuous_snd.comp (e.continuous.comp ?_)).subtype_mk _
          exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        refine continuous_subtype_val.comp (e.symm.continuous.comp (Continuous.prodMk ?_ ?_))
        · exact (continuous_subtype_val.comp continuous_fst).subtype_mk _
        · exact continuous_subtype_val.comp continuous_snd }
  have hEV : IsEvenlyCovered πC P F_C :=
    ⟨inferInstance, V, hPV, hV_open, hπCV_open, HC, fun _ => rfl⟩
  exact hEV.to_isEvenlyCovered_preimage

/-- Core fiber-product theorem for MathOverflow 355093. -/
private theorem main_fiber_product
    {Y₀ Y₁ : Type} [TopologicalSpace Y₀] [TopologicalSpace Y₁]
    [PathConnectedSpace Y₀] [LocallyPathConnectedSpace Y₀]
    [PathConnectedSpace Y₁] [LocallyPathConnectedSpace Y₁]
    (y₀ : Y₀) (e₀ : FundamentalGroup Y₀ y₀ ≃* GenusTwoGroup)
    (p : Y₁ → Y₀) (hp : IsCoveringMap p) (hdeg : ∀ y : Y₀, Nat.card (p ⁻¹' {y}) = 2)
    (σ : Y₁ ≃ₜ Y₁) (hσ_cov : ∀ P : Y₁, p (σ P) = p P) (hσ_ne : σ ≠ Homeomorph.refl Y₁)
    (Λ₁ : Submodule ℤ (Fin 3 → ℂ)) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (AJ : C(Y₁, ComplexTorus Λ₁)) (P₀ : Y₁) (hAJ₀ : AJ P₀ = 0)
    (hAJ_iso : Function.Bijective (Abelianization.map (FundamentalGroup.mapOfEq AJ hAJ₀))) :
    let f : Y₁ → ComplexTorus Λ₁ := fun P => AJ (σ P) - AJ P
    let g : ComplexTorus Λ₁ → ComplexTorus Λ₁ := fun z => z + z
    (∀ x₀ : FiberProd f g,
      IsCoveringMap (fun y : connectedComponent x₀ => y.1.1.1) ∧
      ∀ P : Y₁, Nat.card { y : connectedComponent x₀ // y.1.1.1 = P } = 4) ∧
    Nat.card (ConnectedComponents (FiberProd f g)) = 16 := by
  intro f g
  have hf_cont : Continuous f := (AJ.continuous.comp σ.continuous).sub AJ.continuous
  have hg_qcov : IsAddQuotientCoveringMap (mulTwoHom Λ₁) (mulTwoHom Λ₁).ker :=
    isAddQuotientCoveringMap_mulTwo Λ₁
  have hg_cov : IsCoveringMap g := hg_qcov.isCoveringMap
  let π : FiberProd f g → Y₁ := fun x => x.1.1
  have hπ_cov : IsCoveringMap π := isCoveringMap_pullback hf_cont hg_cov
  have _ : LocallyPathConnectedSpace (FiberProd f g) :=
    locallyPathConnectedSpace_of_isCoveringMap hπ_cov
  -- Pick a path `γ₀` in `Y₁` from `P₀` to `σ P₀` and get the Section 3 fundamental-group data.
  let γ₀ : Path P₀ (σ P₀) := PathConnectedSpace.somePath P₀ (σ P₀)
  let pC : C(Y₁, Y₀) := ⟨p, hp.continuous⟩
  let pStar : FundamentalGroup Y₁ P₀ →* FundamentalGroup Y₀ (p P₀) := FundamentalGroup.map pC P₀
  let t₀ : FundamentalGroup Y₀ (p P₀) :=
    FundamentalGroup.fromPath ⟦(γ₀.map hp.continuous).cast rfl (hσ_cov P₀).symm⟧
  let σStar : FundamentalGroup Y₁ P₀ →* FundamentalGroup Y₁ P₀ :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ₀).symm.toMonoidHom.comp
      (FundamentalGroup.map ⟨σ, σ.continuous⟩ P₀)
  obtain ⟨hpStar_inj, hpStar_idx, ht₀_not, hσStar_conj⟩ :=
    double_cover_fundamentalGroup_data hp hdeg hσ_cov hσ_ne P₀ γ₀
  -- Connect `FundamentalGroup Y₀ (p P₀)` to `GenusTwoGroup`:
  let e_base : FundamentalGroup Y₀ (p P₀) ≃* GenusTwoGroup :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (p P₀) y₀).trans e₀
  -- Connect `Abelianization (FundamentalGroup Y₁ P₀)` to `Multiplicative Λ₁.toAddSubgroup`:
  let ajStar : FundamentalGroup Y₁ P₀ →* FundamentalGroup (ComplexTorus Λ₁) 0 :=
    FundamentalGroup.mapOfEq AJ hAJ₀
  let ι : Abelianization (FundamentalGroup Y₁ P₀) ≃* Multiplicative Λ₁.toAddSubgroup :=
    ((MulEquiv.ofBijective (Abelianization.map ajStar) hAJ_iso).trans
      (torusPi1Equiv Λ₁).abelianizationCongr).trans
      (Abelianization.equivOfComm (H := Multiplicative Λ₁.toAddSubgroup)).symm
  let δ : Multiplicative Λ₁.toAddSubgroup →* Multiplicative Λ₁.toAddSubgroup :=
    { toFun := fun a => ι (Abelianization.map σStar (ι.symm a)) * a⁻¹
      map_one' := by simp
      map_mul' := fun x y => by simp only [map_mul, mul_inv]; ac_rfl }
  have hcard_δ : Nat.card (MonoidHom.range
      ((QuotientGroup.mk' (squaresSubgroup (Multiplicative Λ₁.toAddSubgroup))).comp δ)) = 4 := by
    have ht₀_inv_not : t₀⁻¹ ∉ pStar.range := by
      intro h
      have h' : (t₀⁻¹)⁻¹ ∈ pStar.range := pStar.range.inv_mem h
      rw [inv_inv] at h'
      exact ht₀_not h'
    have hconj' : ∀ x, pStar (σStar x) = t₀⁻¹ * pStar x * (t₀⁻¹)⁻¹ := by
      intro x
      rw [inv_inv]
      exact hσStar_conj x
    exact card_image_delta_transport e_base pStar hpStar_inj hpStar_idx t₀⁻¹ ht₀_inv_not
      σStar hconj' ι
  -- Relate `torusDisp Λ₁ (γ.map hf_cont)` to `δ (ι (Abelianization.of ⟦γ⟧))`!
  have hdisp_eq : ∀ γ : Path P₀ P₀,
      Multiplicative.ofAdd (torusDisp Λ₁ (γ.map hf_cont)) =
        δ (ι (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧))) := by
    intro γ
    let η₁ : Path (AJ (σ P₀)) (AJ (σ P₀)) := (γ.map σ.continuous).map AJ.continuous
    let η₂ : Path (AJ P₀) (AJ P₀) := γ.map AJ.continuous
    have hsub_eq : γ.map hf_cont =
        ⟨⟨fun s => η₁ s - η₂ s, η₁.continuous.sub η₂.continuous⟩,
         by simp [η₁, η₂, f], by simp [η₁, η₂, f]⟩ := by
      ext s; rfl
    rw [hsub_eq, torusDisp_sub]
    let δ₀ : Path (0 : ComplexTorus Λ₁) (AJ (σ P₀)) := (γ₀.map AJ.continuous).cast hAJ₀.symm rfl
    have hη₁ : torusDisp Λ₁ η₁ = torusDisp Λ₁ (δ₀.trans (η₁.trans δ₀.symm)) :=
      (torusDisp_conj Λ₁ δ₀ η₁).symm
    let η₂' : Path (0 : ComplexTorus Λ₁) 0 := η₂.cast hAJ₀.symm hAJ₀.symm
    have hη₂ : torusDisp Λ₁ η₂ = torusDisp Λ₁ η₂' := by
      have hq := isAddQuotientCoveringMap_torus Λ₁
      let Γ := hq.isCoveringMap.liftPath η₂ 0 (η₂.source.trans hAJ₀)
      have hl : ∀ s, (QuotientAddGroup.mk (Γ s) : ComplexTorus Λ₁) = η₂ s := fun s =>
        congr_fun (hq.isCoveringMap.liftPath_lifts ..) s
      apply Subtype.ext
      rw [torusDisp_eq_of_lift Λ₁ η₂ Γ hl, torusDisp_eq_of_lift Λ₁ η₂' Γ hl]
    rw [hη₁, hη₂, ofAdd_sub, div_eq_mul_inv]
    rw [← torusPi1Equiv_apply Λ₁ (δ₀.trans (η₁.trans δ₀.symm)), ← torusPi1Equiv_apply Λ₁ η₂']
    have hι_apply : ∀ x : FundamentalGroup Y₁ P₀,
        ι (Abelianization.of x) = torusPi1Equiv Λ₁ (ajStar x) := by
      intro x
      change (Abelianization.equivOfComm (H := Multiplicative Λ₁.toAddSubgroup)).symm
        (Abelianization.of (torusPi1Equiv Λ₁ (ajStar x))) = torusPi1Equiv Λ₁ (ajStar x)
      exact (Abelianization.equivOfComm (H := Multiplicative Λ₁.toAddSubgroup)).symm_apply_apply _
    have hδ_apply : ∀ x : FundamentalGroup Y₁ P₀,
        δ (ι (Abelianization.of x)) =
          torusPi1Equiv Λ₁ (ajStar (σStar x)) * (torusPi1Equiv Λ₁ (ajStar x))⁻¹ := by
      intro x
      change ι (Abelianization.map σStar (ι.symm (ι (Abelianization.of x)))) *
        (ι (Abelianization.of x))⁻¹ = _
      rw [MulEquiv.symm_apply_apply]
      change ι (Abelianization.of (σStar x)) * (ι (Abelianization.of x))⁻¹ = _
      rw [hι_apply, hι_apply]
    rw [hδ_apply]
    congr 1
    · congr 1
      rw [show ajStar (σStar (FundamentalGroup.fromPath ⟦γ⟧)) =
          (Path.Homotopic.Quotient.map (σStar (FundamentalGroup.fromPath ⟦γ⟧)) AJ).cast
            hAJ₀.symm hAJ₀.symm
        from FundamentalGroup.mapOfEq_apply AJ hAJ₀ _]
      change Path.Homotopic.Quotient.mk (δ₀.trans (η₁.trans δ₀.symm)) =
        (Path.Homotopic.Quotient.map
          ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ₀).symm
            (FundamentalGroup.fromPath ⟦γ.map σ.continuous⟧)) AJ).cast hAJ₀.symm hAJ₀.symm
      rw [fundamentalGroupMulEquivOfPath_symm_apply]
      have hpath_eq : δ₀.trans (η₁.trans δ₀.symm) =
          ((γ₀.trans ((γ.map σ.continuous).trans γ₀.symm)).map AJ.continuous).cast
            hAJ₀.symm hAJ₀.symm := by
        ext s
        change (δ₀.trans (η₁.trans δ₀.symm)) s =
          AJ ((γ₀.trans ((γ.map σ.continuous).trans γ₀.symm)) s)
        simp only [Path.trans_apply]
        split_ifs <;> rfl
      rw [hpath_eq]; rfl
    · congr 2
      rw [show ajStar (FundamentalGroup.fromPath ⟦γ⟧) =
          (Path.Homotopic.Quotient.map (FundamentalGroup.fromPath ⟦γ⟧) AJ).cast hAJ₀.symm hAJ₀.symm
        from FundamentalGroup.mapOfEq_apply AJ hAJ₀ _]
      rfl
  -- Define the monodromy image subgroup `M : AddSubgroup (mulTwoHom Λ₁).ker`:
  let halfMult : Multiplicative Λ₁.toAddSubgroup →* Multiplicative (mulTwoHom Λ₁).ker :=
    AddMonoidHom.toMultiplicative (halfLatticeMap Λ₁)
  have hhalfMult_surj : Function.Surjective halfMult := halfLatticeMap_surjective Λ₁
  have hhalfMult_ker : halfMult.ker = squaresSubgroup (Multiplicative Λ₁.toAddSubgroup) := by
    ext v
    have h1 := SetLike.ext_iff.1 (halfLatticeMap_ker Λ₁) (Multiplicative.toAdd v)
    simp only [MonoidHom.mem_ker, squaresSubgroup, MonoidHom.mem_range, powMonoidHom_apply]
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, AddMonoidHom.mk'_apply] at h1
    constructor
    · intro hv
      obtain ⟨w, hw⟩ := h1.1 (by simpa [halfMult] using hv)
      exact ⟨Multiplicative.ofAdd w, Multiplicative.toAdd.injective (by simp [sq, ← hw])⟩
    · rintro ⟨w, rfl⟩
      have h2 : halfLatticeMap Λ₁ (Multiplicative.toAdd (w ^ 2)) = 0 :=
        h1.2 ⟨Multiplicative.toAdd w, by rw [sq, toAdd_mul]⟩
      exact Multiplicative.toAdd.injective h2
  let eqHalf :
      (Multiplicative Λ₁.toAddSubgroup ⧸ squaresSubgroup (Multiplicative Λ₁.toAddSubgroup)) ≃*
        Multiplicative (mulTwoHom Λ₁).ker :=
    (QuotientGroup.quotientMulEquivOfEq hhalfMult_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective halfMult hhalfMult_surj)
  let M_mult : Subgroup (Multiplicative (mulTwoHom Λ₁).ker) :=
    MonoidHom.range (halfMult.comp δ)
  have hcard_M_mult : Nat.card M_mult = 4 := by
    have hcomp : eqHalf.toMonoidHom.comp
        ((QuotientGroup.mk' (squaresSubgroup (Multiplicative Λ₁.toAddSubgroup))).comp δ) =
        halfMult.comp δ := by ext x; rfl
    have hrange : M_mult = (MonoidHom.range
        ((QuotientGroup.mk' (squaresSubgroup (Multiplicative Λ₁.toAddSubgroup))).comp δ)).map
        eqHalf.toMonoidHom := by
      dsimp [M_mult]; rw [← hcomp, MonoidHom.range_comp]; rfl
    rw [hrange, card_map_mulEquiv eqHalf, hcard_δ]
  let M : AddSubgroup (mulTwoHom Λ₁).ker := Subgroup.toAddSubgroup M_mult
  have hcard_M : Nat.card M = 4 := hcard_M_mult
  have hmem_M_iff : ∀ t : (mulTwoHom Λ₁).ker,
      t ∈ M ↔ ∃ γ : Path P₀ P₀, halfLatticeMap Λ₁ (torusDisp Λ₁ (γ.map hf_cont)) = t := by
    intro t
    change Multiplicative.ofAdd t ∈ M_mult ↔ _
    simp only [M_mult, MonoidHom.mem_range, MonoidHom.comp_apply]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨x, rfl⟩ := ι.surjective a
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨γ⟩ := g
      refine ⟨γ, ?_⟩
      apply Multiplicative.ofAdd.injective
      change halfMult (Multiplicative.ofAdd (torusDisp Λ₁ (γ.map hf_cont))) = Multiplicative.ofAdd t
      rw [hdisp_eq γ]
      exact ha
    · rintro ⟨γ, rfl⟩
      refine ⟨ι (Abelianization.of (FundamentalGroup.fromPath ⟦γ⟧)), ?_⟩
      rw [← hdisp_eq γ]; rfl
  -- Pick a basepoint `z₀ : ComplexTorus Λ₁` in the fiber over `f P₀`:
  obtain ⟨z₀, hz₀⟩ := hg_qcov.surjective (f P₀)
  let x₁ : FiberProd f g := ⟨(P₀, z₀), hz₀.symm⟩
  -- For any `t : (mulTwoHom Λ₁).ker`, define the shifted point `shiftPt z₀ t` in `π ⁻¹' {P₀}`:
  let shiftPt (z : ComplexTorus Λ₁) (hz : g z = f P₀) (t : (mulTwoHom Λ₁).ker) : FiberProd f g :=
    ⟨(P₀, z + t.1), by
      change f P₀ = (z + t.1) + (z + t.1)
      have ht : t.1 + t.1 = 0 := t.2
      calc f P₀ = z + z := hz.symm
        _ = (z + z) + (t.1 + t.1) := by rw [ht, add_zero]
        _ = (z + t.1) + (z + t.1) := by abel⟩
  -- Key characterization: `Joined ⟨(P₀, z), _⟩ (shiftPt z hz t) ↔ t ∈ M`!
  have hjoined_iff : ∀ (z : ComplexTorus Λ₁) (hz : g z = f P₀) (t : (mulTwoHom Λ₁).ker),
      Joined (⟨(P₀, z), hz.symm⟩ : FiberProd f g) (shiftPt z hz t) ↔ t ∈ M := by
    intro z hz t
    rw [hmem_M_iff]
    constructor
    · rintro ⟨Γ⟩
      let γ : Path P₀ P₀ :=
        ⟨⟨fun s => (Γ s).1.1, continuous_fst.comp (continuous_subtype_val.comp Γ.continuous)⟩,
         by dsimp only; rw [Γ.source], by dsimp only; rw [Γ.target]⟩
      refine ⟨γ, ?_⟩
      let η_lift : C(UI, ComplexTorus Λ₁) :=
        ⟨fun s => (Γ s).1.2, continuous_snd.comp (continuous_subtype_val.comp Γ.continuous)⟩
      have hlift_eq : η_lift = hg_cov.liftPath (γ.map hf_cont) z
          ((γ.map hf_cont).source.trans hz.symm) := by
        rw [hg_cov.eq_liftPath_iff']
        refine ⟨funext fun s => (Γ s).2.symm, by change (Γ 0).1.2 = z; rw [Γ.source]⟩
      have hend1 : η_lift 1 = z + t.1 := by change (Γ 1).1.2 = z + t.1; rw [Γ.target]
      have hend2 : η_lift 1 = z + (halfLatticeMap Λ₁ (torusDisp Λ₁ (γ.map hf_cont))).1 := by
        rw [hlift_eq]; exact mulTwo_liftPath_endpoint Λ₁ (γ.map hf_cont) z hz
      exact Subtype.ext (add_left_cancel (hend2.symm.trans hend1))
    · rintro ⟨γ, ht⟩
      let η_lift := hg_cov.liftPath (γ.map hf_cont) z ((γ.map hf_cont).source.trans hz.symm)
      have hend : η_lift 1 = z + t.1 :=
        (mulTwo_liftPath_endpoint Λ₁ (γ.map hf_cont) z hz).trans (by rw [ht])
      refine ⟨⟨⟨fun s => ⟨(γ s, η_lift s),
          (congr_fun (hg_cov.liftPath_lifts (γ.map hf_cont) z
            ((γ.map hf_cont).source.trans hz.symm)) s).symm⟩, ?_⟩, ?_, ?_⟩⟩
      · exact (γ.continuous.prodMk η_lift.continuous).subtype_mk _
      · apply Subtype.ext; apply Prod.ext
        · exact γ.source
        · exact hg_cov.liftPath_zero ..
      · apply Subtype.ext; apply Prod.ext
        · exact γ.target
        · exact hend
  -- Every point `x₀ : FiberProd f g` is joined to some `⟨(P₀, z), hz.symm⟩` over `P₀`:
  have hexists_over_P₀ : ∀ x₀ : FiberProd f g,
      ∃ (z : ComplexTorus Λ₁) (hz : g z = f P₀), Joined x₀ ⟨(P₀, z), hz.symm⟩ := by
    intro x₀
    let α : Path x₀.1.1 P₀ := PathConnectedSpace.somePath x₀.1.1 P₀
    let Γ := hπ_cov.liftPath α x₀ α.source
    have hΓ1 : (Γ 1).1.1 = P₀ := (congr_fun (hπ_cov.liftPath_lifts ..) 1).trans α.target
    refine ⟨(Γ 1).1.2, hΓ1 ▸ (Γ 1).2.symm, ⟨⟨Γ, hπ_cov.liftPath_zero .., ?_⟩⟩⟩
    apply Subtype.ext; apply Prod.ext
    · exact hΓ1
    · rfl
  -- Part 1: For every `x₀ : FiberProd f g`, `π|_{connectedComponent x₀}` is a degree-4 cover.
  have hpart1 : ∀ x₀ : FiberProd f g,
      IsCoveringMap (fun y : connectedComponent x₀ => y.1.1.1) ∧
      ∀ P : Y₁, Nat.card { y : connectedComponent x₀ // y.1.1.1 = P } = 4 := by
    intro x₀
    have hcovC : IsCoveringMap (fun y : connectedComponent x₀ => y.1.1.1) :=
      isCoveringMap_connectedComponent hπ_cov x₀
    refine ⟨hcovC, fun P => ?_⟩
    obtain ⟨z, hz, hx₀_join⟩ := hexists_over_P₀ x₀
    have hcomp_eq :
        connectedComponent x₀ = connectedComponent (⟨(P₀, z), hz.symm⟩ : FiberProd f g) :=
      (connectedComponent_eq_iff_joined _ _).2 hx₀_join
    -- First show fiber over `P₀` has cardinality `4`:
    have hcard_P₀ : Nat.card { y : connectedComponent x₀ // y.1.1.1 = P₀ } = 4 := by
      let eF : M ≃ { y : connectedComponent x₀ // y.1.1.1 = P₀ } :=
        { toFun := fun t =>
            ⟨⟨shiftPt z hz t.1, by
              rw [hcomp_eq, ← pathComponent_eq_connectedComponent]
              exact (hjoined_iff z hz t.1).2 t.2⟩, rfl⟩
          invFun := fun y =>
            let t : (mulTwoHom Λ₁).ker := ⟨y.1.1.1.2 - z, by
              change (y.1.1.1.2 - z) + (y.1.1.1.2 - z) = 0
              have hy : f P₀ = y.1.1.1.2 + y.1.1.1.2 := by
                have h := y.1.1.2; rw [y.2] at h; exact h
              have hz' : z + z = f P₀ := hz
              calc (y.1.1.1.2 - z) + (y.1.1.1.2 - z) = (y.1.1.1.2 + y.1.1.1.2) - (z + z) := by abel
                _ = f P₀ - f P₀ := by rw [← hy, hz']
                _ = 0 := sub_self _⟩
            have hy_eq : shiftPt z hz t = y.1.1 := by
              apply Subtype.ext; apply Prod.ext
              · exact y.2.symm
              · change z + (y.1.1.1.2 - z) = y.1.1.1.2; abel
            have htM : t ∈ M := by
              rw [← hjoined_iff z hz t, hy_eq]
              have hyC : y.1.1 ∈ connectedComponent (⟨(P₀, z), hz.symm⟩ : FiberProd f g) :=
                hcomp_eq ▸ y.1.2
              rw [← pathComponent_eq_connectedComponent] at hyC
              exact hyC
            ⟨t, htM⟩
          left_inv := fun t => Subtype.ext (Subtype.ext (by
            change (z + t.1.1) - z = t.1.1; abel))
          right_inv := fun y => Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext y.2.symm (by
            change z + (y.1.1.1.2 - z) = y.1.1.1.2; abel)))) }
      rw [← Nat.card_congr eF, hcard_M]
    -- Transport from `P₀` to arbitrary `P : Y₁` via `hcovC.monodromy_bijective`!
    let α : Path P₀ P := PathConnectedSpace.somePath P₀ P
    have hbij : Function.Bijective (hcovC.monodromy ⟦α⟧) := hcovC.monodromy_bijective ⟦α⟧
    change Nat.card ((fun y : connectedComponent x₀ => y.1.1.1) ⁻¹' {P}) = 4
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij)]
    exact hcard_P₀
  -- Part 2: `Nat.card (ConnectedComponents (FiberProd f g)) = 16`.
  have hpart2 : Nat.card (ConnectedComponents (FiberProd f g)) = 16 := by
    let Φ : (mulTwoHom Λ₁).ker → ConnectedComponents (FiberProd f g) :=
      fun t => ConnectedComponents.mk (shiftPt z₀ hz₀ t)
    have hΦ_eq : ∀ t₁ t₂ : (mulTwoHom Λ₁).ker, Φ t₁ = Φ t₂ ↔ -t₁ + t₂ ∈ M := by
      intro t₁ t₂
      have hcc : ConnectedComponents.mk (shiftPt z₀ hz₀ t₁) =
          ConnectedComponents.mk (shiftPt z₀ hz₀ t₂) ↔
          connectedComponent (shiftPt z₀ hz₀ t₁) = connectedComponent (shiftPt z₀ hz₀ t₂) :=
        Quotient.eq
      rw [show Φ t₁ = Φ t₂ ↔ _ from hcc, connectedComponent_eq_iff_joined]
      have hshift : shiftPt z₀ hz₀ t₂ =
          shiftPt (z₀ + t₁.1) (shiftPt z₀ hz₀ t₁).2.symm (-t₁ + t₂) := by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · change z₀ + t₂.1 = (z₀ + t₁.1) + (-t₁.1 + t₂.1); abel
      rw [hshift]
      exact hjoined_iff (z₀ + t₁.1) (shiftPt z₀ hz₀ t₁).2.symm (-t₁ + t₂)
    let eCC : ((mulTwoHom Λ₁).ker ⧸ M) ≃ ConnectedComponents (FiberProd f g) :=
      Equiv.ofBijective
        (Quotient.lift Φ (fun t₁ t₂ h => (hΦ_eq t₁ t₂).2 ((QuotientAddGroup.leftRel_apply).1 h)))
        ⟨fun q₁ q₂ hq => Quotient.inductionOn₂ q₁ q₂ (fun t₁ t₂ h => by
          apply Quotient.sound
          exact (QuotientAddGroup.leftRel_apply).2 ((hΦ_eq t₁ t₂).1 h)) hq,
         fun c => Quotient.inductionOn c fun x₀ => by
          obtain ⟨z, hz, hx₀_join⟩ := hexists_over_P₀ x₀
          have hz' : z + z = f P₀ := hz
          have hz₀' : z₀ + z₀ = f P₀ := hz₀
          let t : (mulTwoHom Λ₁).ker := ⟨z - z₀, by
            change (z - z₀) + (z - z₀) = 0
            calc (z - z₀) + (z - z₀) = (z + z) - (z₀ + z₀) := by abel
              _ = f P₀ - f P₀ := by rw [hz', hz₀']
              _ = 0 := sub_self _⟩
          refine ⟨QuotientAddGroup.mk t, ?_⟩
          change ConnectedComponents.mk (shiftPt z₀ hz₀ t) = ConnectedComponents.mk x₀
          apply Quotient.sound
          change connectedComponent (shiftPt z₀ hz₀ t) = connectedComponent x₀
          rw [connectedComponent_eq_iff_joined]
          have hst : shiftPt z₀ hz₀ t = ⟨(P₀, z), hz.symm⟩ := by
            apply Subtype.ext; apply Prod.ext
            · rfl
            · change z₀ + (z - z₀) = z; abel
          rw [hst]
          exact hx₀_join.symm⟩
    rw [← Nat.card_congr eCC]
    have hlag : Nat.card ((mulTwoHom Λ₁).ker ⧸ M) * Nat.card M = Nat.card (mulTwoHom Λ₁).ker := by
      have h := AddSubgroup.index_mul_card M
      simpa [AddSubgroup.index] using h
    rw [hcard_M, card_mulTwo_ker Λ₁] at hlag
    omega
  exact ⟨hpart1, hpart2⟩

theorem main_proof :
    (∀ {Y₀ Y₁ : Type} [TopologicalSpace Y₀] [TopologicalSpace Y₁]
        [PathConnectedSpace Y₀] [LocallyPathConnectedSpace Y₀]
        [PathConnectedSpace Y₁] [LocallyPathConnectedSpace Y₁]
        (y₀ : Y₀) (_ : FundamentalGroup Y₀ y₀ ≃* GenusTwoGroup)
        (p : Y₁ → Y₀) (_ : IsCoveringMap p) (_ : ∀ y : Y₀, Nat.card (p ⁻¹' {y}) = 2)
        (σ : Y₁ ≃ₜ Y₁) (_ : ∀ P : Y₁, p (σ P) = p P) (_ : σ ≠ Homeomorph.refl Y₁)
        (Λ₁ : Submodule ℤ (Fin 3 → ℂ)) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
        (AJ : C(Y₁, ComplexTorus Λ₁)) (P₀ : Y₁) (hAJ₀ : AJ P₀ = 0)
        (_ : Function.Bijective (Abelianization.map (FundamentalGroup.mapOfEq AJ hAJ₀))),
      let f : Y₁ → ComplexTorus Λ₁ := fun P => AJ (σ P) - AJ P
      let g : ComplexTorus Λ₁ → ComplexTorus Λ₁ := fun z => z + z
      (∀ x₀ : FiberProd f g,
        IsCoveringMap (fun y : connectedComponent x₀ => y.1.1.1) ∧
        ∀ P : Y₁, Nat.card { y : connectedComponent x₀ // y.1.1.1 = P } = 4) ∧
      Nat.card (ConnectedComponents (FiberProd f g)) = 16) ∧
    Nat.card { H : Subgroup GenusTwoGroup // H.index = 2 } = 15 :=
  ⟨fun y₀ e₀ p hp hdeg σ hσ_cov hσ_ne Λ₁ _ _ AJ P₀ hAJ₀ hAJ_iso =>
    main_fiber_product y₀ e₀ p hp hdeg σ hσ_cov hσ_ne Λ₁ AJ P₀ hAJ₀ hAJ_iso,
   card_index_two_genusTwo⟩

end Mo355093Proof

theorem OMA.solution : type_of% @OMA.S_mo_355093.main :=
  Mo355093Proof.main_proof
