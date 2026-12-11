import OMAStatements.S_mo_272476
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Abel

open CategoryTheory Representation Representation.IntertwiningMap OMA.S_mo_272476

universe u

namespace Endotrivial

variable {k G : Type u} [Field k] [Group G] [Fintype G]
variable {A B C : Rep.{u} k G}

noncomputable def transfer (A B : Rep.{u} k G) :
    (A →ₗ[k] B) →ₗ[k] (A →ₗ[k] B) := (linHom A.ρ B.ρ).norm

lemma transfer_apply (f : A →ₗ[k] B) (x : A) :
    transfer A B f x = ∑ g : G, B.ρ g (f (A.ρ g⁻¹ x)) := by
  simp [transfer, Representation.norm]

lemma transfer_comp (p : B ⟶ C) (f : A →ₗ[k] B) :
    p.hom.toLinearMap.comp (transfer A B f) = transfer A C (p.hom.toLinearMap.comp f) := by
  ext x
  simp [transfer_apply, Rep.hom_comm_apply]

lemma comp_transfer (i : A ⟶ B) (f : B →ₗ[k] C) :
    (transfer B C f).comp i.hom.toLinearMap = transfer A C (f.comp i.hom.toLinearMap) := by
  ext x
  simp [transfer_apply, Rep.hom_comm_apply]

noncomputable def avg (f : A →ₗ[k] B) : A ⟶ B :=
  Rep.ofHom ⟨transfer A B f, fun g => by
    ext x
    have h := (linHom A.ρ B.ρ).self_norm_apply g f
    have h' := LinearMap.congr_fun h (A.ρ g x)
    change B.ρ g (transfer A B f (A.ρ g⁻¹ (A.ρ g x))) =
      transfer A B f (A.ρ g x) at h'
    have hcancel : A.ρ g⁻¹ (A.ρ g x) = x := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [hcancel] at h'
    exact h'.symm⟩

noncomputable def shift (A : Rep.{u} k G) : Representation k G (G → A) where
  toFun g := LinearMap.pi fun j => LinearMap.proj (g⁻¹ * j)
  map_one' := by ext f j; simp
  map_mul' g h := by ext f j; simp [mul_assoc, Module.End.mul_apply]

omit [Fintype G] in
lemma shift_apply (g j : G) (f : G → A) : shift A g f j = f (g⁻¹ * j) := rfl

noncomputable def cover (A : Rep.{u} k G) : Rep.of (shift A) ⟶ A :=
  Rep.ofHom ⟨∑ j : G, (A.ρ j).comp (LinearMap.proj j), fun g => by
    ext f
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, shift_apply, LinearMap.proj_apply,
      map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun j => by
      simp [← Module.End.mul_apply, ← map_mul]⟩

lemma cover_apply (f : G → A) : (cover A).hom f = ∑ j : G, A.ρ j (f j) := by
  simp [cover]

lemma projective_iff (A : Rep.{u} k G) :
    Projective A ↔ ∃ t : A →ₗ[k] A, transfer A A t = LinearMap.id := by
  classical
  constructor
  · intro hA
    have : Epi (cover A) := (Rep.epi_iff_surjective _).2 fun x => by
      refine ⟨fun j => if j = 1 then x else 0, ?_⟩
      change (cover A).hom (fun j => if j = 1 then x else 0) = x
      rw [cover_apply]
      simp_rw [apply_ite, map_zero]
      simp
    let s := Projective.factorThru (𝟙 A) (cover A)
    refine ⟨(LinearMap.proj (1 : G)).comp s.hom.toLinearMap, ?_⟩
    ext x
    have h := congrArg (fun f : A ⟶ A => f.hom x)
      (Projective.factorThru_comp (𝟙 A) (cover A))
    change (cover A).hom (s.hom x) = x at h
    rw [transfer_apply]
    simp only [LinearMap.comp_apply, LinearMap.proj_apply]
    rw [cover_apply] at h
    refine (Finset.sum_congr rfl fun g _ => ?_).trans h
    congr 1
    have hg := congrArg (fun v : G → A => v 1) (Rep.hom_comm_apply s g⁻¹ x)
    simpa [shift_apply] using hg
  · rintro ⟨t, ht⟩
    constructor
    intro E X f e he
    have hsur := (Rep.epi_iff_surjective e).1 he
    obtain ⟨s, hs⟩ := e.hom.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsur)
    refine ⟨avg (s.comp (f.hom.toLinearMap.comp t)), ?_⟩
    ext x
    change (e.hom.toLinearMap.comp (transfer A E (s.comp (f.hom.toLinearMap.comp t)))) x = f.hom x
    rw [transfer_comp, ← LinearMap.comp_assoc, hs, LinearMap.id_comp, ← transfer_comp, ht]
    rfl

lemma fixed_transfer (hB : Projective B) (x : B) (hx : ∀ g : G, B.ρ g x = x) :
    ∃ y : B, B.ρ.norm y = x := by
  obtain ⟨t, ht⟩ := (projective_iff B).1 hB
  refine ⟨t x, ?_⟩
  have h := LinearMap.congr_fun ht x
  simpa [transfer_apply, hx, Representation.norm] using h

def ScalarModulo (A : Rep.{u} k G) : Prop :=
  ∀ f : A ⟶ A, ∃ (c : k) (t : A →ₗ[k] A),
    f.hom.toLinearMap = c • LinearMap.id + transfer A A t

lemma scalar_retract (i : A ⟶ B) (p : B ⟶ A) (hi : i ≫ p = 𝟙 A)
    (hB : ScalarModulo B) : ScalarModulo A := by
  intro f
  obtain ⟨c, t, ht⟩ := hB (p ≫ f ≫ i)
  refine ⟨c, p.hom.toLinearMap.comp (t.comp i.hom.toLinearMap), ?_⟩
  have h := congrArg (fun T : B →ₗ[k] B => p.hom.toLinearMap.comp (T.comp i.hom.toLinearMap)) ht
  have hs (x : A) : p.hom (i.hom x) = x := by
    simpa using congrArg (fun a : A ⟶ A => a.hom x) hi
  rw [LinearMap.add_comp, LinearMap.smul_comp, LinearMap.id_comp, comp_transfer,
    LinearMap.comp_add, LinearMap.comp_smul, transfer_comp] at h
  ext x
  simpa [hs] using LinearMap.congr_fun h x

omit [Fintype G] in
lemma fixed_end (f : A ⟶ A) (g : G) :
    linHom A.ρ A.ρ g f.hom.toLinearMap = f.hom.toLinearMap := by
  ext x
  simp [← Rep.hom_comm_apply, ← Module.End.mul_apply, ← map_mul, Module.End.one_apply]

lemma scalar_of_split (M Q : Rep.{u} k G) (hQ : Projective Q)
    (hchar : (Fintype.card G : k) = 0)
    (e : Rep.of (linHom M.ρ M.ρ) ≅ sumRep (Rep.trivial k G k) Q) :
    ScalarModulo M ∧ ¬ Projective M := by
  let N := Rep.of (linHom M.ρ M.ρ)
  let T : Rep.{u} k G := Rep.trivial k G k
  let pr : N ⟶ T := e.hom ≫ Rep.ofHom (fst k T.ρ Q.ρ)
  have hz (t : N) : pr.hom (transfer M M t) = 0 := by
    change pr.hom (N.ρ.norm t) = 0
    simp only [Representation.norm, LinearMap.sum_apply, map_sum, Rep.hom_comm_apply]
    change (∑ _g : G, pr.hom t) = 0
    simp [nsmul_eq_mul, hchar]
  have hl (f : M ⟶ M) :
      ∃ t : M →ₗ[k] M, f.hom.toLinearMap =
        (pr.hom f.hom.toLinearMap) • e.inv.hom (1, 0) + transfer M M t := by
    let b := (e.hom.hom f.hom.toLinearMap).2
    have hb (g : G) : Q.ρ g b = b := by
      have hh := Rep.hom_comm_apply e.hom g f.hom.toLinearMap
      change e.hom.hom (linHom M.ρ M.ρ g f.hom.toLinearMap) = (T.ρ.prod Q.ρ) g _ at hh
      rw [fixed_end] at hh
      exact (congrArg Prod.snd hh).symm
    obtain ⟨y, hy⟩ := fixed_transfer hQ b hb
    refine ⟨e.inv.hom (0, y), ?_⟩
    have hn : transfer M M (e.inv.hom (0, y)) = e.inv.hom (0, b) := by
      change N.ρ.norm (e.inv.hom (0, y)) = _
      simp only [Representation.norm, LinearMap.sum_apply]
      have hsum : (∑ g : G, (T.ρ.prod Q.ρ) g (0, y)) = (0, b) := by
        change (∑ g : G, (T.ρ g 0, Q.ρ g y)) = (0, b)
        apply Prod.ext
        · change (LinearMap.fst k T Q) (∑ g : G, (T.ρ g 0, Q.ρ g y)) = 0
          rw [map_sum]
          simp
        · change (LinearMap.snd k T Q) (∑ g : G, (T.ρ g 0, Q.ρ g y)) = b
          rw [map_sum]
          simpa only [LinearMap.snd_apply, Representation.norm, LinearMap.sum_apply] using hy
      calc
        _ = ∑ g : G, e.inv.hom ((T.ρ.prod Q.ρ) g (0, y)) := by
          exact Finset.sum_congr rfl fun g _ => (Rep.hom_comm_apply e.inv g (0, y)).symm
        _ = _ := by rw [← map_sum, hsum]
    have hsplit : (pr.hom f.hom.toLinearMap, b) = e.hom.hom f.hom.toLinearMap := rfl
    rw [hn]
    calc
      _ = e.inv.hom (pr.hom f.hom.toLinearMap, b) :=
        (congrArg e.inv.hom hsplit).trans (Rep.inv_hom_apply _ _ e f.hom.toLinearMap) |>.symm
      _ = _ := by
        have hprod : (pr.hom f.hom.toLinearMap, b) =
            (pr.hom f.hom.toLinearMap : k) • ((1, 0) : T × Q) + (0, b) := by
          simp
        simpa only [map_add, map_smul] using congrArg e.inv.hom hprod
  have hnp : ¬ Projective M := by
    intro hM
    obtain ⟨s, hs⟩ := (projective_iff M).1 hM
    let v : N := e.inv.hom (1, 0)
    have hv (g : G) : N.ρ g v = v := by
      have hfix : (T.ρ.prod Q.ρ) g (1, 0) = (1, 0) := Prod.ext rfl (map_zero (Q.ρ g))
      have heq := (Rep.hom_comm_apply e.inv g (1, 0)).symm
      change N.ρ g v = e.inv.hom ((T.ρ.prod Q.ρ) g (1, 0)) at heq
      simpa only [hfix] using heq
    let f : M ⟶ M := Rep.ofHom ⟨v, fun g => by
      ext x
      have h := LinearMap.congr_fun (hv g) (M.ρ g x)
      change M.ρ g (v (M.ρ g⁻¹ (M.ρ g x))) = v (M.ρ g x) at h
      have hcancel : M.ρ g⁻¹ (M.ρ g x) = x := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl
      rw [hcancel] at h
      exact h.symm⟩
    have he : transfer M M (f.hom.toLinearMap.comp s) = v := by
      rw [← transfer_comp, hs, LinearMap.comp_id]
      rfl
    have hh := hz (f.hom.toLinearMap.comp s)
    rw [he] at hh
    have hv' : pr.hom v = 1 := by
      change (e.hom.hom (e.inv.hom (1, 0))).1 = 1
      exact congrArg Prod.fst (Rep.hom_inv_apply _ _ e (1, 0))
    exact one_ne_zero (hv'.symm.trans hh)
  refine ⟨?_, hnp⟩
  intro f
  obtain ⟨s, hs⟩ := hl (𝟙 M)
  obtain ⟨t, ht⟩ := hl f
  let a := pr.hom (𝟙 M : M ⟶ M).hom.toLinearMap
  have ha : a ≠ 0 := by
    intro h
    apply hnp
    apply (projective_iff M).2
    refine ⟨s, ?_⟩
    change LinearMap.id = a • e.inv.hom (1, 0) + transfer M M s at hs
    simpa [h] using hs.symm
  let c := (pr.hom f.hom.toLinearMap) / a
  refine ⟨c, t - c • s, ?_⟩
  have hca : c * a = pr.hom f.hom.toLinearMap := div_mul_cancel₀ _ ha
  change LinearMap.id = a • e.inv.hom (1, 0) + transfer M M s at hs
  calc
    _ = _ := ht
    _ = _ := by
      rw [map_sub, map_smul, hs, smul_add, smul_smul, hca]
      abel

noncomputable abbrev incl₁ (A B : Rep.{u} k G) : A ⟶ sumRep A B :=
  Rep.ofHom (inl k A.ρ B.ρ)

noncomputable abbrev incl₂ (A B : Rep.{u} k G) : B ⟶ sumRep A B :=
  Rep.ofHom (inr k A.ρ B.ρ)

noncomputable abbrev proj₁ (A B : Rep.{u} k G) : sumRep A B ⟶ A :=
  Rep.ofHom (fst k A.ρ B.ρ)

noncomputable abbrev proj₂ (A B : Rep.{u} k G) : sumRep A B ⟶ B :=
  Rep.ofHom (snd k A.ρ B.ρ)

lemma projective_sum (hA : Projective A) (hB : Projective B) :
    Projective (sumRep A B) := by
  obtain ⟨s, hs⟩ := (projective_iff A).1 hA
  obtain ⟨t, ht⟩ := (projective_iff B).1 hB
  apply (projective_iff _).2
  refine ⟨s.prodMap t, ?_⟩
  apply LinearMap.ext
  intro x
  rw [transfer_apply]
  change (∑ g : G, (A.ρ g (s (A.ρ g⁻¹ x.1)), B.ρ g (t (B.ρ g⁻¹ x.2)))) = x
  apply Prod.ext
  · change (LinearMap.fst k A B) (∑ g : G, _) = x.1
    rw [map_sum]
    simpa [transfer_apply] using LinearMap.congr_fun hs x.1
  · change (LinearMap.snd k A B) (∑ g : G, _) = x.2
    rw [map_sum]
    simpa [transfer_apply] using LinearMap.congr_fun ht x.2

lemma one_projective (h : ScalarModulo (sumRep A B)) : Projective A ∨ Projective B := by
  obtain ⟨c, t, ht⟩ := h (proj₁ A B ≫ incl₁ A B)
  have calcBlock {X : Rep.{u} k G} (i : X ⟶ sumRep A B) (p : sumRep A B ⟶ X)
      (hr : i ≫ p = 𝟙 X) (b : k)
      (hf : p.hom.toLinearMap.comp
        ((proj₁ A B ≫ incl₁ A B).hom.toLinearMap.comp i.hom.toLinearMap)
          = b • LinearMap.id) (hn : b - c ≠ 0) : Projective X := by
    have hh := congrArg (fun T : (sumRep A B →ₗ[k] sumRep A B) =>
      p.hom.toLinearMap.comp (T.comp i.hom.toLinearMap)) ht
    rw [LinearMap.add_comp, LinearMap.smul_comp, LinearMap.id_comp, comp_transfer,
      LinearMap.comp_add, LinearMap.comp_smul, transfer_comp, hf] at hh
    have hpi : p.hom.toLinearMap.comp i.hom.toLinearMap = LinearMap.id :=
      congrArg (fun f : X ⟶ X => f.hom.toLinearMap) hr
    rw [hpi, add_comm (c • LinearMap.id)] at hh
    have hh' := congrArg (fun T : X →ₗ[k] X => T - c • LinearMap.id) hh
    simp only [add_sub_cancel_right, ← sub_smul] at hh'
    apply (projective_iff _).2
    refine ⟨(b - c)⁻¹ • p.hom.toLinearMap.comp (t.comp i.hom.toLinearMap), ?_⟩
    rw [map_smul, ← hh', smul_smul, inv_mul_cancel₀ hn, one_smul]
  by_cases hc : c = 0
  · left
    exact calcBlock (incl₁ A B) (proj₁ A B) (by ext; rfl) 1 (LinearMap.ext fun x => by simp; rfl) (by simp [hc])
  · right
    exact calcBlock (incl₂ A B) (proj₂ A B) (by ext; rfl) 0 (LinearMap.ext fun x => by simp; rfl) (by simp [hc])

noncomputable def swapSum (A B : Rep.{u} k G) : sumRep A B ≅ sumRep B A :=
  Rep.mkIso (Representation.Equiv.mk (LinearEquiv.prodComm k A B)
    (fun _ => LinearMap.ext fun _ => rfl))

noncomputable def mergeSum (e : A ≅ sumRep B C) (D : Rep.{u} k G) :
    sumRep A D ≅ sumRep B (sumRep C D) := by
  let l := ((equivOfIso e).toLinearEquiv.prodCongr (LinearEquiv.refl k D)).trans
    (LinearEquiv.prodAssoc k B C D)
  exact Rep.mkIso (Representation.Equiv.mk l (fun g => LinearMap.ext fun x => by
    have h := Rep.hom_comm_apply e.hom g x.1
    change ((e.hom.hom (A.ρ g x.1)).1, (e.hom.hom (A.ρ g x.1)).2, D.ρ g x.2) =
      (B.ρ g (e.hom.hom x.1).1, C.ρ g (e.hom.hom x.1).2, D.ρ g x.2)
    exact Prod.ext (congrArg (fun y : B × C => y.1) h)
      (Prod.ext (congrArg (fun y : B × C => y.2) h) rfl)))

lemma split_off (A : Rep.{u} k G) [FiniteDimensional k A]
    (hnt : Nontrivial A) (hs : ScalarModulo A) :
    ∃ U P : Rep.{u} k G, Indecomp U ∧ Projective P ∧ Nonempty (A ≅ sumRep U P) := by
  classical
  induction heq : Module.finrank k A using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hd : Indecomp A
    · let Z : Rep.{u} k G := Rep.trivial k G PUnit
      refine ⟨A, Z, hd, (projective_iff Z).2 ⟨0, Subsingleton.elim _ _⟩, ?_⟩
      let l : A ≃ₗ[k] A × Z :=
        (LinearEquiv.uniqueProd (R := k) (M := A) (M₂ := Z)).symm.trans
          (LinearEquiv.prodComm k Z A)
      exact ⟨Rep.mkIso (Representation.Equiv.mk l (fun _ => LinearMap.ext fun _ => rfl))⟩
    · have hx : ∃ B : Rep.{u} k G, Nontrivial B ∧ ∃ C : Rep.{u} k G,
          Nonempty (A ≅ sumRep B C) ∧ Nontrivial C := by
        simpa [Indecomp, hnt, not_subsingleton_iff_nontrivial] using hd
      obtain ⟨B, hB, C, ⟨e⟩, hC⟩ := hx
      have he : ScalarModulo (sumRep B C) := scalar_retract e.inv e.hom e.inv_hom_id hs
      obtain ⟨B, C, ⟨e⟩, hB, hC, hp⟩ :
          ∃ B C : Rep.{u} k G, Nonempty (A ≅ sumRep B C) ∧
            Nontrivial B ∧ Nontrivial C ∧ Projective C := by
        rcases one_projective he with h | h
        · exact ⟨C, B, ⟨e ≪≫ swapSum B C⟩, hC, hB, h⟩
        · exact ⟨B, C, ⟨e⟩, hB, hC, h⟩
      let l := (equivOfIso e).toLinearEquiv
      have : FiniteDimensional k (B × C) := FiniteDimensional.of_injective l.symm.toLinearMap l.symm.injective
      have : FiniteDimensional k B := FiniteDimensional.of_injective (LinearMap.inl k B C) LinearMap.inl_injective
      have : FiniteDimensional k C := FiniteDimensional.of_injective (LinearMap.inr k B C) LinearMap.inr_injective
      have hlt : Module.finrank k B < n := by
        rw [← heq, l.finrank_eq]
        change _ < Module.finrank k (B × C)
        rw [Module.finrank_prod]
        exact Nat.lt_add_of_pos_right (Module.finrank_pos (R := k) (M := C))
      have hsb := scalar_retract (incl₁ B C ≫ e.inv) (e.hom ≫ proj₁ B C) (by
        rw [← Category.assoc, Category.assoc (incl₁ B C), e.inv_hom_id, Category.comp_id]
        ext
        rfl) hs
      obtain ⟨U, P, hu, hpp, ⟨d⟩⟩ := ih _ hlt B hB hsb rfl
      exact ⟨U, sumRep P C, hu, projective_sum hpp hp, ⟨e ≪≫ mergeSum d C⟩⟩

lemma projective_of_card_ne_zero (A : Rep.{u} k G) (hc : (Fintype.card G : k) ≠ 0) :
    Projective A := by
  apply (projective_iff A).2
  refine ⟨(Fintype.card G : k)⁻¹ • LinearMap.id, ?_⟩
  have he : transfer A A LinearMap.id = (Fintype.card G : k) • LinearMap.id := by
    ext x
    simp only [transfer_apply, ← Module.End.mul_apply]
    simp [Nat.cast_smul_eq_nsmul]
  rw [map_smul, he, smul_smul, inv_mul_cancel₀ hc, one_smul]

-- Fitting's decomposition makes every endomorphism of an indecomposable
-- finite-dimensional representation either injective or nilpotent.
omit [Fintype G] in
lemma injective_or_nilpotent [FiniteDimensional k A] (hA : Indecomp A) (f : End A) :
    Function.Injective f.hom ∨ IsNilpotent f := by
  let R : End A →+* Module.End k A :=
    { toFun := fun x => x.hom.toLinearMap
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  obtain ⟨n, hn, hnpos⟩ :=
    ((LinearMap.eventually_isCompl_ker_pow_range_pow (R f)).and
      (Filter.eventually_gt_atTop (0 : ℕ))).exists
  let x := (f ^ n).hom
  let K := x.ker
  let I := x.range
  have hc : IsCompl K.toSubmodule I.toSubmodule := by
    change IsCompl x.toLinearMap.ker x.toLinearMap.range
    change IsCompl (R (f ^ n)).ker (R (f ^ n)).range
    simpa only [map_pow] using hn
  let l := K.toSubmodule.prodEquivOfIsCompl I.toSubmodule hc
  let d : sumRep (Rep.of K.toRepresentation) (Rep.of I.toRepresentation) ≅ A :=
    Rep.mkIso (Representation.Equiv.mk l (fun g => LinearMap.ext fun y => by
      change A.ρ g y.1.val + A.ρ g y.2.val = A.ρ g (y.1.val + y.2.val)
      exact (map_add _ _ _).symm))
  rcases hA.2 _ _ ⟨d.symm⟩ with hK | hI
  · left
    have hx : Function.Injective x.toLinearMap := by
      apply LinearMap.ker_eq_bot.mp
      apply (Submodule.eq_bot_iff _).mpr
      intro y hy
      exact congrArg Subtype.val (hK.elim ⟨y, hy⟩ 0)
    rw [show x.toLinearMap = R (f ^ n) from rfl, map_pow] at hx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
    rw [pow_succ] at hx
    exact fun _ _ hy => hx (congrArg (R f ^ m) hy)
  · right
    refine ⟨n, ?_⟩
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro y
    exact congrArg Subtype.val (hI.elim ⟨x y, LinearMap.mem_range_self _ y⟩ 0)

omit [Fintype G] in
lemma projection_sum (A B : Rep.{u} k G) :
    proj₁ A B ≫ incl₁ A B + proj₂ A B ≫ incl₂ A B = 𝟙 (sumRep A B) := by
  apply Rep.hom_ext
  exact coprod_inl_inr

omit [Fintype G] in
lemma injective_between_cores {U P V Q : Rep.{u} k G} [FiniteDimensional k U]
    (hU : Indecomp U) (hn : ¬ Projective U) (hQ : Projective Q)
    (d : sumRep U P ≅ sumRep V Q) :
    Function.Injective (incl₁ U P ≫ d.hom ≫ proj₁ V Q).hom := by
  let i := incl₁ U P ≫ d.hom
  let p := d.inv ≫ proj₁ U P
  let f : U ⟶ U := i ≫ proj₁ V Q ≫ incl₁ V Q ≫ p
  let a := i ≫ proj₂ V Q
  let b := incl₂ V Q ≫ p
  have hsum : (f : U ⟶ U) + a ≫ b = 𝟙 U := by
    change (i ≫ proj₁ V Q ≫ incl₁ V Q ≫ p) + (i ≫ proj₂ V Q) ≫ incl₂ V Q ≫ p = _
    simp only [Category.assoc]
    rw [← Preadditive.comp_add, ← Category.assoc (proj₁ V Q),
      ← Category.assoc (proj₂ V Q), ← Preadditive.add_comp, projection_sum, Category.id_comp]
    change (incl₁ U P ≫ d.hom) ≫ d.inv ≫ proj₁ U P = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact Rep.hom_ext fst_comp_inl
  let fEnd : End U := f
  rcases injective_or_nilpotent hU fEnd with hinj | hnil
  · intro x y he
    apply hinj
    change (incl₁ V Q ≫ p).hom ((i ≫ proj₁ V Q).hom x) =
      (incl₁ V Q ≫ p).hom ((i ≫ proj₁ V Q).hom y)
    exact congrArg (incl₁ V Q ≫ p).hom he
  · have hfb : 1 - fEnd = (a ≫ b : End U) := by
      change (𝟙 U : U ⟶ U) - (f : U ⟶ U) = _
      rw [← hsum, add_sub_cancel_left]
    obtain ⟨v, hv⟩ := hnil.isUnit_one_sub
    let r : Q ⟶ U := b ≫ (↑v⁻¹ : End U)
    have hr : a ≫ r = 𝟙 U := by
      change a ≫ b ≫ (↑v⁻¹ : End U) = _
      rw [← Category.assoc, ← hfb, ← hv]
      exact v.inv_val
    exact False.elim (hn ((show Retract U Q from ⟨a, r, hr⟩).projective))

omit [Fintype G] in
lemma cores_iso {M U P V Q : Rep.{u} k G} [FiniteDimensional k M]
    (hU : Indecomp U) (hV : Indecomp V) (hnU : ¬ Projective U) (hnV : ¬ Projective V)
    (hP : Projective P) (hQ : Projective Q)
    (s : M ≅ sumRep U P) (t : M ≅ sumRep V Q) : Nonempty (U ≅ V) := by
  let d := s.symm ≪≫ t
  let f := incl₁ U P ≫ d.hom ≫ proj₁ V Q
  let g := incl₁ V Q ≫ d.inv ≫ proj₁ U P
  let i := (incl₁ U P ≫ s.inv).hom.toLinearMap
  let j := (incl₁ V Q ≫ t.inv).hom.toLinearMap
  have hi : Function.Injective i :=
    (equivOfIso s.symm).toLinearEquiv.injective.comp fun _ _ h => congrArg Prod.fst h
  have hj : Function.Injective j :=
    (equivOfIso t.symm).toLinearEquiv.injective.comp fun _ _ h => congrArg Prod.fst h
  have : FiniteDimensional k U := FiniteDimensional.of_injective i hi
  have : FiniteDimensional k V := FiniteDimensional.of_injective j hj
  have hf : Function.Injective f.hom := injective_between_cores hU hnU hQ d
  have hg : Function.Injective g.hom := injective_between_cores hV hnV hP d.symm
  have hdim : Module.finrank k U = Module.finrank k V :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hf)
      (LinearMap.finrank_le_finrank_of_injective hg)
  have hbij : Function.Bijective f.hom :=
    ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hf⟩
  exact ⟨Rep.mkIso (f.hom.ofBijective hbij)⟩

end Endotrivial

theorem OMA.solution : type_of% @OMA.S_mo_272476.main := by
  intro k G _ _ _ M _ Q hQ hendo
  obtain ⟨e⟩ := hendo
  let dualEnd : dualTensorRep M ≅ Rep.of (linHom M.ρ M.ρ) :=
    Rep.mkIso (Representation.Equiv.dualTensorHom M.ρ M.ρ)
  let d := dualEnd.symm ≪≫ e
  have hnt : Nontrivial M := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.mp h
    let x : Rep.of (linHom M.ρ M.ρ) := d.inv.hom (1, 0)
    let y : Rep.of (linHom M.ρ M.ρ) := d.inv.hom (0, 0)
    have hxy : x = y := LinearMap.ext fun _ => Subsingleton.elim _ _
    have hxy' : ((1, 0) : k × Q) = (0, 0) :=
      (Rep.hom_inv_apply _ _ d (1, 0)).symm.trans
        ((congrArg d.hom.hom hxy).trans (Rep.hom_inv_apply _ _ d (0, 0)))
    exact one_ne_zero (congrArg (fun a : k × Q => a.1) hxy')
  by_cases hchar : (Fintype.card G : k) = 0
  · obtain ⟨hs, hn⟩ := Endotrivial.scalar_of_split M Q hQ hchar d
    obtain ⟨U, P, hu, hp, ⟨s⟩⟩ := Endotrivial.split_off M hnt hs
    have hnU : ¬ Projective U :=
      fun hU => hn (Projective.of_iso s.symm (Endotrivial.projective_sum hU hp))
    refine ⟨U, P, hu, hp, ⟨s⟩, iff_of_true hnU hchar, ?_⟩
    rintro _ V R hv hr ⟨d⟩
    have hnV : ¬ Projective V :=
      fun hV => hn (Projective.of_iso d.symm (Endotrivial.projective_sum hV hr))
    exact Endotrivial.cores_iso hu hv hnU hnV hp hr s d
  · have hs : Endotrivial.ScalarModulo M := by
      intro f
      obtain ⟨t, ht⟩ := (Endotrivial.projective_iff M).1 (Endotrivial.projective_of_card_ne_zero M hchar)
      refine ⟨0, f.hom.toLinearMap.comp t, ?_⟩
      rw [zero_smul, zero_add, ← Endotrivial.transfer_comp, ht, LinearMap.comp_id]
    obtain ⟨U, P, hu, hp, s⟩ := Endotrivial.split_off M hnt hs
    exact ⟨U, P, hu, hp, s, iff_of_false
      (not_not_intro (Endotrivial.projective_of_card_ne_zero U hchar)) hchar,
      fun h => False.elim (hchar h)⟩
