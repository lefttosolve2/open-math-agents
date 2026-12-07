import OMAStatements.S_mo_328301
import Mathlib.Algebra.Ring.Rat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

-- Disproof of MathOverflow 328301:
-- Over K = ℚ, let C₁ = C₂ be the 3-dimensional strictly non-cocommutative positively graded
-- non-counital coassociative coalgebra with basis {e₀, e₁, e₂}, Δ(e₀) = Δ(e₁) = 0,
-- Δ(e₂) = e₀ ⊗ e₁, homogeneous degrees deg(e₀) = deg(e₁) = 1 and deg(e₂) = 2, and admissible
-- coalgebra filtration F₀ = 0, F₁ = span{e₀, e₁}, F_k = Cᵢ for k ≥ 2. Then Gr(Cᵢ) ≅ Cᵢ, and the
-- graded product P = Gr(C₁) ⊓ Gr(C₂) is a well-defined positively graded non-counital
-- coassociative ℚ-coalgebra with P₅ ≠ 0 (containing the nonzero length-5 alternating tensor
-- e₀ ⊗ e₀ ⊗ e₀ ⊗ e₀ ⊗ e₀). By contrast, F_k(C₁ ⊓ C₂) = ∑_{p+q=k} (F_p C₁ ⊓ F_q C₂) already
-- equals the whole space C₁ ⊓ C₂ for k = 4 and k = 5 (since F₂ C₁ = C₁ and F₂ C₂ = C₂), so
-- Gr₅(C₁ ⊓ C₂) = F₅ / F₄ = 0, ruling out any graded isomorphism Gr(C₁ ⊓ C₂) ≅ Gr(C₁) ⊓ Gr(C₂).

namespace Mo328301Disproof

open scoped DirectSum TensorProduct
open OMA.S_mo_328301

section GeneralGradedAltProd

variable {K : Type} [Field K]

private lemma lTensor_rTensor_apply {A B C D : Type}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    (f : A →ₗ[K] C) (g : B →ₗ[K] D) (t : A ⊗[K] B) :
    g.lTensor C (f.rTensor B t) = TensorProduct.map f g t := by
  refine TensorProduct.induction_on t (by simp) (fun _ _ => rfl) fun _ _ hs ht => ?_
  simp only [map_add, hs, ht]

private lemma mem_finset_sum_of_mem {R M ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [DecidableEq ι] {s : Finset ι} {S : ι → Submodule R M} {i : ι} (hi : i ∈ s)
    {x : M} (hx : x ∈ S i) : x ∈ ∑ j ∈ s, S j := by
  rw [← Finset.add_sum_erase s S hi]
  exact Submodule.mem_sup_left hx

private lemma mem_sum_submodule {M ι : Type*} [AddCommGroup M] [Module K M] [DecidableEq ι]
    {s : Finset ι} {S : ι → Submodule K M} {x : M} (hx : x ∈ ∑ i ∈ s, S i) :
    ∃ f : ι → M, (∀ i ∈ s, f i ∈ S i) ∧ ∑ i ∈ s, f i = x := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
      rw [Finset.sum_empty] at hx
      change x = 0 at hx
      exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _), by simp [hx]⟩
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Submodule.add_eq_sup, Submodule.mem_sup] at hx
      rcases hx with ⟨y, hy, z, hz, rfl⟩
      rcases ih hz with ⟨g, hg, rfl⟩
      refine ⟨Function.update g a y, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · simpa using hy
        · simpa [show i ≠ a from fun h => ha (h ▸ his)] using hg i his
      · rw [Finset.sum_insert ha, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i hi =>
          Function.update_of_ne (fun h : i = a => ha (by rwa [← h])) y g

private lemma antidiag_zero : Finset.antidiagonal (0 : ℕ) = {(0, 0)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma prependFirst_inj_true {V₁ V₂ : Type}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (x : V₁) (m : ℕ) (w : (altSummand K V₁ V₂ true m).Carrier) :
    prependFirst K V₁ V₂ x (altInj K V₁ V₂ true m w) =
      altInj K V₁ V₂ false (m + 1) (x ⊗ₜ[K] w) := by
  simp only [prependFirst, altInj, LinearMap.flip_apply, DirectSum.toModule_lof]; rfl

private lemma prependFirst_inj_false {V₁ V₂ : Type}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (x : V₁) (m : ℕ) (w : (altSummand K V₁ V₂ false m).Carrier) :
    prependFirst K V₁ V₂ x (altInj K V₁ V₂ false m w) = 0 := by
  simp only [prependFirst, altInj, LinearMap.flip_apply, DirectSum.toModule_lof]; rfl

private lemma prependSecond_inj_false {V₁ V₂ : Type}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (y : V₂) (m : ℕ) (w : (altSummand K V₁ V₂ false m).Carrier) :
    prependSecond K V₁ V₂ y (altInj K V₁ V₂ false m w) =
      altInj K V₁ V₂ true (m + 1) (y ⊗ₜ[K] w) := by
  simp only [prependSecond, altInj, LinearMap.flip_apply, DirectSum.toModule_lof]; rfl

private lemma prependSecond_inj_true {V₁ V₂ : Type}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (y : V₂) (m : ℕ) (w : (altSummand K V₁ V₂ true m).Carrier) :
    prependSecond K V₁ V₂ y (altInj K V₁ V₂ true m w) = 0 := by
  simp only [prependSecond, altInj, LinearMap.flip_apply, DirectSum.toModule_lof]; rfl

private lemma altProdComul_inj (C₁ C₂ : NonCounitalCoalg K) (b : Bool) (m : ℕ)
    (z : (altSummand K C₁.Carrier C₂.Carrier b m).Carrier) :
    altProdComul C₁ C₂ (altInj K C₁.Carrier C₂.Carrier b m z) =
      altSummandComul C₁ C₂ b m z := by
  simp [altProdComul, altInj]

private lemma altSummandComul_false_succ (C₁ C₂ : NonCounitalCoalg K) (m : ℕ)
    (x : C₁.Carrier) (w : (altSummand K C₁.Carrier C₂.Carrier true m).Carrier) :
    altSummandComul C₁ C₂ false (m + 1) (x ⊗ₜ[K] w) =
      altInj K C₁.Carrier C₂.Carrier false 0 x ⊗ₜ[K]
        altInj K C₁.Carrier C₂.Carrier true m w +
      TensorProduct.map (altInj K C₁.Carrier C₂.Carrier false 0)
        ((prependFirst K C₁.Carrier C₂.Carrier).flip
          (altInj K C₁.Carrier C₂.Carrier true m w))
        (C₁.comul x) +
      (prependFirst K C₁.Carrier C₂.Carrier x).rTensor
        (AltProdSpace K C₁.Carrier C₂.Carrier) (altSummandComul C₁ C₂ true m w) := by
  let P := AltProdSpace K C₁.Carrier C₂.Carrier
  let ι₁ : C₁.Carrier →ₗ[K] P := altInj K C₁.Carrier C₂.Carrier false 0
  let fw : C₁.Carrier →ₗ[K] P :=
    (prependFirst K C₁.Carrier C₂.Carrier).flip (altInj K C₁.Carrier C₂.Carrier true m w)
  have hmid : fw.lTensor P (ι₁.rTensor C₁.Carrier (C₁.comul x)) =
      TensorProduct.map ι₁ fw (C₁.comul x) :=
    lTensor_rTensor_apply ι₁ fw (C₁.comul x)
  exact congrArg (fun t =>
    (ι₁ x ⊗ₜ[K] altInj K C₁.Carrier C₂.Carrier true m w + t) +
      (prependFirst K C₁.Carrier C₂.Carrier x).rTensor P (altSummandComul C₁ C₂ true m w)) hmid

private lemma altSummandComul_true_succ (C₁ C₂ : NonCounitalCoalg K) (m : ℕ)
    (y : C₂.Carrier) (w : (altSummand K C₁.Carrier C₂.Carrier false m).Carrier) :
    altSummandComul C₁ C₂ true (m + 1) (y ⊗ₜ[K] w) =
      altInj K C₁.Carrier C₂.Carrier true 0 y ⊗ₜ[K]
        altInj K C₁.Carrier C₂.Carrier false m w +
      TensorProduct.map (altInj K C₁.Carrier C₂.Carrier true 0)
        ((prependSecond K C₁.Carrier C₂.Carrier).flip
          (altInj K C₁.Carrier C₂.Carrier false m w))
        (C₂.comul y) +
      (prependSecond K C₁.Carrier C₂.Carrier y).rTensor
        (AltProdSpace K C₁.Carrier C₂.Carrier) (altSummandComul C₁ C₂ false m w) := by
  let P := AltProdSpace K C₁.Carrier C₂.Carrier
  let ι₂ : C₂.Carrier →ₗ[K] P := altInj K C₁.Carrier C₂.Carrier true 0
  let fw : C₂.Carrier →ₗ[K] P :=
    (prependSecond K C₁.Carrier C₂.Carrier).flip (altInj K C₁.Carrier C₂.Carrier false m w)
  have hmid : fw.lTensor P (ι₂.rTensor C₂.Carrier (C₂.comul y)) =
      TensorProduct.map ι₂ fw (C₂.comul y) :=
    lTensor_rTensor_apply ι₂ fw (C₂.comul y)
  exact congrArg (fun t =>
    (ι₂ y ⊗ₜ[K] altInj K C₁.Carrier C₂.Carrier false m w + t) +
      (prependSecond K C₁.Carrier C₂.Carrier y).rTensor P (altSummandComul C₁ C₂ false m w)) hmid

private noncomputable def startsWithSub (C₁ C₂ : NonCounitalCoalg K) (b : Bool) :
    Submodule K (AltProdSpace K C₁.Carrier C₂.Carrier) :=
  ⨆ j : ℕ, LinearMap.range (altInj K C₁.Carrier C₂.Carrier b j)

private lemma comul_prependFirst (C₁ C₂ : NonCounitalCoalg K) (x : C₁.Carrier)
    {u : AltProdSpace K C₁.Carrier C₂.Carrier} (hu : u ∈ startsWithSub C₁ C₂ true) :
    altProdComul C₁ C₂ (prependFirst K C₁.Carrier C₂.Carrier x u) =
      altInj K C₁.Carrier C₂.Carrier false 0 x ⊗ₜ[K] u +
      TensorProduct.map (altInj K C₁.Carrier C₂.Carrier false 0)
        ((prependFirst K C₁.Carrier C₂.Carrier).flip u) (C₁.comul x) +
      (prependFirst K C₁.Carrier C₂.Carrier x).rTensor
        (AltProdSpace K C₁.Carrier C₂.Carrier) (altProdComul C₁ C₂ u) := by
  let P := AltProdSpace K C₁.Carrier C₂.Carrier
  let ι₁ : C₁.Carrier →ₗ[K] P := altInj K C₁.Carrier C₂.Carrier false 0
  let pr := prependFirst K C₁.Carrier C₂.Carrier
  let lhs : P →ₗ[K] P ⊗[K] P := (altProdComul C₁ C₂).comp (pr x)
  let rhs1 : P →ₗ[K] P ⊗[K] P := TensorProduct.mk K P P (ι₁ x)
  let rhs2 : P →ₗ[K] P ⊗[K] P :=
    ((LinearMap.lTensorHom (R := K) P).comp pr.flip).flip (ι₁.rTensor C₁.Carrier (C₁.comul x))
  let rhs3 : P →ₗ[K] P ⊗[K] P := ((pr x).rTensor P).comp (altProdComul C₁ C₂)
  have hEq : lhs u = (rhs1 + rhs2 + rhs3) u := by
    refine Submodule.iSup_induction
      (fun j => LinearMap.range (altInj K C₁.Carrier C₂.Carrier true j))
      (motive := fun v => lhs v = (rhs1 + rhs2 + rhs3) v) hu ?_ (by simp only [map_zero])
      (fun a b ha hb => by rw [map_add, ha, hb, map_add])
    rintro j _ ⟨w, rfl⟩
    have h1 : lhs (altInj K C₁.Carrier C₂.Carrier true j w) =
        altSummandComul C₁ C₂ false (j + 1) (x ⊗ₜ[K] w) := by
      change altProdComul C₁ C₂ (pr x (altInj K C₁.Carrier C₂.Carrier true j w)) = _
      rw [prependFirst_inj_true]
      exact altProdComul_inj C₁ C₂ false (j + 1) (x ⊗ₜ[K] w)
    rw [h1, altSummandComul_false_succ]
    have hmid := (lTensor_rTensor_apply ι₁
      (pr.flip (altInj K C₁.Carrier C₂.Carrier true j w)) (C₁.comul x)).symm
    have h3 : altProdComul C₁ C₂ (altInj K C₁.Carrier C₂.Carrier true j w) =
        altSummandComul C₁ C₂ true j w := altProdComul_inj C₁ C₂ true j w
    exact (congrArg₂ (fun t s =>
      (ι₁ x ⊗ₜ[K] altInj K C₁.Carrier C₂.Carrier true j w + t) + (pr x).rTensor P s)
      hmid h3.symm)
  exact hEq.trans (congrArg (fun t =>
    (ι₁ x ⊗ₜ[K] u + t) + (pr x).rTensor P (altProdComul C₁ C₂ u))
    (lTensor_rTensor_apply ι₁ (pr.flip u) (C₁.comul x)))

private lemma comul_prependSecond (C₁ C₂ : NonCounitalCoalg K) (y : C₂.Carrier)
    {u : AltProdSpace K C₁.Carrier C₂.Carrier} (hu : u ∈ startsWithSub C₁ C₂ false) :
    altProdComul C₁ C₂ (prependSecond K C₁.Carrier C₂.Carrier y u) =
      altInj K C₁.Carrier C₂.Carrier true 0 y ⊗ₜ[K] u +
      TensorProduct.map (altInj K C₁.Carrier C₂.Carrier true 0)
        ((prependSecond K C₁.Carrier C₂.Carrier).flip u) (C₂.comul y) +
      (prependSecond K C₁.Carrier C₂.Carrier y).rTensor
        (AltProdSpace K C₁.Carrier C₂.Carrier) (altProdComul C₁ C₂ u) := by
  let P := AltProdSpace K C₁.Carrier C₂.Carrier
  let ι₂ : C₂.Carrier →ₗ[K] P := altInj K C₁.Carrier C₂.Carrier true 0
  let pr := prependSecond K C₁.Carrier C₂.Carrier
  let lhs : P →ₗ[K] P ⊗[K] P := (altProdComul C₁ C₂).comp (pr y)
  let rhs1 : P →ₗ[K] P ⊗[K] P := TensorProduct.mk K P P (ι₂ y)
  let rhs2 : P →ₗ[K] P ⊗[K] P :=
    ((LinearMap.lTensorHom (R := K) P).comp pr.flip).flip (ι₂.rTensor C₂.Carrier (C₂.comul y))
  let rhs3 : P →ₗ[K] P ⊗[K] P := ((pr y).rTensor P).comp (altProdComul C₁ C₂)
  have hEq : lhs u = (rhs1 + rhs2 + rhs3) u := by
    refine Submodule.iSup_induction
      (fun j => LinearMap.range (altInj K C₁.Carrier C₂.Carrier false j))
      (motive := fun v => lhs v = (rhs1 + rhs2 + rhs3) v) hu ?_ (by simp only [map_zero])
      (fun a b ha hb => by rw [map_add, ha, hb, map_add])
    rintro j _ ⟨w, rfl⟩
    have h1 : lhs (altInj K C₁.Carrier C₂.Carrier false j w) =
        altSummandComul C₁ C₂ true (j + 1) (y ⊗ₜ[K] w) := by
      change altProdComul C₁ C₂ (pr y (altInj K C₁.Carrier C₂.Carrier false j w)) = _
      rw [prependSecond_inj_false]
      exact altProdComul_inj C₁ C₂ true (j + 1) (y ⊗ₜ[K] w)
    rw [h1, altSummandComul_true_succ]
    have hmid := (lTensor_rTensor_apply ι₂
      (pr.flip (altInj K C₁.Carrier C₂.Carrier false j w)) (C₂.comul y)).symm
    have h3 : altProdComul C₁ C₂ (altInj K C₁.Carrier C₂.Carrier false j w) =
        altSummandComul C₁ C₂ false j w := altProdComul_inj C₁ C₂ false j w
    exact (congrArg₂ (fun t s =>
      (ι₂ y ⊗ₜ[K] altInj K C₁.Carrier C₂.Carrier false j w + t) + (pr y).rTensor P s)
      hmid h3.symm)
  exact hEq.trans (congrArg (fun t =>
    (ι₂ y ⊗ₜ[K] u + t) + (pr y).rTensor P (altProdComul C₁ C₂ u))
    (lTensor_rTensor_apply ι₂ (pr.flip u) (C₂.comul y)))

private lemma altSummandComul_mem_startsWith (C₁ C₂ : NonCounitalCoalg K) :
    ∀ (m : ℕ) (b : Bool) (z : (altSummand K C₁.Carrier C₂.Carrier b m).Carrier),
      altSummandComul C₁ C₂ b m z ∈
        LinearMap.range ((startsWithSub C₁ C₂ b).subtype.rTensor
          (AltProdSpace K C₁.Carrier C₂.Carrier))
  | 0, false, z => by
      let P := AltProdSpace K C₁.Carrier C₂.Carrier
      let S := LinearMap.range ((startsWithSub C₁ C₂ false).subtype.rTensor P)
      let ι : C₁.Carrier →ₗ[K] P := altInj K C₁.Carrier C₂.Carrier false 0
      change TensorProduct.map ι ι (C₁.comul z) ∈ S
      refine TensorProduct.induction_on (C₁.comul z) (by rw [map_zero]; exact Submodule.zero_mem S)
        (fun a b => ⟨⟨ι a, Submodule.mem_iSup_of_mem 0 ⟨a, rfl⟩⟩ ⊗ₜ[K] ι b, rfl⟩)
        (fun s t hs ht => by rw [map_add]; exact Submodule.add_mem S hs ht)
  | 0, true, z => by
      let P := AltProdSpace K C₁.Carrier C₂.Carrier
      let S := LinearMap.range ((startsWithSub C₁ C₂ true).subtype.rTensor P)
      let ι : C₂.Carrier →ₗ[K] P := altInj K C₁.Carrier C₂.Carrier true 0
      change TensorProduct.map ι ι (C₂.comul z) ∈ S
      refine TensorProduct.induction_on (C₂.comul z) (by rw [map_zero]; exact Submodule.zero_mem S)
        (fun a b => ⟨⟨ι a, Submodule.mem_iSup_of_mem 0 ⟨a, rfl⟩⟩ ⊗ₜ[K] ι b, rfl⟩)
        (fun s t hs ht => by rw [map_add]; exact Submodule.add_mem S hs ht)
  | m + 1, false, z => by
      let P := AltProdSpace K C₁.Carrier C₂.Carrier
      let S := LinearMap.range ((startsWithSub C₁ C₂ false).subtype.rTensor P)
      let f : C₁.Carrier ⊗[K] (altSummand K C₁.Carrier C₂.Carrier true m).Carrier →ₗ[K]
          P ⊗[K] P := altSummandComul C₁ C₂ false (m + 1)
      change f z ∈ S
      refine TensorProduct.induction_on z (by rw [map_zero]; exact Submodule.zero_mem S) ?_
        (fun s t hs ht => by rw [map_add]; exact Submodule.add_mem S hs ht)
      intro x w
      change altSummandComul C₁ C₂ false (m + 1) (x ⊗ₜ[K] w) ∈ S
      rw [altSummandComul_false_succ]
      refine Submodule.add_mem S (Submodule.add_mem S ?_ ?_) ?_
      · exact ⟨⟨_, Submodule.mem_iSup_of_mem 0 ⟨x, rfl⟩⟩ ⊗ₜ[K] _, rfl⟩
      · let ι₁ : C₁.Carrier →ₗ[K] P := altInj K C₁.Carrier C₂.Carrier false 0
        let g : C₁.Carrier →ₗ[K] P := (prependFirst K C₁.Carrier C₂.Carrier).flip
          (altInj K C₁.Carrier C₂.Carrier true m w)
        change TensorProduct.map ι₁ g (C₁.comul x) ∈ S
        refine TensorProduct.induction_on (C₁.comul x) (by rw [map_zero]; exact Submodule.zero_mem S)
          (fun x₁ x₂ => ⟨⟨ι₁ x₁, Submodule.mem_iSup_of_mem 0 ⟨x₁, rfl⟩⟩ ⊗ₜ[K] g x₂, rfl⟩)
          (fun s t hs ht => by rw [map_add]; exact Submodule.add_mem S hs ht)
      · rcases altSummandComul_mem_startsWith C₁ C₂ m true w with ⟨t, ht⟩
        rw [← ht]
        refine TensorProduct.induction_on t (by rw [map_zero, map_zero]; exact Submodule.zero_mem S)
          ?_ (fun s t' hs ht' => by rw [map_add, map_add]; exact Submodule.add_mem S hs ht')
        intro u v
        have hmem : prependFirst K C₁.Carrier C₂.Carrier x u.1 ∈ startsWithSub C₁ C₂ false := by
          refine Submodule.iSup_induction
            (fun j => LinearMap.range (altInj K C₁.Carrier C₂.Carrier true j))
            (motive := fun a => prependFirst K C₁.Carrier C₂.Carrier x a ∈ startsWithSub C₁ C₂ false)
            u.2 ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
            (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
          rintro j _ ⟨w', rfl⟩
          rw [prependFirst_inj_true]
          exact Submodule.mem_iSup_of_mem (j + 1) ⟨x ⊗ₜ[K] w', rfl⟩
        exact ⟨⟨_, hmem⟩ ⊗ₜ[K] v, rfl⟩
  | m + 1, true, z => by
      let P := AltProdSpace K C₁.Carrier C₂.Carrier
      let S := LinearMap.range ((startsWithSub C₁ C₂ true).subtype.rTensor P)
      let f : C₂.Carrier ⊗[K] (altSummand K C₁.Carrier C₂.Carrier false m).Carrier →ₗ[K]
          P ⊗[K] P := altSummandComul C₁ C₂ true (m + 1)
      change f z ∈ S
      refine TensorProduct.induction_on z (by rw [map_zero]; exact Submodule.zero_mem S) ?_
        (fun s t hs ht => by rw [map_add]; exact Submodule.add_mem S hs ht)
      intro y w
      change altSummandComul C₁ C₂ true (m + 1) (y ⊗ₜ[K] w) ∈ S
      rw [altSummandComul_true_succ]
      refine Submodule.add_mem S (Submodule.add_mem S ?_ ?_) ?_
      · exact ⟨⟨_, Submodule.mem_iSup_of_mem 0 ⟨y, rfl⟩⟩ ⊗ₜ[K] _, rfl⟩
      · let ι₂ : C₂.Carrier →ₗ[K] P := altInj K C₁.Carrier C₂.Carrier true 0
        let g : C₂.Carrier →ₗ[K] P := (prependSecond K C₁.Carrier C₂.Carrier).flip
          (altInj K C₁.Carrier C₂.Carrier false m w)
        change TensorProduct.map ι₂ g (C₂.comul y) ∈ S
        refine TensorProduct.induction_on (C₂.comul y) (by rw [map_zero]; exact Submodule.zero_mem S)
          (fun y₁ y₂ => ⟨⟨ι₂ y₁, Submodule.mem_iSup_of_mem 0 ⟨y₁, rfl⟩⟩ ⊗ₜ[K] g y₂, rfl⟩)
          (fun s t hs ht => by rw [map_add]; exact Submodule.add_mem S hs ht)
      · rcases altSummandComul_mem_startsWith C₁ C₂ m false w with ⟨t, ht⟩
        rw [← ht]
        refine TensorProduct.induction_on t (by rw [map_zero, map_zero]; exact Submodule.zero_mem S)
          ?_ (fun s t' hs ht' => by rw [map_add, map_add]; exact Submodule.add_mem S hs ht')
        intro u v
        have hmem : prependSecond K C₁.Carrier C₂.Carrier y u.1 ∈ startsWithSub C₁ C₂ true := by
          refine Submodule.iSup_induction
            (fun j => LinearMap.range (altInj K C₁.Carrier C₂.Carrier false j))
            (motive := fun a => prependSecond K C₁.Carrier C₂.Carrier y a ∈ startsWithSub C₁ C₂ true)
            u.2 ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
            (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
          rintro j _ ⟨w', rfl⟩
          rw [prependSecond_inj_false]
          exact Submodule.mem_iSup_of_mem (j + 1) ⟨y ⊗ₜ[K] w', rfl⟩
        exact ⟨⟨_, hmem⟩ ⊗ₜ[K] v, rfl⟩

private lemma map₃_coassoc {A P : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup P] [Module K P]
    (ΔA : A →ₗ[K] A ⊗[K] A)
    (hA : (TensorProduct.assoc K A A A).toLinearMap.comp ((ΔA.rTensor A).comp ΔA) =
      (ΔA.lTensor A).comp ΔA)
    (f g h : A →ₗ[K] P) (x : A) :
    TensorProduct.assoc K P P P
      ((TensorProduct.map (TensorProduct.map f g ∘ₗ ΔA) h) (ΔA x)) =
      (TensorProduct.map f (TensorProduct.map g h ∘ₗ ΔA)) (ΔA x) := by
  let F : A ⊗[K] (A ⊗[K] A) →ₗ[K] P ⊗[K] (P ⊗[K] P) :=
    TensorProduct.map f (TensorProduct.map g h)
  have h1 : TensorProduct.assoc K P P P
      ((TensorProduct.map (TensorProduct.map f g ∘ₗ ΔA) h) (ΔA x)) =
      F (TensorProduct.assoc K A A A ((ΔA.rTensor A) (ΔA x))) := by
    refine TensorProduct.induction_on (ΔA x) (by simp) ?_ ?_
    · intro a b
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.rTensor_tmul]
      refine TensorProduct.induction_on (ΔA a) (by simp) ?_ ?_
      · intro a₁ a₂; rfl
      · intro s t hs ht; simp only [map_add, TensorProduct.add_tmul, hs, ht]
    · intro s t hs ht; simp only [map_add, hs, ht]
  have h2 : (TensorProduct.map f (TensorProduct.map g h ∘ₗ ΔA)) (ΔA x) =
      F ((ΔA.lTensor A) (ΔA x)) := by
    refine TensorProduct.induction_on (ΔA x) (by simp) ?_ ?_
    · intro a b; rfl
    · intro s t hs ht; simp only [map_add, hs, ht]
  rw [h1, h2]
  exact congrArg F (LinearMap.congr_fun hA x)

private lemma coassoc_step {A W P : Type}
    [AddCommGroup A] [Module K A] [AddCommGroup W] [Module K W] [AddCommGroup P] [Module K P]
    (ΔA : A →ₗ[K] A ⊗[K] A)
    (hA : (TensorProduct.assoc K A A A).toLinearMap.comp ((ΔA.rTensor A).comp ΔA) =
      (ΔA.lTensor A).comp ΔA)
    (Δ : P →ₗ[K] P ⊗[K] P) (S : Submodule K P)
    (ιA : A →ₗ[K] P) (ιW : W →ₗ[K] P) (pr : A →ₗ[K] P →ₗ[K] P)
    (hΔA : ∀ a : A, Δ (ιA a) = TensorProduct.map ιA ιA (ΔA a))
    (hΔpr : ∀ (a : A) {u : P}, u ∈ S →
      Δ (pr a u) = ιA a ⊗ₜ[K] u + TensorProduct.map ιA (pr.flip u) (ΔA a) +
        (pr a).rTensor P (Δ u))
    (x : A) (w : W) (hwS : ιW w ∈ S)
    (hΔwS : Δ (ιW w) ∈ LinearMap.range (S.subtype.rTensor P))
    (ih : TensorProduct.assoc K P P P ((Δ.rTensor P) (Δ (ιW w))) =
      (Δ.lTensor P) (Δ (ιW w))) :
    let rhs := ιA x ⊗ₜ[K] ιW w + TensorProduct.map ιA (pr.flip (ιW w)) (ΔA x) +
      (pr x).rTensor P (Δ (ιW w))
    TensorProduct.assoc K P P P ((Δ.rTensor P) rhs) = (Δ.lTensor P) rhs := by
  intro rhs
  let term1 : P ⊗[K] (P ⊗[K] P) :=
    ((TensorProduct.mk K P P).flip (ιW w)).lTensor P (TensorProduct.map ιA ιA (ΔA x))
  let term2 : P ⊗[K] (P ⊗[K] P) :=
    TensorProduct.map ιA ((TensorProduct.map ιA (pr.flip (ιW w))).comp ΔA) (ΔA x)
  let term3 : P ⊗[K] (P ⊗[K] P) := ιA x ⊗ₜ[K] Δ (ιW w)
  let midMap : P ⊗[K] P →ₗ[K] P ⊗[K] (P ⊗[K] P) :=
    (((LinearMap.lTensorHom (R := K) P).comp
      ((LinearMap.rTensorHom (R := K) P).comp pr).flip).flip
      ((ιA.rTensor A) (ΔA x)))
  let term4 : P ⊗[K] (P ⊗[K] P) := midMap (Δ (ιW w))
  let term5 : P ⊗[K] (P ⊗[K] P) := ((pr x).rTensor (P ⊗[K] P)) ((Δ.lTensor P) (Δ (ιW w)))
  have hA1 : TensorProduct.assoc K P P P ((Δ.rTensor P) (ιA x ⊗ₜ[K] ιW w)) = term1 := by
    rw [LinearMap.rTensor_tmul, hΔA x]
    change TensorProduct.assoc K P P P (TensorProduct.map ιA ιA (ΔA x) ⊗ₜ[K] ιW w) =
      ((TensorProduct.mk K P P).flip (ιW w)).lTensor P (TensorProduct.map ιA ιA (ΔA x))
    refine TensorProduct.induction_on (ΔA x)
      (by simp only [map_zero, TensorProduct.zero_tmul]) (fun _ _ => rfl)
      (fun _ _ h1 h2 => by simp only [map_add, TensorProduct.add_tmul, h1, h2])
  have hA2 : TensorProduct.assoc K P P P
      ((Δ.rTensor P) (TensorProduct.map ιA (pr.flip (ιW w)) (ΔA x))) = term2 := by
    have hcomp : Δ.comp ιA = (TensorProduct.map ιA ιA).comp ΔA := LinearMap.ext hΔA
    have hstep : (Δ.rTensor P) (TensorProduct.map ιA (pr.flip (ιW w)) (ΔA x)) =
        TensorProduct.map ((TensorProduct.map ιA ιA).comp ΔA) (pr.flip (ιW w)) (ΔA x) := by
      rw [LinearMap.rTensor_def, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
        LinearMap.id_comp, hcomp]
    rw [hstep]
    exact map₃_coassoc ΔA hA ιA ιA (pr.flip (ιW w)) x
  have hA3 : TensorProduct.assoc K P P P ((Δ.rTensor P) (((pr x).rTensor P) (Δ (ιW w)))) =
      term3 + term4 + term5 := by
    rw [show term5 = ((pr x).rTensor (P ⊗[K] P))
      (TensorProduct.assoc K P P P ((Δ.rTensor P) (Δ (ιW w)))) from by rw [ih]]
    change _ = ιA x ⊗ₜ[K] Δ (ιW w) + midMap (Δ (ιW w)) +
      ((pr x).rTensor (P ⊗[K] P)) (TensorProduct.assoc K P P P ((Δ.rTensor P) (Δ (ιW w))))
    rcases hΔwS with ⟨t, ht⟩
    rw [← ht]
    refine TensorProduct.induction_on t (by simp only [map_zero, TensorProduct.tmul_zero, add_zero])
      ?_ (fun _ _ h1 h2 => by simp only [map_add, TensorProduct.tmul_add, h1, h2]; abel)
    intro u v
    simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype, hΔpr x u.2,
      TensorProduct.add_tmul, map_add, TensorProduct.assoc_tmul]
    congr 1
    · congr 1
      change TensorProduct.assoc K P P P (TensorProduct.map ιA (pr.flip u.1) (ΔA x) ⊗ₜ[K] v) =
        (((LinearMap.rTensorHom (R := K) P).comp pr).flip (u.1 ⊗ₜ[K] v)).lTensor P
          ((ιA.rTensor A) (ΔA x))
      refine TensorProduct.induction_on (ΔA x)
        (by simp only [map_zero, TensorProduct.zero_tmul]) (fun _ _ => rfl)
        (fun _ _ h1 h2 => by simp only [map_add, TensorProduct.add_tmul, h1, h2])
    · refine TensorProduct.induction_on (Δ u.1)
        (by simp only [map_zero, TensorProduct.zero_tmul]) (fun _ _ => rfl)
        (fun _ _ h1 h2 => by simp only [map_add, TensorProduct.add_tmul, h1, h2])
  have hB1 : (Δ.lTensor P) (ιA x ⊗ₜ[K] ιW w) = term3 := rfl
  have hB2 : (Δ.lTensor P) (TensorProduct.map ιA (pr.flip (ιW w)) (ΔA x)) =
      term1 + term2 + term4 := by
    let g1 := ((TensorProduct.mk K P P).flip (ιW w)).lTensor P ∘ₗ TensorProduct.map ιA ιA
    let g2 := TensorProduct.map ιA ((TensorProduct.map ιA (pr.flip (ιW w))).comp ΔA)
    let g3 := (((LinearMap.rTensorHom (R := K) P).comp pr).flip (Δ (ιW w))).lTensor P ∘ₗ
      ιA.rTensor A
    change (Δ.lTensor P) (TensorProduct.map ιA (pr.flip (ιW w)) (ΔA x)) =
      g1 (ΔA x) + g2 (ΔA x) + g3 (ΔA x)
    refine TensorProduct.induction_on (ΔA x) (by simp only [map_zero, add_zero]) ?_
      (fun _ _ h1 h2 => by simp only [map_add, h1, h2]; abel)
    intro x₁ x₂
    simp only [g1, g2, g3, TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.flip_apply,
      LinearMap.comp_apply, LinearMap.rTensor_tmul, hΔpr x₂ hwS, TensorProduct.tmul_add]
    rfl
  have hB3 : (Δ.lTensor P) (((pr x).rTensor P) (Δ (ιW w))) = term5 := by
    change (Δ.lTensor P) (((pr x).rTensor P) (Δ (ιW w))) =
      ((pr x).rTensor (P ⊗[K] P)) ((Δ.lTensor P) (Δ (ιW w)))
    refine TensorProduct.induction_on (Δ (ιW w)) (by simp only [map_zero]) (fun _ _ => rfl)
      (fun _ _ h1 h2 => by simp only [map_add, h1, h2])
  simp only [rhs, map_add, hA1, hA2, hA3, hB1, hB2, hB3]
  abel

private lemma altProdComul_coassoc_aux (C₁ C₂ : NonCounitalCoalg K) :
    ∀ (m : ℕ) (b : Bool) (z : (altSummand K C₁.Carrier C₂.Carrier b m).Carrier),
      TensorProduct.assoc K
        (AltProdSpace K C₁.Carrier C₂.Carrier)
        (AltProdSpace K C₁.Carrier C₂.Carrier)
        (AltProdSpace K C₁.Carrier C₂.Carrier)
        (((altProdComul C₁ C₂).rTensor (AltProdSpace K C₁.Carrier C₂.Carrier))
          (altSummandComul C₁ C₂ b m z)) =
      ((altProdComul C₁ C₂).lTensor (AltProdSpace K C₁.Carrier C₂.Carrier))
        (altSummandComul C₁ C₂ b m z)
  | 0, false, z => by
      let P := AltProdSpace K C₁.Carrier C₂.Carrier
      let ι : C₁.Carrier →ₗ[K] P := altInj K C₁.Carrier C₂.Carrier false 0
      have hcomp : (altProdComul C₁ C₂).comp ι = (TensorProduct.map ι ι).comp C₁.comul :=
        LinearMap.ext fun a => altProdComul_inj C₁ C₂ false 0 a
      have hL : ((altProdComul C₁ C₂).rTensor P) (TensorProduct.map ι ι (C₁.comul z)) =
          TensorProduct.map ((TensorProduct.map ι ι).comp C₁.comul) ι (C₁.comul z) := by
        rw [LinearMap.rTensor_def, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
          LinearMap.id_comp, hcomp]
      have hR : ((altProdComul C₁ C₂).lTensor P) (TensorProduct.map ι ι (C₁.comul z)) =
          TensorProduct.map ι ((TensorProduct.map ι ι).comp C₁.comul) (C₁.comul z) := by
        rw [LinearMap.lTensor_def, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
          LinearMap.id_comp, hcomp]
      exact (congrArg (TensorProduct.assoc K P P P) hL).trans
        ((map₃_coassoc C₁.comul C₁.coassoc ι ι ι z).trans hR.symm)
  | 0, true, z => by
      let P := AltProdSpace K C₁.Carrier C₂.Carrier
      let ι : C₂.Carrier →ₗ[K] P := altInj K C₁.Carrier C₂.Carrier true 0
      have hcomp : (altProdComul C₁ C₂).comp ι = (TensorProduct.map ι ι).comp C₂.comul :=
        LinearMap.ext fun a => altProdComul_inj C₁ C₂ true 0 a
      have hL : ((altProdComul C₁ C₂).rTensor P) (TensorProduct.map ι ι (C₂.comul z)) =
          TensorProduct.map ((TensorProduct.map ι ι).comp C₂.comul) ι (C₂.comul z) := by
        rw [LinearMap.rTensor_def, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
          LinearMap.id_comp, hcomp]
      have hR : ((altProdComul C₁ C₂).lTensor P) (TensorProduct.map ι ι (C₂.comul z)) =
          TensorProduct.map ι ((TensorProduct.map ι ι).comp C₂.comul) (C₂.comul z) := by
        rw [LinearMap.lTensor_def, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
          LinearMap.id_comp, hcomp]
      exact (congrArg (TensorProduct.assoc K P P P) hL).trans
        ((map₃_coassoc C₂.comul C₂.coassoc ι ι ι z).trans hR.symm)
  | m + 1, false, z => by
      let P := AltProdSpace K C₁.Carrier C₂.Carrier
      let Δ := altProdComul C₁ C₂
      let fS : C₁.Carrier ⊗[K] (altSummand K C₁.Carrier C₂.Carrier true m).Carrier →ₗ[K]
          P ⊗[K] P := altSummandComul C₁ C₂ false (m + 1)
      change TensorProduct.assoc K P P P ((Δ.rTensor P) (fS z)) = (Δ.lTensor P) (fS z)
      refine TensorProduct.induction_on z (by rw [map_zero, map_zero, map_zero, map_zero]) ?_
        (fun s t hs ht => by rw [map_add, map_add, map_add, map_add, hs, ht])
      intro x w
      have hfw : fS (x ⊗ₜ[K] w) = altSummandComul C₁ C₂ false (m + 1) (x ⊗ₜ[K] w) := rfl
      rw [hfw, altSummandComul_false_succ, ← altProdComul_inj C₁ C₂ true m w]
      exact coassoc_step C₁.comul C₁.coassoc Δ (startsWithSub C₁ C₂ true)
        (altInj K C₁.Carrier C₂.Carrier false 0) (altInj K C₁.Carrier C₂.Carrier true m)
        (prependFirst K C₁.Carrier C₂.Carrier)
        (fun a => altProdComul_inj C₁ C₂ false 0 a)
        (fun a _ hu => comul_prependFirst C₁ C₂ a hu)
        x w (Submodule.mem_iSup_of_mem m ⟨w, rfl⟩)
        (by rw [altProdComul_inj]; exact altSummandComul_mem_startsWith C₁ C₂ m true w)
        (by rw [altProdComul_inj]; exact altProdComul_coassoc_aux C₁ C₂ m true w)
  | m + 1, true, z => by
      let P := AltProdSpace K C₁.Carrier C₂.Carrier
      let Δ := altProdComul C₁ C₂
      let fS : C₂.Carrier ⊗[K] (altSummand K C₁.Carrier C₂.Carrier false m).Carrier →ₗ[K]
          P ⊗[K] P := altSummandComul C₁ C₂ true (m + 1)
      change TensorProduct.assoc K P P P ((Δ.rTensor P) (fS z)) = (Δ.lTensor P) (fS z)
      refine TensorProduct.induction_on z (by rw [map_zero, map_zero, map_zero, map_zero]) ?_
        (fun s t hs ht => by rw [map_add, map_add, map_add, map_add, hs, ht])
      intro y w
      have hfw : fS (y ⊗ₜ[K] w) = altSummandComul C₁ C₂ true (m + 1) (y ⊗ₜ[K] w) := rfl
      rw [hfw, altSummandComul_true_succ, ← altProdComul_inj C₁ C₂ false m w]
      exact coassoc_step C₂.comul C₂.coassoc Δ (startsWithSub C₁ C₂ false)
        (altInj K C₁.Carrier C₂.Carrier true 0) (altInj K C₁.Carrier C₂.Carrier false m)
        (prependSecond K C₁.Carrier C₂.Carrier)
        (fun a => altProdComul_inj C₁ C₂ true 0 a)
        (fun a _ hu => comul_prependSecond C₁ C₂ a hu)
        y w (Submodule.mem_iSup_of_mem m ⟨w, rfl⟩)
        (by rw [altProdComul_inj]; exact altSummandComul_mem_startsWith C₁ C₂ m false w)
        (by rw [altProdComul_inj]; exact altProdComul_coassoc_aux C₁ C₂ m false w)

private lemma altProdComul_coassoc (C₁ C₂ : NonCounitalCoalg K) :
    let P := AltProdSpace K C₁.Carrier C₂.Carrier
    (TensorProduct.assoc K P P P).toLinearMap.comp
      (((altProdComul C₁ C₂).rTensor P).comp (altProdComul C₁ C₂)) =
    ((altProdComul C₁ C₂).lTensor P).comp (altProdComul C₁ C₂) := by
  apply DirectSum.linearMap_ext
  rintro ⟨b, m⟩
  ext z
  simpa [altProdComul, altInj] using altProdComul_coassoc_aux C₁ C₂ m b z

private lemma isInternal_tensor {M N : Type}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {A : ℕ → Submodule K M} {B : ℕ → Submodule K N}
    (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B) :
    DirectSum.IsInternal (fun n : ℕ =>
      ∑ pq ∈ Finset.antidiagonal n,
        LinearMap.range (TensorProduct.map (A pq.1).subtype (B pq.2).subtype)) := by
  let C : ℕ → Submodule K (M ⊗[K] N) := fun n =>
    ∑ pq ∈ Finset.antidiagonal n,
      LinearMap.range (TensorProduct.map (A pq.1).subtype (B pq.2).subtype)
  let T : ℕ × ℕ → Type := fun pq => ↥(A pq.1) ⊗[K] ↥(B pq.2)
  let eA := LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA
  let eB := LinearEquiv.ofBijective (DirectSum.coeLinearMap B) hB
  let toMN : (⨁ pq : ℕ × ℕ, T pq) →ₗ[K] M ⊗[K] N :=
    DirectSum.toModule K (ℕ × ℕ) (M ⊗[K] N) fun pq =>
      TensorProduct.map (A pq.1).subtype (B pq.2).subtype
  let bil : (⨁ p : ℕ, ↥(A p)) →ₗ[K] (⨁ q : ℕ, ↥(B q)) →ₗ[K] ⨁ pq : ℕ × ℕ, T pq :=
    DirectSum.toModule K ℕ _ fun p =>
      (DirectSum.toModule K ℕ (↥(A p) →ₗ[K] ⨁ pq : ℕ × ℕ, T pq) fun q =>
        ((TensorProduct.mk K ↥(A p) ↥(B q)).compr₂
          (DirectSum.lof K (ℕ × ℕ) T (p, q))).flip).flip
  let fromMN : M ⊗[K] N →ₗ[K] ⨁ pq : ℕ × ℕ, T pq :=
    (TensorProduct.lift bil).comp (TensorProduct.map eA.symm.toLinearMap eB.symm.toLinearMap)
  have hfrom_to : ∀ (pq : ℕ × ℕ) (t : T pq),
      fromMN (toMN (DirectSum.lof K (ℕ × ℕ) T pq t)) = DirectSum.lof K (ℕ × ℕ) T pq t := by
    rintro ⟨p, q⟩ t
    refine TensorProduct.induction_on t (by simp only [map_zero]) ?_
      (fun _ _ h1 h2 => by simp only [map_add, h1, h2])
    intro a b
    have ha : eA.symm a.1 = DirectSum.lof K ℕ (fun i => ↥(A i)) p a :=
      eA.injective ((eA.apply_symm_apply a.1).trans (DirectSum.coeLinearMap_of A p a).symm)
    have hb : eB.symm b.1 = DirectSum.lof K ℕ (fun j => ↥(B j)) q b :=
      eB.injective ((eB.apply_symm_apply b.1).trans (DirectSum.coeLinearMap_of B q b).symm)
    have h1 : toMN (DirectSum.lof K (ℕ × ℕ) T (p, q) (a ⊗ₜ[K] b)) = a.1 ⊗ₜ[K] b.1 := by
      exact DirectSum.toModule_lof K (M := T) (p, q) (a ⊗ₜ[K] b)
    rw [h1]
    change bil (eA.symm a.1) (eB.symm b.1) = DirectSum.lof K (ℕ × ℕ) T (p, q) (a ⊗ₜ[K] b)
    rw [ha, hb]
    simp only [bil, DirectSum.toModule_lof, LinearMap.flip_apply]
    rfl
  have hto_from : ∀ z : M ⊗[K] N, toMN (fromMN z) = z := by
    intro z
    refine TensorProduct.induction_on z (by simp only [map_zero]) ?_
      (fun _ _ h1 h2 => by simp only [map_add, h1, h2])
    intro x y
    have hx : eA (eA.symm x) = x := eA.apply_symm_apply x
    have hy : eB (eB.symm y) = y := eB.apply_symm_apply y
    conv_rhs => rw [← hx, ← hy]
    change toMN (bil (eA.symm x) (eB.symm y)) =
      DirectSum.coeLinearMap A (eA.symm x) ⊗ₜ[K] DirectSum.coeLinearMap B (eB.symm y)
    refine DirectSum.induction_on (eA.symm x)
      (by simp only [map_zero, LinearMap.zero_apply, TensorProduct.zero_tmul]) ?_
      (fun _ _ h1 h2 => by
        simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, h1, h2])
    intro p a
    refine DirectSum.induction_on (eB.symm y)
      (by simp only [map_zero, TensorProduct.tmul_zero]) ?_
      (fun _ _ h1 h2 => by simp only [map_add, TensorProduct.tmul_add, h1, h2])
    intro q b
    have hbil : bil (DirectSum.of (fun i => ↥(A i)) p a) (DirectSum.of (fun j => ↥(B j)) q b) =
        DirectSum.lof K (ℕ × ℕ) T (p, q) (a ⊗ₜ[K] b) := by
      change bil (DirectSum.lof K ℕ _ p a) (DirectSum.lof K ℕ _ q b) = _
      simp only [bil, DirectSum.toModule_lof, LinearMap.flip_apply]
      rfl
    rw [hbil, DirectSum.coeLinearMap_of, DirectSum.coeLinearMap_of]
    exact DirectSum.toModule_lof K (M := T) (p, q) (a ⊗ₜ[K] b)
  have hsupp : ∀ (n : ℕ) {z : M ⊗[K] N}, z ∈ C n →
      ∀ pq : ℕ × ℕ, pq.1 + pq.2 ≠ n → (fromMN z) pq = 0 := by
    intro n z hz pq hpq
    rcases mem_sum_submodule hz with ⟨f, hf_mem, rfl⟩
    change (DirectSum.component K (ℕ × ℕ) T pq) (fromMN (∑ i ∈ Finset.antidiagonal n, f i)) = 0
    simp only [map_sum]
    refine Finset.sum_eq_zero fun rs hrs => ?_
    rcases hf_mem rs hrs with ⟨t, ht⟩
    have hto : toMN (DirectSum.lof K (ℕ × ℕ) T rs t) = f rs := by
      rw [← ht]; exact DirectSum.toModule_lof K (M := T) rs t
    have h1 : fromMN (f rs) = DirectSum.lof K (ℕ × ℕ) T rs t := by
      rw [← hto]; exact hfrom_to rs t
    have hne : rs ≠ pq := fun heq => hpq (heq ▸ Finset.mem_antidiagonal.mp hrs)
    change (fromMN (f rs)) pq = 0
    rw [h1]
    exact DirectSum.of_eq_of_ne (β := T) rs pq t (Ne.symm hne)
  refine ⟨?_, ?_⟩
  · intro d₁ d₂ h
    have hc : DirectSum.coeLinearMap C d₁ = DirectSum.coeLinearMap C d₂ := h
    have h0 : fromMN (DirectSum.coeLinearMap C (d₁ - d₂)) = 0 := by
      rw [map_sub, hc, sub_self, map_zero]
    refine sub_eq_zero.mp ?_
    ext n
    change ((d₁ - d₂) n).1 = 0
    rw [← hto_from ((d₁ - d₂) n).1]
    suffices fromMN ((d₁ - d₂) n).1 = 0 by rw [this, map_zero]
    ext pq
    by_cases hpq : pq.1 + pq.2 = n
    · have heval : (fromMN (DirectSum.coeLinearMap C (d₁ - d₂))) pq =
          (fromMN ((d₁ - d₂) n).1) pq := by
        let ev : (M ⊗[K] N) →ₗ[K] T pq := (DirectSum.component K (ℕ × ℕ) T pq).comp fromMN
        change ev (DirectSum.coeLinearMap C (d₁ - d₂)) = ev ((d₁ - d₂) n).1
        let gL : (⨁ m : ℕ, ↥(C m)) →ₗ[K] T pq := ev.comp (DirectSum.coeLinearMap C)
        let gR : (⨁ m : ℕ, ↥(C m)) →ₗ[K] T pq :=
          ev.comp ((C n).subtype.comp (DirectSum.component K ℕ (fun m => ↥(C m)) n))
        change gL (d₁ - d₂) = gR (d₁ - d₂)
        refine DirectSum.induction_on (d₁ - d₂) (by rw [map_zero, map_zero]) ?_
          (fun a b ha hb => by rw [map_add, map_add, ha, hb])
        intro m y
        have hL' : gL (DirectSum.of (fun i => ↥(C i)) m y) = ev y.1 := by
          change ev (DirectSum.coeLinearMap C (DirectSum.of _ m y)) = ev y.1
          rw [DirectSum.coeLinearMap_of]
        rw [hL']
        by_cases hmn : m = n
        · subst hmn
          change ev y.1 = ev ((DirectSum.of (fun i => ↥(C i)) m y m).1)
          have hs : (DirectSum.of (fun i => ↥(C i)) m y) m = y := DirectSum.of_eq_same (β := fun i => ↥(C i)) m y
          rw [hs]
        · change ev y.1 = ev ((DirectSum.of (fun i => ↥(C i)) m y n).1)
          have hs : (DirectSum.of (fun i => ↥(C i)) m y) n = 0 := DirectSum.of_eq_of_ne (β := fun i => ↥(C i)) m n y (Ne.symm hmn)
          rw [hs, Submodule.coe_zero, map_zero]
          exact hsupp m y.2 pq (fun h' => hmn (h'.symm.trans hpq))
      change (fromMN ((d₁ - d₂) n).1) pq = 0
      rw [← heval, h0]; rfl
    · exact hsupp n ((d₁ - d₂) n).2 pq hpq
  · intro z
    rw [← hto_from z]
    refine DirectSum.induction_on (fromMN z) ⟨0, map_zero _⟩ ?_
      (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, map_add, ha, hb]⟩)
    intro pq t
    have hmem : toMN (DirectSum.lof K (ℕ × ℕ) T pq t) ∈ C (pq.1 + pq.2) :=
      by
      have hto : toMN (DirectSum.lof K (ℕ × ℕ) T pq t) = TensorProduct.map (A pq.1).subtype (B pq.2).subtype t :=
        DirectSum.toModule_lof K (M := T) pq t
      rw [hto]
      exact mem_finset_sum_of_mem (i := pq) (Finset.mem_antidiagonal.mpr rfl) ⟨t, rfl⟩
    exact ⟨DirectSum.of (fun n => ↥(C n)) (pq.1 + pq.2) ⟨_, hmem⟩,
      DirectSum.coeLinearMap_of C (pq.1 + pq.2) _⟩

private lemma altSummandDeg_isInternal (D₁ D₂ : GradedCoalg K) :
    ∀ (m : ℕ) (b : Bool), DirectSum.IsInternal (altSummandDeg D₁ D₂ b m)
  | 0, false => D₁.isInternal
  | 0, true => D₂.isInternal
  | m + 1, false => isInternal_tensor D₁.isInternal (altSummandDeg_isInternal D₁ D₂ m true)
  | m + 1, true => isInternal_tensor D₂.isInternal (altSummandDeg_isInternal D₁ D₂ m false)

private lemma gradedAltProdDeg_isInternal (D₁ D₂ : GradedCoalg K) :
    DirectSum.IsInternal (gradedAltProdDeg D₁ D₂) := by
  let W : Bool × ℕ → Type := fun p => (altSummand K D₁.Carrier D₂.Carrier p.1 p.2).Carrier
  have hcomp : ∀ (n : ℕ) {z : AltProdSpace K D₁.Carrier D₂.Carrier},
      z ∈ gradedAltProdDeg D₁ D₂ n →
      ∀ p : Bool × ℕ, z p ∈ altSummandDeg D₁ D₂ p.1 p.2 n := by
    intro n z hz p
    refine Submodule.iSup_induction
      (fun q : Bool × ℕ =>
        (altSummandDeg D₁ D₂ q.1 q.2 n).map (altInj K D₁.Carrier D₂.Carrier q.1 q.2))
      (motive := fun w => w p ∈ altSummandDeg D₁ D₂ p.1 p.2 n)
      hz ?_ (by simp only [DirectSum.zero_apply, Submodule.zero_mem])
      (fun a b ha hb => by rw [DirectSum.add_apply]; exact Submodule.add_mem _ ha hb)
    rintro q _ ⟨w, hw, rfl⟩
    by_cases hqp : q = p
    · subst hqp
      have heq : (altInj K D₁.Carrier D₂.Carrier q.1 q.2 w) q = w :=
        DirectSum.of_eq_same (β := W) q w
      rw [heq]; exact hw
    · have heq : (altInj K D₁.Carrier D₂.Carrier q.1 q.2 w) p = 0 :=
        DirectSum.of_eq_of_ne (β := W) q p w (Ne.symm hqp)
      rw [heq]; exact Submodule.zero_mem _
  refine ⟨?_, ?_⟩
  · intro d₁ d₂ h
    have hc : DirectSum.coeLinearMap (gradedAltProdDeg D₁ D₂) d₁ =
        DirectSum.coeLinearMap (gradedAltProdDeg D₁ D₂) d₂ := h
    have h0 : DirectSum.coeLinearMap (gradedAltProdDeg D₁ D₂) (d₁ - d₂) = 0 := by
      rw [map_sub, hc, sub_self]
    refine sub_eq_zero.mp ?_
    have hpt : ∀ (p : Bool × ℕ) (n : ℕ), ((d₁ - d₂) n).1 p = 0 := by
      intro p
      let step : (n : ℕ) → ↥(gradedAltProdDeg D₁ D₂ n) →ₗ[K] ↥(altSummandDeg D₁ D₂ p.1 p.2 n) :=
        fun n =>
          { toFun := fun y => ⟨y.1 p, hcomp n y.2 p⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun c y => Subtype.ext (DirectSum.smul_apply c y.1 p) }
      let projMap : (⨁ n : ℕ, ↥(gradedAltProdDeg D₁ D₂ n)) →ₗ[K]
          ⨁ n : ℕ, ↥(altSummandDeg D₁ D₂ p.1 p.2 n) :=
        DirectSum.toModule K ℕ _ fun n =>
          (DirectSum.lof K ℕ (fun m => ↥(altSummandDeg D₁ D₂ p.1 p.2 m)) n).comp (step n)
      have hdp_sum : DirectSum.coeLinearMap (altSummandDeg D₁ D₂ p.1 p.2) (projMap (d₁ - d₂)) =
          (DirectSum.component K (Bool × ℕ) W p)
            (DirectSum.coeLinearMap (gradedAltProdDeg D₁ D₂) (d₁ - d₂)) := by
        refine DirectSum.induction_on (d₁ - d₂) (by simp only [map_zero]) ?_
          (fun a b ha hb => by simp only [map_add, ha, hb])
        intro n y
        change DirectSum.coeLinearMap (altSummandDeg D₁ D₂ p.1 p.2)
          (projMap (DirectSum.lof K ℕ _ n y)) =
          (DirectSum.coeLinearMap (gradedAltProdDeg D₁ D₂) (DirectSum.of _ n y)) p
        have hpm : projMap (DirectSum.lof K ℕ (fun k => ↥(gradedAltProdDeg D₁ D₂ k)) n y) =
            DirectSum.of (fun m => ↥(altSummandDeg D₁ D₂ p.1 p.2 m)) n (step n y) :=
          DirectSum.toModule_lof K (M := fun k => ↥(gradedAltProdDeg D₁ D₂ k)) n y
        rw [hpm, DirectSum.coeLinearMap_of, DirectSum.coeLinearMap_of]
        rfl
      rw [h0, map_zero] at hdp_sum
      have hdp0 : projMap (d₁ - d₂) = 0 := (altSummandDeg_isInternal D₁ D₂ p.2 p.1).1
        (hdp_sum.trans (map_zero (DirectSum.coeAddMonoidHom (altSummandDeg D₁ D₂ p.1 p.2))).symm)
      intro n
      have hdp_app : ((projMap (d₁ - d₂)) n).1 = ((d₁ - d₂) n).1 p := by
        let lhsF : (⨁ m : ℕ, ↥(gradedAltProdDeg D₁ D₂ m)) →ₗ[K] W p :=
          (altSummandDeg D₁ D₂ p.1 p.2 n).subtype.comp
            ((DirectSum.component K ℕ (fun m => ↥(altSummandDeg D₁ D₂ p.1 p.2 m)) n).comp projMap)
        let rhsF : (⨁ m : ℕ, ↥(gradedAltProdDeg D₁ D₂ m)) →ₗ[K] W p :=
          (DirectSum.component K (Bool × ℕ) W p).comp
            ((gradedAltProdDeg D₁ D₂ n).subtype.comp
              (DirectSum.component K ℕ (fun m => ↥(gradedAltProdDeg D₁ D₂ m)) n))
        change lhsF (d₁ - d₂) = rhsF (d₁ - d₂)
        refine DirectSum.induction_on (d₁ - d₂) (by simp only [map_zero]) ?_
          (fun a b ha hb => by simp only [map_add, ha, hb])
        intro m y
        have hpm : projMap (DirectSum.of (fun k => ↥(gradedAltProdDeg D₁ D₂ k)) m y) =
            DirectSum.of (fun k => ↥(altSummandDeg D₁ D₂ p.1 p.2 k)) m (step m y) :=
          DirectSum.toModule_lof K (M := fun k => ↥(gradedAltProdDeg D₁ D₂ k)) m y
        change ((projMap (DirectSum.of (fun k => ↥(gradedAltProdDeg D₁ D₂ k)) m y)) n).1 =
          ((DirectSum.of (fun k => ↥(gradedAltProdDeg D₁ D₂ k)) m y) n).1 p
        rw [hpm]
        by_cases hmn : m = n
        · subst hmn
          rw [DirectSum.of_eq_same (β := fun k => ↥(altSummandDeg D₁ D₂ p.1 p.2 k)) m (step m y),
            DirectSum.of_eq_same (β := fun k => ↥(gradedAltProdDeg D₁ D₂ k)) m y]; rfl
        · rw [DirectSum.of_eq_of_ne (β := fun k => ↥(altSummandDeg D₁ D₂ p.1 p.2 k)) m n _ (Ne.symm hmn),
            DirectSum.of_eq_of_ne (β := fun k => ↥(gradedAltProdDeg D₁ D₂ k)) m n _ (Ne.symm hmn)]
          rfl
      rw [← hdp_app, hdp0]; rfl
    ext n p
    exact hpt p n
  · intro z
    refine DirectSum.induction_on z ⟨0, map_zero _⟩ ?_
      (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, ha, hb]⟩)
    rintro ⟨b, m⟩ w
    obtain ⟨dw, rfl⟩ := (altSummandDeg_isInternal D₁ D₂ m b).2 w
    refine DirectSum.induction_on dw ⟨0, by simp only [map_zero]⟩ ?_
      (fun _ _ ⟨a, ha⟩ ⟨a', ha'⟩ => ⟨a + a', by rw [map_add, map_add, map_add, ha, ha']⟩)
    intro n y
    refine ⟨DirectSum.of (fun k => ↥(gradedAltProdDeg D₁ D₂ k)) n
      ⟨altInj K D₁.Carrier D₂.Carrier b m y.1,
        Submodule.mem_iSup_of_mem (b, m) ⟨y.1, y.2, rfl⟩⟩, ?_⟩
    rw [DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    rfl

private lemma altSummandDeg_zero (D₁ D₂ : GradedCoalg K) :
    ∀ (m : ℕ) (b : Bool), altSummandDeg D₁ D₂ b m 0 = ⊥
  | 0, false => D₁.deg_zero
  | 0, true => D₂.deg_zero
  | m + 1, false => by
      simp only [altSummandDeg, antidiag_zero, Finset.sum_singleton, eq_bot_iff]
      rintro _ ⟨t, rfl⟩
      let f0 := TensorProduct.map (D₁.deg 0).subtype (altSummandDeg D₁ D₂ true m 0).subtype
      suffices f0 t = 0 from (Submodule.mem_bot K).mpr this
      refine TensorProduct.induction_on t (map_zero f0) (fun a b => ?_)
        (fun _ _ hs ht => by rw [map_add, hs, ht, add_zero])
      have ha : a.1 = 0 := (Submodule.mem_bot K).mp (D₁.deg_zero ▸ a.2)
      change a.1 ⊗ₜ[K] b.1 = 0
      rw [ha, TensorProduct.zero_tmul]
  | m + 1, true => by
      simp only [altSummandDeg, antidiag_zero, Finset.sum_singleton, eq_bot_iff]
      rintro _ ⟨t, rfl⟩
      let f0 := TensorProduct.map (D₂.deg 0).subtype (altSummandDeg D₁ D₂ false m 0).subtype
      suffices f0 t = 0 from (Submodule.mem_bot K).mpr this
      refine TensorProduct.induction_on t (map_zero f0) (fun a b => ?_)
        (fun _ _ hs ht => by rw [map_add, hs, ht, add_zero])
      have ha : a.1 = 0 := (Submodule.mem_bot K).mp (D₂.deg_zero ▸ a.2)
      change a.1 ⊗ₜ[K] b.1 = 0
      rw [ha, TensorProduct.zero_tmul]

private lemma gradedAltProdDeg_zero (D₁ D₂ : GradedCoalg K) :
    gradedAltProdDeg D₁ D₂ 0 = ⊥ := by
  simp [gradedAltProdDeg, altSummandDeg_zero]

private lemma prependFirst_mem_deg (D₁ D₂ : GradedCoalg K) {p q : ℕ}
    {x : D₁.Carrier} (hx : x ∈ D₁.deg p)
    {u : AltProdSpace K D₁.Carrier D₂.Carrier} (hu : u ∈ gradedAltProdDeg D₁ D₂ q) :
    prependFirst K D₁.Carrier D₂.Carrier x u ∈ gradedAltProdDeg D₁ D₂ (p + q) := by
  refine Submodule.iSup_induction
    (fun r : Bool × ℕ =>
      (altSummandDeg D₁ D₂ r.1 r.2 q).map (altInj K D₁.Carrier D₂.Carrier r.1 r.2))
    (motive := fun v => prependFirst K D₁.Carrier D₂.Carrier x v ∈ gradedAltProdDeg D₁ D₂ (p + q))
    hu ?_ (by simp) (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
  rintro ⟨b, m⟩ _ ⟨w, hw, rfl⟩
  cases b
  · simp [prependFirst_inj_false]
  · rw [prependFirst_inj_true]
    refine Submodule.mem_iSup_of_mem (false, m + 1) ⟨x ⊗ₜ[K] w, ?_, rfl⟩
    exact mem_finset_sum_of_mem (i := (p, q)) (Finset.mem_antidiagonal.mpr rfl)
      ⟨⟨x, hx⟩ ⊗ₜ[K] ⟨w, hw⟩, rfl⟩

private lemma prependSecond_mem_deg (D₁ D₂ : GradedCoalg K) {p q : ℕ}
    {y : D₂.Carrier} (hy : y ∈ D₂.deg p)
    {u : AltProdSpace K D₁.Carrier D₂.Carrier} (hu : u ∈ gradedAltProdDeg D₁ D₂ q) :
    prependSecond K D₁.Carrier D₂.Carrier y u ∈ gradedAltProdDeg D₁ D₂ (p + q) := by
  refine Submodule.iSup_induction
    (fun r : Bool × ℕ =>
      (altSummandDeg D₁ D₂ r.1 r.2 q).map (altInj K D₁.Carrier D₂.Carrier r.1 r.2))
    (motive := fun v => prependSecond K D₁.Carrier D₂.Carrier y v ∈ gradedAltProdDeg D₁ D₂ (p + q))
    hu ?_ (by simp) (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
  rintro ⟨b, m⟩ _ ⟨w, hw, rfl⟩
  cases b
  · rw [prependSecond_inj_false]
    refine Submodule.mem_iSup_of_mem (true, m + 1) ⟨y ⊗ₜ[K] w, ?_, rfl⟩
    exact mem_finset_sum_of_mem (i := (p, q)) (Finset.mem_antidiagonal.mpr rfl)
      ⟨⟨y, hy⟩ ⊗ₜ[K] ⟨w, hw⟩, rfl⟩
  · simp [prependSecond_inj_true]

private lemma altSummandComul_deg (D₁ D₂ : GradedCoalg K) :
    ∀ (m : ℕ) (b : Bool) (k : ℕ)
      {z : (altSummand K D₁.Carrier D₂.Carrier b m).Carrier},
      z ∈ altSummandDeg D₁ D₂ b m k →
      altSummandComul D₁.toNonCounitalCoalg D₂.toNonCounitalCoalg b m z ∈
        ∑ rs ∈ Finset.antidiagonal k,
          LinearMap.range (TensorProduct.map
            (gradedAltProdDeg D₁ D₂ rs.1).subtype (gradedAltProdDeg D₁ D₂ rs.2).subtype)
  | 0, false, k, z, hz => by
      let P := AltProdSpace K D₁.Carrier D₂.Carrier
      let ι : D₁.Carrier →ₗ[K] P := altInj K D₁.Carrier D₂.Carrier false 0
      let T := ∑ rs ∈ Finset.antidiagonal k,
        LinearMap.range (TensorProduct.map
          (gradedAltProdDeg D₁ D₂ rs.1).subtype (gradedAltProdDeg D₁ D₂ rs.2).subtype)
      rcases mem_sum_submodule (D₁.comul_deg k ⟨z, hz, rfl⟩) with ⟨f, hf, hsum⟩
      change TensorProduct.map ι ι (D₁.comul z) ∈ T
      rw [← hsum, map_sum]
      refine Submodule.sum_mem T fun rs hrs => ?_
      rcases hf rs hrs with ⟨t, ht⟩
      rw [← ht]
      refine TensorProduct.induction_on t (by rw [map_zero, map_zero]; exact Submodule.zero_mem T)
        ?_ (fun _ _ hs ht => by rw [map_add, map_add]; exact Submodule.add_mem T hs ht)
      intro a b
      exact mem_finset_sum_of_mem hrs
        ⟨⟨ι a.1, Submodule.mem_iSup_of_mem (false, 0) ⟨a.1, a.2, rfl⟩⟩ ⊗ₜ[K]
          ⟨ι b.1, Submodule.mem_iSup_of_mem (false, 0) ⟨b.1, b.2, rfl⟩⟩, rfl⟩
  | 0, true, k, z, hz => by
      let P := AltProdSpace K D₁.Carrier D₂.Carrier
      let ι : D₂.Carrier →ₗ[K] P := altInj K D₁.Carrier D₂.Carrier true 0
      let T := ∑ rs ∈ Finset.antidiagonal k,
        LinearMap.range (TensorProduct.map
          (gradedAltProdDeg D₁ D₂ rs.1).subtype (gradedAltProdDeg D₁ D₂ rs.2).subtype)
      rcases mem_sum_submodule (D₂.comul_deg k ⟨z, hz, rfl⟩) with ⟨f, hf, hsum⟩
      change TensorProduct.map ι ι (D₂.comul z) ∈ T
      rw [← hsum, map_sum]
      refine Submodule.sum_mem T fun rs hrs => ?_
      rcases hf rs hrs with ⟨t, ht⟩
      rw [← ht]
      refine TensorProduct.induction_on t (by rw [map_zero, map_zero]; exact Submodule.zero_mem T)
        ?_ (fun _ _ hs ht => by rw [map_add, map_add]; exact Submodule.add_mem T hs ht)
      intro a b
      exact mem_finset_sum_of_mem hrs
        ⟨⟨ι a.1, Submodule.mem_iSup_of_mem (true, 0) ⟨a.1, a.2, rfl⟩⟩ ⊗ₜ[K]
          ⟨ι b.1, Submodule.mem_iSup_of_mem (true, 0) ⟨b.1, b.2, rfl⟩⟩, rfl⟩
  | m + 1, false, k, z, hz => by
      let P := AltProdSpace K D₁.Carrier D₂.Carrier
      let T := ∑ rs ∈ Finset.antidiagonal k,
        LinearMap.range (TensorProduct.map
          (gradedAltProdDeg D₁ D₂ rs.1).subtype (gradedAltProdDeg D₁ D₂ rs.2).subtype)
      rcases mem_sum_submodule hz with ⟨f, hf, rfl⟩
      rw [map_sum]
      refine Submodule.sum_mem T fun pq hpq => ?_
      have hpqk : pq.1 + pq.2 = k := Finset.mem_antidiagonal.mp hpq
      rcases hf pq hpq with ⟨t, ht⟩
      rw [← ht]
      let fS : D₁.Carrier ⊗[K] (altSummand K D₁.Carrier D₂.Carrier true m).Carrier →ₗ[K]
          P ⊗[K] P := altSummandComul D₁.toNonCounitalCoalg D₂.toNonCounitalCoalg false (m + 1)
      change fS (TensorProduct.map (D₁.deg pq.1).subtype
        (altSummandDeg D₁ D₂ true m pq.2).subtype t) ∈ T
      refine TensorProduct.induction_on t (by rw [map_zero, map_zero]; exact Submodule.zero_mem T)
        ?_ (fun _ _ hs ht => by rw [map_add, map_add]; exact Submodule.add_mem T hs ht)
      intro x w
      change altSummandComul D₁.toNonCounitalCoalg D₂.toNonCounitalCoalg false (m + 1)
        (x.1 ⊗ₜ[K] w.1) ∈ T
      rw [altSummandComul_false_succ]
      have hw_deg : altInj K D₁.Carrier D₂.Carrier true m w.1 ∈ gradedAltProdDeg D₁ D₂ pq.2 :=
        Submodule.mem_iSup_of_mem (true, m) ⟨w.1, w.2, rfl⟩
      refine Submodule.add_mem T (Submodule.add_mem T ?_ ?_) ?_
      · exact mem_finset_sum_of_mem hpq
          ⟨⟨_, Submodule.mem_iSup_of_mem (false, 0) ⟨x.1, x.2, rfl⟩⟩ ⊗ₜ[K] ⟨_, hw_deg⟩, rfl⟩
      · rcases mem_sum_submodule (D₁.comul_deg pq.1 ⟨x.1, x.2, rfl⟩) with ⟨g, hg, hgsum⟩
        let ι₁ : D₁.Carrier →ₗ[K] P := altInj K D₁.Carrier D₂.Carrier false 0
        let prw : D₁.Carrier →ₗ[K] P := (prependFirst K D₁.Carrier D₂.Carrier).flip
          (altInj K D₁.Carrier D₂.Carrier true m w.1)
        change TensorProduct.map ι₁ prw (D₁.comul x.1) ∈ T
        rw [← hgsum, map_sum]
        refine Submodule.sum_mem T fun ab hab => ?_
        have habp : ab.1 + ab.2 = pq.1 := Finset.mem_antidiagonal.mp hab
        rcases hg ab hab with ⟨s, hs⟩
        rw [← hs]
        refine TensorProduct.induction_on s (by rw [map_zero, map_zero]; exact Submodule.zero_mem T)
          ?_ (fun _ _ h1 h2 => by rw [map_add, map_add]; exact Submodule.add_mem T h1 h2)
        intro x₁ x₂
        exact mem_finset_sum_of_mem (i := (ab.1, ab.2 + pq.2))
          (Finset.mem_antidiagonal.mpr (by omega))
          ⟨⟨ι₁ x₁.1, Submodule.mem_iSup_of_mem (false, 0) ⟨x₁.1, x₁.2, rfl⟩⟩ ⊗ₜ[K]
            ⟨prw x₂.1, prependFirst_mem_deg D₁ D₂ x₂.2 hw_deg⟩, rfl⟩
      · rcases mem_sum_submodule (altSummandComul_deg D₁ D₂ m true pq.2 w.2) with ⟨g, hg, hgsum⟩
        rw [← hgsum, map_sum]
        refine Submodule.sum_mem T fun cd hcd => ?_
        have hcdq : cd.1 + cd.2 = pq.2 := Finset.mem_antidiagonal.mp hcd
        rcases hg cd hcd with ⟨s, hs⟩
        rw [← hs]
        refine TensorProduct.induction_on s (by rw [map_zero, map_zero]; exact Submodule.zero_mem T)
          ?_ (fun _ _ h1 h2 => by rw [map_add, map_add]; exact Submodule.add_mem T h1 h2)
        intro u v
        exact mem_finset_sum_of_mem (i := (pq.1 + cd.1, cd.2))
          (Finset.mem_antidiagonal.mpr (by omega))
          ⟨⟨_, prependFirst_mem_deg D₁ D₂ x.2 u.2⟩ ⊗ₜ[K] v, rfl⟩
  | m + 1, true, k, z, hz => by
      let P := AltProdSpace K D₁.Carrier D₂.Carrier
      let T := ∑ rs ∈ Finset.antidiagonal k,
        LinearMap.range (TensorProduct.map
          (gradedAltProdDeg D₁ D₂ rs.1).subtype (gradedAltProdDeg D₁ D₂ rs.2).subtype)
      rcases mem_sum_submodule hz with ⟨f, hf, rfl⟩
      rw [map_sum]
      refine Submodule.sum_mem T fun pq hpq => ?_
      have hpqk : pq.1 + pq.2 = k := Finset.mem_antidiagonal.mp hpq
      rcases hf pq hpq with ⟨t, ht⟩
      rw [← ht]
      let fS : D₂.Carrier ⊗[K] (altSummand K D₁.Carrier D₂.Carrier false m).Carrier →ₗ[K]
          P ⊗[K] P := altSummandComul D₁.toNonCounitalCoalg D₂.toNonCounitalCoalg true (m + 1)
      change fS (TensorProduct.map (D₂.deg pq.1).subtype
        (altSummandDeg D₁ D₂ false m pq.2).subtype t) ∈ T
      refine TensorProduct.induction_on t (by rw [map_zero, map_zero]; exact Submodule.zero_mem T)
        ?_ (fun _ _ hs ht => by rw [map_add, map_add]; exact Submodule.add_mem T hs ht)
      intro y w
      change altSummandComul D₁.toNonCounitalCoalg D₂.toNonCounitalCoalg true (m + 1)
        (y.1 ⊗ₜ[K] w.1) ∈ T
      rw [altSummandComul_true_succ]
      have hw_deg : altInj K D₁.Carrier D₂.Carrier false m w.1 ∈ gradedAltProdDeg D₁ D₂ pq.2 :=
        Submodule.mem_iSup_of_mem (false, m) ⟨w.1, w.2, rfl⟩
      refine Submodule.add_mem T (Submodule.add_mem T ?_ ?_) ?_
      · exact mem_finset_sum_of_mem hpq
          ⟨⟨_, Submodule.mem_iSup_of_mem (true, 0) ⟨y.1, y.2, rfl⟩⟩ ⊗ₜ[K] ⟨_, hw_deg⟩, rfl⟩
      · rcases mem_sum_submodule (D₂.comul_deg pq.1 ⟨y.1, y.2, rfl⟩) with ⟨g, hg, hgsum⟩
        let ι₂ : D₂.Carrier →ₗ[K] P := altInj K D₁.Carrier D₂.Carrier true 0
        let prw : D₂.Carrier →ₗ[K] P := (prependSecond K D₁.Carrier D₂.Carrier).flip
          (altInj K D₁.Carrier D₂.Carrier false m w.1)
        change TensorProduct.map ι₂ prw (D₂.comul y.1) ∈ T
        rw [← hgsum, map_sum]
        refine Submodule.sum_mem T fun ab hab => ?_
        have habp : ab.1 + ab.2 = pq.1 := Finset.mem_antidiagonal.mp hab
        rcases hg ab hab with ⟨s, hs⟩
        rw [← hs]
        refine TensorProduct.induction_on s (by rw [map_zero, map_zero]; exact Submodule.zero_mem T)
          ?_ (fun _ _ h1 h2 => by rw [map_add, map_add]; exact Submodule.add_mem T h1 h2)
        intro y₁ y₂
        exact mem_finset_sum_of_mem (i := (ab.1, ab.2 + pq.2))
          (Finset.mem_antidiagonal.mpr (by omega))
          ⟨⟨ι₂ y₁.1, Submodule.mem_iSup_of_mem (true, 0) ⟨y₁.1, y₁.2, rfl⟩⟩ ⊗ₜ[K]
            ⟨prw y₂.1, prependSecond_mem_deg D₁ D₂ y₂.2 hw_deg⟩, rfl⟩
      · rcases mem_sum_submodule (altSummandComul_deg D₁ D₂ m false pq.2 w.2) with ⟨g, hg, hgsum⟩
        rw [← hgsum, map_sum]
        refine Submodule.sum_mem T fun cd hcd => ?_
        have hcdq : cd.1 + cd.2 = pq.2 := Finset.mem_antidiagonal.mp hcd
        rcases hg cd hcd with ⟨s, hs⟩
        rw [← hs]
        refine TensorProduct.induction_on s (by rw [map_zero, map_zero]; exact Submodule.zero_mem T)
          ?_ (fun _ _ h1 h2 => by rw [map_add, map_add]; exact Submodule.add_mem T h1 h2)
        intro u v
        exact mem_finset_sum_of_mem (i := (pq.1 + cd.1, cd.2))
          (Finset.mem_antidiagonal.mpr (by omega))
          ⟨⟨_, prependSecond_mem_deg D₁ D₂ y.2 u.2⟩ ⊗ₜ[K] v, rfl⟩

private noncomputable def mkGradedAltProd (D₁ D₂ : GradedCoalg K) : GradedCoalg K where
  Carrier := AltProdSpace K D₁.Carrier D₂.Carrier
  comul := altProdComul D₁.toNonCounitalCoalg D₂.toNonCounitalCoalg
  coassoc := altProdComul_coassoc D₁.toNonCounitalCoalg D₂.toNonCounitalCoalg
  deg := gradedAltProdDeg D₁ D₂
  isInternal := gradedAltProdDeg_isInternal D₁ D₂
  deg_zero := gradedAltProdDeg_zero D₁ D₂
  comul_deg := by
    rintro k _ ⟨z, hz, rfl⟩
    refine Submodule.iSup_induction
      (fun r : Bool × ℕ =>
        (altSummandDeg D₁ D₂ r.1 r.2 k).map (altInj K D₁.Carrier D₂.Carrier r.1 r.2))
      (motive := fun w => altProdComul D₁.toNonCounitalCoalg D₂.toNonCounitalCoalg w ∈ _)
      hz ?_ (by simp) (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    rintro ⟨b, m⟩ _ ⟨w, hw, rfl⟩
    rw [altProdComul_inj]
    exact altSummandComul_deg D₁ D₂ m b k hw

private lemma mkGradedAltProd_spec (D₁ D₂ : GradedCoalg K) :
    IsGradedAltProd D₁ D₂ (mkGradedAltProd D₁ D₂) := by
  refine ⟨LinearEquiv.refl K _, ?_, fun n => Submodule.map_id _⟩
  apply LinearMap.ext
  intro x
  change (TensorProduct.map LinearMap.id LinearMap.id) (altProdComul D₁.toNonCounitalCoalg D₂.toNonCounitalCoalg x) = altProdComul D₁.toNonCounitalCoalg D₂.toNonCounitalCoalg x
  rw [TensorProduct.map_id, LinearMap.id_apply]

end GeneralGradedAltProd

section Counterexample

private abbrev V : Type := Fin 3 → ℚ

private def e₀ : V := Pi.single 0 1
private def e₁ : V := Pi.single 1 1
private def e₂ : V := Pi.single 2 1

private noncomputable def toyComul : V →ₗ[ℚ] V ⊗[ℚ] V :=
  (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) 2).smulRight (e₀ ⊗ₜ[ℚ] e₁)

private lemma toyComul_e₀ : toyComul e₀ = 0 := by
  have h : e₀ 2 = 0 := Pi.single_eq_of_ne (by omega) 1
  simp [toyComul, h]

private lemma toyComul_e₁ : toyComul e₁ = 0 := by
  have h : e₁ 2 = 0 := Pi.single_eq_of_ne (by omega) 1
  simp [toyComul, h]

private lemma toyComul_coassoc :
    (TensorProduct.assoc ℚ V V V).toLinearMap.comp ((toyComul.rTensor V).comp toyComul) =
      (toyComul.lTensor V).comp toyComul := by
  have h0 : e₀ 2 = 0 := Pi.single_eq_of_ne (by omega) 1
  have h1 : e₁ 2 = 0 := Pi.single_eq_of_ne (by omega) 1
  ext v
  simp [toyComul, h0, h1]

private noncomputable def toyDeg : ℕ → Submodule ℚ V
  | 1 => Submodule.span ℚ {e₀, e₁}
  | 2 => Submodule.span ℚ {e₂}
  | _ => ⊥

private lemma mem_toyDeg_one_apply_two {v : V} (hv : v ∈ toyDeg 1) : v 2 = 0 := by
  refine Submodule.span_induction ?_ rfl (fun a b _ _ ha hb => by simp [ha, hb])
    (fun c a _ ha => by simp [ha]) hv
  rintro x (rfl | rfl)
  · exact Pi.single_eq_of_ne (by omega) 1
  · exact Pi.single_eq_of_ne (by omega) 1

private lemma mem_toyDeg_two_apply_zero {v : V} (hv : v ∈ toyDeg 2) : v 0 = 0 := by
  refine Submodule.span_induction ?_ rfl (fun a b _ _ ha hb => by simp [ha, hb])
    (fun c a _ ha => by simp [ha]) hv
  rintro x rfl
  exact Pi.single_eq_of_ne (by omega) 1

private lemma mem_toyDeg_two_apply_one {v : V} (hv : v ∈ toyDeg 2) : v 1 = 0 := by
  refine Submodule.span_induction ?_ rfl (fun a b _ _ ha hb => by simp [ha, hb])
    (fun c a _ ha => by simp [ha]) hv
  rintro x rfl
  exact Pi.single_eq_of_ne (by omega) 1

private lemma e₀_mem_toyDeg_one : e₀ ∈ toyDeg 1 :=
  Submodule.subset_span (by simp)

private lemma e₁_mem_toyDeg_one : e₁ ∈ toyDeg 1 :=
  Submodule.subset_span (by simp)

private lemma e₂_mem_toyDeg_two : e₂ ∈ toyDeg 2 :=
  Submodule.subset_span (by simp)

private noncomputable def projToyDeg : (n : ℕ) → V →ₗ[ℚ] ↥(toyDeg n)
  | 1 =>
      { toFun := fun v => ⟨v 0 • e₀ + v 1 • e₁,
          Submodule.add_mem _ (Submodule.smul_mem _ _ e₀_mem_toyDeg_one)
            (Submodule.smul_mem _ _ e₁_mem_toyDeg_one)⟩
        map_add' := fun u v => by ext i; simp only [Submodule.coe_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        map_smul' := fun c v => by ext i; simp only [SetLike.val_smul, RingHom.id_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring }
  | 2 =>
      { toFun := fun v => ⟨v 2 • e₂, Submodule.smul_mem _ _ e₂_mem_toyDeg_two⟩
        map_add' := fun u v => by ext i; simp only [Submodule.coe_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        map_smul' := fun c v => by ext i; simp only [SetLike.val_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring }
  | 0 => 0
  | _ + 3 => 0

private lemma vec_decomp (v : V) : v = (v 0 • e₀ + v 1 • e₁) + v 2 • e₂ := by
  ext i
  fin_cases i <;> simp [e₀, e₁, e₂]

private lemma projToyDeg_self : ∀ (n : ℕ) (y : ↥(toyDeg n)), projToyDeg n y.1 = y
  | 0, ⟨y, hy⟩ => Subtype.ext (by simp [show y = 0 from hy, projToyDeg])
  | 1, ⟨y, hy⟩ => Subtype.ext (by
      have h := vec_decomp y
      rw [mem_toyDeg_one_apply_two hy, zero_smul, add_zero] at h
      exact h.symm)
  | 2, ⟨y, hy⟩ => Subtype.ext (by
      have h := vec_decomp y
      rw [mem_toyDeg_two_apply_zero hy, mem_toyDeg_two_apply_one hy] at h
      simp only [zero_smul, add_zero, zero_add] at h
      exact h.symm)
  | n + 3, ⟨y, hy⟩ => Subtype.ext (by simp [show y = 0 from hy, projToyDeg])

private lemma projToyDeg_other : ∀ {m n : ℕ}, m ≠ n → ∀ {v : V}, v ∈ toyDeg m → projToyDeg n v = 0
  | 0, _, _, v, hv => by rw [show v = 0 from hv, map_zero]
  | _ + 3, _, _, v, hv => by rw [show v = 0 from hv, map_zero]
  | _, 0, _, _, _ => rfl
  | _, _ + 3, _, _, _ => rfl
  | 1, 1, h, _, _ => absurd rfl h
  | 2, 2, h, _, _ => absurd rfl h
  | 1, 2, _, _, hv => Subtype.ext (by simp [projToyDeg, mem_toyDeg_one_apply_two hv])
  | 2, 1, _, _, hv => Subtype.ext (by
      simp [projToyDeg, mem_toyDeg_two_apply_zero hv, mem_toyDeg_two_apply_one hv])

private lemma toyDeg_isInternal : DirectSum.IsInternal toyDeg := by
  refine ⟨?_, ?_⟩
  · intro d₁ d₂ h
    have hc : DirectSum.coeLinearMap toyDeg d₁ = DirectSum.coeLinearMap toyDeg d₂ := h
    have h0 : DirectSum.coeLinearMap toyDeg (d₁ - d₂) = 0 := by rw [map_sub, hc, sub_self]
    refine sub_eq_zero.mp ?_
    refine DFinsupp.ext fun n => Subtype.ext ?_
    have hproj : projToyDeg n (DirectSum.coeLinearMap toyDeg (d₁ - d₂)) = (d₁ - d₂) n := by
      refine DirectSum.induction_on (d₁ - d₂) (by simp) ?_
        (fun a b ha hb => by simp only [map_add, DirectSum.add_apply, ha, hb])
      intro m y
      simp only [DirectSum.coeLinearMap_of]
      by_cases hmn : m = n
      · subst hmn; rw [projToyDeg_self, DirectSum.of_eq_same]
      · rw [projToyDeg_other hmn y.2, DirectSum.of_eq_of_ne (β := fun i => ↥(toyDeg i)) m n y (Ne.symm hmn)]
    rw [h0, map_zero] at hproj
    exact congrArg Subtype.val hproj.symm
  · intro v
    refine ⟨DirectSum.of (fun n => ↥(toyDeg n)) 1 (projToyDeg 1 v) +
      DirectSum.of (fun n => ↥(toyDeg n)) 2 (projToyDeg 2 v), ?_⟩
    rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    exact (vec_decomp v).symm

private noncomputable def toyGraded : GradedCoalg ℚ where
  Carrier := V
  comul := toyComul
  coassoc := toyComul_coassoc
  deg := toyDeg
  isInternal := toyDeg_isInternal
  deg_zero := rfl
  comul_deg := by
    rintro k _ ⟨v, hv, rfl⟩
    match k with
    | 0 => rw [show v = 0 from hv, map_zero]; exact Submodule.zero_mem _
    | 1 => simp [toyComul, mem_toyDeg_one_apply_two hv]
    | 2 =>
        refine mem_finset_sum_of_mem (i := (1, 1)) (Finset.mem_antidiagonal.mpr rfl) ?_
        exact ⟨v 2 • (⟨e₀, e₀_mem_toyDeg_one⟩ ⊗ₜ[ℚ] ⟨e₁, e₁_mem_toyDeg_one⟩), by simp [toyComul]⟩
    | _ + 3 => rw [show v = 0 from hv, map_zero]; exact Submodule.zero_mem _

private noncomputable def toyFilt : ℕ → Submodule ℚ V
  | 0 => ⊥
  | 1 => toyDeg 1
  | _ + 2 => ⊤

private lemma toyFilt_mono : Monotone toyFilt := by
  intro i j hij
  match i, j with
  | 0, _ => exact bot_le
  | 1, 0 => omega
  | 1, 1 => exact le_rfl
  | 1, _ + 2 => exact le_top
  | _ + 2, 0 => omega
  | _ + 2, 1 => omega
  | _ + 2, _ + 2 => exact le_top

private lemma e₀_mem_toyFilt {n : ℕ} (hn : 1 ≤ n) : e₀ ∈ toyFilt n :=
  toyFilt_mono hn e₀_mem_toyDeg_one

private lemma e₁_mem_toyFilt {n : ℕ} (hn : 1 ≤ n) : e₁ ∈ toyFilt n :=
  toyFilt_mono hn e₁_mem_toyDeg_one

private lemma toyFilt_isAdm : IsAdmFiltration toyComul toyFilt := by
  refine ⟨rfl, toyFilt_mono, top_unique (le_trans le_rfl (le_iSup toyFilt 2)), ?_⟩
  rintro k _ ⟨v, hv, rfl⟩
  match k with
  | 0 => rw [show v = 0 from hv, map_zero]; exact Submodule.zero_mem _
  | 1 => simp [toyComul, mem_toyDeg_one_apply_two hv]
  | n + 2 =>
      refine mem_finset_sum_of_mem (i := (1, n + 1)) (Finset.mem_antidiagonal.mpr (by omega)) ?_
      exact ⟨v 2 • (⟨e₀, e₀_mem_toyFilt le_rfl⟩ ⊗ₜ[ℚ]
        ⟨e₁, e₁_mem_toyFilt (Nat.succ_pos n)⟩), by simp [toyComul]⟩

private lemma projToyDeg_vanish_lt : ∀ {m n : ℕ}, m < n → ∀ {v : V}, v ∈ toyFilt m →
    projToyDeg n v = 0
  | 0, _, _, v, hv => by rw [show v = 0 from hv, map_zero]
  | 1, 2, _, v, hv => projToyDeg_other (by omega) hv
  | _, _ + 3, _, _, _ => rfl
  | _ + 1, 0, h, _, _ => by omega
  | _ + 1, 1, h, _, _ => by omega
  | _ + 2, 2, h, _, _ => by omega

private lemma toyDeg_le_toyFilt (n : ℕ) : toyDeg n ≤ toyFilt n := by
  match n with
  | 0 => exact le_rfl
  | 1 => exact le_rfl
  | 2 => exact le_top
  | _ + 3 => exact bot_le

private noncomputable def toyGrIso (n : ℕ) :
    AssocGradedPiece ℚ toyFilt n ≃ₗ[ℚ] ↥(toyDeg n) := by
  let f : ↥(toyFilt n) →ₗ[ℚ] ↥(toyDeg n) := (projToyDeg n).comp (toyFilt n).subtype
  have hker : prevStepSubmodule toyFilt n ≤ LinearMap.ker f := by
    intro x hx
    rw [LinearMap.mem_ker]
    cases n with
    | zero =>
        simp only [prevStepSubmodule, ↓reduceIte, Submodule.mem_bot] at hx
        rw [hx, map_zero]
    | succ m =>
        simp only [prevStepSubmodule, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          Submodule.mem_comap] at hx
        exact projToyDeg_vanish_lt (Nat.lt_succ_self m) hx
  let toF : AssocGradedPiece ℚ toyFilt n →ₗ[ℚ] ↥(toyDeg n) :=
    Submodule.liftQ (prevStepSubmodule toyFilt n) f hker
  let invF : ↥(toyDeg n) →ₗ[ℚ] AssocGradedPiece ℚ toyFilt n :=
    (assocGradedProj toyFilt n).comp (Submodule.inclusion (toyDeg_le_toyFilt n))
  refine { toLinearMap := toF, invFun := invF, left_inv := ?_,
           right_inv := fun y => projToyDeg_self n y }
  intro q
  refine Submodule.Quotient.induction_on (prevStepSubmodule toyFilt n) q fun x => ?_
  apply (Submodule.Quotient.eq (prevStepSubmodule toyFilt n)).mpr
  have hmem : ∀ (k : ℕ) (z : ↥(toyFilt k)),
      (⟨(projToyDeg k z.1).1, toyDeg_le_toyFilt k (projToyDeg k z.1).2⟩ : ↥(toyFilt k)) - z ∈
        prevStepSubmodule toyFilt k := by
    intro k z
    match k with
    | 0 =>
        have hz : z.1 = 0 := z.2
        have h0 : (⟨(projToyDeg 0 z.1).1, toyDeg_le_toyFilt 0 (projToyDeg 0 z.1).2⟩ :
            ↥(toyFilt 0)) - z = 0 := Subtype.ext (by simp [hz, projToyDeg])
        rw [h0]; exact Submodule.zero_mem _
    | 1 =>
        have h1 : (⟨(projToyDeg 1 z.1).1, toyDeg_le_toyFilt 1 (projToyDeg 1 z.1).2⟩ :
            ↥(toyFilt 1)) - z = 0 := Subtype.ext (by
          exact sub_eq_zero.mpr (congrArg Subtype.val (projToyDeg_self 1 z)))
        rw [h1]; exact Submodule.zero_mem _
    | 2 =>
        change (projToyDeg 2 z.1).1 - z.1 ∈ toyFilt 1
        have h2 : (projToyDeg 2 z.1).1 - z.1 = -(z.1 0 • e₀ + z.1 1 • e₁) := by
          have hv : z.1 = (z.1 0 • e₀ + z.1 1 • e₁) + z.1 2 • e₂ := vec_decomp z.1
          change z.1 2 • e₂ - z.1 = -(z.1 0 • e₀ + z.1 1 • e₁)
          nth_rw 2 [hv]
          abel
        rw [h2]
        exact Submodule.neg_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ e₀_mem_toyDeg_one)
          (Submodule.smul_mem _ _ e₁_mem_toyDeg_one))
    | m + 3 =>
        change (projToyDeg (m + 3) z.1).1 - z.1 ∈ toyFilt (m + 2)
        exact Submodule.mem_top
  exact hmem n x

private lemma toyGrIso_proj (n : ℕ) (x : ↥(toyFilt n)) :
    toyGrIso n (assocGradedProj toyFilt n x) = projToyDeg n x.1 :=
  rfl

private lemma toy_isAssocGraded : IsAssocGraded toyGraded.comul toyFilt toyGraded := by
  refine ⟨toyFilt_isAdm, toyGrIso, ?_⟩
  intro k x u hu
  let g : (n : ℕ) → V →ₗ[ℚ] V := fun n => (toyDeg n).subtype.comp (projToyDeg n)
  let hmap : (n : ℕ) → ↥(toyFilt n) →ₗ[ℚ] V := fun n => (g n).comp (toyFilt n).subtype
  have hg_idem : ∀ n : ℕ, (g n).comp (g n) = g n := fun n =>
    LinearMap.ext fun v => congrArg Subtype.val (projToyDeg_self n (projToyDeg n v))
  have hg_lt : ∀ {m n : ℕ}, m < n → (g n).comp (toyFilt m).subtype = 0 := fun hmn =>
    LinearMap.ext fun v => congrArg Subtype.val (projToyDeg_vanish_lt hmn v.2)
  have hu' : toyComul x.1 = ∑ pq ∈ Finset.antidiagonal k,
      TensorProduct.map (toyFilt pq.1).subtype (toyFilt pq.2).subtype (u pq) := hu
  change toyComul ((projToyDeg k x.1).1) =
    ∑ pq ∈ Finset.antidiagonal k, TensorProduct.map (hmap pq.1) (hmap pq.2) (u pq)
  have hterm : ∀ pq ∈ Finset.antidiagonal k,
      TensorProduct.map (hmap pq.1) (hmap pq.2) (u pq) =
        TensorProduct.map (g pq.1) (g pq.2) (toyComul x.1) := by
    intro pq hpq
    have hpqk : pq.1 + pq.2 = k := Finset.mem_antidiagonal.mp hpq
    symm
    rw [hu', map_sum, Finset.sum_eq_single pq]
    · exact LinearMap.congr_fun
        (TensorProduct.map_comp (g pq.1) (g pq.2) (toyFilt pq.1).subtype (toyFilt pq.2).subtype).symm
        (u pq)
    · intro rs hrs hne
      have hrsk : rs.1 + rs.2 = k := Finset.mem_antidiagonal.mp hrs
      have hlt : rs.1 < pq.1 ∨ rs.2 < pq.2 := by
        rcases pq with ⟨p, q⟩; rcases rs with ⟨r, s⟩
        rw [Ne, Prod.mk.injEq, not_and_or] at hne
        omega
      have hcomp_zero : (TensorProduct.map (g pq.1) (g pq.2)).comp
          (TensorProduct.map (toyFilt rs.1).subtype (toyFilt rs.2).subtype) = 0 := by
        rw [← TensorProduct.map_comp]
        rcases hlt with h1 | h2
        · rw [hg_lt h1, TensorProduct.map_zero_left]
        · rw [hg_lt h2, TensorProduct.map_zero_right]
      exact LinearMap.congr_fun hcomp_zero (u rs)
    · intro hnot; exact absurd hpq hnot
  rw [Finset.sum_congr rfl hterm]
  have hg1_e₀ : g 1 e₀ = e₀ := congrArg Subtype.val (projToyDeg_self 1 ⟨e₀, e₀_mem_toyDeg_one⟩)
  have hg1_e₁ : g 1 e₁ = e₁ := congrArg Subtype.val (projToyDeg_self 1 ⟨e₁, e₁_mem_toyDeg_one⟩)
  have hg_ne1_e₀ : ∀ {n : ℕ}, n ≠ 1 → g n e₀ = 0 := fun hn =>
    congrArg Subtype.val (projToyDeg_other hn.symm e₀_mem_toyDeg_one)
  have hg_ne1_e₁ : ∀ {n : ℕ}, n ≠ 1 → g n e₁ = 0 := fun hn =>
    congrArg Subtype.val (projToyDeg_other hn.symm e₁_mem_toyDeg_one)
  by_cases hk2 : k = 2
  · subst hk2
    rw [Finset.sum_eq_single (1, 1)]
    · have he₂ : e₂ 2 = 1 := Pi.single_eq_same 2 1
      change (x.1 2 • e₂) 2 • (e₀ ⊗ₜ[ℚ] e₁) =
        TensorProduct.map (g 1) (g 1) (x.1 2 • (e₀ ⊗ₜ[ℚ] e₁))
      rw [map_smul, TensorProduct.map_tmul, hg1_e₀, hg1_e₁]
      simp only [Pi.smul_apply, he₂, smul_eq_mul, mul_one]
    · intro pq _ hne
      have hne1 : pq.1 ≠ 1 ∨ pq.2 ≠ 1 := by
        rcases pq with ⟨p, q⟩; rw [Ne, Prod.mk.injEq, not_and_or] at hne; exact hne
      rcases hne1 with h1 | h2
      · change TensorProduct.map (g pq.1) (g pq.2) (x.1 2 • (e₀ ⊗ₜ[ℚ] e₁)) = 0
        rw [map_smul, TensorProduct.map_tmul, hg_ne1_e₀ h1, TensorProduct.zero_tmul, smul_zero]
      · change TensorProduct.map (g pq.1) (g pq.2) (x.1 2 • (e₀ ⊗ₜ[ℚ] e₁)) = 0
        rw [map_smul, TensorProduct.map_tmul, hg_ne1_e₁ h2, TensorProduct.tmul_zero, smul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : 1 + 1 = 2)) hnot
  · have hrhs : ∑ pq ∈ Finset.antidiagonal k,
        TensorProduct.map (g pq.1) (g pq.2) (toyComul x.1) = 0 := by
      refine Finset.sum_eq_zero fun pq hpq => ?_
      have hpqk : pq.1 + pq.2 = k := Finset.mem_antidiagonal.mp hpq
      have hne1 : pq.1 ≠ 1 ∨ pq.2 ≠ 1 := by omega
      rcases hne1 with h1 | h2
      · change TensorProduct.map (g pq.1) (g pq.2) (x.1 2 • (e₀ ⊗ₜ[ℚ] e₁)) = 0
        rw [map_smul, TensorProduct.map_tmul, hg_ne1_e₀ h1, TensorProduct.zero_tmul, smul_zero]
      · change TensorProduct.map (g pq.1) (g pq.2) (x.1 2 • (e₀ ⊗ₜ[ℚ] e₁)) = 0
        rw [map_smul, TensorProduct.map_tmul, hg_ne1_e₁ h2, TensorProduct.tmul_zero, smul_zero]
    rw [hrhs]
    match k with
    | 0 => exact map_zero toyComul
    | 1 =>
        change ((projToyDeg 1 x.1).1 2) • (e₀ ⊗ₜ[ℚ] e₁) = 0
        rw [mem_toyDeg_one_apply_two (projToyDeg 1 x.1).2, zero_smul]
    | 2 => exact absurd rfl hk2
    | _ + 3 => exact map_zero toyComul

private lemma altSummandMap_surjective {W₁ W₂ V₁ V₂ : Type}
    [AddCommGroup W₁] [Module ℚ W₁] [AddCommGroup W₂] [Module ℚ W₂]
    [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]
    {f₁ : W₁ →ₗ[ℚ] V₁} {f₂ : W₂ →ₗ[ℚ] V₂}
    (hf₁ : Function.Surjective f₁) (hf₂ : Function.Surjective f₂) :
    ∀ (m : ℕ) (b : Bool), Function.Surjective (altSummandMap ℚ f₁ f₂ b m)
  | 0, false => hf₁
  | 0, true => hf₂
  | m + 1, false => fun z => by
      refine TensorProduct.induction_on z ⟨0, map_zero _⟩ ?_ ?_
      · intro a b
        rcases hf₁ a with ⟨a', rfl⟩
        rcases altSummandMap_surjective hf₁ hf₂ m true b with ⟨b', rfl⟩
        exact ⟨a' ⊗ₜ[ℚ] b', rfl⟩
      · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨s + t, map_add _ s t⟩
  | m + 1, true => fun z => by
      refine TensorProduct.induction_on z ⟨0, map_zero _⟩ ?_ ?_
      · intro a b
        rcases hf₂ a with ⟨a', rfl⟩
        rcases altSummandMap_surjective hf₁ hf₂ m false b with ⟨b', rfl⟩
        exact ⟨a' ⊗ₜ[ℚ] b', rfl⟩
      · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩; exact ⟨s + t, map_add _ s t⟩

private lemma prodFiltration_eq_top {k : ℕ} (hk : 4 ≤ k) :
    prodFiltration toyFilt toyFilt k = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  have hmem : (2, k - 2) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (by omega)
  refine mem_finset_sum_of_mem hmem ?_
  have hs1 : Function.Surjective (toyFilt 2).subtype := fun v => ⟨⟨v, Submodule.mem_top⟩, rfl⟩
  have hs2 : Function.Surjective (toyFilt (k - 2)).subtype := fun v => by
    obtain ⟨r, hr⟩ : ∃ r, k - 2 = r + 2 := ⟨k - 4, by omega⟩
    have hv : v ∈ toyFilt (k - 2) := by rw [hr]; exact Submodule.mem_top
    exact ⟨⟨v, hv⟩, rfl⟩
  refine DirectSum.induction_on z (Submodule.zero_mem _) ?_
    (fun _ _ ha hb => Submodule.add_mem _ ha hb)
  rintro ⟨b, m⟩ w
  rcases altSummandMap_surjective hs1 hs2 m b w with ⟨w', rfl⟩
  refine ⟨altInj ℚ ↥(toyFilt 2) ↥(toyFilt (k - 2)) b m w', ?_⟩
  exact DirectSum.toModule_lof ℚ (M := fun q : Bool × ℕ =>
    (altSummand ℚ ↥(toyFilt 2) ↥(toyFilt (k - 2)) q.1 q.2).Carrier) (b, m) w'

private noncomputable def evalSummand :
    (b : Bool) → (m : ℕ) → (altSummand ℚ V V b m).Carrier →ₗ[ℚ] ℚ
  | false, 0 => LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) 0
  | true, 0 => LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) 0
  | false, m + 1 =>
      TensorProduct.lift
        (((LinearMap.mul ℚ ℚ).comp
          (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) 0)).compl₂
          (evalSummand true m))
  | true, m + 1 =>
      TensorProduct.lift
        (((LinearMap.mul ℚ ℚ).comp
          (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) 0)).compl₂
          (evalSummand false m))

private noncomputable def e₀Word : (b : Bool) → (m : ℕ) → (altSummand ℚ V V b m).Carrier
  | false, 0 => e₀
  | true, 0 => e₀
  | false, m + 1 => e₀ ⊗ₜ[ℚ] e₀Word true m
  | true, m + 1 => e₀ ⊗ₜ[ℚ] e₀Word false m

private lemma evalSummand_e₀Word : ∀ (m : ℕ) (b : Bool), evalSummand b m (e₀Word b m) = 1
  | 0, false => Pi.single_eq_same (M := fun _ : Fin 3 => ℚ) 0 1
  | 0, true => Pi.single_eq_same (M := fun _ : Fin 3 => ℚ) 0 1
  | m + 1, false => by
      have h0 : e₀ 0 = 1 := Pi.single_eq_same (M := fun _ : Fin 3 => ℚ) 0 1
      change e₀ 0 * evalSummand true m (e₀Word true m) = 1
      rw [h0, evalSummand_e₀Word m true, one_mul]
  | m + 1, true => by
      have h0 : e₀ 0 = 1 := Pi.single_eq_same (M := fun _ : Fin 3 => ℚ) 0 1
      change e₀ 0 * evalSummand false m (e₀Word false m) = 1
      rw [h0, evalSummand_e₀Word m false, one_mul]

private lemma e₀Word_mem_deg :
    ∀ (m : ℕ) (b : Bool),
      (e₀Word b m : (altSummand ℚ toyGraded.Carrier toyGraded.Carrier b m).Carrier) ∈
        altSummandDeg toyGraded toyGraded b m (m + 1)
  | 0, false => e₀_mem_toyDeg_one
  | 0, true => e₀_mem_toyDeg_one
  | m + 1, false => by
      let S := altSummandDeg toyGraded toyGraded true m (m + 1)
      have hw : (e₀Word true m :
          (altSummand ℚ toyGraded.Carrier toyGraded.Carrier true m).Carrier) ∈ S :=
        e₀Word_mem_deg m true
      have hpair : (1, m + 1) ∈ Finset.antidiagonal (m + 1 + 1) :=
        Finset.mem_antidiagonal.mpr (by omega)
      refine mem_finset_sum_of_mem (s := Finset.antidiagonal (m + 1 + 1))
        (S := fun pq => LinearMap.range (TensorProduct.map
          (toyGraded.deg pq.1).subtype (altSummandDeg toyGraded toyGraded true m pq.2).subtype))
        hpair ?_
      exact ⟨(⟨e₀, e₀_mem_toyDeg_one⟩ : ↥(toyGraded.deg 1)) ⊗ₜ[ℚ] (⟨_, hw⟩ : ↥S), rfl⟩
  | m + 1, true => by
      let S := altSummandDeg toyGraded toyGraded false m (m + 1)
      have hw : (e₀Word false m :
          (altSummand ℚ toyGraded.Carrier toyGraded.Carrier false m).Carrier) ∈ S :=
        e₀Word_mem_deg m false
      have hpair : (1, m + 1) ∈ Finset.antidiagonal (m + 1 + 1) :=
        Finset.mem_antidiagonal.mpr (by omega)
      refine mem_finset_sum_of_mem (s := Finset.antidiagonal (m + 1 + 1))
        (S := fun pq => LinearMap.range (TensorProduct.map
          (toyGraded.deg pq.1).subtype (altSummandDeg toyGraded toyGraded false m pq.2).subtype))
        hpair ?_
      exact ⟨(⟨e₀, e₀_mem_toyDeg_one⟩ : ↥(toyGraded.deg 1)) ⊗ₜ[ℚ] (⟨_, hw⟩ : ↥S), rfl⟩

private theorem refute_main : ¬ (type_of% @OMA.S_mo_328301.main) := by
  intro hmain
  let C : NonCounitalCoalg ℚ := toyGraded.toNonCounitalCoalg
  let P : GradedCoalg ℚ := mkGradedAltProd toyGraded toyGraded
  obtain ⟨G, ⟨_, iso, _⟩, ⟨φ⟩⟩ :=
    hmain ℚ C C toyFilt toyFilt toyGraded toyGraded P
      toy_isAssocGraded toy_isAssocGraded (mkGradedAltProd_spec toyGraded toyGraded)
  have hG5 : G.deg 5 = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨q, hq⟩ := (iso 5).surjective ⟨y, hy⟩
    have hsub : ∀ z : AssocGradedPiece ℚ (prodFiltration toyFilt toyFilt) 5, z = 0 := fun z =>
      Submodule.Quotient.induction_on _ z fun a =>
        (Submodule.Quotient.mk_eq_zero _).mpr <| by
          change a.1 ∈ prodFiltration toyFilt toyFilt 4
          rw [prodFiltration_eq_top (k := 4) (by omega)]
          exact Submodule.mem_top
    have hq0 : q = 0 := hsub q
    have hy0 : y = 0 := by
      have h1 : (iso 5 q).1 = y := congrArg Subtype.val hq
      rw [hq0, map_zero, Submodule.coe_zero] at h1
      exact h1.symm
    rw [hy0]
    exact Submodule.zero_mem ⊥
  have hP5 : gradedAltProdDeg toyGraded toyGraded 5 = ⊥ := by
    change P.deg 5 = ⊥
    rw [← φ.map_deg 5, hG5, Submodule.map_bot]
  let z₅ : AltProdSpace ℚ toyGraded.Carrier toyGraded.Carrier :=
    altInj ℚ toyGraded.Carrier toyGraded.Carrier false 4 (e₀Word false 4)
  have hz₅_mem : z₅ ∈ gradedAltProdDeg toyGraded toyGraded 5 :=
    Submodule.mem_iSup_of_mem (false, 4) ⟨e₀Word false 4, e₀Word_mem_deg 4 false, rfl⟩
  rw [hP5] at hz₅_mem
  have hz₅_zero : z₅ = 0 := (Submodule.mem_bot ℚ).mp hz₅_mem
  have hw_zero : e₀Word false 4 = 0 := by
    have h1 : z₅ (false, 4) = 0 := by rw [hz₅_zero]; rfl
    have h2 : z₅ (false, 4) = e₀Word false 4 :=
      DirectSum.of_eq_same (β := fun q : Bool × ℕ =>
        (altSummand ℚ toyGraded.Carrier toyGraded.Carrier q.1 q.2).Carrier)
        (false, 4) (e₀Word false 4)
    exact h2.symm.trans h1
  have hone : (1 : ℚ) = 0 := by
    rw [← evalSummand_e₀Word 4 false, hw_zero, map_zero]
  exact one_ne_zero hone

end Counterexample

end Mo328301Disproof

/-- The filtration `F_k(C₁ ⊓ C₂) = ∑_{p + q = k} (F_p C₁ ⊓ F_q C₂)` does not yield an associated
graded `k`-coalgebra isomorphic to `Gr(C₁) ⊓ Gr(C₂)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328301.main) :=
  Mo328301Disproof.refute_main
