import OMAStatements.S_mo_40991
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
A nonamenable Tarski monster of prime exponent has no nontrivial finite quotient.
For such a target, restricting a cover to finitely many lifts makes the kernel
profinitely dense and ensures that it contains every prime power. The remaining
obstruction is an amenability criterion for this specific type of dense kernel.
-/

namespace OMA.R_mo_40991_R1

open OMA.S_mo_40991

private theorem amenable_of_surjective {H G : Type} [Group H] [Group G]
    (f : H →* G) (hf : Function.Surjective f) (hH : IsAmenable H) : IsAmenable G := by
  obtain ⟨μ, hnonneg, huniv, hadd, hinv⟩ := hH
  refine ⟨fun s => μ (f ⁻¹' s), fun s => hnonneg _, huniv, ?_, ?_⟩
  · intro s t hd
    exact hadd _ _ (hd.preimage f)
  · intro g s
    obtain ⟨h, rfl⟩ := hf g
    have heq : f ⁻¹' ((fun x => f h * x) '' s) =
        (fun x => h * x) '' (f ⁻¹' s) := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        refine ⟨h⁻¹ * x, ?_, by simp⟩
        change f (h⁻¹ * x) ∈ s
        rw [map_mul, map_inv, ← hxy, inv_mul_cancel_left]
        exact hy
      · rintro ⟨y, hy, rfl⟩
        exact ⟨f y, hy, (map_mul f h y).symm⟩
    change μ (f ⁻¹' ((fun x => f h * x) '' s)) = μ (f ⁻¹' s)
    rw [heq, hinv]

private theorem amenable_subgroup {H : Type} [Group H] (K : Subgroup H)
    (hH : IsAmenable H) : IsAmenable K := by
  classical
  let coset : H → Quotient (QuotientGroup.rightRel K) := Quotient.mk _
  let rep : Quotient (QuotientGroup.rightRel K) → H := Quotient.out
  have hrep (x : H) : x * (rep (coset x))⁻¹ ∈ K :=
    QuotientGroup.rightRel_apply.1 (Quotient.exact (Quotient.out_eq (coset x)))
  let f (x : H) : K := ⟨x * (rep (coset x))⁻¹, hrep x⟩
  have equivariant (k : K) (x : H) : f ((k : H) * x) = k * f x := by
    have hc : coset ((k : H) * x) = coset x :=
      Quotient.sound (QuotientGroup.rightRel_apply.2 (by
        simpa [mul_assoc] using K.inv_mem k.property))
    apply Subtype.ext
    change ((k : H) * x) * (rep (coset ((k : H) * x)))⁻¹ =
      (k : H) * (x * (rep (coset x))⁻¹)
    rw [hc, mul_assoc]
  obtain ⟨μ, hnonneg, huniv, hadd, hinv⟩ := hH
  refine ⟨fun s => μ (f ⁻¹' s), fun s => hnonneg _, huniv, ?_, ?_⟩
  · intro s t hd
    exact hadd _ _ (hd.preimage f)
  · intro k s
    have heq : f ⁻¹' ((fun x => k * x) '' s) =
        (fun x => (k : H) * x) '' (f ⁻¹' s) := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        refine ⟨(↑k⁻¹ : H) * x, ?_, by simp⟩
        change f ((↑k⁻¹ : H) * x) ∈ s
        rw [equivariant, ← hxy, inv_mul_cancel_left]
        exact hy
      · rintro ⟨y, hy, rfl⟩
        exact ⟨f y, hy, (equivariant k y).symm⟩
    change μ (f ⁻¹' ((fun x => k * x) '' s)) = μ (f ⁻¹' s)
    rw [heq, hinv]

private theorem residuallyFinite_subgroup {H : Type} [Group H] (D : Subgroup H)
    (hH : IsResiduallyFinite H) : IsResiduallyFinite D := by
  intro x hx
  have hne : (x : H) ≠ 1 := fun he => hx (Subtype.ext he)
  obtain ⟨M, hM, hfin, hxM⟩ := hH x hne
  let _ : M.Normal := hM
  let f := (QuotientGroup.mk' M).comp D.subtype
  refine ⟨f.ker, inferInstance, ?_, ?_⟩
  · exact Finite.of_injective _ (QuotientGroup.quotientKerEquivRange f).injective
  · intro hmem
    exact hxM ((QuotientGroup.eq_one_iff x.val).1 (MonoidHom.mem_ker.1 hmem))

private theorem finitelyGenerated_lift {H G : Type} [Group H] [Group G]
    (hG : Group.FG G) (f : H →* G) (hf : Function.Surjective f) :
    ∃ D : Subgroup H, Group.FG D ∧ Function.Surjective (f.comp D.subtype) := by
  classical
  obtain ⟨s, hs, hsf⟩ := Group.fg_iff.1 hG
  obtain ⟨lift, hlift⟩ := hf.hasRightInverse
  let D := Subgroup.closure (lift '' s)
  refine ⟨D, (Group.fg_iff_subgroup_fg D).2 ?_, ?_⟩
  · exact (Subgroup.fg_iff D).2 ⟨lift '' s, rfl, hsf.image lift⟩
  · have himage : f '' (lift '' s) = s := by
      rw [Set.image_image]
      have hcomp : (fun x => f (lift x)) = id := funext hlift
      simpa only [hcomp, Set.image_id]
    have hmap : D.map f = ⊤ := by
      rw [show D = Subgroup.closure (lift '' s) from rfl, f.map_closure, himage, hs]
    intro g
    have hg : g ∈ D.map f := hmap.symm ▸ Subgroup.mem_top g
    obtain ⟨d, hd, hfg⟩ := Subgroup.mem_map.1 hg
    exact ⟨⟨d, hd⟩, hfg⟩

private theorem kernel_dense {H G : Type} [Group H] [Group G]
    (hG : ∀ (F : Type) [Group F] [Finite F] (f : G →* F) (g : G), f g = 1)
    (f : H →* G) (hf : Function.Surjective f) (M : Subgroup H) [M.Normal]
    (hM : Finite (H ⧸ M)) : f.ker ⊔ M = ⊤ := by
  let _ : Finite (H ⧸ M) := hM
  let K : Subgroup H := f.ker ⊔ M
  let _ : K.Normal := Subgroup.sup_normal _ _
  have hMK : M ≤ K := le_sup_right
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  let q := QuotientGroup.map f.ker K (MonoidHom.id H) le_sup_left
  have hsurj : Function.Surjective
      (QuotientGroup.map M K (MonoidHom.id H) hMK) := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K y
    exact ⟨QuotientGroup.mk' M x, rfl⟩
  let _ : Finite (H ⧸ K) := Finite.of_surjective _ hsurj
  let g : G →* H ⧸ K := q.comp e.symm.toMonoidHom
  apply top_unique
  intro x _
  apply (QuotientGroup.eq_one_iff x).1
  have hx := hG (H ⧸ K) g (e (QuotientGroup.mk' f.ker x))
  change q (e.symm (e (QuotientGroup.mk' f.ker x))) = 1 at hx
  rw [e.symm_apply_apply] at hx
  exact hx

/-- The properties needed from a prime-exponent Tarski monster.
See A. Yu. Olʹshanskii, *Geometry of Defining Relations in Groups* (1991). -/
def H1 : Prop :=
  ∃ (p : ℕ) (_ : Nat.Prime p) (G : Type) (_ : Group G),
    Group.FG G ∧ (∀ g : G, g ^ p = 1) ∧ ¬ IsAmenable G ∧
      ∀ (F : Type) [Group F] [Finite F] (f : G →* F) (g : G), f g = 1

/-- A dense-kernel criterion restricted to finitely generated residually finite groups
and to amenable kernels containing all powers of a fixed prime exponent. -/
def H2 : Prop :=
  ∀ (p : ℕ) (_ : Nat.Prime p) (H : Type) [Group H] (K : Subgroup H) [K.Normal],
    Group.FG H → IsResiduallyFinite H → IsAmenable K →
    (∀ h : H, h ^ p ∈ K) →
    (∀ (M : Subgroup H) [M.Normal], Finite (H ⧸ M) → K ⊔ M = ⊤) →
    IsAmenable H

/-- An amenability obstruction for prime-power kernels implies the exact root. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_40991.main := by
  intro hWitness hCriterion
  obtain ⟨p, hp, G, instG, hFG, hexp, hG, hFinite⟩ := hWitness
  refine ⟨G, instG, ?_⟩
  rintro ⟨H, instH, N, hN, hRF, hAmenable, ⟨e⟩⟩
  let _ : N.Normal := hN
  let f : H →* G := e.toMonoidHom.comp (QuotientGroup.mk' N)
  have hf : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective N)
  obtain ⟨D, hD, hq⟩ := finitelyGenerated_lift hFG f hf
  let q := f.comp D.subtype
  let intoN : q.ker →* N :=
    { toFun := fun d => ⟨d.val.val, by
        apply (QuotientGroup.eq_one_iff d.val.val).1
        exact e.injective (by simpa [q, f] using MonoidHom.mem_ker.1 d.property)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hinj : Function.Injective intoN := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun n : N => (n : H)) h))
  let eN := MonoidHom.ofInjective hinj
  have hK : IsAmenable q.ker :=
    amenable_of_surjective eN.symm.toMonoidHom eN.symm.surjective
      (amenable_subgroup intoN.range hAmenable)
  exact hG (amenable_of_surjective q hq
    (hCriterion p hp D q.ker hD (residuallyFinite_subgroup D hRF) hK
      (fun d => MonoidHom.mem_ker.2 (by rw [map_pow, hexp]))
      (fun M _ hM => kernel_dense hFinite q hq M hM)))

end OMA.R_mo_40991_R1
