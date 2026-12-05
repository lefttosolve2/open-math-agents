import OMAStatements.S_mo_511454
import Mathlib

namespace OMA.D511454

open MonoidAlgebra TensorProduct

/-- The group `(ℤ/2)²`, realised as `ℤˣ × ℤˣ`. -/
abbrev G : Type := ℤˣ × ℤˣ

/-- The group algebra of `G`. -/
abbrev H : Type := MonoidAlgebra ℂ G

/-- The twisted star: conjugate the coefficients and swap the two factors of `G`. -/
noncomputable def starHom : H →+* H :=
  (mapDomainRingHom ℂ (MulEquiv.prodComm : ℤˣ × ℤˣ ≃* ℤˣ × ℤˣ).toMonoidHom).comp
    (mapRingHom G (starRingEnd ℂ))

lemma starHom_single (g : G) (c : ℂ) :
    starHom (single g c) = single g.swap (star c) := by
  simp [starHom]

lemma starHom_starHom (x : H) : starHom (starHom x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g c => simp [starHom_single]

noncomputable instance instStarRingH : StarRing H where
  star := starHom
  star_involutive := starHom_starHom
  star_mul a b := by
    show starHom (a * b) = starHom b * starHom a
    rw [map_mul, mul_comm]
  star_add a b := map_add starHom a b

lemma star_single (g : G) (c : ℂ) :
    star (single g c : H) = single g.swap (star c) := starHom_single g c

instance instStarModuleH : StarModule ℂ H where
  star_smul c x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single g r => simp [star_single]

lemma kac : OMA.S_mo_511454.IsKacAlgebra H := by
  refine ⟨inferInstance, fun a => ?_⟩
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [star_add, map_add, hx, hy]
  | single g c => simp [star_single]

/-- The inclusion of the group algebra of the first factor. -/
noncomputable def φ : MonoidAlgebra ℂ ℤˣ →ₐ[ℂ] H :=
  mapDomainAlgHom ℂ ℂ (MonoidHom.inl ℤˣ ℤˣ)

lemma φ_single (g : ℤˣ) (c : ℂ) : φ (single g c) = single (g, 1) c := by
  simp [φ]

/-- The group algebra of the first factor, as a subalgebra. -/
noncomputable def K : Subalgebra ℂ H := φ.range

lemma coideal : OMA.S_mo_511454.IsLeftCoidealSubalgebra K := by
  rintro k ⟨x, rfl⟩
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by simp [ha, hb]⟩
  | single g c =>
    refine ⟨(single (g, 1) 1 : H) ⊗ₜ[ℂ] (⟨single (g, 1) c, ⟨single g c, φ_single g c⟩⟩ : K), ?_⟩
    simp [φ_single]

end OMA.D511454

open OMA.D511454 MonoidAlgebra

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511454.main) := by
  intro h
  have h1 := h H kac K coideal (single ((-1 : ℤˣ), 1) 1) ⟨single (-1) 1, φ_single _ _⟩
  rw [star_single] at h1
  obtain ⟨x, hx⟩ := h1
  have h2 := congrArg (fun f : H => f.coeff (1, -1)) hx
  simp [φ, Finsupp.mapDomain_of_notMem_range] at h2
