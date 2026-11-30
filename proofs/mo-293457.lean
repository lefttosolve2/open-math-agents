import OMAStatements.S_mo_293457
import Mathlib

open scoped BigOperators MonoidAlgebra Classical

namespace OMA.P_mo_293457

open OMA.S_mo_293457

variable {G : Type*} [Group G] [Fintype G]
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

private noncomputable def uniform (G : Type*) [Group G] [Fintype G] : ℂ[G] :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun _ => (Fintype.card G : ℂ)⁻¹)

private theorem coeff_uniform (g : G) : (uniform G).coeff g = (Fintype.card G : ℂ)⁻¹ := rfl

private theorem lift_eq_sum (ρ : Representation ℂ G W) (x : ℂ[G]) :
    ρ.asAlgebraHom x = ∑ g : G, x.coeff g • ρ g := by
  rw [ρ.asAlgebraHom_def, MonoidAlgebra.lift_apply]
  exact Finsupp.sum_fintype _ _ (fun _ => zero_smul _ _)

private theorem trace_lift (V : FDRep ℂ G) (x : ℂ[G]) :
    LinearMap.trace ℂ V (Representation.asAlgebraHom V.ρ x) = ∑ g : G, x.coeff g * V.character g := by
  rw [lift_eq_sum, map_sum]
  simp [FDRep.character, smul_eq_mul]

omit [Fintype G] in
private theorem trace_scalar (V : FDRep ℂ G) (z : ℂ) :
    LinearMap.trace ℂ V (algebraMap ℂ (Module.End ℂ V) z) =
      z * (Module.finrank ℂ V : ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one, smul_eq_mul]

omit [Fintype G] in
private theorem single_comm (x : ℂ[G])
    (hx : ∀ g h : G, x.coeff (h * g * h⁻¹) = x.coeff g) (h : G) :
    x * MonoidAlgebra.single h 1 = MonoidAlgebra.single h 1 * x := by
  apply MonoidAlgebra.ext
  ext g
  simp only [MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply,
    mul_one, one_mul]
  simpa [mul_assoc] using hx (h⁻¹ * g) h

omit [Fintype G] in
private theorem exists_scalar (ρ : Representation ℂ G W) [FiniteDimensional ℂ W]
    [Representation.IsIrreducible ρ] (x : ℂ[G])
    (hx : ∀ g h : G, x.coeff (h * g * h⁻¹) = x.coeff g) :
    ∃ z : ℂ, ρ.asAlgebraHom x = algebraMap ℂ (Module.End ℂ W) z := by
  let A : Representation.IntertwiningMap ρ ρ :=
    { toLinearMap := ρ.asAlgebraHom x
      isIntertwining' := fun g => by
        change ρ.asAlgebraHom x * ρ g = ρ g * ρ.asAlgebraHom x
        simpa only [map_mul, Representation.asAlgebraHom_single_one] using
          congrArg ρ.asAlgebraHom (single_comm x hx g) }
  obtain ⟨z, hz⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 A
  refine ⟨z, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact (congrArg Representation.IntertwiningMap.toLinearMap hz).symm

private theorem action_eq_ratio (V : FDRep ℂ G) [Representation.IsIrreducible V.ρ] (Q : ℂ[G])
    (hq : ∀ g h : G, Q.coeff (h * g * h⁻¹) = Q.coeff g) :
    Representation.asAlgebraHom V.ρ Q = algebraMap ℂ (Module.End ℂ V) (characterRatio Q V) := by
  obtain ⟨z, hz⟩ := exists_scalar V.ρ Q hq
  have hModule : Nontrivial (Representation.asModule V.ρ) :=
    IsSimpleModule.nontrivial ℂ[G] (Representation.asModule V.ρ)
  haveI : Nontrivial V :=
    @Equiv.nontrivial _ _ (Representation.asModuleEquiv V.ρ).toEquiv.symm hModule
  have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
  have hz' : characterRatio Q V = z := by
    rw [characterRatio, ← trace_lift, hz, trace_scalar, mul_div_cancel_right₀ _ hd]
  rw [hz', hz]

private theorem action_trivial (ρ : Representation ℂ G W) [ρ.IsTrivial] (x : ℂ[G]) :
    ρ.asAlgebraHom x = algebraMap ℂ (Module.End ℂ W) (∑ g : G, x.coeff g) := by
  rw [lift_eq_sum, Algebra.algebraMap_eq_smul_one, Finset.sum_smul]
  simp only [ρ.isTrivial_def, Module.End.one_eq_id]

private theorem action_uniform_zero (V : FDRep ℂ G) [Representation.IsIrreducible V.ρ]
    (hV : ¬ Representation.IsTrivial V.ρ) : Representation.asAlgebraHom V.ρ (uniform G) = 0 := by
  obtain ⟨z, hz⟩ := exists_scalar V.ρ (uniform G) (by simp only [coeff_uniform, implies_true])
  have hz0 : z = 0 := by
    by_contra hne
    apply hV
    constructor
    intro g
    have hu : MonoidAlgebra.single g 1 * uniform G = uniform G := by
      apply MonoidAlgebra.ext
      ext h
      simp only [MonoidAlgebra.coeff_single_mul_apply, one_mul, coeff_uniform]
    have hfix := congrArg (Representation.asAlgebraHom V.ρ) hu
    rw [map_mul, Representation.asAlgebraHom_single_one, hz,
      Algebra.algebraMap_eq_smul_one] at hfix
    ext v
    have hv := LinearMap.congr_fun hfix v
    simp only [Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_smul] at hv
    simpa [smul_smul, hne] using congrArg (fun w : V => z⁻¹ • w) hv
  rw [hz, hz0, map_zero]

theorem character_sum (Q : ℂ[G]) (k : ℕ) (V : FDRep ℂ G) [Representation.IsIrreducible V.ρ]
    (hmass : ∑ g : G, Q.coeff g = 1)
    (hq : ∀ g h : G, Q.coeff (h * g * h⁻¹) = Q.coeff g) :
    ∑ g : G, V.character g * ((Q ^ k).coeff g - (Fintype.card G : ℂ)⁻¹) =
      if Representation.IsTrivial V.ρ then 0 else characterRatio Q V ^ k * (Module.finrank ℂ V : ℂ) := by
  have htrace : ∑ g : G, V.character g * ((Q ^ k).coeff g - (Fintype.card G : ℂ)⁻¹) =
      LinearMap.trace ℂ V (Representation.asAlgebraHom V.ρ (Q ^ k - uniform G)) := by
    rw [trace_lift]
    apply Finset.sum_congr rfl
    intro g _
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_uniform, mul_comm]
  rw [htrace, map_sub, map_pow]
  by_cases hV : Representation.IsTrivial V.ρ
  · haveI := hV
    have hU : ∑ g : G, (uniform G).coeff g = 1 := by
      simp [coeff_uniform, Fintype.card_ne_zero]
    rw [if_pos hV, action_trivial V.ρ Q, hmass, action_trivial V.ρ (uniform G), hU]
    simp
  · rw [if_neg hV, action_eq_ratio V Q hq, action_uniform_zero V hV, sub_zero,
      ← map_pow, trace_scalar]

end OMA.P_mo_293457

theorem OMA.solution : type_of% @OMA.S_mo_293457.main := by
  intro G _ _ ι _ Q k V _ a f _ hmass hclass hf
  have hs : (∑ g : G, f g * ((Q ^ k).coeff g - (Fintype.card G : ℂ)⁻¹)) =
      ∑ i : ι, a i * ∑ g : G, (V i).character g *
        ((Q ^ k).coeff g - (Fintype.card G : ℂ)⁻¹) := by
    simp_rw [hf, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hs]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [OMA.P_mo_293457.character_sum Q k (V i) hmass hclass]
  split_ifs <;> simp [norm_pow, mul_assoc]
