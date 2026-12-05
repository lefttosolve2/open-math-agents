import OMAStatements.S_mo_379036
import Mathlib

open IsLocalRing

instance OMA.henZ2 : HenselianLocalRing ℤ_[2] where
  is_henselian f hf a₀ h₁ h₂ :=
    HenselianRing.is_henselian f hf a₀ h₁ (h₂.map _)

abbrev OMA.RR : Type := Localization.Away (2 : ℤ_[2])
abbrev OMA.SS : Type := Localization.Away (0 : OMA.RR)

instance OMA.ftR : Algebra.FiniteType ℤ_[2] OMA.RR :=
  haveI : Algebra.FinitePresentation ℤ_[2] OMA.RR := IsLocalization.Away.finitePresentation (2 : ℤ_[2])
  Algebra.FiniteType.of_finitePresentation

instance OMA.smS : Algebra.Smooth OMA.RR OMA.SS :=
  Algebra.Smooth.of_isLocalization_Away (0 : OMA.RR)

instance OMA.ftS : Algebra.FiniteType ℤ_[2] OMA.SS :=
  Algebra.FiniteType.trans (S := OMA.RR) inferInstance inferInstance

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379036.main) := by
  intro h
  have hS : Subsingleton OMA.SS := by
    have hu : IsUnit (algebraMap OMA.RR OMA.SS 0) := IsLocalization.Away.algebraMap_isUnit (0 : OMA.RR)
    rw [map_zero] at hu
    exact (subsingleton_or_nontrivial OMA.SS).resolve_right (fun hn => not_isUnit_zero hu)
  have hJ : (maximalIdeal ℤ_[2]).map (algebraMap ℤ_[2] OMA.RR) = ⊤ := by
    apply Ideal.eq_top_of_isUnit_mem _ (x := algebraMap ℤ_[2] OMA.RR 2)
    · exact Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 (by exact_mod_cast PadicInt.p_nonunit (p := 2)))
    · exact IsLocalization.Away.algebraMap_isUnit (2 : ℤ_[2])
  have hQ : Subsingleton (OMA.RR ⧸ (maximalIdeal ℤ_[2]).map (algebraMap ℤ_[2] OMA.RR)) :=
    Ideal.Quotient.subsingleton_iff.2 hJ
  obtain ⟨g, hg⟩ := h ℤ_[2] OMA.RR OMA.SS
    ⟨{ toFun := fun _ => 0, map_one' := Subsingleton.elim _ _, map_mul' := fun _ _ => Subsingleton.elim _ _,
       map_zero' := rfl, map_add' := fun _ _ => Subsingleton.elim _ _ }, RingHom.ext fun x => Subsingleton.elim _ _⟩
  have h01 : (0 : OMA.RR) = 1 := by
    rw [← map_zero g, ← map_one g]
    exact congrArg g (Subsingleton.elim _ _)
  have hinj : Function.Injective (algebraMap ℤ_[2] OMA.RR) :=
    IsLocalization.injective OMA.RR (powers_le_nonZeroDivisors_of_noZeroDivisors (x := (2 : ℤ_[2])) two_ne_zero)
  have : (0 : ℤ_[2]) = 1 := hinj (by rw [map_zero, map_one]; exact h01)
  exact zero_ne_one this
