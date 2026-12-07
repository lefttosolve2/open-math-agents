import OMAStatements.S_mo_474481
import Mathlib

-- Disproof: n = 2, m = -2, K = Q(zeta_8) with a = zeta - zeta^3, b = zeta + zeta^3 (a^2 = 2, b^2 = -2);
-- the integers of K are Z[zeta], hence O[zeta] for O the integers of Q(a), but 2 and -2 are not coprime.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_474481

/-- The cyclotomic field `Q(zeta_8)`. -/
abbrev K8 : Type := CyclotomicField 8 ℚ

end OMA.P_mo_474481

open NumberField OMA.P_mo_474481 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474481.main) := by
  intro h
  have : IsCyclotomicExtension {8} ℚ K8 := CyclotomicField.isCyclotomicExtension 8 ℚ
  let ζ : K8 := IsCyclotomicExtension.zeta 8 ℚ K8
  have hζ : IsPrimitiveRoot ζ 8 := IsCyclotomicExtension.zeta_spec 8 ℚ K8
  have h4 : ζ ^ 4 = -1 := by
    have h8 : ζ ^ 8 = 1 := hζ.pow_eq_one
    have hne : ζ ^ 4 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have hm : (ζ ^ 4 - 1) * (ζ ^ 4 + 1) = 0 := by
      have e : (ζ ^ 4 - 1) * (ζ ^ 4 + 1) = ζ ^ 8 - 1 := by ring
      rw [e, h8, sub_self]
    rcases mul_eq_zero.1 hm with h' | h'
    · exact absurd (sub_eq_zero.1 h') hne
    · exact eq_neg_of_add_eq_zero_left h'
  let a : K8 := ζ - ζ ^ 3
  let b : K8 := ζ + ζ ^ 3
  have ha : a ^ 2 = ((2 : ℤ) : K8) := by
    have e : a ^ 2 = ζ ^ 2 - 2 * ζ ^ 4 + ζ ^ 4 * ζ ^ 2 := by ring
    rw [e, h4]; push_cast; ring
  have hb : b ^ 2 = ((-2 : ℤ) : K8) := by
    have e : b ^ 2 = ζ ^ 2 + 2 * ζ ^ 4 + ζ ^ 4 * ζ ^ 2 := by ring
    rw [e, h4]; push_cast; ring
  have htop : IntermediateField.adjoin ℚ {a, b} = ⊤ := by
    have ha' : a ∈ IntermediateField.adjoin ℚ ({a, b} : Set K8) :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hb' : b ∈ IntermediateField.adjoin ℚ ({a, b} : Set K8) :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hz : ζ ∈ IntermediateField.adjoin ℚ ({a, b} : Set K8) := by
      have e : ζ = (a + b) / 2 := by
        simp only [a, b]; ring
      rw [e]
      exact div_mem (add_mem ha' hb') (ofNat_mem _ 2)
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin ℚ ({ζ} : Set K8) := by
      rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ]; trivial
    exact (Algebra.adjoin_le (Set.singleton_subset_iff.2 hz) :
      Algebra.adjoin ℚ ({ζ} : Set K8) ≤
        (IntermediateField.adjoin ℚ ({a, b} : Set K8)).toSubalgebra) hx
  have hmono : ∃ θ : 𝓞 K8, ∀ x : 𝓞 K8, ∃ p : Polynomial (𝓞 K8),
      (∀ i, (p.coeff i : K8) ∈ IntermediateField.adjoin ℚ {a}) ∧ p.eval θ = x := by
    refine ⟨hζ.toInteger, fun x => ?_⟩
    have hx : x ∈ Algebra.adjoin ℤ ({hζ.toInteger} : Set (𝓞 K8)) := by
      rw [IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨q, rfl⟩ := hx
    refine ⟨q.map (Int.castRingHom (𝓞 K8)), fun i => ?_, ?_⟩
    · rw [Polynomial.coeff_map, eq_intCast]
      exact intCast_mem _ _
    · rw [Polynomial.eval_map]
      simp [Polynomial.aeval_def, algebraMap_int_eq]
  have hsq2 : Squarefree (2 : ℤ) := Int.prime_two.squarefree
  have hsqm2 : Squarefree (-2 : ℤ) := Int.prime_two.neg.squarefree
  obtain ⟨u, v, huv⟩ := h 2 (-2) hsq2 hsqm2 (by norm_num) (by norm_num) (by norm_num) K8 a b ha hb
    htop hmono
  omega
