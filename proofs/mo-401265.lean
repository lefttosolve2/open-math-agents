import OMAStatements.S_mo_401265
open OMA.S_mo_401265
open scoped LaurentSeries
namespace OMAAux_S_mo_401265
open scoped LaurentSeries
theorem main_aux : ∀ (k : Type) [Field k] [Finite k] (p : ℕ) [Fact (Nat.Prime p)] [CharP k p],
    let K := k⸨X⸩
    let x : K := HahnSeries.single 1 1
    ∃ a : AlgebraicClosure K,
      a ^ p = algebraMap K (AlgebraicClosure K) x ∧
      let L := IntermediateField.adjoin K {a}
      ¬ ∃ D : Derivation ℤ L L, ∀ f : K,
        D (algebraMap K L f) = algebraMap K L (LaurentSeries.hasseDeriv k 1 f)  := by
  intro k _ _ p _ _ K x
  have hp : Nat.Prime p := Fact.out
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) x) hp.pos
  refine ⟨a, ha, ?_⟩
  intro L
  rintro ⟨D, hD⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have haL : a ∈ L := IntermediateField.mem_adjoin_simple_self K a
  have hpow : (⟨a, haL⟩ : L) ^ p = algebraMap K L x := by
    apply Subtype.ext
    exact ha
  have hx : LaurentSeries.hasseDeriv k 1 x = 1 := by
    ext n
    rw [LaurentSeries.hasseDeriv_coeff]
    by_cases hn : n = 0
    · subst hn
      simp [x]
    · have h1 : n + ((1 : ℕ) : ℤ) ≠ 1 := by
        push_cast
        omega
      simp only [x]
      rw [HahnSeries.coeff_single_of_ne h1, smul_zero, HahnSeries.coeff_one, if_neg hn]
  have h1 := hD x
  rw [← hpow, Derivation.leibniz_pow, hx, map_one] at h1
  rw [← Nat.cast_smul_eq_nsmul L p, CharP.cast_eq_zero L p, zero_smul] at h1
  exact zero_ne_one h1
end OMAAux_S_mo_401265

theorem OMA.solution : type_of% @OMA.S_mo_401265.main := by exact @OMAAux_S_mo_401265.main_aux
