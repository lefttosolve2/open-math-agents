import OMAStatements.S_mo_198735
import Mathlib
namespace OMA
universe u
noncomputable abbrev K := HahnSeries ℚ (ULift.{u} ℚ)
noncomputable abbrev V : ValuationSubring K.{u} :=
  (AddValuation.toValuation (HahnSeries.addVal ℚ (ULift.{u} ℚ))).valuationSubring
noncomputable def t (q : ℚ) (hq : 0 ≤ q) : V.{u} :=
  ⟨HahnSeries.single q 1, by
    rw [Valuation.mem_valuationSubring_iff]
    change (0 : WithTop ℚ) ≤ (HahnSeries.single q (1 : ULift.{u} ℚ)).orderTop
    rw [HahnSeries.orderTop_single one_ne_zero]
    exact_mod_cast hq⟩
lemma t_mem (q : ℚ) (hq : 0 < q) : t.{u} q hq.le ∈ IsLocalRing.maximalIdeal V.{u} := by
  apply ValuationSubring.coe_mem_nonunits_iff.mp
  apply (V.mem_nonunits_iff_or).mpr
  right
  have hinv : (HahnSeries.single q (1 : ULift.{u} ℚ))⁻¹ = HahnSeries.single (-q) 1 := by
    apply inv_eq_of_mul_eq_one_right
    simp [HahnSeries.single_mul_single]
  change (HahnSeries.single q (1 : ULift.{u} ℚ))⁻¹ ∉ V
  rw [hinv, Valuation.mem_valuationSubring_iff]
  change ¬ (0 : WithTop ℚ) ≤ (HahnSeries.single (-q) (1 : ULift.{u} ℚ)).orderTop
  rw [HahnSeries.orderTop_single one_ne_zero]
  exact_mod_cast (not_le.mpr (neg_neg_of_pos hq))
lemma t_ne : t.{u} 1 (by norm_num) ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  exact HahnSeries.single_ne_zero one_ne_zero this
lemma t_mem_pow (n : ℕ) : t.{u} 1 (by norm_num) ∈ (IsLocalRing.maximalIdeal V.{u}) ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    have hp : (0 : ℚ) < 1 / (n + 1 : ℚ) := by positivity
    have he : (t.{u} (1 / (n + 1 : ℚ)) hp.le) ^ (n + 1) = t.{u} 1 (by norm_num) := by
      apply Subtype.ext
      change (HahnSeries.single (1 / (n + 1 : ℚ)) (1 : ULift.{u} ℚ)) ^ (n + 1) = HahnSeries.single 1 1
      rw [HahnSeries.single_pow]
      congr 1
      · simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp
      · simp
    rw [← he]
    exact Ideal.pow_mem_pow (t_mem _ hp) _
lemma t_mem_smul (n : ℕ) : t.{u} 1 (by norm_num) ∈ (IsLocalRing.maximalIdeal V.{u}) ^ n • (⊤ : Submodule V.{u} V.{u}) := by
  simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using t_mem_pow.{u} n
lemma not_noeth : ¬ IsNoetherianRing V.{u} := by
  intro h
  letI := h
  have hh : IsHausdorff (IsLocalRing.maximalIdeal V.{u}) V.{u} :=
    IsHausdorff.of_le_jacobson _ _ (by
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top])
  exact t_ne (hh.haus _ (fun n => SModEq.zero.mpr (t_mem_smul n)))
end OMA
open OMA in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198735.main) := by
  intro h
  have hi := (h V not_noeth).injective
  apply t_ne
  apply hi
  rw [map_zero, AdicCompletion.algebraMap_apply]
  apply AdicCompletion.ext
  intro n
  rw [AdicCompletion.of_apply]
  change (Submodule.Quotient.mk (t 1 (by norm_num))) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr (t_mem_smul n)
