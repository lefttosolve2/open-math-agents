import OMAStatements.S_mo_457170
import Mathlib

namespace OMA.X_mo_457170

open Polynomial

lemma key (p : ℕ) [Fact p.Prime] (x y : ℚ_[p]) (hxy : x ≠ y) :
    ∃ f g : Polynomial ℚ_[p],
      IsCoprime f g ∧
      OMA.S_mo_457170.rationalTrace f g ∪ OMA.S_mo_457170.rationalTrace g f = Set.univ ∧
      Disjoint (OMA.S_mo_457170.rationalTrace f g) (OMA.S_mo_457170.rationalTrace g f) ∧
      x ∈ OMA.S_mo_457170.rationalTrace f g ∧ y ∈ OMA.S_mo_457170.rationalTrace g f := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  set v : ℤ := (y - x).valuation with hv
  have hnc : ‖((p : ℚ_[p]) ^ (2 * v + 1))‖ = (p : ℝ) ^ (-(2 * v + 1)) := by
    rw [norm_zpow, Padic.norm_p]
    exact inv_zpow' _ _
  have hny : ‖y - x‖ = (p : ℝ) ^ (-v) := Padic.norm_eq_zpow_neg_valuation hyx
  have hfe : ∀ z : ℚ_[p], ‖((X - C x) ^ 2 : Polynomial ℚ_[p]).eval z‖ = ‖z - x‖ ^ 2 := by
    intro z; simp [norm_pow]
  have hc0 : ((p : ℚ_[p]) ^ (2 * v + 1)) ≠ 0 := zpow_ne_zero _ hpne
  have hcpos : 0 < ‖((p : ℚ_[p]) ^ (2 * v + 1))‖ := norm_pos_iff.mpr hc0
  have hdisj : ∀ z : ℚ_[p], ‖z - x‖ ^ 2 ≠ ‖((p : ℚ_[p]) ^ (2 * v + 1))‖ := by
    intro z h
    by_cases hz : z - x = 0
    · rw [hz, norm_zero, hnc] at h
      linarith [zpow_pos hp0 (-(2 * v + 1))]
    · rw [Padic.norm_eq_zpow_neg_valuation hz, hnc, ← zpow_natCast, ← zpow_mul] at h
      have := zpow_right_injective₀ hp0 hp1.ne' h
      push_cast at this
      omega
  refine ⟨(X - C x) ^ 2, C ((p : ℚ_[p]) ^ (2 * v + 1)), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, C (((p : ℚ_[p]) ^ (2 * v + 1))⁻¹), ?_⟩
    rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hc0, C_1]
  · apply Set.eq_univ_of_forall
    intro z
    simp only [OMA.S_mo_457170.rationalTrace, Set.mem_union, Set.mem_ofPred_eq]
    exact le_total _ _
  · rw [Set.disjoint_left]
    intro z h1 h2
    simp only [OMA.S_mo_457170.rationalTrace, Set.mem_ofPred_eq, hfe, eval_C] at h1 h2
    exact hdisj z (le_antisymm h1 h2)
  · simp only [OMA.S_mo_457170.rationalTrace, Set.mem_ofPred_eq, hfe, eval_C, sub_self]
    simpa using hcpos.le
  · simp only [OMA.S_mo_457170.rationalTrace, Set.mem_ofPred_eq, hfe, eval_C]
    rw [hny, hnc, ← zpow_natCast, ← zpow_mul]
    apply zpow_le_zpow_right₀ hp1.le
    push_cast
    omega

end OMA.X_mo_457170

theorem OMA.solution : type_of% @OMA.S_mo_457170.main := by
  intro p _
  refine ⟨?_, ?_, ?_⟩
  · have : IrreducibleSpace (PrimeSpectrum (Polynomial ℚ_[p])) := inferInstance
    infer_instance
  · exact Infinite.of_injective (Nat.cast : ℕ → ℚ_[p]) Nat.cast_injective
  · intro x y h
    exact OMA.X_mo_457170.key p x y h
