import OMAStatements.S_mo_395670
namespace OMA.X_mo_395670
open Polynomial

abbrev K := AlgebraicClosure ℚ_[3]

theorem no_cube_root (x : ℚ_[3]) : x ^ 3 ≠ 3 := by
  intro h
  have hx : x ≠ 0 := by rintro rfl; norm_num at h
  have := congrArg Padic.valuation h
  rw [Padic.valuation_pow, Padic.valuation_ofNat] at this
  have h3 : padicValNat 3 3 = 1 := by simp
  rw [h3] at this
  omega

theorem no_sqrt (x : ℚ_[3]) : x ^ 2 ≠ -3 := by
  intro h
  have h4 : x ^ 4 = 9 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, h]; norm_num
  have hx : x ≠ 0 := by rintro rfl; norm_num at h4
  have := congrArg Padic.valuation h4
  rw [Padic.valuation_pow, Padic.valuation_ofNat] at this
  have h9 : padicValNat 3 9 = 2 := by
    rw [show (9:ℕ) = 3 ^ 2 by norm_num, padicValNat.prime_pow]
  rw [h9] at this
  omega

theorem irr3 : Irreducible (X ^ 3 - C (3 : ℚ_[3])) := by
  have hm : (X ^ 3 - C (3 : ℚ_[3])).Monic := monic_X_pow_sub_C _ (by norm_num)
  have hd : (X ^ 3 - C (3 : ℚ_[3])).natDegree = 3 := natDegree_X_pow_sub_C
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  rw [mem_roots hm.ne_zero, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
  exact no_cube_root x hx

theorem irr2 : Irreducible (X ^ 2 + C (3 : ℚ_[3])) := by
  have hm : (X ^ 2 + C (3 : ℚ_[3])).Monic := by monicity!
  have hd : (X ^ 2 + C (3 : ℚ_[3])).natDegree = 2 := by
    rw [natDegree_add_C, natDegree_X_pow]
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  rw [mem_roots hm.ne_zero, IsRoot, eval_add, eval_pow, eval_X, eval_C, add_eq_zero_iff_eq_neg] at hx
  exact no_sqrt x hx

theorem finrank_of (p : ℚ_[3][X]) (hirr : Irreducible p) (hm : p.Monic) (x : K)
    (hx : aeval x p = 0) :
    Module.finrank ℚ_[3] (IntermediateField.adjoin ℚ_[3] {x}) = p.natDegree ∧
    FiniteDimensional ℚ_[3] (IntermediateField.adjoin ℚ_[3] {x}) := by
  have hint : IsIntegral ℚ_[3] x := ⟨p, hm, hx⟩
  refine ⟨?_, IntermediateField.adjoin.finiteDimensional hint⟩
  rw [IntermediateField.adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic hirr hx hm]

theorem inf_bot (A B : IntermediateField ℚ_[3] K) [FiniteDimensional ℚ_[3] A]
    [FiniteDimensional ℚ_[3] B] (hA : Module.finrank ℚ_[3] A = 3)
    (hB : Module.finrank ℚ_[3] B = 2) : A ⊓ B = ⊥ := by
  have h1 := IntermediateField.finrank_dvd_of_le_right (K := ℚ_[3]) (inf_le_left : A ⊓ B ≤ A)
  have h2 := IntermediateField.finrank_dvd_of_le_right (K := ℚ_[3]) (inf_le_right : A ⊓ B ≤ B)
  rw [hA] at h1; rw [hB] at h2
  have h3 : Module.finrank ℚ_[3] ↥(A ⊓ B) ∣ Nat.gcd 3 2 := Nat.dvd_gcd h1 h2
  norm_num at h3
  exact h3

end OMA.X_mo_395670

open OMA.X_mo_395670 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_395670.main := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (X ^ 3 - C (3 : K)) (by
    rw [degree_X_pow_sub_C (by norm_num)]; norm_num)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (X ^ 2 + C (3 : K)) (by
    rw [degree_add_C (by rw [degree_X_pow]; norm_num), degree_X_pow]; norm_num)
  simp only [IsRoot, eval_sub, eval_add, eval_pow, eval_X, eval_C] at hα hβ
  have hα3 : α ^ 3 = 3 := by linear_combination hα
  have hβ2 : β ^ 2 = -3 := by linear_combination hβ
  have hα0 : α ≠ 0 := by rintro rfl; norm_num at hα3
  set γ : K := α * ((β - 1) / 2) with hγ
  have hb : (β - 1) ^ 3 = 8 := by linear_combination (β - 3) * hβ2
  have hγ3 : γ ^ 3 = 3 := by
    rw [hγ, mul_pow, div_pow, hb, hα3]; norm_num
  have aev3 : ∀ x : K, x ^ 3 = 3 → aeval x (X ^ 3 - C (3 : ℚ_[3])) = 0 := by
    intro x hx; simp only [map_sub, map_pow, aeval_X, map_ofNat]; rw [hx]; ring
  have aev2 : aeval β (X ^ 2 + C (3 : ℚ_[3])) = 0 := by
    simp only [map_add, map_pow, aeval_X, map_ofNat]; rw [hβ2]; ring
  have hm3 : (X ^ 3 - C (3 : ℚ_[3])).Monic := monic_X_pow_sub_C _ (by norm_num)
  have hm2 : (X ^ 2 + C (3 : ℚ_[3])).Monic := by monicity!
  obtain ⟨r1, f1⟩ := finrank_of _ irr3 hm3 α (aev3 α hα3)
  obtain ⟨r2, f2⟩ := finrank_of _ irr3 hm3 γ (aev3 γ hγ3)
  obtain ⟨r0, f0⟩ := finrank_of _ irr2 hm2 β aev2
  rw [natDegree_X_pow_sub_C] at r1 r2
  rw [natDegree_add_C, natDegree_X_pow] at r0
  refine ⟨IntermediateField.adjoin ℚ_[3] {β}, IntermediateField.adjoin ℚ_[3] {α},
    IntermediateField.adjoin ℚ_[3] {γ}, r0, f1, f2, inf_bot _ _ r1 r0, inf_bot _ _ r2 r0, ?_,
    by rw [r1]; norm_num, by rw [r2]; norm_num⟩
  rw [IntermediateField.adjoin_simple_le_iff]
  have ha : α ∈ IntermediateField.adjoin ℚ_[3] {α} ⊔ IntermediateField.adjoin ℚ_[3] {γ} :=
    le_sup_left (a := IntermediateField.adjoin ℚ_[3] {α})
      (IntermediateField.mem_adjoin_simple_self ℚ_[3] α)
  have hg : γ ∈ IntermediateField.adjoin ℚ_[3] {α} ⊔ IntermediateField.adjoin ℚ_[3] {γ} :=
    le_sup_right (a := IntermediateField.adjoin ℚ_[3] {α})
      (IntermediateField.mem_adjoin_simple_self ℚ_[3] γ)
  have hβe : β = γ * α⁻¹ + γ * α⁻¹ + 1 := by
    rw [hγ]; field_simp; ring
  rw [hβe]
  exact add_mem (add_mem (mul_mem hg (inv_mem ha)) (mul_mem hg (inv_mem ha))) (one_mem _)
