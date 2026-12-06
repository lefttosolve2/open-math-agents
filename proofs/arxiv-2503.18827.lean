import OMAStatements.S_arxiv_2503_18827

open Polynomial

private lemma zmod_eq_of_pow_eq_self {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    [Algebra (ZMod p) L] (γ : L) (hγ : γ ^ p = γ) :
    ∃ z : ZMod p, γ = algebraMap (ZMod p) L z := by
  let φ : ZMod p →+* L := algebraMap (ZMod p) L
  have hp2 : 2 ≤ p := Fact.out (p := p.Prime) |>.two_le
  have hpoly : (∏ z : ZMod p, (X - C (φ z))) = X ^ p - X := by
    have hmonic1 : Monic (∏ z : ZMod p, (X - C (φ z))) :=
      monic_prod_of_monic _ _ fun z _ => monic_X_sub_C (φ z)
    have hdeg1 : (∏ z : ZMod p, (X - C (φ z))).natDegree = p := by
      rw [natDegree_prod_of_monic _ _ fun z _ => monic_X_sub_C (φ z)]
      simp [ZMod.card]
    have hmonic2 : Monic (X ^ p - X : L[X]) := by
      refine monic_X_pow_sub ?_
      rw [degree_X]
      exact_mod_cast (by omega : 1 < p)
    have hdeg2 : (X ^ p - X : L[X]).natDegree = p := by
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow p
      · rw [natDegree_X, natDegree_X_pow]
        omega
    have hdvd : (∏ z : ZMod p, (X - C (φ z))) ∣ (X ^ p - X) := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro a _ b _ hab
        have hne : φ b - φ a ≠ 0 := sub_ne_zero.mpr fun h => hab (φ.injective h).symm
        dsimp only [Function.onFun]
        refine ⟨C (φ b - φ a)⁻¹, -C (φ b - φ a)⁻¹, ?_⟩
        calc C (φ b - φ a)⁻¹ * (X - C (φ a)) + -C (φ b - φ a)⁻¹ * (X - C (φ b))
            = C ((φ b - φ a)⁻¹ * (φ b - φ a)) := by rw [map_mul, map_sub]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
      · intro z _
        rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X]
        have hpow : (φ z) ^ p = φ z := by
          rw [← map_pow, ZMod.pow_card]
        rw [hpow, sub_self]
    exact (eq_of_monic_of_dvd_of_natDegree_le hmonic1 hmonic2 hdvd (by rw [hdeg1, hdeg2])).symm
  have heval : eval γ (∏ z : ZMod p, (X - C (φ z))) = 0 := by
    rw [hpoly, eval_sub, eval_pow, eval_X, hγ, sub_self]
  rw [eval_prod, Finset.prod_eq_zero_iff] at heval
  rcases heval with ⟨z, _, hz⟩
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hz
  exact ⟨z, hz⟩

private lemma artin_schreier_linear {p : ℕ} [Fact p.Prime] {K L ι : Type*}
    [Field K] [Field L] [CharP K p] [CharP L p]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L] [Algebra K L]
    [IsScalarTower (ZMod p) K L] [Fintype ι]
    (a : ι → K) (α : ι → L) (hα : ∀ i, (α i) ^ p - α i = algebraMap K L (a i))
    (c : ι → ZMod p) :
    (∑ i, c i • α i) ^ p - (∑ i, c i • α i) = algebraMap K L (∑ i, c i • a i) := by
  have hpow : (∑ i, c i • α i) ^ p = ∑ i, (c i • α i) ^ p := by
    rw [← frobenius_def, map_sum]
    simp only [frobenius_def]
  have hsmul : ∀ i, (c i • α i) ^ p = c i • (α i) ^ p := by
    intro i
    rw [Algebra.smul_def, mul_pow, ← map_pow, ZMod.pow_card, ← Algebra.smul_def]
  rw [hpow]
  simp_rw [hsmul, ← Finset.sum_sub_distrib, ← smul_sub, hα]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_18827.main := by
  intro p hp K L ι _ _ _ _ _ _ _ _ _ a α hα
  constructor
  · intro h c ⟨x, hx⟩
    apply h c
    let β : L := ∑ i, c i • α i
    have hβ : β ^ p - β = (algebraMap K L x) ^ p - algebraMap K L x := by
      dsimp only [β]
      rw [artin_schreier_linear a α hα c, ← hx, map_sub, map_pow]
    have hγ : (β - algebraMap K L x) ^ p = β - algebraMap K L x := by
      have hsub : (β - algebraMap K L x) ^ p = β ^ p - (algebraMap K L x) ^ p :=
        sub_pow_char _ _
      rw [hsub]
      linear_combination hβ
    rcases zmod_eq_of_pow_eq_self (β - algebraMap K L x) hγ with ⟨z, hz⟩
    refine ⟨x + algebraMap (ZMod p) K z, ?_⟩
    rw [map_add, ← IsScalarTower.algebraMap_apply (ZMod p) K L z, ← hz]
    ring
  · intro h c ⟨x, hx⟩
    apply h c
    have h1 : algebraMap K L (∑ i, c i • a i) = algebraMap K L (x ^ p - x) := by
      rw [← artin_schreier_linear a α hα c, ← hx, map_sub, map_pow]
    exact ⟨x, (algebraMap K L).injective h1.symm⟩
