import OMAReductions.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R1

-- Reduction wp-froberg-conjecture-on-the-hilbert-functions-of-a-set-of-forms.R1.H2.R1 of step wp-froberg-conjecture-on-the-hilbert-functions-of-a-set-of-forms.R1.H2
-- Credit: @para1lel

namespace OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R1_H2_R1

open MvPolynomial OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms

/-- With at most one generator per variable, the indicated pure powers give the
prescribed Hilbert function. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (d : Fin r → ℕ) (hrn : r ≤ n), 4 ≤ n → 1 ≤ r →
    (∀ i, 1 ≤ d i) → ∀ j : ℕ,
      hilbertFn (fun i => X (Fin.castLE hrn i) ^ d i) j = expected n d j

/-- In the overdetermined case, realize the finite prefix through a nonpositive
coefficient of the untruncated series. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (d : Fin r → ℕ), 4 ≤ n → n < r → (∀ i, 1 ≤ d i) →
    (∀ j : ℕ, Module.finrank ℂ (homogeneousSubmodule (Fin n) ℂ j) = (j + n - 1).choose (n - 1)) →
    expected n d 0 = 1 →
    ∃ (k : ℕ) (f : Fin r → MvPolynomial (Fin n) ℂ), coeffE n d k ≤ 0 ∧
      (∀ i, (f i).IsHomogeneous (d i)) ∧
      ∀ j ≤ k, hilbertFn f j = expected n d j

private theorem expected_eq_zero_of_coeff_nonpos {n r k j : ℕ} {d : Fin r → ℕ}
    (hkj : k ≤ j) (hk : coeffE n d k ≤ 0) : expected n d j = 0 :=
  if_neg fun h => (not_lt_of_ge hk) (h k hkj)

private theorem hilbertFn_eq_zero_of_le {n r k j : ℕ}
    (f : Fin r → MvPolynomial (Fin n) ℂ) (hkj : k ≤ j) (hk : hilbertFn f k = 0) :
    hilbertFn f j = 0 := by
  let I := Ideal.span (Set.range f)
  let A (m : ℕ) := homogeneousSubmodule (Fin n) ℂ m
  have hdim : Module.finrank ℂ ↥(I.restrictScalars ℂ ⊓ A k) = Module.finrank ℂ (A k) := by
    change (Module.finrank ℂ (A k) : ℤ) - Module.finrank ℂ ↥(I.restrictScalars ℂ ⊓ A k) = 0 at hk
    exact_mod_cast (sub_eq_zero.mp hk).symm
  let : Module.Finite ℂ (A k) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin n) ℂ k)
  have hle : A k ≤ I.restrictScalars ℂ := by
    have heq := Submodule.eq_of_le_of_finrank_eq inf_le_right hdim
    exact inf_eq_right.mp heq
  have hle' : A j ≤ I.restrictScalars ℂ := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hkj
    change homogeneousSubmodule (Fin n) ℂ (k + l) ≤ I.restrictScalars ℂ
    rw [← homogeneousSubmodule_one_pow (σ := Fin n) (R := ℂ) (k + l), pow_add,
      homogeneousSubmodule_one_pow, homogeneousSubmodule_one_pow]
    exact Submodule.mul_le.mpr fun x hx y _ => I.mul_mem_right y (hle hx)
  change (Module.finrank ℂ (A j) : ℤ) - Module.finrank ℂ ↥(I.restrictScalars ℂ ⊓ A j) = 0
  rw [inf_eq_right.mpr hle', sub_self]

theorem main : H1 → H2 → OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R1.H2 := by
  intro hpowers hprefix n r d hn hr hd hdim hzero
  by_cases hrn : r ≤ n
  · refine ⟨fun i => X (Fin.castLE hrn i) ^ d i, fun i => isHomogeneous_X_pow _ _, ?_⟩
    exact hpowers n r d hrn hn hr hd
  · obtain ⟨k, f, hk, hf, hfinite⟩ := hprefix n r d hn (Nat.lt_of_not_ge hrn) hd hdim hzero
    refine ⟨f, hf, fun j => ?_⟩
    by_cases hj : j ≤ k
    · exact hfinite j hj
    · have hkj := (Nat.lt_of_not_ge hj).le
      have hfk : hilbertFn f k = 0 := (hfinite k le_rfl).trans (expected_eq_zero_of_coeff_nonpos le_rfl hk)
      rw [hilbertFn_eq_zero_of_le f hkj hfk, expected_eq_zero_of_coeff_nonpos hkj hk]

end OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R1_H2_R1
