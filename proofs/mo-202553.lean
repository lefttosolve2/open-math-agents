import OMAStatements.S_mo_202553
import Mathlib.Tactic

/-!
# Disproof for MathOverflow 202553

Refutes `OMA.S_mo_202553.main` by taking `k = ℚ`, `R = MvPolynomial (Fin 2) ℚ`, `ι = Fin 2`,
`D = Ideal.span {X, Y}`, `H 0 = Ideal.span {Y^2}`, and `H 1 = Ideal.span {Y^2 - X * Y}`:
- Every `f ∈ closureIdeal D (H 0 ⊔ H 1)` satisfies `X^n * f ∈ (Y^2, Y^2 - X*Y)`, forcing
  constant term `f.coeff 0 = 0` and hence `f ∈ D`, so all three `· ⊔ D` terms equal `D`.
- By induction on `n`, `X^n * f ∈ (Y^2)` forces `f ∈ (Y^2)` and `X^n * f ∈ (Y^2 - X*Y)` forces
  `f ∈ (Y^2 - X*Y)`, so `(H 0 ⊔ H 1)`'s closure contains `Y` (since `s * Y ∈ (Y^2, X*Y)` for all
  `s ∈ D`) while `closureIdeal D (H 0) ⊔ closureIdeal D (H 1) = (Y^2, Y^2 - X*Y)` has zero
  coefficient at `Y`.
-/

namespace OMA.P_mo_202553

open OMA.S_mo_202553

noncomputable abbrev R := MvPolynomial (Fin 2) ℚ

noncomputable def X0 : R := MvPolynomial.X 0
noncomputable def Y0 : R := MvPolynomial.X 1

lemma X0_eq : X0 = MvPolynomial.monomial (Finsupp.single 0 1) (1 : ℚ) := by
  simp [X0, MvPolynomial.X]

lemma Y0_eq : Y0 = MvPolynomial.monomial (Finsupp.single 1 1) (1 : ℚ) := by
  simp [Y0, MvPolynomial.X]

lemma coeff_mul_monomial_one (p : R) (a m : Fin 2 →₀ ℕ) :
    (p * MvPolynomial.monomial a (1 : ℚ)).coeff m =
      if a ≤ m then p.coeff (m - a) else 0 := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p, Finset.sum_mul]
  simp_rw [MvPolynomial.monomial_mul, mul_one]
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hle : a ≤ m
  · rw [if_pos hle]
    by_cases hmem : m - a ∈ p.support
    · rw [Finset.sum_eq_single (m - a)]
      · simp [tsub_add_cancel_of_le hle]
      · intro b _ hb
        have hne : b + a ≠ m := fun h => hb (by rw [← h, add_tsub_cancel_right])
        simp [hne]
      · intro hnot
        exact False.elim (hnot hmem)
    · have h0 : p.coeff (m - a) = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [h0]
      refine Finset.sum_eq_zero fun b hb_mem => ?_
      by_cases heq : b + a = m
      · exfalso
        apply hmem
        have hb : b = m - a := by rw [← heq, add_tsub_cancel_right]
        rwa [← hb]
      · simp [heq]
  · rw [if_neg hle]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : b + a ≠ m := fun h => hle (by rw [← h]; exact le_add_self)
    simp [hne]

lemma coeff_X0_pow_mul (n : ℕ) (f : R) (m : Fin 2 →₀ ℕ) :
    (X0 ^ n * f).coeff (m + Finsupp.single 0 n) = f.coeff m := by
  have hXn : X0 ^ n = MvPolynomial.monomial (Finsupp.single 0 n) (1 : ℚ) := by
    rw [X0_eq, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [mul_comm, hXn, coeff_mul_monomial_one, if_pos le_add_self, add_tsub_cancel_right]

lemma coeff_X0_pow_mul_zero (n : ℕ) (f : R) {m : Fin 2 →₀ ℕ} (hm : m 0 < n) :
    (X0 ^ n * f).coeff m = 0 := by
  have hXn : X0 ^ n = MvPolynomial.monomial (Finsupp.single 0 n) (1 : ℚ) := by
    rw [X0_eq, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [mul_comm, hXn, coeff_mul_monomial_one]
  split_ifs with hle
  · exfalso
    have h0 := hle 0
    simp only [Finsupp.single_eq_same] at h0
    omega
  · rfl

lemma dvd_X0_of_coeff_zero {q : R} (hq : ∀ m : Fin 2 →₀ ℕ, m 0 = 0 → q.coeff m = 0) :
    X0 ∣ q := by
  classical
  rw [MvPolynomial.as_sum q]
  refine Finset.dvd_sum fun m hm => ?_
  have hm0 : m 0 ≠ 0 := by
    intro h0
    exact MvPolynomial.mem_support_iff.mp hm (hq m h0)
  have hge : Finsupp.single (0 : Fin 2) 1 ≤ m := by
    intro i
    fin_cases i
    · simp; omega
    · simp
  have hm_eq : m = Finsupp.single (0 : Fin 2) 1 + (m - Finsupp.single 0 1) :=
    (add_tsub_cancel_of_le hge).symm
  refine ⟨MvPolynomial.monomial (m - Finsupp.single 0 1) (q.coeff m), ?_⟩
  rw [X0_eq, MvPolynomial.monomial_mul, one_mul, ← hm_eq]

lemma mem_D_of_coeff_zero {f : R} (hf : f.coeff 0 = 0) :
    f ∈ Ideal.span ({X0, Y0} : Set R) := by
  classical
  rw [MvPolynomial.as_sum f]
  refine Ideal.sum_mem _ fun m hm => ?_
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    exact MvPolynomial.mem_support_iff.mp hm hf
  have hne : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hm0
    ext i
    fin_cases i <;> simp [hcon.1, hcon.2]
  rcases hne with h0 | h1
  · have hge : Finsupp.single (0 : Fin 2) 1 ≤ m := by
      intro i; fin_cases i <;> simp; omega
    have hm_eq : m = Finsupp.single (0 : Fin 2) 1 + (m - Finsupp.single 0 1) :=
      (add_tsub_cancel_of_le hge).symm
    have hmon : MvPolynomial.monomial m (f.coeff m) =
        MvPolynomial.monomial (m - Finsupp.single 0 1) (f.coeff m) * X0 := by
      rw [X0_eq, MvPolynomial.monomial_mul, mul_one, add_comm, ← hm_eq]
    rw [hmon]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · have hge : Finsupp.single (1 : Fin 2) 1 ≤ m := by
      intro i; fin_cases i <;> simp; omega
    have hm_eq : m = Finsupp.single (1 : Fin 2) 1 + (m - Finsupp.single 1 1) :=
      (add_tsub_cancel_of_le hge).symm
    have hmon : MvPolynomial.monomial m (f.coeff m) =
        MvPolynomial.monomial (m - Finsupp.single 1 1) (f.coeff m) * Y0 := by
      rw [Y0_eq, MvPolynomial.monomial_mul, mul_one, add_comm, ← hm_eq]
    rw [hmon]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

lemma coeff_mul_Y0_sq_zero {a : R} {m : Fin 2 →₀ ℕ} (hm : m 1 < 2) :
    (a * Y0 ^ 2).coeff m = 0 := by
  have hY2 : Y0 ^ 2 = MvPolynomial.monomial (Finsupp.single 1 2) (1 : ℚ) := by
    rw [Y0_eq, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hY2, coeff_mul_monomial_one]
  split_ifs with hle
  · exfalso
    have h1 := hle 1
    simp only [Finsupp.single_eq_same] at h1
    omega
  · rfl

lemma coeff_mul_X0_Y0_zero_0 {b : R} {m : Fin 2 →₀ ℕ} (hm : m 0 = 0) :
    (b * (X0 * Y0)).coeff m = 0 := by
  have hXY : X0 * Y0 = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℚ) := by
    rw [X0_eq, Y0_eq, MvPolynomial.monomial_mul, one_mul]
  rw [hXY, coeff_mul_monomial_one]
  split_ifs with hle
  · exfalso
    have h0 := hle 0
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.single_apply] at h0
    omega
  · rfl

lemma coeff_mul_X0_Y0_zero_1 {b : R} {m : Fin 2 →₀ ℕ} (hm : m 1 = 0) :
    (b * (X0 * Y0)).coeff m = 0 := by
  have hXY : X0 * Y0 = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℚ) := by
    rw [X0_eq, Y0_eq, MvPolynomial.monomial_mul, one_mul]
  rw [hXY, coeff_mul_monomial_one]
  split_ifs with hle
  · exfalso
    have h1 := hle 1
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.single_apply] at h1
    omega
  · rfl

lemma dvd_of_X0_pow_mul_Y0_sq :
    ∀ (n : ℕ) (f : R), Y0 ^ 2 ∣ X0 ^ n * f → Y0 ^ 2 ∣ f
  | 0, f, h => by simpa using h
  | n + 1, f, ⟨q, hq⟩ => by
      have hqX : ∀ m : Fin 2 →₀ ℕ, m 0 = 0 → q.coeff m = 0 := by
        intro m hm0
        have hlhs : (X0 ^ (n + 1) * f).coeff (m + Finsupp.single 1 2) = 0 := by
          apply coeff_X0_pow_mul_zero
          simp [hm0]
        have hEq := congrArg (fun p : R => p.coeff (m + Finsupp.single 1 2)) hq
        rw [hlhs] at hEq
        have hrhs : (Y0 ^ 2 * q).coeff (m + Finsupp.single 1 2) = q.coeff m := by
          have hY2 : Y0 ^ 2 = MvPolynomial.monomial (Finsupp.single 1 2) (1 : ℚ) := by
            rw [Y0_eq, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
              smul_eq_mul, mul_one]
          rw [mul_comm, hY2, coeff_mul_monomial_one, if_pos le_add_self, add_tsub_cancel_right]
        rw [hrhs] at hEq
        exact hEq.symm
      obtain ⟨q', hqq'⟩ := dvd_X0_of_coeff_zero hqX
      have hX0 : X0 ≠ 0 := MvPolynomial.X_ne_zero 0
      apply dvd_of_X0_pow_mul_Y0_sq n f ⟨q', ?_⟩
      apply mul_left_cancel₀ hX0
      calc X0 * (X0 ^ n * f) = X0 ^ (n + 1) * f := by ring
        _ = Y0 ^ 2 * q := hq
        _ = Y0 ^ 2 * (X0 * q') := by rw [hqq']
        _ = X0 * (Y0 ^ 2 * q') := by ring

lemma dvd_of_X0_pow_mul_sub :
    ∀ (n : ℕ) (f : R), (Y0 ^ 2 - X0 * Y0) ∣ X0 ^ n * f → (Y0 ^ 2 - X0 * Y0) ∣ f
  | 0, f, h => by simpa using h
  | n + 1, f, ⟨q, hq⟩ => by
      have hqX : ∀ m : Fin 2 →₀ ℕ, m 0 = 0 → q.coeff m = 0 := by
        intro m hm0
        have hlhs : (X0 ^ (n + 1) * f).coeff (m + Finsupp.single 1 2) = 0 := by
          apply coeff_X0_pow_mul_zero
          simp [hm0]
        have hEq := congrArg (fun p : R => p.coeff (m + Finsupp.single 1 2)) hq
        rw [hlhs] at hEq
        have hdistrib : (Y0 ^ 2 - X0 * Y0) * q = q * Y0 ^ 2 - q * (X0 * Y0) := by ring
        rw [hdistrib, MvPolynomial.coeff_sub] at hEq
        have h2 : (q * (X0 * Y0)).coeff (m + Finsupp.single 1 2) = 0 := by
          apply coeff_mul_X0_Y0_zero_0
          simp [hm0]
        have h1 : (q * Y0 ^ 2).coeff (m + Finsupp.single 1 2) = q.coeff m := by
          have hY2 : Y0 ^ 2 = MvPolynomial.monomial (Finsupp.single 1 2) (1 : ℚ) := by
            rw [Y0_eq, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
              smul_eq_mul, mul_one]
          rw [hY2, coeff_mul_monomial_one, if_pos le_add_self, add_tsub_cancel_right]
        rw [h1, h2, sub_zero] at hEq
        exact hEq.symm
      obtain ⟨q', hqq'⟩ := dvd_X0_of_coeff_zero hqX
      have hX0 : X0 ≠ 0 := MvPolynomial.X_ne_zero 0
      apply dvd_of_X0_pow_mul_sub n f ⟨q', ?_⟩
      apply mul_left_cancel₀ hX0
      calc X0 * (X0 ^ n * f) = X0 ^ (n + 1) * f := by ring
        _ = (Y0 ^ 2 - X0 * Y0) * q := hq
        _ = (Y0 ^ 2 - X0 * Y0) * (X0 * q') := by rw [hqq']
        _ = X0 * ((Y0 ^ 2 - X0 * Y0) * q') := by ring

end OMA.P_mo_202553

/-- Disproves `OMA.S_mo_202553.main` on `MvPolynomial (Fin 2) ℚ` with `D = (X, Y)`,
`H 0 = (Y^2)`, and `H 1 = (Y^2 - X*Y)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202553.main) := by
  intro hmain
  have : IsIntegrallyClosed OMA.P_mo_202553.R := inferInstance
  let D : Ideal OMA.P_mo_202553.R := Ideal.span {OMA.P_mo_202553.X0, OMA.P_mo_202553.Y0}
  let H : Fin 2 → Ideal OMA.P_mo_202553.R :=
    ![Ideal.span {OMA.P_mo_202553.Y0 ^ 2},
      Ideal.span {OMA.P_mo_202553.Y0 ^ 2 - OMA.P_mo_202553.X0 * OMA.P_mo_202553.Y0}]
  have hsup_eq : (⨆ i : Fin 2, H i) =
      Ideal.span {OMA.P_mo_202553.Y0 ^ 2,
        OMA.P_mo_202553.Y0 ^ 2 - OMA.P_mo_202553.X0 * OMA.P_mo_202553.Y0} := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      fin_cases i
      · exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      · exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))
    · refine Ideal.span_le.mpr ?_
      intro p hp
      rcases hp with rfl | rfl
      · exact le_iSup H 0 (Ideal.subset_span rfl)
      · exact le_iSup H 1 (Ideal.subset_span rfl)
  have hcl_le_D : OMA.S_mo_202553.closureIdeal D (⨆ i : Fin 2, H i) ≤ D := by
    intro f hf
    obtain ⟨n, hn⟩ := hf OMA.P_mo_202553.X0 (Ideal.subset_span (Set.mem_insert _ _))
    rw [hsup_eq, Ideal.mem_span_pair] at hn
    obtain ⟨a, b, hab⟩ := hn
    have hconst : (OMA.P_mo_202553.X0 ^ n * f).coeff (Finsupp.single 0 n) = f.coeff 0 := by
      simpa using OMA.P_mo_202553.coeff_X0_pow_mul n f 0
    have hrhs : (a * OMA.P_mo_202553.Y0 ^ 2 +
        b * (OMA.P_mo_202553.Y0 ^ 2 - OMA.P_mo_202553.X0 * OMA.P_mo_202553.Y0)).coeff
        (Finsupp.single 0 n) = 0 := by
      have hrew : a * OMA.P_mo_202553.Y0 ^ 2 +
          b * (OMA.P_mo_202553.Y0 ^ 2 - OMA.P_mo_202553.X0 * OMA.P_mo_202553.Y0) =
          (a + b) * OMA.P_mo_202553.Y0 ^ 2 - b * (OMA.P_mo_202553.X0 * OMA.P_mo_202553.Y0) := by
        ring
      rw [hrew, MvPolynomial.coeff_sub,
        OMA.P_mo_202553.coeff_mul_Y0_sq_zero (by simp),
        OMA.P_mo_202553.coeff_mul_X0_Y0_zero_1 (by simp), sub_zero]
    have hf0 : f.coeff 0 = 0 := by
      rw [← hconst, ← hab, hrhs]
    exact OMA.P_mo_202553.mem_D_of_coeff_zero hf0
  have hhyp : ∀ i : Fin 2,
      OMA.S_mo_202553.closureIdeal D (⨆ j, H j) ⊔ D =
        OMA.S_mo_202553.closureIdeal D (H i) ⊔ D := by
    intro i
    apply le_antisymm
    · exact sup_le (hcl_le_D.trans le_sup_right) le_sup_right
    · refine sup_le (le_trans ?_ le_sup_left) le_sup_right
      intro f hf s hs
      obtain ⟨n, hn⟩ := hf s hs
      exact ⟨n, le_iSup H i hn⟩
  have hconc := hmain ℚ OMA.P_mo_202553.R (Fin 2) D H hhyp
  have hY_mem : OMA.P_mo_202553.Y0 ∈ OMA.S_mo_202553.closureIdeal D (⨆ i, H i) := by
    intro s hs
    rw [Ideal.mem_span_pair] at hs
    obtain ⟨a, b, rfl⟩ := hs
    refine ⟨1, ?_⟩
    rw [pow_one, hsup_eq, Ideal.mem_span_pair]
    refine ⟨a + b, -a, ?_⟩
    ring
  rw [hconc] at hY_mem
  have hcl_eq : (⨆ i : Fin 2, OMA.S_mo_202553.closureIdeal D (H i)) = ⨆ i : Fin 2, H i := by
    congr 1
    funext i
    fin_cases i
    · apply le_antisymm
      · intro f hf
        obtain ⟨n, hn⟩ := hf OMA.P_mo_202553.X0 (Ideal.subset_span (Set.mem_insert _ _))
        dsimp [H] at hn ⊢
        rw [Ideal.mem_span_singleton] at hn ⊢
        exact OMA.P_mo_202553.dvd_of_X0_pow_mul_Y0_sq n f hn
      · intro f hf s hs
        exact ⟨0, by simpa using hf⟩
    · apply le_antisymm
      · intro f hf
        obtain ⟨n, hn⟩ := hf OMA.P_mo_202553.X0 (Ideal.subset_span (Set.mem_insert _ _))
        dsimp [H] at hn ⊢
        rw [Ideal.mem_span_singleton] at hn ⊢
        exact OMA.P_mo_202553.dvd_of_X0_pow_mul_sub n f hn
      · intro f hf s hs
        exact ⟨0, by simpa using hf⟩
  rw [hcl_eq, hsup_eq, Ideal.mem_span_pair] at hY_mem
  obtain ⟨a, b, hab⟩ := hY_mem
  have hcoeff := congrArg (fun p : OMA.P_mo_202553.R => p.coeff (Finsupp.single 1 1)) hab
  have hrew : a * OMA.P_mo_202553.Y0 ^ 2 +
      b * (OMA.P_mo_202553.Y0 ^ 2 - OMA.P_mo_202553.X0 * OMA.P_mo_202553.Y0) =
      (a + b) * OMA.P_mo_202553.Y0 ^ 2 - b * (OMA.P_mo_202553.X0 * OMA.P_mo_202553.Y0) := by ring
  rw [hrew, MvPolynomial.coeff_sub,
    OMA.P_mo_202553.coeff_mul_Y0_sq_zero (by simp),
    OMA.P_mo_202553.coeff_mul_X0_Y0_zero_0 (by simp), sub_zero] at hcoeff
  have h1 : OMA.P_mo_202553.Y0.coeff (Finsupp.single 1 1) = 1 := by
    simp [OMA.P_mo_202553.Y0]
  rw [← hcoeff] at h1
  exact one_ne_zero h1.symm
