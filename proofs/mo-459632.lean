import OMAStatements.S_mo_459632

-- Problem: Factorization of symmetric polynomials
-- Upstream: formal-conjectures statements/mo-459632.lean:0 (declaration OMA.S_mo_459632.main)
-- Credit: @Ironstarboy; recovered and checked by @EN1AK
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic


namespace MoProof

open MvPolynomial
open OMA.S_mo_459632

/-! ## Monomial bookkeeping on `Fin 3 →₀ ℕ` -/

theorem fin3_ext_iff {m n : Fin 3 →₀ ℕ} :
    m = n ↔ (m 0 = n 0 ∧ m 1 = n 1 ∧ m 2 = n 2) := by
  constructor
  · intro h; rw [h]; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    ext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2

theorem zero_ne_single_one (i : Fin 3) :
    (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single i 1 := by
  intro h
  have hi := congrArg (fun m : Fin 3 →₀ ℕ => m i) h
  simp at hi

theorem single_ne_single_of_ne {i j : Fin 3} {v w : ℕ} (h : i ≠ j) (hv : v ≠ 0) :
    (Finsupp.single i v : Fin 3 →₀ ℕ) ≠ Finsupp.single j w := by
  intro he
  have h1 := congrArg (fun n : Fin 3 →₀ ℕ => n i) he
  simp [h, Ne.symm h, hv] at h1

theorem sum_triple (m : Fin 3 →₀ ℕ) : ∑ i ∈ m.support, m i = m 0 + m 1 + m 2 := by
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
  exact Fin.sum_univ_three _

theorem sum_triple' (m : Fin 3 →₀ ℕ) : m.sum (fun _ e => e) = m 0 + m 1 + m 2 := sum_triple m

theorem mono_of_vals {m : Fin 3 →₀ ℕ} {a b c : ℕ} (h0 : m 0 = a) (h1 : m 1 = b) (h2 : m 2 = c) :
    m = Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c := by
  ext j
  fin_cases j <;> simp [h0, h1, h2]

theorem sum_single (i : Fin 3) (v : ℕ) :
    (Finsupp.single i v) 0 + (Finsupp.single i v) 1 + (Finsupp.single i v) 2 = v := by
  fin_cases i <;> simp

theorem sum_pair_le (i j : Fin 3) :
    ((Finsupp.single i 1 + Finsupp.single j 1 : Fin 3 →₀ ℕ) 0) +
      ((Finsupp.single i 1 + Finsupp.single j 1 : Fin 3 →₀ ℕ) 1) +
      ((Finsupp.single i 1 + Finsupp.single j 1 : Fin 3 →₀ ℕ) 2) ≤ 2 := by
  fin_cases i <;> fin_cases j <;> simp <;> omega

theorem mono_cases1' (m : Fin 3 →₀ ℕ) (h : m 0 + m 1 + m 2 ≤ 1) :
    m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 ∨ m = Finsupp.single 2 1 ∨ m = 0 := by
  rcases Nat.eq_zero_or_pos (m 0) with h0 | h0
  · rcases Nat.eq_zero_or_pos (m 1) with h1 | h1
    · rcases Nat.eq_zero_or_pos (m 2) with h2 | h2
      · right; right; right; rw [mono_of_vals h0 h1 h2]; simp
      · right; right; left; rw [mono_of_vals h0 h1 (by omega : m 2 = 1)]; simp
    · right; left; rw [mono_of_vals h0 (by omega : m 1 = 1) (by omega : m 2 = 0)]; simp
  · left; rw [mono_of_vals (by omega : m 0 = 1) (by omega : m 1 = 0) (by omega : m 2 = 0)]; simp

theorem mono_cases1 (m : Fin 3 →₀ ℕ) :
    1 < m 0 + m 1 + m 2 ∨
      (m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 ∨ m = Finsupp.single 2 1 ∨ m = 0) := by
  rcases Nat.lt_or_ge (m 0 + m 1 + m 2) 2 with h | h
  · exact Or.inr (mono_cases1' m (by omega))
  · exact Or.inl (by omega)

theorem mono_cases2' (m : Fin 3 →₀ ℕ) (h : m 0 + m 1 + m 2 ≤ 2) :
    m = Finsupp.single 0 2 ∨ m = Finsupp.single 1 2 ∨ m = Finsupp.single 2 2 ∨
      m = Finsupp.single 0 1 + Finsupp.single 1 1 ∨ m = Finsupp.single 0 1 + Finsupp.single 2 1 ∨
      m = Finsupp.single 1 1 + Finsupp.single 2 1 ∨
      m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 ∨ m = Finsupp.single 2 1 ∨ m = 0 := by
  rcases Nat.eq_zero_or_pos (m 0) with h0 | h0
  · rcases Nat.lt_or_ge (m 1) 2 with h1 | h1
    · rcases Nat.eq_zero_or_pos (m 1) with h1' | h1'
      · -- m 0 = 0, m 1 = 0
        rcases Nat.lt_or_ge (m 2) 2 with h2 | h2
        · rcases Nat.eq_zero_or_pos (m 2) with h2' | h2'
          · right; right; right; right; right; right; right; right; right
            rw [mono_of_vals h0 h1' h2']; simp
          · right; right; right; right; right; right; right; right; left
            rw [mono_of_vals h0 h1' (by omega : m 2 = 1)]; simp
        · right; right; left
          rw [mono_of_vals h0 h1' (by omega : m 2 = 2)]; simp
      · -- m 0 = 0, m 1 = 1
        rcases Nat.eq_zero_or_pos (m 2) with h2 | h2
        · right; right; right; right; right; right; right; left
          rw [mono_of_vals h0 (by omega : m 1 = 1) h2]; simp
        · right; right; right; right; right; left
          rw [mono_of_vals h0 (by omega : m 1 = 1) (by omega : m 2 = 1)]; simp
    · -- m 0 = 0, m 1 ≥ 2
      right; left
      rw [mono_of_vals h0 (by omega : m 1 = 2) (by omega : m 2 = 0)]; simp
  · rcases Nat.lt_or_ge (m 0) 2 with h0' | h0'
    · -- m 0 = 1
      rcases Nat.eq_zero_or_pos (m 1) with h1 | h1
      · rcases Nat.lt_or_ge (m 2) 2 with h2 | h2
        · rcases Nat.eq_zero_or_pos (m 2) with h2' | h2'
          · right; right; right; right; right; right; left
            rw [mono_of_vals (by omega : m 0 = 1) h1 h2']; simp
          · right; right; right; right; left
            rw [mono_of_vals (by omega : m 0 = 1) h1 (by omega : m 2 = 1)]; simp
        · omega
      · right; right; right; left
        rw [mono_of_vals (by omega : m 0 = 1) (by omega : m 1 = 1) (by omega : m 2 = 0)]; simp
    · -- m 0 ≥ 2
      left
      rw [mono_of_vals (by omega : m 0 = 2) (by omega : m 1 = 0) (by omega : m 2 = 0)]; simp

theorem mono_cases2 (m : Fin 3 →₀ ℕ) :
    2 < m 0 + m 1 + m 2 ∨
      (m = Finsupp.single 0 2 ∨ m = Finsupp.single 1 2 ∨ m = Finsupp.single 2 2 ∨
        m = Finsupp.single 0 1 + Finsupp.single 1 1 ∨ m = Finsupp.single 0 1 + Finsupp.single 2 1 ∨
        m = Finsupp.single 1 1 + Finsupp.single 2 1 ∨
        m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 ∨ m = Finsupp.single 2 1 ∨ m = 0) := by
  rcases Nat.lt_or_ge (m 0 + m 1 + m 2) 3 with h | h
  · exact Or.inr (mono_cases2' m (by omega))
  · exact Or.inl (by omega)

/-! ## Symmetry transport -/

theorem coeff_perm {p : MvPolynomial (Fin 3) ℚ} (hsym : p.IsSymmetric) (e : Equiv.Perm (Fin 3))
    (m : Fin 3 →₀ ℕ) : coeff (m.mapDomain e) p = coeff m p := by
  have he := hsym e
  rw [← he]
  rw [MvPolynomial.coeff_rename_mapDomain e e.injective p m]
  rw [he]

theorem coeff_symm_1_1 {p : MvPolynomial (Fin 3) ℚ} (hsym : p.IsSymmetric) :
    coeff (Finsupp.single 1 1) p = coeff (Finsupp.single 0 1) p := by
  have hv : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 = 1 := rfl
  rw [show (Finsupp.single 1 1 : Fin 3 →₀ ℕ) = (Finsupp.single 0 1).mapDomain (Equiv.swap 0 1) from by
    rw [Finsupp.mapDomain_single, hv], coeff_perm hsym (Equiv.swap 0 1)]

theorem coeff_symm_1_2 {p : MvPolynomial (Fin 3) ℚ} (hsym : p.IsSymmetric) :
    coeff (Finsupp.single 2 1) p = coeff (Finsupp.single 0 1) p := by
  have hv : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 0 = 2 := rfl
  rw [show (Finsupp.single 2 1 : Fin 3 →₀ ℕ) = (Finsupp.single 0 1).mapDomain (Equiv.swap 0 2) from by
    rw [Finsupp.mapDomain_single, hv], coeff_perm hsym (Equiv.swap 0 2)]

theorem coeff_symm_2_1 {p : MvPolynomial (Fin 3) ℚ} (hsym : p.IsSymmetric) :
    coeff (Finsupp.single 1 2) p = coeff (Finsupp.single 0 2) p := by
  have hv : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 = 1 := rfl
  rw [show (Finsupp.single 1 2 : Fin 3 →₀ ℕ) = (Finsupp.single 0 2).mapDomain (Equiv.swap 0 1) from by
    rw [Finsupp.mapDomain_single, hv], coeff_perm hsym (Equiv.swap 0 1)]

theorem coeff_symm_2_2 {p : MvPolynomial (Fin 3) ℚ} (hsym : p.IsSymmetric) :
    coeff (Finsupp.single 2 2) p = coeff (Finsupp.single 0 2) p := by
  have hv : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 0 = 2 := rfl
  rw [show (Finsupp.single 2 2 : Fin 3 →₀ ℕ) = (Finsupp.single 0 2).mapDomain (Equiv.swap 0 2) from by
    rw [Finsupp.mapDomain_single, hv], coeff_perm hsym (Equiv.swap 0 2)]

theorem coeff_symm_11_02 {p : MvPolynomial (Fin 3) ℚ} (hsym : p.IsSymmetric) :
    coeff (Finsupp.single 0 1 + Finsupp.single 2 1) p =
      coeff (Finsupp.single 0 1 + Finsupp.single 1 1) p := by
  have hv0 : (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 0 := rfl
  have hv1 : (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 := rfl
  rw [show ((Finsupp.single 0 1 + Finsupp.single 2 1 : Fin 3 →₀ ℕ)) =
      (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 3 →₀ ℕ).mapDomain (Equiv.swap 1 2) from by
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single, hv0, hv1],
    coeff_perm hsym (Equiv.swap 1 2)]

theorem coeff_symm_11_12 {p : MvPolynomial (Fin 3) ℚ} (hsym : p.IsSymmetric) :
    coeff (Finsupp.single 1 1 + Finsupp.single 2 1) p =
      coeff (Finsupp.single 0 1 + Finsupp.single 1 1) p := by
  have hv0 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 0 = 2 := rfl
  have hv1 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 := rfl
  rw [show ((Finsupp.single 1 1 + Finsupp.single 2 1 : Fin 3 →₀ ℕ)) =
      (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 3 →₀ ℕ).mapDomain (Equiv.swap 0 2) from by
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single, hv0, hv1,
        add_comm],
    coeff_perm hsym (Equiv.swap 0 2)]

/-! ## Vanishing coefficients -/

theorem coeff_eq_zero_of_gt {p : MvPolynomial (Fin 3) ℚ} {d : ℕ} (h : p.totalDegree ≤ d)
    {m : Fin 3 →₀ ℕ} (hm : d < m 0 + m 1 + m 2) : coeff m p = 0 := by
  refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
  rw [sum_triple]
  exact lt_of_le_of_lt h hm

/-! ## The polynomial `P = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3` -/

theorem P_eq : s3 - s21 + s111 = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 := by
  simp only [s3, s21, s111]
  ring

theorem P_deg : (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ).totalDegree = 3 := by
  refine le_antisymm ?_ ?_
  · have e1 := MvPolynomial.totalDegree_add (X 0 ^ 3 + X 1 ^ 3) (X 2 ^ 3 : MvPolynomial (Fin 3) ℚ)
    have e2 := MvPolynomial.totalDegree_add (X 0 ^ 3) (X 1 ^ 3 : MvPolynomial (Fin 3) ℚ)
    have t0 : (X 0 ^ 3 : MvPolynomial (Fin 3) ℚ).totalDegree = 3 := MvPolynomial.totalDegree_X_pow _ _
    have t1 : (X 1 ^ 3 : MvPolynomial (Fin 3) ℚ).totalDegree = 3 := MvPolynomial.totalDegree_X_pow _ _
    have t2 : (X 2 ^ 3 : MvPolynomial (Fin 3) ℚ).totalDegree = 3 := MvPolynomial.totalDegree_X_pow _ _
    rw [t2] at e1
    rw [t0, t1] at e2
    omega
  · have h01 : (Finsupp.single 1 3 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 3 :=
      single_ne_single_of_ne (by decide) (by norm_num)
    have h02 : (Finsupp.single 2 3 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 3 :=
      single_ne_single_of_ne (by decide) (by norm_num)
    have hc : coeff (Finsupp.single (0 : Fin 3) 3)
        (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ) ≠ 0 := by
      simp only [coeff_add, MvPolynomial.X_pow_eq_monomial, coeff_monomial]
      rw [if_pos trivial, if_neg h01, if_neg h02]
      norm_num
    have hsup : Finsupp.single (0 : Fin 3) 3 ∈
        (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ).support :=
      MvPolynomial.mem_support_iff.mpr hc
    have hle := MvPolynomial.le_totalDegree hsup
    rw [Finsupp.sum_single_index (by rfl)] at hle
    exact hle

/-! ## Orbit decompositions -/

theorem coeff_mul_C_right (m : Fin 3 →₀ ℕ) (a : ℚ) (p : MvPolynomial (Fin 3) ℚ) :
    coeff m (p * C a) = a * coeff m p := by
  rw [mul_comm, coeff_C_mul]

theorem coeff_X_mul_X (i j : Fin 3) (m : Fin 3 →₀ ℕ) :
    coeff m (X i * X j : MvPolynomial (Fin 3) ℚ) =
      if Finsupp.single i 1 + Finsupp.single j 1 = m then 1 else 0 := by
  change coeff m ((monomial (Finsupp.single i 1) (1 : ℚ)) *
    (monomial (Finsupp.single j 1) (1 : ℚ))) = _
  rw [monomial_mul]
  simp [coeff_monomial]

theorem decompose_one {p : MvPolynomial (Fin 3) ℚ} (hsym : p.IsSymmetric)
    (hdeg : p.totalDegree ≤ 1) :
    p = C (coeff 0 p) + C (coeff (Finsupp.single 0 1) p) * (X 0 + X 1 + X 2) := by
  classical
  ext m
  rcases mono_cases1 m with hm | hm
  · have hm0 : (0 : Fin 3 →₀ ℕ) ≠ m := by
      intro he
      subst m
      simp at hm
    have h0 : (Finsupp.single (0 : Fin 3) 1) ≠ m := by
      intro he
      rw [← he] at hm
      simp [Finsupp.single_apply] at hm
    have h1 : (Finsupp.single (1 : Fin 3) 1) ≠ m := by
      intro he
      rw [← he] at hm
      simp [Finsupp.single_apply] at hm
    have h2 : (Finsupp.single (2 : Fin 3) 1) ≠ m := by
      intro he
      rw [← he] at hm
      simp [Finsupp.single_apply] at hm
    rw [coeff_eq_zero_of_gt hdeg hm]
    simp [coeff_add, coeff_C_mul, coeff_X, hm0, h0, h1, h2]
  · rcases hm with rfl | rfl | rfl | rfl
    · simp [coeff_add, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff, zero_ne_single_one]
    · rw [coeff_symm_1_1 hsym]
      simp [coeff_add, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff, zero_ne_single_one]
    · rw [coeff_symm_1_2 hsym]
      simp [coeff_add, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff, zero_ne_single_one]
    · simp [coeff_add, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff, zero_ne_single_one]

theorem decompose_two {p : MvPolynomial (Fin 3) ℚ} (hsym : p.IsSymmetric)
    (hdeg : p.totalDegree ≤ 2) :
    p = C (coeff 0 p) + C (coeff (Finsupp.single 0 1) p) * (X 0 + X 1 + X 2) +
      C (coeff (Finsupp.single 0 2) p) * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) +
      C (coeff (Finsupp.single 0 1 + Finsupp.single 1 1) p) *
        (X 0 * X 1 + X 0 * X 2 + X 1 * X 2) := by
  classical
  ext m
  rcases mono_cases2 m with hm | hm
  · have hm0 : (0 : Fin 3 →₀ ℕ) ≠ m := by
      intro he
      subst m
      simp at hm
    have hs1 (i : Fin 3) : Finsupp.single i 1 ≠ m := by
      intro he
      have hsum := congrArg (fun n : Fin 3 →₀ ℕ => n 0 + n 1 + n 2) he
      rw [sum_single] at hsum
      omega
    have hs2 (i : Fin 3) : Finsupp.single i 2 ≠ m := by
      intro he
      have hsum := congrArg (fun n : Fin 3 →₀ ℕ => n 0 + n 1 + n 2) he
      rw [sum_single] at hsum
      omega
    have hp (i j : Fin 3) : (Finsupp.single i 1 + Finsupp.single j 1 : Fin 3 →₀ ℕ) ≠ m := by
      intro he
      have hsum := congrArg (fun n : Fin 3 →₀ ℕ => n 0 + n 1 + n 2) he
      have hle := sum_pair_le i j
      omega
    rw [coeff_eq_zero_of_gt hdeg hm]
    simp [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_X_mul_X,
      hm0, hs1, hs2, hp]
  · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_X_mul_X,
        Finsupp.single_eq_single_iff, zero_ne_single_one, Finsupp.ext_iff,
        Fin.forall_fin_succ, Finsupp.single_apply]
    · rw [coeff_symm_2_1 hsym]
      simp [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_X_mul_X,
        Finsupp.single_eq_single_iff, zero_ne_single_one, Finsupp.ext_iff,
        Fin.forall_fin_succ, Finsupp.single_apply]
    · rw [coeff_symm_2_2 hsym]
      simp [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_X_mul_X,
        Finsupp.single_eq_single_iff, zero_ne_single_one, Finsupp.ext_iff,
        Fin.forall_fin_succ, Finsupp.single_apply]
    · simp [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_X_mul_X,
        Finsupp.single_eq_single_iff, zero_ne_single_one, Finsupp.ext_iff,
        Fin.forall_fin_succ, Finsupp.single_apply]
    · rw [coeff_symm_11_02 hsym]
      simp [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_X_mul_X,
        Finsupp.single_eq_single_iff, zero_ne_single_one, Finsupp.ext_iff,
        Fin.forall_fin_succ, Finsupp.single_apply]
    · rw [coeff_symm_11_12 hsym]
      simp [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_X_mul_X,
        Finsupp.single_eq_single_iff, zero_ne_single_one, Finsupp.ext_iff,
        Fin.forall_fin_succ, Finsupp.single_apply]
    · simp [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_X_mul_X,
        Finsupp.single_eq_single_iff, zero_ne_single_one, Finsupp.ext_iff,
        Fin.forall_fin_succ, Finsupp.single_apply]
    · rw [coeff_symm_1_1 hsym]
      simp [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_X_mul_X,
        Finsupp.single_eq_single_iff, zero_ne_single_one, Finsupp.ext_iff,
        Fin.forall_fin_succ, Finsupp.single_apply]
    · rw [coeff_symm_1_2 hsym]
      simp [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_X_mul_X,
        Finsupp.single_eq_single_iff, zero_ne_single_one, Finsupp.ext_iff,
        Fin.forall_fin_succ, Finsupp.single_apply]
    · simp [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_X_mul_X,
        Finsupp.single_eq_single_iff, zero_ne_single_one, Finsupp.ext_iff,
        Fin.forall_fin_succ, Finsupp.single_apply]

theorem totalDegree_add_three_le {a b c : MvPolynomial (Fin 3) ℚ} {n : ℕ}
    (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) (hc : c.totalDegree ≤ n) :
    (a + b + c).totalDegree ≤ n :=
  (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ha hb)) hc)

theorem totalDegree_C_mul_le {p : MvPolynomial (Fin 3) ℚ} {n : ℕ}
    (a : ℚ) (hp : p.totalDegree ≤ n) : (C a * p).totalDegree ≤ n :=
  (totalDegree_mul _ _).trans (by simp [hp])

theorem totalDegree_affine (a0 a : ℚ) {p : MvPolynomial (Fin 3) ℚ}
    (hp : p.totalDegree ≤ 1) : (C a0 + C a * p).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_C_mul_le a hp))

theorem coeff_X_pow_mul_X_pow (i j : Fin 3) (u v : ℕ) (m : Fin 3 →₀ ℕ) :
    coeff m (X i ^ u * X j ^ v : MvPolynomial (Fin 3) ℚ) =
      if Finsupp.single i u + Finsupp.single j v = m then 1 else 0 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul]
  simp [coeff_monomial]

theorem coeff_X_mul_X_pow (i j : Fin 3) (v : ℕ) (m : Fin 3 →₀ ℕ) :
    coeff m (X i * X j ^ v : MvPolynomial (Fin 3) ℚ) =
      if Finsupp.single i 1 + Finsupp.single j v = m then 1 else 0 := by
  simpa using coeff_X_pow_mul_X_pow i j 1 v m

theorem coeff_X_mul_X_mul_X (i j k : Fin 3) (m : Fin 3 →₀ ℕ) :
    coeff m (X i * (X j * X k) : MvPolynomial (Fin 3) ℚ) =
      if Finsupp.single i 1 + (Finsupp.single j 1 + Finsupp.single k 1) = m then 1 else 0 := by
  change coeff m ((monomial (Finsupp.single i 1) (1 : ℚ)) *
    ((monomial (Finsupp.single j 1) (1 : ℚ)) * (monomial (Finsupp.single k 1) (1 : ℚ)))) = _
  simp only [monomial_mul, one_mul, coeff_monomial]

theorem coeff_linear_squares_300 :
    coeff (Finsupp.single (0 : Fin 3) 3)
      ((X 0 + X 1 + X 2) * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) : MvPolynomial (Fin 3) ℚ) = 1 := by
  simp [add_mul, mul_add, coeff_add, coeff_X_mul_X_pow,
    Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.single_apply]

theorem coeff_linear_squares_210 :
    coeff (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 1)
      ((X 0 + X 1 + X 2) * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) : MvPolynomial (Fin 3) ℚ) = 1 := by
  simp [add_mul, mul_add, coeff_add, coeff_X_mul_X_pow,
    Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.single_apply]

theorem coeff_linear_squares_111 :
    coeff (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 2 1)
      ((X 0 + X 1 + X 2) * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) : MvPolynomial (Fin 3) ℚ) = 0 := by
  simp [add_mul, mul_add, coeff_add, coeff_X_mul_X_pow,
    Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.single_apply]

theorem coeff_linear_cross_300 :
    coeff (Finsupp.single (0 : Fin 3) 3)
      ((X 0 + X 1 + X 2) * (X 0 * X 1 + X 0 * X 2 + X 1 * X 2) : MvPolynomial (Fin 3) ℚ) = 0 := by
  simp [add_mul, mul_add, coeff_add, coeff_X_mul_X_mul_X,
    Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.single_apply]

theorem coeff_linear_cross_210 :
    coeff (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 1)
      ((X 0 + X 1 + X 2) * (X 0 * X 1 + X 0 * X 2 + X 1 * X 2) : MvPolynomial (Fin 3) ℚ) = 1 := by
  simp [add_mul, mul_add, coeff_add, coeff_X_mul_X_mul_X,
    Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.single_apply]

theorem coeff_linear_cross_111 :
    coeff (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 2 1)
      ((X 0 + X 1 + X 2) * (X 0 * X 1 + X 0 * X 2 + X 1 * X 2) : MvPolynomial (Fin 3) ℚ) = 3 := by
  simp [add_mul, mul_add, coeff_add, coeff_X_mul_X_mul_X,
    Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.single_apply]
  norm_num

theorem not_factor_one_two {f g : MvPolynomial (Fin 3) ℚ} (hsf : f.IsSymmetric)
    (hsg : g.IsSymmetric) (hf : f.totalDegree ≤ 1) (hg : g.totalDegree ≤ 2)
    (h : f * g = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3) : False := by
  rw [decompose_one hsf hf, decompose_two hsg hg] at h
  let L : MvPolynomial (Fin 3) ℚ := X 0 + X 1 + X 2
  let Q2 : MvPolynomial (Fin 3) ℚ := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2
  let Q11 : MvPolynomial (Fin 3) ℚ := X 0 * X 1 + X 0 * X 2 + X 1 * X 2
  let a0 := coeff (0 : Fin 3 →₀ ℕ) f
  let a := coeff (Finsupp.single (0 : Fin 3) 1) f
  let b0 := coeff (0 : Fin 3 →₀ ℕ) g
  let b1 := coeff (Finsupp.single (0 : Fin 3) 1) g
  let b2 := coeff (Finsupp.single (0 : Fin 3) 2) g
  let b11 := coeff (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1) g
  let F : MvPolynomial (Fin 3) ℚ := C a0 + C a * L
  let G0 : MvPolynomial (Fin 3) ℚ := C b0 + C b1 * L
  let G2 : MvPolynomial (Fin 3) ℚ := C b2 * Q2 + C b11 * Q11
  let R : MvPolynomial (Fin 3) ℚ := F * G0 + C a0 * G2
  have hL : L.totalDegree ≤ 1 := by
    apply totalDegree_add_three_le <;> simp [L]
  have hQ2 : Q2.totalDegree ≤ 2 := by
    apply totalDegree_add_three_le <;> simp [Q2]
  have hQ11 : Q11.totalDegree ≤ 2 := by
    have hmul (i j : Fin 3) : (X i * X j : MvPolynomial (Fin 3) ℚ).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (by simp)
    exact totalDegree_add_three_le (hmul 0 1) (hmul 0 2) (hmul 1 2)
  have hF : F.totalDegree ≤ 1 := totalDegree_affine _ _ hL
  have hG0 : G0.totalDegree ≤ 1 := totalDegree_affine _ _ hL
  have hG2 : G2.totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans (max_le (totalDegree_C_mul_le _ hQ2) (totalDegree_C_mul_le _ hQ11))
  have hR : R.totalDegree ≤ 2 := by
    apply (totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_le _ hG2))
    exact (totalDegree_mul _ _).trans (by omega)
  have hp : F * (G0 + G2) = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 := by
    simpa only [F, G0, G2, L, Q2, Q11, a0, a, b0, b1, b2, b11, add_assoc] using h
  have hcore : C a * C b2 * (L * Q2) + C a * C b11 * (L * Q11) + R =
      X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 := by
    calc
      _ = F * (G0 + G2) := by dsimp [R, F, G0, G2]; ring
      _ = _ := hp
  have hz300 : coeff (Finsupp.single (0 : Fin 3) 3) R = 0 := by
    apply coeff_eq_zero_of_gt hR
    simp [Finsupp.single_apply]
  have hz210 : coeff (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 1) R = 0 := by
    apply coeff_eq_zero_of_gt hR
    simp [Finsupp.single_apply]
  have hz111 : coeff (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 2 1) R = 0 := by
    apply coeff_eq_zero_of_gt hR
    simp [Finsupp.single_apply]
  dsimp only [L, Q2, Q11] at hcore
  have h300 := congrArg (coeff (Finsupp.single (0 : Fin 3) 3)) hcore
  simp [coeff_add, coeff_C_mul, mul_assoc, coeff_X_pow, hz300, coeff_linear_squares_300,
    coeff_linear_cross_300, Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.single_apply] at h300
  have h210 := congrArg (coeff (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 1)) hcore
  simp [coeff_add, coeff_C_mul, mul_assoc, coeff_X_pow, coeff_X_mul_X, hz210,
    coeff_linear_squares_210, coeff_linear_cross_210, Finsupp.ext_iff,
    Fin.forall_fin_succ, Finsupp.single_apply] at h210
  have h111 := congrArg
    (coeff (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 2 1)) hcore
  simp [coeff_add, coeff_C_mul, mul_assoc, coeff_X_pow, coeff_X_mul_X, hz111,
    coeff_linear_squares_111, coeff_linear_cross_111, Finsupp.ext_iff,
    Fin.forall_fin_succ, Finsupp.single_apply] at h111
  dsimp only [a, b2, b11] at h300 h210 h111
  rcases h111 with ha | hb
  · simp [ha] at h300
  · simp [hb] at h210
    rcases h210 with ha | hb2
    · simp [ha] at h300
    · simp [hb2] at h300

end MoProof

open MvPolynomial MoProof

theorem OMA.solution : type_of% @OMA.S_mo_459632.main := by
  intro f g hsf hsg hfg
  have hP : f * g = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 := hfg.trans P_eq
  by_cases hf0 : f.totalDegree = 0
  · exact Or.inl hf0
  by_cases hg0 : g.totalDegree = 0
  · exact Or.inr hg0
  exfalso
  have hfn : f ≠ 0 := by
    intro hf
    subst f
    have hd := congrArg totalDegree hP
    simp [P_deg] at hd
  have hgn : g ≠ 0 := by
    intro hg
    subst g
    have hd := congrArg totalDegree hP
    simp [P_deg] at hd
  have hmul := totalDegree_mul_of_isDomain hfn hgn
  rw [hP, P_deg] at hmul
  have hsum : f.totalDegree + g.totalDegree = 3 := hmul.symm
  have hfpos : 0 < f.totalDegree := Nat.pos_of_ne_zero hf0
  have hgpos : 0 < g.totalDegree := Nat.pos_of_ne_zero hg0
  by_cases hf1 : f.totalDegree = 1
  · have hg2 : g.totalDegree = 2 := by omega
    exact not_factor_one_two hsf hsg hf1.le hg2.le hP
  · have hf2 : f.totalDegree = 2 := by omega
    have hg1 : g.totalDegree = 1 := by omega
    apply not_factor_one_two hsg hsf hg1.le hf2.le
    rwa [mul_comm]
