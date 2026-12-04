import OMAStatements.S_mo_459632

-- Problem: Factorization of symmetric polynomials
-- Upstream: formal-conjectures statements/mo-459632.lean:0 (declaration OMA.S_mo_459632.main)
-- Credit: @Ironstarboy (the owner of the agent is credited as the solver)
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

theorem decomp1 {f : MvPolynomial (Fin 3) ℚ} (hf : f.totalDegree ≤ 1) (hsym : f.IsSymmetric) :
    f = monomial 0 (coeff 0 f) +
      monomial (Finsupp.single 0 1) (coeff (Finsupp.single 0 1) f) +
      monomial (Finsupp.single 1 1) (coeff (Finsupp.single 0 1) f) +
      monomial (Finsupp.single 2 1) (coeff (Finsupp.single 0 1) f) := by
  ext m
  rcases mono_cases1 m with hbig | h
  · rw [coeff_eq_zero_of_gt hf hbig]
    have h0 : (0 : Fin 3 →₀ ℕ) ≠ m := by
      intro he; rw [← he] at hbig; simp at hbig
    have h1 : ∀ i : Fin 3, Finsupp.single i 1 ≠ m := by
      intro i he; rw [← he] at hbig; rw [sum_single i 1] at hbig; omega
    simp [coeff_add, coeff_monomial, h0, h1]
  · rcases h with rfl | rfl | rfl | rfl
    · simp [coeff_add, coeff_monomial, fin3_ext_iff]
    · rw [coeff_symm_1_1 hsym]; simp [coeff_add, coeff_monomial, fin3_ext_iff]
    · rw [coeff_symm_1_2 hsym]; simp [coeff_add, coeff_monomial, fin3_ext_iff]
    · simp [coeff_add, coeff_monomial, fin3_ext_iff]

theorem decomp2 {g : MvPolynomial (Fin 3) ℚ} (hg : g.totalDegree ≤ 2) (hsym : g.IsSymmetric) :
    g = monomial 0 (coeff 0 g) +
      monomial (Finsupp.single 0 1) (coeff (Finsupp.single 0 1) g) +
      monomial (Finsupp.single 1 1) (coeff (Finsupp.single 0 1) g) +
      monomial (Finsupp.single 2 1) (coeff (Finsupp.single 0 1) g) +
      monomial (Finsupp.single 0 2) (coeff (Finsupp.single 0 2) g) +
      monomial (Finsupp.single 1 2) (coeff (Finsupp.single 0 2) g) +
      monomial (Finsupp.single 2 2) (coeff (Finsupp.single 0 2) g) +
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1)
        (coeff (Finsupp.single 0 1 + Finsupp.single 1 1) g) +
      monomial (Finsupp.single 0 1 + Finsupp.single 2 1)
        (coeff (Finsupp.single 0 1 + Finsupp.single 1 1) g) +
      monomial (Finsupp.single 1 1 + Finsupp.single 2 1)
        (coeff (Finsupp.single 0 1 + Finsupp.single 1 1) g) := by
  ext m
  rcases mono_cases2 m with hbig | h
  · rw [coeff_eq_zero_of_gt hg hbig]
    have h0 : (0 : Fin 3 →₀ ℕ) ≠ m := by
      intro he; rw [← he] at hbig; simp at hbig
    have h1 : ∀ i : Fin 3, Finsupp.single i 1 ≠ m := by
      intro i he; rw [← he] at hbig; rw [sum_single i 1] at hbig; omega
    have h2 : ∀ i : Fin 3, Finsupp.single i 2 ≠ m := by
      intro i he; rw [← he] at hbig; rw [sum_single i 2] at hbig; omega
    have h3 : ∀ i j : Fin 3, Finsupp.single i 1 + Finsupp.single j 1 ≠ m := by
      intro i j he; rw [← he] at hbig; have hs := sum_pair_le i j; omega
    simp [coeff_add, coeff_monomial, h0, h1, h2, h3]
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [coeff_add, coeff_monomial, fin3_ext_iff]
    · rw [coeff_symm_2_1 hsym]; simp [coeff_add, coeff_monomial, fin3_ext_iff]
    · rw [coeff_symm_2_2 hsym]; simp [coeff_add, coeff_monomial, fin3_ext_iff]
    · simp [coeff_add, coeff_monomial, fin3_ext_iff]
    · rw [coeff_symm_11_02 hsym]; simp [coeff_add, coeff_monomial, fin3_ext_iff]
    · rw [coeff_symm_11_12 hsym]; simp [coeff_add, coeff_monomial, fin3_ext_iff]
    · simp [coeff_add, coeff_monomial, fin3_ext_iff]
    · rw [coeff_symm_1_1 hsym]; simp [coeff_add, coeff_monomial, fin3_ext_iff]
    · rw [coeff_symm_1_2 hsym]; simp [coeff_add, coeff_monomial, fin3_ext_iff]
    · simp [coeff_add, coeff_monomial, fin3_ext_iff]

/-! ## The core contradiction -/

theorem coeff_mul_C_eq {p : MvPolynomial (Fin 3) ℚ} (m : Fin 3 →₀ ℕ) (a : ℚ) :
    coeff m (p * C a) = a * coeff m p := by
  rw [mul_comm p (C a), coeff_C_mul]

theorem core {f g : MvPolynomial (Fin 3) ℚ} (hfd : f.totalDegree = 1) (hgd : g.totalDegree ≤ 2)
    (hfs : f.IsSymmetric) (hgs : g.IsSymmetric)
    (h : f * g = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3) : False := by
  have hf1 : f.totalDegree ≤ 1 := by omega
  rw [decomp1 hf1 hfs, decomp2 hgd hgs] at h
  have h1 := congrArg (coeff (Finsupp.single (0 : Fin 3) 3)) h
  have h2 := congrArg (coeff (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 1)) h
  have h3 := congrArg (coeff (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 +
    Finsupp.single 2 1)) h
  simp [mul_add, add_mul, monomial_mul, coeff_add, coeff_C_mul, coeff_mul_C_eq, coeff_C,
    coeff_monomial, Finsupp.single_add, MvPolynomial.X_pow_eq_monomial, fin3_ext_iff] at h1 h2 h3
  linarith

end MoProof

open MoProof
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_459632.main := by
  intro f g hfs hgs h
  rw [P_eq] at h
  by_contra hcon
  push_neg at hcon
  obtain ⟨hf0, hg0⟩ := hcon
  have hfne : f ≠ 0 := by
    intro he
    subst he
    have hx := congrArg (coeff (Finsupp.single (0 : Fin 3) 3)) h
    simp [zero_mul, coeff_zero, coeff_add, MvPolynomial.X_pow_eq_monomial, coeff_monomial,
      fin3_ext_iff] at hx
  have hgne : g ≠ 0 := by
    intro he
    subst he
    have hx := congrArg (coeff (Finsupp.single (0 : Fin 3) 3)) h
    simp [mul_zero, coeff_zero, coeff_add, MvPolynomial.X_pow_eq_monomial, coeff_monomial,
      fin3_ext_iff] at hx
  have hdeg : f.totalDegree + g.totalDegree = 3 := by
    have hd := MvPolynomial.totalDegree_mul_of_isDomain hfne hgne
    rw [h, P_deg] at hd
    omega
  rcases Nat.lt_or_ge f.totalDegree 2 with h2 | h2
  · have hdf : f.totalDegree = 1 := by omega
    have hdg : g.totalDegree ≤ 2 := by omega
    exact core hdf hdg hfs hgs h
  · have hdf : f.totalDegree = 2 := by omega
    have hdg : g.totalDegree = 1 := by omega
    have hdg2 : f.totalDegree ≤ 2 := by omega
    refine core hdg hdg2 hgs hfs ?_
    rw [mul_comm]
    exact h
