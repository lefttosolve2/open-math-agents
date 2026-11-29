import OMAStatements.S_mo_410600
import Mathlib

open Filter Topology Finset

namespace OMA.Work410600

/-- `ω = exp(2πi/3)`. -/
noncomputable abbrev ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem omega_cube : ω ^ 3 = 1 := by
  rw [← Complex.exp_nat_mul]
  have : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

theorem omega_ne_one : ω ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h2 : (2 * Real.pi * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have : (1 : ℂ) = 3 * n := by
    have := hn
    field_simp at this
    linear_combination this
  have h3 : (1 : ℤ) = 3 * n := by exact_mod_cast this
  omega

theorem omega_sum : 1 + ω + ω ^ 2 = 0 := by
  have h : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
    linear_combination omega_cube
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (sub_eq_zero.mp h) omega_ne_one
  · exact h

theorem cube_factor (a : ℂ) : (1 + a) * (1 + ω * a) * (1 + ω ^ 2 * a) = 1 + a ^ 3 := by
  linear_combination (a + a ^ 2 * ω) * omega_sum + a ^ 3 * omega_cube

/-- The product `∏_{j < M} (1 + z/(j+1))`. -/
noncomputable def R (z : ℂ) (M : ℕ) : ℂ := ∏ j ∈ range M, (1 + z / ((j : ℂ) + 1))

theorem prod_shift (z : ℂ) (M : ℕ) :
    ∏ j ∈ range M, (1 + z + (j : ℂ)) = (M.factorial : ℂ) * R z M := by
  unfold R
  have : ∀ j ∈ range M, (1 + z + (j : ℂ)) = ((j : ℂ) + 1) * (1 + z / ((j : ℂ) + 1)) := by
    intro j _
    have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    field_simp
    ring
  rw [prod_congr rfl this, prod_mul_distrib]
  congr 1
  rw [← Finset.prod_range_add_one_eq_factorial]
  push_cast
  rfl

theorem GammaSeq_eq (z : ℂ) (N : ℕ) (hR : R z (N + 1) ≠ 0) :
    Complex.GammaSeq (1 + z) N = (N : ℂ) ^ (1 + z) / (((N : ℂ) + 1) * R z (N + 1)) := by
  unfold Complex.GammaSeq
  rw [prod_shift, Nat.factorial_succ]
  have hf : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  push_cast
  field_simp

theorem prod_R (x : ℂ) (M : ℕ) :
    R x M * R (ω * x) M * R (ω ^ 2 * x) M = ∏ j ∈ range M, (1 + x ^ 3 / ((j : ℂ) + 1) ^ 3) := by
  unfold R
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [mul_div_assoc, mul_div_assoc, cube_factor, div_pow]

theorem Icc_prod (f : ℕ → ℂ) (N : ℕ) :
    ∏ n ∈ Icc 1 N, f n = ∏ j ∈ range N, f (j + 1) := by
  rw [show Icc 1 N = Ioc 0 N from Finset.Icc_add_one_left_eq_Ioc 0 N]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, ← ih, Finset.prod_Ioc_succ_top (Nat.zero_le N)]

theorem cpow_three (x : ℂ) (N : ℕ) (hN : N ≠ 0) :
    (N : ℂ) ^ (1 + x) * (N : ℂ) ^ (1 + ω * x) * (N : ℂ) ^ (1 + ω ^ 2 * x) = (N : ℂ) ^ 3 := by
  have h0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [← Complex.cpow_add _ _ h0, ← Complex.cpow_add _ _ h0]
  have : 1 + x + (1 + ω * x) + (1 + ω ^ 2 * x) = ((3 : ℕ) : ℂ) := by
    linear_combination x * omega_sum
  rw [this, Complex.cpow_natCast]

theorem prodThm : ∀ x : ℂ,
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.Icc 1 N, (1 + x ^ 3 / (n : ℂ) ^ 3)) atTop
      (𝓝 (Complex.Gamma (1 + x) *
        Complex.Gamma (1 + Complex.exp (2 * Real.pi * Complex.I / 3) * x) *
        Complex.Gamma (1 + Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 * x))⁻¹) := by
  intro x
  change Tendsto _ atTop (𝓝 (Complex.Gamma (1 + x) * Complex.Gamma (1 + ω * x) *
    Complex.Gamma (1 + ω ^ 2 * x))⁻¹)
  by_cases hzero : ∃ m : ℕ, 1 ≤ m ∧ 1 + x ^ 3 / (m : ℂ) ^ 3 = 0
  · obtain ⟨m, hm, hm0⟩ := hzero
    -- the right side is `0⁻¹ = 0`
    have hG : Complex.Gamma (1 + x) * Complex.Gamma (1 + ω * x) *
        Complex.Gamma (1 + ω ^ 2 * x) = 0 := by
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hc := cube_factor (x / m)
      rw [div_pow, hm0] at hc
      have key : ∀ z : ℂ, 1 + z / m = 0 → Complex.Gamma (1 + z) = 0 := by
        intro z hz
        have : 1 + z = -(((m - 1 : ℕ) : ℕ) : ℂ) := by
          have hz' : z = -m := by field_simp at hz; linear_combination hz
          rw [hz']; push_cast [Nat.cast_sub hm]; ring
        rw [this]; exact Complex.Gamma_neg_nat_eq_zero _
      rcases mul_eq_zero.mp hc with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rw [key x h]; ring
        · rw [← mul_div_assoc] at h; rw [key _ h]; ring
      · rw [← mul_div_assoc] at h; rw [key _ h]; ring
    rw [hG, inv_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop m] with N hN
    symm
    apply prod_eq_zero (i := m) (by simp [Finset.mem_Icc]; omega) hm0
  · push_neg at hzero
    have hfac : ∀ z : ℂ, (z = x ∨ z = ω * x ∨ z = ω ^ 2 * x) → ∀ m : ℕ, 1 ≤ m →
        1 + z / (m : ℂ) ≠ 0 := by
      intro z hz m hm h0
      apply hzero m hm
      have hc := cube_factor (x / m)
      rw [div_pow] at hc
      rw [← hc]
      rcases hz with rfl | rfl | rfl
      · rw [h0]; ring
      · rw [mul_div_assoc] at h0; rw [h0]; ring
      · rw [mul_div_assoc] at h0; rw [h0]; ring
    have hRne : ∀ z : ℂ, (z = x ∨ z = ω * x ∨ z = ω ^ 2 * x) → ∀ M, R z M ≠ 0 := by
      intro z hz M
      unfold R
      rw [prod_ne_zero_iff]
      intro j _
      have := hfac z hz (j + 1) (by omega)
      push_cast at this
      exact this
    have hGne : ∀ z : ℂ, (z = x ∨ z = ω * x ∨ z = ω ^ 2 * x) → Complex.Gamma (1 + z) ≠ 0 := by
      intro z hz
      apply Complex.Gamma_ne_zero
      intro k hk
      apply hfac z hz (k + 1) (by omega)
      have : z = -((k : ℂ) + 1) := by linear_combination hk
      rw [this]; push_cast
      have : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      field_simp; ring
    have hG : Complex.Gamma (1 + x) * Complex.Gamma (1 + ω * x) *
        Complex.Gamma (1 + ω ^ 2 * x) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hGne x (Or.inl rfl)) (hGne _ (Or.inr (Or.inl rfl))))
        (hGne _ (Or.inr (Or.inr rfl)))
    -- limits of the GammaSeq product
    have hlim : Tendsto (fun N : ℕ => Complex.GammaSeq (1 + x) N * Complex.GammaSeq (1 + ω * x) N *
        Complex.GammaSeq (1 + ω ^ 2 * x) N) atTop
        (𝓝 (Complex.Gamma (1 + x) * Complex.Gamma (1 + ω * x) * Complex.Gamma (1 + ω ^ 2 * x))) :=
      ((Complex.GammaSeq_tendsto_Gamma _).mul (Complex.GammaSeq_tendsto_Gamma _)).mul
        (Complex.GammaSeq_tendsto_Gamma _)
    have hratio : Tendsto (fun N : ℕ => ((N : ℂ) / ((N : ℂ) + 1)) ^ 3) atTop (𝓝 1) := by
      have h := (tendsto_natCast_div_add_atTop (1 : ℂ)).pow 3
      simpa using h
    have hQ : Tendsto (fun N : ℕ => ∏ j ∈ range (N + 1), (1 + x ^ 3 / ((j : ℂ) + 1) ^ 3)) atTop
        (𝓝 (Complex.Gamma (1 + x) * Complex.Gamma (1 + ω * x) *
          Complex.Gamma (1 + ω ^ 2 * x))⁻¹) := by
      have h := hratio.mul (hlim.inv₀ hG)
      rw [one_mul] at h
      apply h.congr'
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : N ≠ 0 := by omega
      rw [GammaSeq_eq x N (hRne x (Or.inl rfl) _),
        GammaSeq_eq _ N (hRne _ (Or.inr (Or.inl rfl)) _),
        GammaSeq_eq _ N (hRne _ (Or.inr (Or.inr rfl)) _), ← prod_R]
      have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
      have h0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
      have hc := cpow_three x N hN0
      have r1 := hRne x (Or.inl rfl) (N + 1)
      have r2 := hRne _ (Or.inr (Or.inl rfl)) (N + 1)
      have r3 := hRne _ (Or.inr (Or.inr rfl)) (N + 1)
      have p1 : (N : ℂ) ^ (1 + x) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; tauto
      have p2 : (N : ℂ) ^ (1 + ω * x) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; tauto
      have p3 : (N : ℂ) ^ (1 + ω ^ 2 * x) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; tauto
      rw [div_mul_div_comm, div_mul_div_comm, hc]
      field_simp
    have := (tendsto_add_atTop_iff_nat
      (f := fun M => ∏ j ∈ range M, (1 + x ^ 3 / ((j : ℂ) + 1) ^ 3)) 1).mp hQ
    refine this.congr (fun N => ?_)
    rw [Icc_prod]
    simp only [Nat.cast_add, Nat.cast_one]

end OMA.Work410600

theorem OMA.solution : type_of% @OMA.S_mo_410600.main := OMA.Work410600.prodThm

