import OMAStatements.S_mo_277662

namespace OMA.P_mo_277662

open OMA.S_mo_277662

private lemma hasSum_prod_mul_of_nonneg {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j) :
    HasSum (fun x : ℕ × ℕ => f x.1 * g x.2) (a * b) := by
  have hsum : Summable (fun x : ℕ × ℕ => f x.1 * g x.2) := by
    rw [summable_prod_of_nonneg (fun x => mul_nonneg (hf0 x.1) (hg0 x.2))]
    refine ⟨fun i => hg.summable.mul_left (f i), ?_⟩
    have hrew : (fun i => ∑' j, f i * g j) = fun i => f i * b := by
      ext i; rw [tsum_mul_left, hg.tsum_eq]
    rw [hrew]
    exact hf.summable.mul_right b
  rw [hsum.hasSum_iff]
  rw [hsum.tsum_prod' (fun i => hg.summable.mul_left (f i))]
  simp_rw [tsum_mul_left, hg.tsum_eq]
  rw [tsum_mul_right, hf.tsum_eq]

private lemma alg_id (p L2 Lp Lq : ℝ) (hp_ne : p ≠ 0) (h2p_ne : 2 - p ≠ 0) :
    (2 * p ^ 2 * Lp) * (p * (2 - p))⁻¹ +
      (2 * p ^ 2 * Lq) * ((1 - p) ^ 2 / (p * (2 - p)) ^ 2) +
    ((2 * p ^ 2 * (1 - p) * (L2 + 2 * Lp + Lq)) * ((p * (2 - p))⁻¹ * p⁻¹) +
      (4 * p ^ 2 * (1 - p) * Lq) * (((1 - p) ^ 2 / (p * (2 - p)) ^ 2) * p⁻¹) +
      (2 * p ^ 2 * (1 - p) * Lq) * ((p * (2 - p))⁻¹ * ((1 - p) / p ^ 2))) =
    (2 - 2 * p) / (2 - p) * L2 + 2 * Lp + (2 - 2 * p) / p * Lq := by
  field_simp [hp_ne, h2p_ne]
  ring

set_option maxHeartbeats 800000 in
theorem solution : ∀ p : ℝ, 0 < p → p < 1 →
    entropy2 p = (2 - 2 * p) / (2 - p) * Real.log 2 + 2 * Real.log p +
      (2 - 2 * p) / p * Real.log (1 - p) := by
  intro p hp0 hp1
  set q : ℝ := 1 - p
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hq2_0 : 0 ≤ q ^ 2 := sq_nonneg q
  have hq2_1 : q ^ 2 < 1 := by nlinarith
  have hnorm_q : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  have hnorm_q2 : ‖q ^ 2‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq2_0]; exact hq2_1
  -- Basic 1D geometric series
  have hG1 : HasSum (fun d : ℕ => q ^ d) (1 - q)⁻¹ :=
    hasSum_geometric_of_lt_one (le_of_lt hq0) hq1
  have hG2 : HasSum (fun i : ℕ => (q ^ 2) ^ i) (1 - q ^ 2)⁻¹ :=
    hasSum_geometric_of_lt_one hq2_0 hq2_1
  have hN1 : HasSum (fun d : ℕ => (d : ℝ) * q ^ d) (q / (1 - q) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm_q
  have hN2 : HasSum (fun i : ℕ => (i : ℝ) * (q ^ 2) ^ i) (q ^ 2 / (1 - q ^ 2) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm_q2
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have hq_ne : q ≠ 0 := ne_of_gt hq0
  have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp_ne
  have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq_ne
  -- Expand diagonal term: Pdiag p i * log (Pdiag p i)
  have hdiag_eq : ∀ i : ℕ, Pdiag p i * Real.log (Pdiag p i) =
      (2 * p ^ 2 * Real.log p) * (q ^ 2) ^ i +
      (2 * p ^ 2 * Real.log q) * ((i : ℝ) * (q ^ 2) ^ i) := by
    intro i
    have hP : Pdiag p i = p ^ 2 * (q ^ 2) ^ i := by
      dsimp only [Pdiag, q]
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i 2]
      ring
    rw [hP]
    have hlog : Real.log (p ^ 2 * (q ^ 2) ^ i) = 2 * Real.log p + 2 * (i : ℝ) * Real.log q := by
      rw [Real.log_mul hp2_ne (pow_ne_zero i hq2_ne), Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hlog]; ring
  have hdiag_sum : HasSum (fun i : ℕ => Pdiag p i * Real.log (Pdiag p i))
      ((2 * p ^ 2 * Real.log p) * (1 - q ^ 2)⁻¹ +
       (2 * p ^ 2 * Real.log q) * (q ^ 2 / (1 - q ^ 2) ^ 2)) := by
    simp_rw [hdiag_eq]
    exact (hG2.mul_left _).add (hN2.mul_left _)
  -- Expand off-diagonal term: Poff p (i, d) * log (Poff p (i, d))
  have hoff_eq : ∀ x : ℕ × ℕ, Poff p x * Real.log (Poff p x) =
      (2 * p ^ 2 * q * (Real.log 2 + 2 * Real.log p + Real.log q)) * ((q ^ 2) ^ x.1 * q ^ x.2) +
      (4 * p ^ 2 * q * Real.log q) * (((x.1 : ℝ) * (q ^ 2) ^ x.1) * q ^ x.2) +
      (2 * p ^ 2 * q * Real.log q) * ((q ^ 2) ^ x.1 * ((x.2 : ℝ) * q ^ x.2)) := by
    intro ⟨i, d⟩
    have hP : Poff p (i, d) = 2 * p ^ 2 * q * ((q ^ 2) ^ i * q ^ d) := by
      dsimp only [Poff, q]
      rw [← pow_mul, mul_comm 2 i]
      have hpow : (1 - p) ^ i * (1 - p) ^ (i + d + 1) = (1 - p) * ((1 - p) ^ (i * 2) * (1 - p) ^ d) := by
        rw [← pow_add, ← pow_add, ← pow_succ']
        congr 1; omega
      calc 2 * ((1 - p) ^ i * p) * ((1 - p) ^ (i + d + 1) * p)
          = 2 * p ^ 2 * ((1 - p) ^ i * (1 - p) ^ (i + d + 1)) := by ring
        _ = 2 * p ^ 2 * ((1 - p) * ((1 - p) ^ (i * 2) * (1 - p) ^ d)) := by rw [hpow]
        _ = 2 * p ^ 2 * (1 - p) * ((1 - p) ^ (i * 2) * (1 - p) ^ d) := by ring
    rw [hP]
    have h2ne : (2 : ℝ) ≠ 0 := two_ne_zero
    have hlog : Real.log (2 * p ^ 2 * q * ((q ^ 2) ^ i * q ^ d)) =
        Real.log 2 + 2 * Real.log p + Real.log q + 2 * (i : ℝ) * Real.log q + (d : ℝ) * Real.log q := by
      rw [Real.log_mul (mul_ne_zero (mul_ne_zero h2ne hp2_ne) hq_ne)
          (mul_ne_zero (pow_ne_zero i hq2_ne) (pow_ne_zero d hq_ne)),
        Real.log_mul (mul_ne_zero h2ne hp2_ne) hq_ne,
        Real.log_mul h2ne hp2_ne,
        Real.log_mul (pow_ne_zero i hq2_ne) (pow_ne_zero d hq_ne),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hlog]; ring
  have hP00 : HasSum (fun x : ℕ × ℕ => (q ^ 2) ^ x.1 * q ^ x.2) ((1 - q ^ 2)⁻¹ * (1 - q)⁻¹) :=
    hasSum_prod_mul_of_nonneg hG2 hG1 (fun i => pow_nonneg hq2_0 i) (fun d => pow_nonneg (le_of_lt hq0) d)
  have hP10 : HasSum (fun x : ℕ × ℕ => ((x.1 : ℝ) * (q ^ 2) ^ x.1) * q ^ x.2)
      ((q ^ 2 / (1 - q ^ 2) ^ 2) * (1 - q)⁻¹) :=
    hasSum_prod_mul_of_nonneg hN2 hG1
      (fun i => mul_nonneg (Nat.cast_nonneg i) (pow_nonneg hq2_0 i))
      (fun d => pow_nonneg (le_of_lt hq0) d)
  have hP01 : HasSum (fun x : ℕ × ℕ => (q ^ 2) ^ x.1 * ((x.2 : ℝ) * q ^ x.2))
      ((1 - q ^ 2)⁻¹ * (q / (1 - q) ^ 2)) :=
    hasSum_prod_mul_of_nonneg hG2 hN1
      (fun i => pow_nonneg hq2_0 i)
      (fun d => mul_nonneg (Nat.cast_nonneg d) (pow_nonneg (le_of_lt hq0) d))
  have hoff_sum : HasSum (fun x : ℕ × ℕ => Poff p x * Real.log (Poff p x))
      ((2 * p ^ 2 * q * (Real.log 2 + 2 * Real.log p + Real.log q)) * ((1 - q ^ 2)⁻¹ * (1 - q)⁻¹) +
       (4 * p ^ 2 * q * Real.log q) * ((q ^ 2 / (1 - q ^ 2) ^ 2) * (1 - q)⁻¹) +
       (2 * p ^ 2 * q * Real.log q) * ((1 - q ^ 2)⁻¹ * (q / (1 - q) ^ 2))) := by
    simp_rw [hoff_eq]
    exact ((hP00.mul_left _).add (hP10.mul_left _)).add (hP01.mul_left _)
  unfold entropy2
  rw [hdiag_sum.tsum_eq, hoff_sum.tsum_eq]
  have h1q : 1 - q = p := by dsimp only [q]; ring
  have h1q2 : 1 - q ^ 2 = p * (2 - p) := by dsimp only [q]; ring
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have h2p_ne : 2 - p ≠ 0 := by linarith
  rw [h1q, h1q2]
  dsimp only [q]
  exact alg_id p (Real.log 2) (Real.log p) (Real.log (1 - p)) hp_ne h2p_ne

end OMA.P_mo_277662

theorem OMA.solution : type_of% @OMA.S_mo_277662.main :=
  OMA.P_mo_277662.solution
