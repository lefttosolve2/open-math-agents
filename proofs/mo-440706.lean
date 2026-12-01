import OMAStatements.S_mo_440706
import Mathlib

namespace OMA.W228b

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

def K (p : ℕ) : ℕ := Nat.log 2 p + 1

abbrev Om (p : ℕ) := Fin (K p) → Bool

def mu (p : ℕ) : Measure (Om p) := (PMF.uniformOfFintype (Om p)).toMeasure

instance (p : ℕ) : IsProbabilityMeasure (mu p) := by unfold mu; infer_instance

def chi {k : ℕ} (c : Fin k → Bool) (ω : Fin k → Bool) : ℝ :=
  ∏ b, if (c b && ω b) = true then (-1 : ℝ) else 1

def Y (p : ℕ) (j : Fin p) (ω : Om p) : ℝ := chi (fun b => (j.val + 1).testBit b.val) ω

def A (p : ℕ) : Matrix (Fin p) (Fin p) ℝ := fun i _ => if i.val = 0 then 1 / Real.sqrt p else 0

lemma sum_chi {k : ℕ} (c : Fin k → Bool) (hc : ∃ b, c b = true) : ∑ ω, chi c ω = 0 := by
  obtain ⟨b, hb⟩ := hc
  unfold chi
  rw [← Fintype.prod_sum (fun b v => if (c b && v) = true then (-1 : ℝ) else 1)]
  apply Finset.prod_eq_zero (Finset.mem_univ b)
  simp [hb]

lemma chi_mul {k : ℕ} (c d ω : Fin k → Bool) :
    chi c ω * chi d ω = chi (fun b => xor (c b) (d b)) ω := by
  unfold chi; rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro b _
  beta_reduce
  generalize c b = x; generalize d b = y; generalize ω b = z
  cases x <;> cases y <;> cases z <;> norm_num

lemma chi_sq {k : ℕ} (c ω : Fin k → Bool) : chi c ω ^ 2 = 1 := by
  rw [sq, chi_mul]; unfold chi; simp

lemma chi_pm {k : ℕ} (c ω : Fin k → Bool) : chi c ω = 1 ∨ chi c ω = -1 := by
  unfold chi
  apply Finset.prod_induction _ (fun x : ℝ => x = 1 ∨ x = -1)
  · rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
  · left; rfl
  · intro b _; split_ifs <;> simp

lemma chi_zero {k : ℕ} (c : Fin k → Bool) : chi c (fun _ => false) = 1 := by
  unfold chi; simp

lemma lt_K (p : ℕ) : p < 2 ^ K p := Nat.lt_pow_succ_log_self (by norm_num) p

lemma bits_eq (k n m : ℕ) (hn : n < 2 ^ k) (hm : m < 2 ^ k)
    (h : ∀ b : Fin k, n.testBit b.val = m.testBit b.val) : n = m := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < k
  · exact h ⟨i, hi⟩
  · have hk : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

lemma Y_ne (p : ℕ) (j : Fin p) : ∃ b : Fin (K p), (j.val + 1).testBit b.val = true := by
  by_contra h; push Not at h
  have := bits_eq (K p) (j.val + 1) 0 (by have := lt_K p; omega) (by positivity)
    (fun b => by simpa using h b)
  omega

lemma Y_dist (p : ℕ) (i j : Fin p) (hij : i ≠ j) :
    ∃ b : Fin (K p), xor ((i.val + 1).testBit b.val) ((j.val + 1).testBit b.val) = true := by
  by_contra h; push Not at h
  apply hij; apply Fin.ext
  have := bits_eq (K p) (i.val + 1) (j.val + 1) (by have := lt_K p; omega)
    (by have := lt_K p; omega) (fun b => by
      have hb := h b
      revert hb; cases (i.val + 1).testBit b.val <;> cases (j.val + 1).testBit b.val <;> simp)
  omega

lemma integral_mu (p : ℕ) (f : Om p → ℝ) : ∫ ω, f ω ∂(mu p) = ((2 : ℝ) ^ K p)⁻¹ * ∑ ω, f ω := by
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  congr 1
  simp [mu, Measure.real]

def B (p : ℕ) : Matrix (Fin p) (Fin p) ℝ := fun _ _ => 1 / (p : ℝ)

lemma B_sq (p : ℕ) : (B p)ᴴ * B p = B p := by
  ext j k
  have hp : (p : ℝ) ≠ 0 := by have := j.pos; positivity
  simp [B, Matrix.mul_apply]
  field_simp

lemma B_norm (p : ℕ) : ‖B p‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (B p)
  rw [B_sq] at h
  nlinarith [norm_nonneg (B p)]

lemma A_sq (p : ℕ) : (A p)ᴴ * A p = B p := by
  ext j k
  have hp0 := j.pos
  have hp : (p : ℝ) ≠ 0 := by positivity
  simp only [Matrix.mul_apply, conjTranspose_apply, A, B, star_trivial]
  rw [Finset.sum_eq_single ⟨0, hp0⟩]
  · simp only [if_true]
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  · intro i _ hi
    have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [this]
  · simp

lemma A_norm (p : ℕ) : ‖A p‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (A p)
  rw [A_sq] at h
  nlinarith [norm_nonneg (A p), B_norm p]

lemma Y_zero (p : ℕ) (j : Fin p) : Y p j (fun _ => false) = 1 := chi_zero _

lemma pow_K (p : ℕ) (hp : p ≠ 0) : (2 : ℝ) ^ K p ≤ 2 * p := by
  have h := Nat.pow_log_le_self 2 hp
  have h2 : 2 ^ K p ≤ 2 * p := by unfold K; rw [pow_succ]; omega
  exact_mod_cast h2

lemma sol : type_of% @OMA.S_mo_440706.main := by
  refine ⟨Om, fun p => inferInstance, mu, Y, A, fun p => inferInstance,
    fun p i m => Integrable.of_finite, ?_, ?_, ?_, ?_, ⟨1, fun p => A_norm p⟩, 4, by norm_num, 0, ?_⟩
  · intro p i
    rw [integral_mu]; unfold Y; rw [sum_chi _ (Y_ne p i), mul_zero]
  · intro p i
    unfold Y; simp only [chi_sq]; simp
  · intro p i j hij
    rw [integral_mu]; unfold Y; simp only [chi_mul]; rw [sum_chi _ (Y_dist p i j hij), mul_zero]
  · intro m _
    refine ⟨1, fun p i => ?_⟩
    calc ∫ ω, Y p i ω ^ m ∂(mu p) ≤ ∫ _ω, (1 : ℝ) ∂(mu p) := by
          apply integral_mono Integrable.of_finite Integrable.of_finite
          intro ω
          rcases chi_pm (fun b : Fin (K p) => (i.val + 1).testBit b.val) ω with h | h
          · show chi _ ω ^ m ≤ 1
            rw [h, one_pow]
          · show chi _ ω ^ m ≤ 1
            rw [h]
            rcases neg_one_pow_eq_or ℝ m with h' | h' <;> rw [h'] <;> norm_num
      _ = 1 := by simp
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * C)
    have h := hC (n + 1) (Nat.succ_pos n)
    rw [integral_mu] at h
    set p := n + 1 with hpdef
    have hp0 : p ≠ 0 := by omega
    have hpr : (0 : ℝ) < p := by positivity
    have hsum : ((A p *ᵥ fun j => Y p j (fun _ => false)) ⟨0, Nat.succ_pos n⟩) ^ 4
        ≤ ∑ ω, ((A p *ᵥ fun j => Y p j ω) ⟨0, Nat.succ_pos n⟩) ^ 4 :=
      Finset.single_le_sum (f := fun ω => ((A p *ᵥ fun j => Y p j ω) ⟨0, Nat.succ_pos n⟩) ^ 4)
        (fun ω _ => by positivity) (Finset.mem_univ _)
    have hval : (A p *ᵥ fun j => Y p j (fun _ => false)) ⟨0, Nat.succ_pos n⟩ = Real.sqrt p := by
      simp only [Matrix.mulVec, dotProduct, Y_zero, mul_one, A, if_true]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hs := Real.mul_self_sqrt (le_of_lt hpr)
      have hs0 : 0 < Real.sqrt p := Real.sqrt_pos.2 hpr
      field_simp
      linarith
    rw [hval] at hsum
    have h4 : Real.sqrt (p : ℝ) ^ 4 = (p : ℝ) ^ 2 := by
      have hs := Real.sq_sqrt (le_of_lt hpr)
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs]
    rw [h4] at hsum
    have hK := pow_K p hp0
    have hKpos : (0 : ℝ) < 2 ^ K p := by positivity
    have h1 : ((2 : ℝ) ^ K p)⁻¹ * (p : ℝ) ^ 2 ≤ ((2 : ℝ) ^ K p)⁻¹ *
        ∑ ω, ((A p *ᵥ fun j => Y p j ω) ⟨0, Nat.succ_pos n⟩) ^ 4 :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have h2 : (p : ℝ) / 2 ≤ ((2 : ℝ) ^ K p)⁻¹ * (p : ℝ) ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ hKpos]
      nlinarith
    have hpn : (p : ℝ) = n + 1 := by rw [hpdef]; push_cast; ring
    linarith

end

end OMA.W228b

theorem OMA.solution : type_of% @OMA.S_mo_440706.main := OMA.W228b.sol
