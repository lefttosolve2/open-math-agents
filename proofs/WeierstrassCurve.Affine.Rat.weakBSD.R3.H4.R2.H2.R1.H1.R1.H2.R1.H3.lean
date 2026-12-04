import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1
import Mathlib

lemma oma_rec_bound_aux (x : ℕ → ℝ) (q c s : ℝ) (hq : 0 ≤ q) (hcq : c ≤ q)
    (hs : 0 ≤ s) (hsq : s ≤ q) (h0 : |x 0| ≤ 1)
    (h : ∀ k : ℕ, |x (k + 1)| ≤ c * |x k| + s ^ (k + 1)) :
    ∀ k : ℕ, |x k| ≤ (k + 1) * q ^ k := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have hc : c * |x k| ≤ q * ((k + 1) * q ^ k) := by
      have hxk : 0 ≤ |x k| := abs_nonneg _
      calc c * |x k| ≤ q * |x k| := mul_le_mul_of_nonneg_right hcq hxk
        _ ≤ q * ((k + 1) * q ^ k) := mul_le_mul_of_nonneg_left ih hq
    have hsp : s ^ (k + 1) ≤ q ^ (k + 1) := pow_le_pow_left₀ hs hsq _
    calc |x (k + 1)| ≤ c * |x k| + s ^ (k + 1) := h k
      _ ≤ q * ((k + 1) * q ^ k) + q ^ (k + 1) := add_le_add hc hsp
      _ = ((((k + 1 : ℕ) : ℝ)) + 1) * q ^ (k + 1) := by push_cast; ring

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1.H3 := by
  intro a q x hq ha h0 h1 hrec
  have hx0 : |x 0| ≤ 1 := by rw [h0]; simp
  have haq := abs_le.mp ha
  have key : ∃ c s : ℝ, c ≤ q ∧ 0 ≤ s ∧ s ≤ q ∧
      ∀ k : ℕ, |x (k + 1)| ≤ c * |x k| + s ^ (k + 1) := by
    rcases le_or_gt (a ^ 2) (4 * q) with ha2 | ha2
    · -- complex or double roots
      obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = q :=
        ⟨Real.sqrt q, Real.sqrt_nonneg q, Real.sq_sqrt (by linarith)⟩
      have hr1 : 1 ≤ r := by nlinarith
      have hrq : r ≤ q := by nlinarith
      have har : |a| ≤ 2 * r := by
        exact abs_le_of_sq_le_sq (by nlinarith) (by linarith)
      have inv : ∀ k : ℕ, x (k + 1) ^ 2 - a * x (k + 1) * x k + q * x k ^ 2 = q ^ (k + 1) := by
        intro k
        induction k with
        | zero => simp only [zero_add, h0, h1]; ring
        | succ k ih =>
          have h2 : x (k + 1 + 1) = a * x (k + 1) - q * x k := hrec k
          linear_combination (x (k + 1 + 1) - q * x k) * h2 + q * ih
      refine ⟨|a| / 2, r, by linarith, hr0, hrq, ?_⟩
      intro k
      have e : (2 * r ^ (k + 1)) ^ 2 = 4 * q ^ (k + 1) := by rw [← hr2]; ring
      have hsq : (2 * x (k + 1) - a * x k) ^ 2 ≤ (2 * r ^ (k + 1)) ^ 2 := by
        rw [e]
        nlinarith [inv k, mul_nonneg (sub_nonneg.mpr ha2) (sq_nonneg (x k))]
      have hpow : 0 ≤ 2 * r ^ (k + 1) := by
        have := pow_nonneg hr0 (k + 1); linarith
      have habs := abs_le.mp (abs_le_of_sq_le_sq hsq hpow)
      have h3 := abs_le.mp (le_of_eq (abs_mul a (x k)))
      rw [abs_le]
      constructor <;> linarith [habs.1, habs.2, h3.1, h3.2]
    · -- distinct real roots
      obtain ⟨d, hd⟩ : ∃ d : ℝ, d ^ 2 = a ^ 2 - 4 * q :=
        ⟨Real.sqrt (a ^ 2 - 4 * q), Real.sq_sqrt (by linarith)⟩
      obtain ⟨α, β, hs, hp⟩ : ∃ α β : ℝ, α + β = a ∧ α * β = q :=
        ⟨(a + d) / 2, (a - d) / 2, by ring, by linear_combination (-1 / 4 : ℝ) * hd⟩
      have rel : ∀ k : ℕ, x (k + 1) - α * x k = β ^ (k + 1) := by
        intro k
        induction k with
        | zero => simp only [zero_add, h0, h1]; linear_combination (-1 : ℝ) * hs
        | succ k ih =>
          have h2 : x (k + 1 + 1) = a * x (k + 1) - q * x k := hrec k
          linear_combination h2 - x (k + 1) * hs + x k * hp + β * ih
      have hpos : 0 < α * β := by rw [hp]; linarith
      have hab : |α| ≤ q ∧ |β| ≤ q := by
        rcases mul_pos_iff.mp hpos with h | h
        · rw [abs_of_pos h.1, abs_of_pos h.2]; constructor <;> linarith
        · rw [abs_of_neg h.1, abs_of_neg h.2]; constructor <;> linarith
      refine ⟨|α|, |β|, hab.1, abs_nonneg _, hab.2, ?_⟩
      intro k
      have e : x (k + 1) = α * x k + β ^ (k + 1) := by linarith [rel k]
      have h3 := abs_le.mp (le_of_eq (abs_mul α (x k)))
      have h4 := abs_le.mp (le_of_eq (abs_pow β (k + 1)))
      rw [e, abs_le]
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  obtain ⟨c, s, hcq, hs0, hsq, hstep⟩ := key
  exact oma_rec_bound_aux x q c s (by linarith) hcq hs0 hsq hx0 hstep
