import OMAStatements.S_mo_259331
import Mathlib

namespace OMA.S_mo_259331

lemma coef_nonneg {n : ℕ} {c : ℝ} (hn : 0 < n) (hc0 : 0 < c) (hc1 : c < 1) {k : ℕ} (hk : k ≤ n) :
    0 ≤ up n c k ∧ up n c k ≤ 1 ∧ 0 ≤ down n c k ∧ 0 ≤ 1 - up n c k - down n c k := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hq : (k:ℝ) / n ≤ 1 := by rw [div_le_one hnr]; exact hkn
  have hq0 : 0 ≤ (k:ℝ) / n := by positivity
  unfold up down
  have e : c * k / n = c * ((k:ℝ) / n) := by ring
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mul_nonneg <;> linarith
  · nlinarith
  · positivity
  · nlinarith [mul_nonneg hc0.le (sub_nonneg.mpr hq), mul_nonneg (sub_nonneg.mpr hc1.le) hq0]

lemma kernel_mono {n : ℕ} {c : ℝ} (hn : 0 < n) (hc0 : 0 < c) (hc1 : c < 1) {g h : ℕ → ℝ}
    (hgh : ∀ j ≤ n, g j ≤ h j) {k : ℕ} (hk : k ≤ n) : kernel n c g k ≤ kernel n c h k := by
  obtain ⟨h1, -, h2, h3⟩ := coef_nonneg hn hc0 hc1 hk
  unfold kernel
  split_ifs with hk0
  · exact le_rfl
  · have a1 := hgh (min (k+1) n) (min_le_right _ _)
    have a2 := hgh (k-1) (by omega)
    have a3 := hgh k hk
    have := mul_le_mul_of_nonneg_left a1 h1
    have := mul_le_mul_of_nonneg_left a2 h2
    have := mul_le_mul_of_nonneg_left a3 h3
    linarith

lemma kernel_smul (n : ℕ) (c a : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    kernel n c (fun j => a * g j) k = a * kernel n c g k := by
  unfold kernel; split_ifs <;> ring

lemma r_bounds {n : ℕ} {c : ℝ} (hn : 0 < n) (hc0 : 0 < c) (hc1 : c < 1) :
    0 < r n c ∧ r n c < 1 := by
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold r
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]; linarith

lemma drift {n : ℕ} {c : ℝ} (hn : 0 < n) (hc0 : 0 < c) (hc1 : c < 1) {k : ℕ} (hk : k ≤ n) :
    kernel n c (potential n c) k ≤ (1 - delta n c) * potential n c k := by
  obtain ⟨hr0, hr1⟩ := r_bounds hn hc0 hc1
  obtain ⟨h1, hu1, h2, h3⟩ := coef_nonneg hn hc0 hc1 hk
  unfold kernel
  split_ifs with hk0
  · subst hk0; simp [potential]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k-1, by omega⟩
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have hP : 0 < (r n c)^m := pow_pos hr0 m
    have e1 : potential n c (min (m+1+1) n) ≤
        potential n c (m+1) + r n c * (r n c)^m * (1 - r n c) := by
      rcases le_or_gt (m+2) n with h | h
      · rw [min_eq_left h]; unfold potential; apply le_of_eq; ring
      · have hmin : min (m+1+1) n = m + 1 := by omega
        rw [hmin]
        have : 0 ≤ r n c * (r n c)^m * (1 - r n c) := by
          apply mul_nonneg; positivity; linarith
        linarith
    have e2 : potential n c (m+1-1) = potential n c (m+1) - (r n c)^m * (1 - r n c) := by
      simp only [Nat.add_sub_cancel]; unfold potential; ring
    have hdown : 2 * r n c ≤ down n c (m+1) := by
      unfold down r
      have : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos m
      rw [show 2 * (c / (2 * n)) = c * 1 / n by field_simp]
      apply div_le_div_of_nonneg_right _ hnr.le
      nlinarith
    have hrn : (r n c)^n ≤ (r n c)^(m+1) := pow_le_pow_of_le_one hr0.le hr1.le hk
    have hpot : 0 ≤ potential n c (m+1) ∧ potential n c (m+1) ≤ 1 := by
      unfold potential
      constructor
      · have := pow_le_one₀ hr0.le hr1.le (n := m+1); linarith
      · have := pow_pos hr0 (m+1); linarith
    rw [e2]
    have s1 := mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add'.mpr e1) h1
    have hQ : 0 ≤ r n c * (r n c)^m * (1 - r n c) := by
      apply mul_nonneg; positivity; linarith
    have s2 : up n c (m+1) * (r n c * (r n c)^m * (1 - r n c)) ≤ r n c * (r n c)^m * (1 - r n c) := by
      nlinarith
    have s3 : 2 * r n c * ((r n c)^m * (1 - r n c)) ≤ down n c (m+1) * ((r n c)^m * (1 - r n c)) := by
      apply mul_le_mul_of_nonneg_right hdown
      apply mul_nonneg hP.le; linarith
    have s4 : delta n c * potential n c (m+1) ≤ (1 - r n c) * (r n c * (r n c)^m) := by
      unfold delta
      have : (1 - r n c) * r n c ^ n * potential n c (m+1) ≤ (1 - r n c) * r n c ^ n := by
        have : 0 ≤ (1 - r n c) * r n c ^ n := by apply mul_nonneg; linarith; positivity
        nlinarith [hpot.2]
      have h' : (1 - r n c) * r n c ^ n ≤ (1 - r n c) * (r n c * (r n c)^m) := by
        rw [← pow_succ']; exact mul_le_mul_of_nonneg_left hrn (by linarith)
      linarith
    nlinarith

theorem surv_bound {n : ℕ} {c : ℝ} (hn : 0 < n) (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ t, ∀ k ≤ n, (1 - r n c) * survival n c t k ≤ potential n c k * (1 - delta n c)^t := by
  obtain ⟨hr0, hr1⟩ := r_bounds hn hc0 hc1
  intro t
  induction t with
  | zero =>
    intro k hk
    simp only [survival, pow_zero, mul_one]
    split_ifs with h
    · subst h; simp [potential]
    · unfold potential
      have : r n c ^ k ≤ r n c := pow_le_of_le_one hr0.le hr1.le (by omega)
      linarith
  | succ t ih =>
    intro k hk
    have hd : 0 ≤ 1 - delta n c := by
      unfold delta
      have : r n c ^ n ≤ 1 := pow_le_one₀ hr0.le hr1.le
      nlinarith
    rw [survival, ← kernel_smul]
    calc kernel n c (fun j => (1 - r n c) * survival n c t j) k
        ≤ kernel n c (fun j => (1 - delta n c)^t * potential n c j) k :=
          kernel_mono hn hc0 hc1 (fun j hj => by rw [mul_comm ((1 - delta n c)^t)]; exact ih j hj) hk
      _ = (1 - delta n c)^t * kernel n c (potential n c) k := kernel_smul _ _ _ _ _
      _ ≤ (1 - delta n c)^t * ((1 - delta n c) * potential n c k) :=
          mul_le_mul_of_nonneg_left (drift hn hc0 hc1 hk) (pow_nonneg hd _)
      _ = potential n c k * (1 - delta n c)^(t+1) := by ring

end OMA.S_mo_259331

open OMA.S_mo_259331 in
theorem OMA.solution : type_of% @OMA.S_mo_259331.main := by
  intro n c hn hc0 hc1
  obtain ⟨hr0, hr1⟩ := r_bounds hn hc0 hc1
  have hd0 : 0 < delta n c := by unfold delta; apply mul_pos; linarith; positivity
  have hd1 : delta n c < 1 := by
    unfold delta
    have : r n c ^ n ≤ 1 := pow_le_one₀ hr0.le hr1.le
    nlinarith
  refine ⟨hd0, hd1, fun k hk => drift hn hc0 hc1 hk, surv_bound hn hc0 hc1, ?_⟩
  intro T k hk
  have hφ : 0 ≤ potential n c k := by
    unfold potential; have := pow_le_one₀ hr0.le hr1.le (n := k); linarith
  have hsum : (1 - r n c) * (∑ t ∈ Finset.range T, survival n c t k) ≤
      potential n c k * ∑ t ∈ Finset.range T, (1 - delta n c)^t := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun t _ => surv_bound hn hc0 hc1 t k hk)
  have hgeom : delta n c * ∑ t ∈ Finset.range T, (1 - delta n c)^t = 1 - (1 - delta n c)^T := by
    have := geom_sum_mul (1 - delta n c) T
    linear_combination (-1:ℝ) * this
  have hpow : 0 ≤ (1 - delta n c)^T := pow_nonneg (by linarith) _
  calc delta n c * (1 - r n c) * (∑ t ∈ Finset.range T, survival n c t k)
      = delta n c * ((1 - r n c) * (∑ t ∈ Finset.range T, survival n c t k)) := by ring
    _ ≤ delta n c * (potential n c k * ∑ t ∈ Finset.range T, (1 - delta n c)^t) :=
        mul_le_mul_of_nonneg_left hsum hd0.le
    _ = potential n c k * (1 - (1 - delta n c)^T) := by rw [← hgeom]; ring
    _ ≤ potential n c k := by nlinarith
