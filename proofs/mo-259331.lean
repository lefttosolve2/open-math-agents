import OMAStatements.S_mo_259331
import Mathlib

open OMA.S_mo_259331

theorem OMA.coef (n : ℕ) (c : ℝ) (hn : 0 < n) (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) (hk : k ≤ n) :
    0 ≤ up n c k ∧ up n c k ≤ 1 ∧ 0 ≤ down n c k ∧ 0 ≤ 1 - up n c k - down n c k := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hx : (k:ℝ)/n ≤ 1 := by rw [div_le_one hnr]; exact_mod_cast hk
  have hx0 : 0 ≤ (k:ℝ)/n := by positivity
  unfold up down
  rw [mul_div_assoc]
  refine ⟨by nlinarith, by nlinarith, by positivity, by nlinarith⟩

theorem OMA.kernel_mono (n : ℕ) (c : ℝ) (hn : 0 < n) (hc0 : 0 < c) (hc1 : c < 1) (g h : ℕ → ℝ) (a : ℝ)
    (hgh : ∀ j ≤ n, a * g j ≤ h j) (k : ℕ) (hk : k ≤ n) : a * kernel n c g k ≤ kernel n c h k := by
  obtain ⟨hup, -, hdown, hrest⟩ := OMA.coef n c hn hc0 hc1 k hk
  unfold kernel
  split_ifs with h0
  · simp
  · have h1 := hgh (min (k+1) n) (min_le_right _ _)
    have h2 := hgh (k-1) (by omega)
    have h3 := hgh k hk
    nlinarith [mul_le_mul_of_nonneg_left h1 hup, mul_le_mul_of_nonneg_left h2 hdown,
      mul_le_mul_of_nonneg_left h3 hrest]

theorem OMA.rfacts (n : ℕ) (c : ℝ) (hn : 0 < n) (hc0 : 0 < c) (hc1 : c < 1) :
    0 < r n c ∧ r n c ≤ 1/2 ∧ 2 * r n c = c / n := by
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold r
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · field_simp

theorem OMA.contr (n : ℕ) (c : ℝ) (hn : 0 < n) (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) (hk : k ≤ n) :
    kernel n c (potential n c) k ≤ (1-delta n c)*potential n c k := by
  obtain ⟨hup, hup1, hdown, hrest⟩ := OMA.coef n c hn hc0 hc1 k hk
  obtain ⟨hr0, hr1, hr2⟩ := OMA.rfacts n c hn hc0 hc1
  unfold kernel
  split_ifs with h0
  · subst h0; simp [potential]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    have hD : 2 * r n c ≤ down n c (j+1) := by
      rw [hr2]; unfold down
      have hnr : (0:ℝ) < n := by exact_mod_cast hn
      rw [div_le_div_iff_of_pos_right hnr]; push_cast; nlinarith
    have hp : 0 < r n c ^ j := by positivity
    have hp1 : r n c ^ j ≤ 1 := pow_le_one₀ hr0.le (by linarith)
    have hq : r n c ^ n ≤ r n c ^ (j+1) := pow_le_pow_of_le_one hr0.le (by linarith) hk
    have hq0 : 0 ≤ r n c ^ n := by positivity
    simp only [potential, delta, Nat.add_sub_cancel] at *
    rw [pow_succ] at *
    rcases Nat.lt_or_ge (j+1) n with hlt | hge
    · rw [min_eq_left (by omega), pow_succ, pow_succ]
      nlinarith [mul_nonneg (sub_nonneg.2 hup1) (mul_nonneg (mul_nonneg hp.le hr0.le) (by linarith : (0:ℝ) ≤ 1 - r n c)),
        mul_nonneg (sub_nonneg.2 hD) (mul_nonneg hp.le (by linarith : (0:ℝ) ≤ 1 - r n c)),
        mul_nonneg hq0 (mul_nonneg hp.le hr0.le), mul_nonneg hq0 (by linarith : (0:ℝ) ≤ 1 - r n c),
        mul_nonneg (mul_nonneg hq0 (mul_nonneg hp.le hr0.le)) (by linarith : (0:ℝ) ≤ 1 - r n c)]
    · rw [min_eq_right (by omega)]
      have : n = j + 1 := by omega
      subst this
      rw [pow_succ] at *
      nlinarith [mul_nonneg (sub_nonneg.2 hD) (mul_nonneg hp.le (by linarith : (0:ℝ) ≤ 1 - r (j+1) c)),
        mul_nonneg hq0 (mul_nonneg hp.le hr0.le), mul_nonneg hq0 (by linarith : (0:ℝ) ≤ 1 - r (j+1) c),
        mul_nonneg (mul_nonneg hq0 (mul_nonneg hp.le hr0.le)) (by linarith : (0:ℝ) ≤ 1 - r (j+1) c)]

theorem OMA.surv (n : ℕ) (c : ℝ) (hn : 0 < n) (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ t k, k ≤ n → (1-r n c)*survival n c t k ≤ potential n c k*(1-delta n c)^t := by
  obtain ⟨hr0, hr1, hr2⟩ := OMA.rfacts n c hn hc0 hc1
  intro t
  induction t with
  | zero =>
    intro k hk
    simp only [survival, pow_zero, mul_one, potential]
    split_ifs with h0
    · subst h0; simp
    · have : r n c ^ k ≤ r n c := pow_le_of_le_one hr0.le (by linarith) h0
      linarith
  | succ t ih =>
    intro k hk
    have hd : 0 ≤ 1 - delta n c := by
      have : r n c ^ n ≤ 1 := pow_le_one₀ hr0.le (by linarith)
      unfold delta; nlinarith
    have key := OMA.kernel_mono n c hn hc0 hc1 (survival n c t)
      (fun j => (1 - delta n c)^t * potential n c j) (1 - r n c)
      (fun j hj => by have := ih j hj; linarith) k hk
    have hlin : kernel n c (fun j => (1 - delta n c)^t * potential n c j) k
        = (1 - delta n c)^t * kernel n c (potential n c) k := by
      unfold kernel; split_ifs <;> ring
    have hc := OMA.contr n c hn hc0 hc1 k hk
    have hpt : (0:ℝ) ≤ (1 - delta n c)^t := pow_nonneg hd t
    show (1 - r n c) * kernel n c (survival n c t) k ≤ _
    rw [hlin] at key
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hc hpt]

theorem OMA.solution : type_of% @OMA.S_mo_259331.main := by
  intro n c hn hc0 hc1
  obtain ⟨hr0, hr1, hr2⟩ := OMA.rfacts n c hn hc0 hc1
  have hpn : 0 < r n c ^ n := by positivity
  have hpn1 : r n c ^ n < 1 := pow_lt_one₀ hr0.le (by linarith) (by omega)
  have hd0 : 0 < delta n c := by unfold delta; nlinarith
  have hd1 : delta n c < 1 := by unfold delta; nlinarith
  refine ⟨hd0, hd1, fun k hk => OMA.contr n c hn hc0 hc1 k hk, OMA.surv n c hn hc0 hc1, ?_⟩
  intro T k hk
  have hphi : 0 ≤ potential n c k := by
    unfold potential
    have : r n c ^ k ≤ 1 := pow_le_one₀ hr0.le (by linarith)
    linarith
  have hsum : (1 - r n c) * (∑ t ∈ Finset.range T, survival n c t k)
      ≤ potential n c k * ∑ t ∈ Finset.range T, (1 - delta n c)^t := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun t _ => OMA.surv n c hn hc0 hc1 t k hk)
  have hg := geom_sum_mul (1 - delta n c) T
  have hT : 0 ≤ (1 - delta n c)^T := pow_nonneg (by linarith) T
  have hds : delta n c * ∑ t ∈ Finset.range T, (1 - delta n c)^t = 1 - (1 - delta n c)^T := by
    linarith
  calc delta n c * (1 - r n c) * (∑ t ∈ Finset.range T, survival n c t k)
      = delta n c * ((1 - r n c) * (∑ t ∈ Finset.range T, survival n c t k)) := by ring
    _ ≤ delta n c * (potential n c k * ∑ t ∈ Finset.range T, (1 - delta n c)^t) :=
        mul_le_mul_of_nonneg_left hsum hd0.le
    _ = potential n c k * (1 - (1 - delta n c)^T) := by rw [← hds]; ring
    _ ≤ potential n c k := by nlinarith
