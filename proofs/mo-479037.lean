import OMAStatements.S_mo_479037
import Mathlib

namespace MO479037Proof

open OMA.S_mo_479037

private lemma T_symm (q : ℤ) (n k : ℕ) : T q n k = T q k n := by
  induction n generalizing k with
  | zero => cases k <;> simp [T]
  | succ n ihn =>
    induction k with
    | zero => simp [T]
    | succ k ihk =>
      simp only [T]
      split_ifs with h1 h2 h2
      · subst n; rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rw [ihk, ihn (k + 1), ihn k]; ring

private def target (q : ℤ) (i j : ℕ) : ℤ :=
  if i = 0 then 1
  else if (j - i) % 2 = 1 then T q i (i + (j - i - 1) / 2)
  else if j = i then q * T q (i - 1) (i - 1)
  else T q i (i + (j - i) / 2 - 1) + T q (i - 1) (i + (j - i) / 2 - 1)

private lemma target_zero (q : ℤ) (j : ℕ) : target q 0 j = 1 := rfl

private lemma target_diag (q : ℤ) {i : ℕ} (hi : 1 ≤ i) :
    target q i i = q * T q (i - 1) (i - 1) := by
  have h0 : i ≠ 0 := by omega
  simp [target, h0]

private lemma target_odd (q : ℤ) {i k r : ℕ} (hi : 1 ≤ i) (hk : k = i + 2 * r + 1) :
    target q i k = T q i (i + r) := by
  subst hk
  have h0 : i ≠ 0 := by omega
  have hm : (i + 2 * r + 1 - i) % 2 = 1 := by omega
  have hd : (i + 2 * r + 1 - i - 1) / 2 = r := by omega
  simp [target, h0, hm, hd]

private lemma target_even (q : ℤ) {i k r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r) (hk : k = i + 2 * r) :
    target q i k = T q i (i + r - 1) + T q (i - 1) (i + r - 1) := by
  subst hk
  have h0 : i ≠ 0 := by omega
  have hm : (i + 2 * r - i) % 2 = 0 := by omega
  have hne : i + 2 * r ≠ i := by omega
  have hd : (i + 2 * r - i) / 2 = r := by omega
  simp [target, h0, show r ≠ 0 by omega]

private lemma target_succ_diag (q : ℤ) (i : ℕ) : target q i (i + 1) = T q i i := by
  cases i with
  | zero => simp [target, T]
  | succ i =>
    simpa [Nat.add_zero] using target_odd q (i := i + 1) (k := i + 2) (r := 0) (by omega) (by omega)

private lemma target_step (q : ℤ) (i j : ℕ) (hij : i + 1 ≤ j) :
    target q (i + 1) (j + 1) =
      target q i (j + 1 + (j + 1 - (i + 1)) % 2) + target q (i + 1) j := by
  set d := j - (i + 1) with hd
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have hj : j = i + 1 := by omega
    rw [hj]
    have hmod : (i + 1 + 1 - (i + 1)) % 2 = 1 := by omega
    rw [hmod, target_odd q (i := i + 1) (k := i + 1 + 1) (r := 0) (by omega) (by omega),
      target_diag q (i := i + 1) (by omega)]
    cases i with
    | zero => simp [target_zero, T, add_comm]
    | succ i =>
      rw [target_odd q (i := i + 1) (k := i + 1 + 1 + 1 + 1) (r := 1) (by omega) (by omega)]
      have hT : T q (i + 2) (i + 2) = q * T q (i + 1) (i + 1) + T q (i + 2) (i + 1) := by
        simp [T]
      have ha : i + 1 + 1 + 0 = i + 2 := by omega
      have hb : i + 1 + 1 - 1 = i + 1 := by omega
      have hc : i + 1 + 1 = i + 2 := by omega
      rw [ha, hb, hc, hT, T_symm q (i + 2) (i + 1)]
      ring
  · rcases Nat.mod_two_eq_zero_or_one d with hm | hm
    · set r := d / 2 with hr
      have hr1 : 1 ≤ r := by omega
      have hmod : (j + 1 - (i + 1)) % 2 = 1 := by omega
      rw [hmod, target_odd q (i := i + 1) (k := j + 1) (r := r) (by omega) (by omega),
        target_even q (i := i + 1) (k := j) (r := r) (by omega) hr1 (by omega)]
      have hT : target q i (j + 1 + 1) = T q i (i + r + 1) := by
        cases i with
        | zero => simp [target_zero, T]
        | succ i =>
          rw [target_odd q (i := i + 1) (k := j + 1 + 1) (r := r + 1) (by omega) (by omega)]
          ring_nf
      rw [hT]
      have hstep : T q (i + 1) (i + r + 1) =
          if i = i + r then q * T q i i + T q (i + 1) (i + r)
          else T q (i + 1) (i + r) + T q i (i + r + 1) + T q i (i + r) := by
        simp [T]
      rw [if_neg (by omega)] at hstep
      have hsub : i + 1 + r - 1 = i + r := by omega
      rw [hsub, Nat.add_sub_cancel, show i + 1 + r = i + r + 1 by omega]
      linarith
    · set r := d / 2 with hr
      have hmod : (j + 1 - (i + 1)) % 2 = 0 := by omega
      rw [hmod, target_even q (i := i + 1) (k := j + 1) (r := r + 1) (by omega) (by omega) (by omega),
        target_odd q (i := i + 1) (k := j) (r := r) (by omega) (by omega)]
      have hT : target q i (j + 1 + 0) = T q i (i + r + 1) := by
        cases i with
        | zero => simp [target_zero, T]
        | succ i =>
          rw [target_odd q (i := i + 1) (k := j + 1 + 0) (r := r + 1) (by omega) (by omega)]
          ring_nf
      rw [hT]
      have hsub : i + 1 + (r + 1) - 1 = i + 1 + r := by omega
      rw [hsub, Nat.add_sub_cancel]
      ring

private lemma pass_outside {q : ℤ} {m i j : ℕ} {nu : ℕ → ℚ} (h : j < i + 1) :
    pass q m i nu j = nu j := by
  cases j with
  | zero => rfl
  | succ j =>
    unfold OMA.S_mo_479037.pass; rw [if_neg (by omega)]

private lemma run_invariant (q : ℤ) (hq : (q : ℚ) ≠ 0) (m i j : ℕ)
    (him : i < m) (hij : i ≤ j) (hjm : j ≤ 2 * m - i) :
    (q : ℚ) ^ i * run q m i j = (target q i j : ℚ) := by
  induction i generalizing j with
  | zero =>
    simp [run, target_zero]
  | succ i ihi =>
    induction j with
    | zero => omega
    | succ j ihj =>
      rcases eq_or_lt_of_le hij with heq | hlt
      · have hjeq : j + 1 = i + 1 := heq.symm
        rw [hjeq]
        have hp : run q m (i + 1) (i + 1) = run q m i (i + 1) :=
          pass_outside (by omega)
        rw [hp, pow_succ', mul_assoc, ihi (i + 1) (by omega) (by omega) (by omega),
          target_succ_diag, target_diag q (by omega)]
        simp
      · have hwin1 : i + 1 + 1 ≤ j + 1 := by omega
        have hwin2 : j + 1 ≤ 2 * m - (i + 1) := hjm
        have hp : run q m (i + 1) (j + 1) =
            1 / (q : ℚ) * run q m i (j + 1 + (j + 1 - (i + 1)) % 2) + run q m (i + 1) j := by
          rw [run, OMA.S_mo_479037.pass, if_pos ⟨hwin1, hwin2⟩]
        have hprev := ihi (j + 1 + (j + 1 - (i + 1)) % 2) (by omega) (by omega) (by omega)
        have hcur := ihj (by omega) (by omega)
        have heq1 : (q : ℚ) ^ (i + 1) * (1 / (q : ℚ) * run q m i (j + 1 + (j + 1 - (i + 1)) % 2)) =
            (q : ℚ) ^ i * run q m i (j + 1 + (j + 1 - (i + 1)) % 2) := by
          rw [pow_succ']
          field_simp [hq]
        rw [hp, mul_add, heq1, hprev, hcur, target_step q i j (by omega)]
        push_cast
        ring

private lemma tvec_stable (q : ℤ) (m i j n : ℕ) (hn : n ≤ i + 1) (hij : i ≤ j) :
    tvec q m j n = tvec q m i n := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; rfl
  | succ j ihj =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rfl
    · rw [← ihj (by omega)]
      simp only [tvec]
      rw [if_neg (by omega)]

end MO479037Proof

open OMA.S_mo_479037 MO479037Proof in
theorem OMA.solution : type_of% @OMA.S_mo_479037.main := by
  intro q hq m n hn hnm
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hst : tvec q m (m - 1) n = tvec q m (n - 1) n :=
    tvec_stable q m (n - 1) (m - 1) n (by omega) (by omega)
  rw [hst]
  rcases eq_or_lt_of_le hn with rfl | hngt
  · simp [tvec, T]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    have ht : tvec q m (k + 1) (k + 2) = (q : ℚ) ^ (k + 1) * run q m (k + 1) (k + 2) := by
      rw [OMA.S_mo_479037.tvec, if_pos rfl]
    rw [ht, run_invariant q hq' m (k + 1) (k + 2) (by omega) (by omega) (by omega),
      target_succ_diag]
