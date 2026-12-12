import OMAStatements.S_oeis_a208277

namespace OMA.A208277

open OMA.S_oeis_a208277

private theorem q0 (b : ℕ) : prFrom b 0 = 1 := by
  rw [prFrom]
  simp

private theorem q1 (b : ℕ) {m : ℕ} (hm : m ≠ 0) :
    prFrom b m = (m % (b + 2)) * prFrom (b + 1) (m / (b + 2)) := by
  rw [prFrom]
  simp [hm]

private theorem q2 {b d q : ℕ} (hd : 0 < d) (hlt : d < b + 2) :
    prFrom b (d + (b + 2) * q) = d * prFrom (b + 1) q := by
  rw [q1 _ (by omega)]
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
    Nat.add_mul_div_left _ _ (by omega : 0 < b + 2), Nat.div_eq_of_lt hlt, zero_add]

private theorem q3 {b d : ℕ} (hd : 0 < d) (hlt : d < b + 2) :
    prFrom b d = d := by
  simpa only [mul_zero, add_zero, q0, mul_one] using
    (q2 (q := 0) hd hlt)

private theorem q4 : pr 0 = 1 := q0 0

private theorem pr_one : pr 1 = 1 := q3 (b := 0) (by omega) (by omega)

private theorem q5 {m : ℕ} (hm : m % 2 = 0) : pr m ≤ 1 := by
  rcases eq_or_ne m 0 with rfl | hn
  · rw [q4]
  · unfold pr
    rw [q1 0 hn]
    change (m % 2) * prFrom 1 (m / 2) ≤ 1
    simp [hm]

private theorem q6 {m : ℕ} (h : 1 < pr m) : 1 < m := by
  by_contra! hm
  interval_cases m
  · simp [q4] at h
  · simp [pr_one] at h

private theorem q7 {m t : ℕ} (h : pr^[t] m ≤ 1) : persistence m ≤ t :=
  Nat.sInf_le (s := {i : ℕ | pr^[i] m ≤ 1}) h

private theorem q8 {m : ℕ} (hm : m ≤ 1) : persistence m = 0 :=
  Nat.eq_zero_of_le_zero (q7 (t := 0) hm)

private theorem q9 {m : ℕ} (hp : 0 < persistence m) : 1 < m := by
  by_contra! hm
  rw [q8 hm] at hp
  omega

private theorem qa {m : ℕ} (hm : 1 < m)
    (hhit : pr^[persistence (pr m)] (pr m) ≤ 1) :
    persistence m = persistence (pr m) + 1 := by
  have hsucc : pr^[(persistence (pr m) + 1)] m ≤ 1 := by
    rw [Function.iterate_succ_apply]
    exact hhit
  have hmin : pr^[persistence m] m ≤ 1 :=
    Nat.sInf_mem (s := {t : ℕ | pr^[t] m ≤ 1}) ⟨_, hsucc⟩
  apply Nat.le_antisymm (q7 hsucc)
  cases ht : persistence m with
  | zero =>
      rw [ht, Function.iterate_zero_apply] at hmin
      omega
  | succ t =>
      rw [ht, Function.iterate_succ_apply] at hmin
      exact Nat.succ_le_succ (q7 hmin)

private theorem qb {m : ℕ} (hm : 1 < m)
    (hp : 0 < persistence (pr m)) : persistence m = persistence (pr m) + 1 := by
  apply qa hm
  exact Nat.sInf_mem (s := {t : ℕ | pr^[t] (pr m) ≤ 1}) (Nat.nonempty_of_pos_sInf hp)

private theorem qc : persistence 2 = 1 := by
  have hp : pr 2 ≤ 1 := q5 (by omega)
  have hz := q8 hp
  have hhit : pr^[persistence (pr 2)] (pr 2) ≤ 1 := by
    rwa [hz, Function.iterate_zero_apply]
  rw [qa (by omega) hhit, hz]

private theorem qd {m : ℕ} (hp : 2 < persistence m) :
    4 ≤ m ∧ 3 ∣ m := by
  have hm := q9 (show 0 < persistence m by omega)
  have hodd : pr m % 2 ≠ 0 := by
    intro heven
    have h2 : pr^[2] m ≤ 1 := q5 heven
    have := q7 h2
    omega
  have hprod : pr m = (m % 2) * prFrom 1 (m / 2) :=
    q1 0 (by omega)
  have hlast : m % 2 = 1 := by
    by_contra h
    have hz : m % 2 = 0 := by omega
    simp [hprod, hz] at hodd
  have hprod' : pr m = (m / 2 % 3) * prFrom 2 (m / 2 / 3) := by
    rw [hprod, hlast, one_mul]
    exact q1 1 (by omega)
  have hsecond : m / 2 % 3 = 1 := by
    by_contra h
    have hh : m / 2 % 3 = 0 ∨ m / 2 % 3 = 2 := by omega
    rcases hh with hh | hh
    · exact hodd (by simp [hprod', hh])
    · exact hodd (by rw [hprod', hh, Nat.mul_mod]; simp)
  have hdiv : 3 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
  have hm3 : m ≠ 3 := by
    intro he
    subst m
    have h3 : pr 3 = 1 := by
      change prFrom 0 (1 + (0 + 2) * 1) = 1
      rw [q2 (by omega : 0 < 1) (by omega), one_mul]
      exact q3 (by omega) (by omega)
    have h1 : persistence 3 ≤ 1 := q7 (t := 1) h3.le
    omega
  exact ⟨by omega, hdiv⟩

private def fill (b : ℕ) : ℕ → ℕ → ℕ
  | 0, c => c
  | t + 1, c => 1 + (b + 2) * fill (b + 1) t c

private theorem qe {b t c : ℕ} (hc : 0 < c) (hlt : c < b + t + 2) :
    prFrom b (fill b t c) = c := by
  induction t generalizing b with
  | zero => exact q3 hc hlt
  | succ t ih =>
      rw [fill, q2 (by omega : 0 < 1) (by omega : 1 < b + 2), one_mul]
      exact ih (by omega)

private theorem qf {b t c d : ℕ} (h : c < d) : fill b t c < fill b t d := by
  induction t generalizing b with
  | zero => exact h
  | succ t ih =>
      simp only [fill]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left ih (by omega)) 1

private theorem qg (b t c : ℕ) :
    (b + 1).factorial * fill b t c =
      c * (b + t + 1).factorial + ∑ j ∈ Finset.Ico (b + 1) (b + t + 1), j.factorial := by
  induction t generalizing b with
  | zero => simp [fill, mul_comm]
  | succ t ih =>
      have he : b + (t + 1) + 1 = (b + 1) + t + 1 := by omega
      rw [fill, he, Finset.sum_eq_sum_Ico_succ_bot (by omega : b + 1 < b + 1 + t + 1)]
      rw [Nat.mul_add, mul_one, ← Nat.mul_assoc, Nat.mul_comm (b + 1).factorial (b + 2),
        ← Nat.factorial_succ (b + 1), ih]
      ac_rfl

private theorem qh {k : ℕ} (hk : 1 ≤ k) :
    classicalBound k = fill 0 (k - 1) k := by
  have h := qg 0 (k - 1) k
  have he : k - 1 + 1 = k := by omega
  simpa only [Nat.factorial_one, one_mul, zero_add, he, classicalBound] using h.symm

private theorem qi (t : ℕ) :
    ∑ j ∈ Finset.Ico 1 (t + 1), j.factorial < (t + 1).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ t + 1), Nat.factorial_succ (t + 1)]
      have hm := Nat.mul_le_mul_right (t + 1).factorial (show 2 ≤ t + 1 + 1 by omega)
      omega

private theorem qj {k : ℕ} (hk : 1 ≤ k) :
    classicalBound k < (k + 1).factorial := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  change classicalBound (t + 1) < (t + 1 + 1).factorial
  rw [classicalBound, Nat.factorial_succ (t + 1),
    Nat.add_mul (t + 1) 1 (t + 1).factorial, one_mul]
  exact Nat.add_lt_add_left (qi t) _

private def qk (k : ℕ) : ℕ :=
  1 + 2 * (1 + 3 * (3 + 4 * fill 3 (k - 4) (k / 3)))

private theorem ql {k : ℕ} (hk : 4 ≤ k) (hd : 3 ∣ k) :
    pr (qk k) = k := by
  unfold pr qk
  rw [q2 (b := 0) (by omega : 0 < 1) (by omega),
    q2 (b := 1) (by omega : 0 < 1) (by omega),
    q2 (b := 2) (by omega : 0 < 3) (by omega),
    one_mul, one_mul, qe (by omega : 0 < k / 3) (by omega)]
  exact Nat.mul_div_cancel' hd

private theorem qm {k : ℕ} (hk : 4 ≤ k) :
    qk k < classicalBound k := by
  rw [qh (by omega : 1 ≤ k)]
  rw [show k - 1 = (k - 4) + 1 + 1 + 1 by omega]
  change 1 + 2 * (1 + 3 * (3 + 4 * fill 3 (k - 4) (k / 3))) <
    1 + 2 * (1 + 3 * (1 + 4 * fill 3 (k - 4) k))
  have h := qf (b := 3) (t := k - 4) (show k / 3 < k by omega)
  omega

private theorem qn {k : ℕ} (hk : 1 ≤ k) : pr (classicalBound k) = k := by
  rw [qh hk]
  exact qe (by omega) (by omega)

private theorem qo {m k : ℕ} (hpr : pr m = k)
    (hp : 0 < persistence k) : persistence m = persistence k + 1 := by
  have hm : 1 < pr m := by rw [hpr]; exact q9 hp
  have hpos : 0 < persistence (pr m) := by rwa [hpr]
  rw [qb (q6 hm) hpos, hpr]

private theorem qp (n : ℕ) : ∃ m : ℕ, persistence m = n := by
  induction n with
  | zero => exact ⟨0, q8 (by omega)⟩
  | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨2, qc⟩
      · obtain ⟨m, hm⟩ := ih
        have hp : 0 < persistence m := by rwa [hm]
        have hlarge := q9 hp
        refine ⟨classicalBound m, ?_⟩
        rw [qo (qn (k := m) (by omega)) hp, hm]

private theorem qq (n : ℕ) : persistence (a n) = n :=
  Nat.sInf_mem (s := {m : ℕ | persistence m = n}) (qp n)

private theorem qr {n m : ℕ} (hn : 1 < n) (hm : pr m = a (n - 1)) :
    a n ≤ m := by
  have hp : 0 < persistence (a (n - 1)) := by rw [qq]; omega
  apply Nat.sInf_le (s := {k : ℕ | persistence k = n})
  change persistence m = n
  rw [qo hm hp, qq]
  omega

private def qs (k : ℕ) : ℕ :=
  if 4 ≤ k ∧ 3 ∣ k then qk k else classicalBound k

end OMA.A208277

open OMA.S_oeis_a208277 OMA.A208277

theorem OMA.solution : type_of% @OMA.S_oeis_a208277.main := by
  refine ⟨qp, ?_, qs, ?_, 4, ?_⟩
  · intro n hn
    have hk : 1 ≤ a (n - 1) := by
      have hp : 0 < persistence (a (n - 1)) := by rw [qq]; omega
      exact (q9 hp).le
    exact ⟨qr hn (qn hk), qj hk⟩
  · intro n hn
    by_cases h : 4 ≤ a (n - 1) ∧ 3 ∣ a (n - 1)
    · rw [qs, if_pos h]
      exact ⟨qr hn (ql h.1 h.2), (qm h.1).le⟩
    · rw [qs, if_neg h]
      have hp : 0 < persistence (a (n - 1)) := by rw [qq]; omega
      exact ⟨qr hn (qn (q9 hp).le), le_rfl⟩
  · intro n hn
    have hp : 2 < persistence (a (n - 1)) := by rw [qq]; omega
    have h := qd hp
    rw [qs, if_pos h]
    exact qm h.1
