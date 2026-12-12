import OMAReductions.R_oeis_a078611_R1

private def q0 (m : ℕ) : Bool :=
  1 < m &&
  (m == 2 || m % 2 != 0) &&
  (m == 3 || m % 3 != 0) &&
  (m == 5 || m % 5 != 0) &&
  (m == 7 || m % 7 != 0) &&
  (m == 11 || m % 11 != 0) &&
  (m == 13 || m % 13 != 0) &&
  (m == 17 || m % 17 != 0) &&
  (m == 19 || m % 19 != 0) &&
  (m == 23 || m % 23 != 0)

private lemma q1 {p d : ℕ} (hp : p.Prime) (hd : d ≠ 1) :
    (p == d || p % d != 0) = true := by
  by_cases hmod : p % d = 0
  · have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2
    · exact absurd h1 hd
    · simp [h2]
  · simp [hmod]

private lemma q2 {p : ℕ} (hp : p.Prime) : q0 p = true := by
  unfold q0
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp.one_lt, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  all_goals exact q1 hp (by decide)

private lemma q3 {q : ℕ} (hq : q.Prime) (hq28 : q ≤ 28) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 := by
  have h2 : 2 ≤ q := hq.two_le
  interval_cases q <;> first | decide | (exfalso; revert hq; decide)

private lemma q4 {m : ℕ} (hm : m < 841) (hf : q0 m = true) : m.Prime := by
  unfold q0 at hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at hf
  rcases hf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm1, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩
  by_contra hnp
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hqd : m.minFac ∣ m := Nat.minFac_dvd m
  have hq28 : m.minFac ≤ 28 := by nlinarith
  rcases q3 hq hq28 with h | h | h | h | h | h | h | h | h
  · rw [h] at hqd hq; rcases h2 with rfl | hne; exact hnp hq; exact hne (Nat.mod_eq_zero_of_dvd hqd)
  · rw [h] at hqd hq; rcases h3 with rfl | hne; exact hnp hq; exact hne (Nat.mod_eq_zero_of_dvd hqd)
  · rw [h] at hqd hq; rcases h5 with rfl | hne; exact hnp hq; exact hne (Nat.mod_eq_zero_of_dvd hqd)
  · rw [h] at hqd hq; rcases h7 with rfl | hne; exact hnp hq; exact hne (Nat.mod_eq_zero_of_dvd hqd)
  · rw [h] at hqd hq; rcases h11 with rfl | hne; exact hnp hq; exact hne (Nat.mod_eq_zero_of_dvd hqd)
  · rw [h] at hqd hq; rcases h13 with rfl | hne; exact hnp hq; exact hne (Nat.mod_eq_zero_of_dvd hqd)
  · rw [h] at hqd hq; rcases h17 with rfl | hne; exact hnp hq; exact hne (Nat.mod_eq_zero_of_dvd hqd)
  · rw [h] at hqd hq; rcases h19 with rfl | hne; exact hnp hq; exact hne (Nat.mod_eq_zero_of_dvd hqd)
  · rw [h] at hqd hq; rcases h23 with rfl | hne; exact hnp hq; exact hne (Nat.mod_eq_zero_of_dvd hqd)

private def q5 (p k : ℕ) : ℕ → Option ℕ
  | 0 => none
  | fuel + 1 =>
    if k < p && k < 340 && q0 (p - k) && q0 (p + k) then some k
    else q5 p (k + 1) fuel

private lemma q6 (p k fuel : ℕ) (hk : 0 < k)
    (h : (q5 p k fuel).isSome = true) :
    ∃ k', 0 < k' ∧ k' < p ∧ k' < 340 ∧ q0 (p - k') = true ∧ q0 (p + k') = true := by
  induction fuel generalizing k with
  | zero => simp [q5] at h
  | succ f ih =>
    unfold q5 at h
    split at h
    · rename_i cond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
      rcases cond with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨k, hk, h1, h2, h3, h4⟩
    · exact ih (k + 1) (by omega) h

private def q7 (lo : ℕ) : ℕ → Bool
  | 0 => lo ≤ 3 || 500 < lo || !q0 lo || (q5 lo 1 85).isSome
  | d + 1 => q7 lo d && q7 (lo + 2 ^ d) d

private lemma q8 (lo d p : ℕ) (h : q7 lo d = true)
    (hlo : lo ≤ p) (hhi : p < lo + 2 ^ d) (hp3 : 3 < p) (hp500 : p ≤ 500)
    (hpf : q0 p = true) :
    (q5 p 1 85).isSome = true := by
  induction d generalizing lo with
  | zero =>
    have : p = lo := by omega
    subst this
    unfold q7 at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with ((hle | hgt) | hnp) | hsome
    · omega
    · omega
    · rw [hpf] at hnp; contradiction
    · exact hsome
  | succ d ih =>
    unfold q7 at h
    simp only [Bool.and_eq_true] at h
    by_cases hmid : p < lo + 2 ^ d
    · exact ih lo h.1 hlo hmid
    · exact ih (lo + 2 ^ d) h.2 (by omega) (by rw [Nat.pow_succ, Nat.mul_two] at hhi; omega)

private theorem q9 : q7 0 9 = true := by rfl

theorem OMA.solution : OMA.R_oeis_a078611_R1.H1 := by
  intro p hp hp3 hp500
  have hpf : q0 p = true := q2 hp
  have hsome := q8 0 9 p q9 (Nat.zero_le p) (by omega) hp3 hp500 hpf
  rcases q6 p 1 85 Nat.one_pos hsome with ⟨k, hk0, hkp, hk340, hsub, hadd⟩
  exact ⟨k, hk0, hkp, q4 (by omega) hsub, q4 (by omega) hadd⟩
