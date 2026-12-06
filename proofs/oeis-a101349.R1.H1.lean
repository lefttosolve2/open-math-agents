import OMAReductions.R_oeis_a101349_R1

-- Step oeis-a101349.R1.H1: hypothesis H1 of reduction oeis-a101349.R1
-- Credit: @58trgrgy2s-oss
-- Kernel prime counting gives prime(3001) < 27500; certified primes Q_i with (i+1)^3 < Q_i < (i+2)^3 separate consecutive cubes, so no gap between consecutive primes holds two cubes.


namespace OMA.P_oeis_a101349_R1_H1

/-- Trial division: `pl n f d` checks no `e ∈ [d, √n]` divides `n` (fuel `f`). -/
def pl (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => decide (n < d * d) || (n % d != 0 && pl n f (d + 1))

theorem pl_sound (n : ℕ) : ∀ (f d : ℕ), pl n f d = true →
    ∀ e, d ≤ e → e * e ≤ n → n % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d h; simp [pl] at h
  | succ f ih =>
    intro d h e hde hen
    simp only [pl, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · exact h1
      · exact ih (d + 1) h2 e hlt hen

def ptest (n : ℕ) : Bool := decide (2 ≤ n) && pl n n 2

theorem ptest_sound (n : ℕ) (h : ptest n = true) : n.Prime := by
  simp only [ptest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  exact pl_sound n n 2 h n.minFac hm2 (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

/-- number of `m ∈ [a, a + l)` passing `ptest`. -/
def cntR (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => cntR a l + (if ptest (a + l) then 1 else 0)

theorem cntR_le (a : ℕ) : ∀ l, Nat.count Nat.Prime a + cntR a l ≤ Nat.count Nat.Prime (a + l) := by
  intro l
  induction l with
  | zero => simp [cntR]
  | succ l ih =>
    rw [cntR, ← Nat.add_assoc, ← Nat.add_assoc a l 1, Nat.count_succ]
    by_cases h : ptest (a + l) = true
    · rw [if_pos h, if_pos (ptest_sound _ h)]; omega
    · rw [if_neg h]; omega

theorem c0 : cntR 0 5000 = 669 := by decide +kernel
theorem c1 : cntR 5000 5000 = 560 := by decide +kernel
theorem c2 : cntR 10000 5000 = 525 := by decide +kernel
theorem c3 : cntR 15000 5000 = 508 := by decide +kernel
theorem c4 : cntR 20000 5000 = 500 := by decide +kernel
theorem c5 : cntR 25000 2500 = 242 := by decide +kernel

theorem count_big : 3000 < Nat.count Nat.Prime 27500 := by
  have h0 := cntR_le 0 5000
  have h1 := cntR_le 5000 5000
  have h2 := cntR_le 10000 5000
  have h3 := cntR_le 15000 5000
  have h4 := cntR_le 20000 5000
  have h5 := cntR_le 25000 2500
  rw [c0] at h0; rw [c1] at h1; rw [c2] at h2; rw [c3] at h3; rw [c4] at h4; rw [c5] at h5
  norm_num at h0 h1 h2 h3 h4 h5
  omega

theorem nth_lt (n : ℕ) (hn : n ≤ 3000) : Nat.nth Nat.Prime n < 27500 :=
  lt_of_le_of_lt (Nat.nth_monotone Nat.infinite_setOf_prime hn) (Nat.nth_lt_of_lt_count count_big)

/-- a prime strictly between consecutive cubes `k^3` and `(k+1)^3`, for `k = 1, …, 30`. -/
def Q : List ℕ := [2, 11, 29, 67, 127, 223, 347, 521, 733, 1009, 1361, 1733, 2203, 2749, 3389,
  4099, 4919, 5839, 6863, 8009, 9277, 10651, 12197, 13829, 15629, 17579, 19687, 21961, 24391,
  27011]

theorem Q_ok : (List.range 30).all (fun i => ptest (Q.getD i 0) &&
    decide ((i + 1) ^ 3 < Q.getD i 0) && decide (Q.getD i 0 < (i + 2) ^ 3)) = true := by
  decide +kernel

theorem prime_between_cubes (k : ℕ) (h1 : 1 ≤ k) (h30 : k ≤ 30) :
    ∃ q, q.Prime ∧ k ^ 3 < q ∧ q < (k + 1) ^ 3 := by
  have := List.all_eq_true.1 Q_ok (k - 1) (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨hp, hlo⟩, hhi⟩ := this
  refine ⟨_, ptest_sound _ hp, ?_, ?_⟩
  · rw [show k - 1 + 1 = k by omega] at hlo; exact hlo
  · rw [show k - 1 + 2 = k + 1 by omega] at hhi; exact hhi

end OMA.P_oeis_a101349_R1_H1

open OMA.S_oeis_a101349 in
theorem OMA.solution : OMA.R_oeis_a101349_R1.H1 := by
  intro n h1 h3000
  by_contra hcon
  push Not at hcon
  set s := {k : ℕ | prime n < k ^ 3 ∧ k ^ 3 < prime (n + 1)} with hs
  have hfin : s.Finite := Set.finite_of_ncard_pos (by have h' : 1 < s.ncard := hcon; omega)
  obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff hfin).1 hcon
  have hP : prime (n + 1) < 27500 := by
    unfold prime; rw [show n + 1 - 1 = n by omega]
    exact OMA.P_oeis_a101349_R1_H1.nth_lt n h3000
  have hP2 : 2 ≤ prime n := (Nat.prime_nth_prime _).two_le
  -- wlog x < y
  have key : ∀ u v : ℕ, u ∈ s → v ∈ s → u < v → False := by
    intro u v hu hv huv
    obtain ⟨hu1, hu2⟩ := hu
    obtain ⟨hv1, hv2⟩ := hv
    have hu0 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with rfl | h
      · simp at hu1
      · exact h
    have hu30 : u ≤ 30 := by
      by_contra h
      have : 31 ^ 3 ≤ u ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    obtain ⟨q, hq, hq1, hq2⟩ := OMA.P_oeis_a101349_R1_H1.prime_between_cubes u hu0 hu30
    have hvv : (u + 1) ^ 3 ≤ v ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hqlt : q < Nat.nth Nat.Prime (n - 1 + 1) := by
      rw [show n - 1 + 1 = n + 1 - 1 by omega]
      show q < prime (n + 1)
      omega
    have := Nat.le_nth_of_lt_nth_succ hqlt hq
    have : prime n < q := by omega
    unfold prime at this
    omega
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · exact key x y hx hy h
  · exact key y x hy hx h
