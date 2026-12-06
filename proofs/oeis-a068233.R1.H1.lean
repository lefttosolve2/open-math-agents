import OMAReductions.R_oeis_a068233_R1
import Mathlib

/-! The primes 180799, 180811, 180847, 180871, 180883, 180907 are consecutive (every number strictly between two
of them has a divisor below 600) and all are `≡ 7 (mod 12)`. With `i = π(180799 - 1)`, i.e.
`i = Nat.count Nat.Prime 180799`, we get `Nat.nth Nat.Prime (i + j) = p_j` for `j < 6` by
`Nat.nth_count`, stepping the count with `Nat.count_succ` across each gap. Primality of the
`p_j` is certified by trial division (`pr`, justified via `Nat.minFac`). -/

namespace OMA.P_oeis_a068233_R1_H1

/-- Trial division of an odd `n` by `d, d + 2, d + 4, …`, stopping once `d * d > n`. -/
def tdiv2 (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then true else (n % d != 0) && tdiv2 n f (d + 2)

theorem prime_of_tdiv2 (n : ℕ) (hn : 2 ≤ n) (hodd : n % 2 = 1) : ∀ f d, 3 ≤ d → d % 2 = 1 →
    (∀ m, 2 ≤ m → m < d → ¬ m ∣ n) → tdiv2 n f d = true → n.Prime := by
  intro f
  induction f with
  | zero => intro d _ _ _ h; simp [tdiv2] at h
  | succ f ih =>
    intro d hd hdo hm h
    simp only [tdiv2] at h
    split_ifs at h with hlt
    · by_contra hnp
      have h1 := Nat.minFac_sq_le_self (by omega) hnp
      have h2 := Nat.minFac_prime (show n ≠ 1 by omega)
      have h3 : n.minFac < d := by
        by_contra h4
        push Not at h4
        have : d * d ≤ n.minFac * n.minFac := Nat.mul_le_mul h4 h4
        rw [sq] at h1
        omega
      exact hm _ h2.two_le h3 (Nat.minFac_dvd n)
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      apply ih (d + 2) (by omega) (by omega) _ h.2
      intro m hm2 hmd hdvd
      rcases Nat.lt_or_ge m d with h5 | h5
      · exact hm m hm2 h5 hdvd
      · rcases Nat.eq_or_lt_of_le h5 with h6 | h6
        · subst h6
          exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
        · have h7 : m = d + 1 := by omega
          have h8 : 2 ∣ m := ⟨(d + 1) / 2, by omega⟩
          have h9 := Nat.mod_eq_zero_of_dvd (dvd_trans h8 hdvd)
          omega

/-- A primality certificate by trial division. -/
def pr (n : ℕ) : Bool := decide (n = 2) || (decide (2 ≤ n) && decide (n % 2 = 1) && tdiv2 n n 3)

theorem prime_of_pr (n : ℕ) (h : pr n = true) : n.Prime := by
  simp only [pr, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨h1, h2⟩, h3⟩
  · subst h; exact Nat.prime_two
  · refine prime_of_tdiv2 n h1 h2 n 3 le_rfl rfl (fun m hm1 hm2 hdvd => ?_) h3
    have hm : m = 2 := by omega
    subst hm
    have := Nat.mod_eq_zero_of_dvd hdvd
    omega

/-- `m` has a divisor `q` with `2 ≤ q < m` and `q < 600`. -/
def hasSmall (m : ℕ) : Bool :=
  (List.range 600).any (fun q => decide (2 ≤ q) && decide (q < m) && m % q == 0)

theorem not_prime_of_hasSmall (m : ℕ) (h : hasSmall m = true) : ¬ m.Prime := by
  simp only [hasSmall, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.mem_range] at h
  obtain ⟨q, -, ⟨h2, hq⟩, hmod⟩ := h
  intro hp
  rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1 <;> omega

/-- Every number in `[a, a + d)` has a small divisor. -/
def gapOk (a d : ℕ) : Bool := (List.range d).all (fun k => hasSmall (a + k))

theorem count_gap (a : ℕ) : ∀ d, (∀ k < d, ¬ (a + k).Prime) →
    Nat.count Nat.Prime (a + d) = Nat.count Nat.Prime a := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro h
    rw [← add_assoc, Nat.count_succ, if_neg (h d (by omega)), add_zero]
    exact ih (fun k hk => h k (by omega))

theorem count_next (a b : ℕ) (ha : a.Prime) (hab : a < b) (hg : gapOk (a + 1) (b - a - 1) = true) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a + 1 := by
  simp only [gapOk, List.all_eq_true, List.mem_range] at hg
  have h1 := count_gap (a + 1) (b - a - 1) (fun k hk => not_prime_of_hasSmall _ (hg k hk))
  rw [show a + 1 + (b - a - 1) = b by omega] at h1
  rw [h1, Nat.count_succ, if_pos ha]

end OMA.P_oeis_a068233_R1_H1

open OMA.P_oeis_a068233_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a068233_R1.H1 := by
  unfold OMA.R_oeis_a068233_R1.H1
  intro n _ hn
  refine ⟨Nat.count Nat.Prime 180799, fun j hj => ?_⟩
  have hp0 : Nat.Prime 180799 := prime_of_pr _ (by decide +kernel)
  have hp1 : Nat.Prime 180811 := prime_of_pr _ (by decide +kernel)
  have hp2 : Nat.Prime 180847 := prime_of_pr _ (by decide +kernel)
  have hp3 : Nat.Prime 180871 := prime_of_pr _ (by decide +kernel)
  have hp4 : Nat.Prime 180883 := prime_of_pr _ (by decide +kernel)
  have hp5 : Nat.Prime 180907 := prime_of_pr _ (by decide +kernel)
  have c1 : Nat.count Nat.Prime 180811 = Nat.count Nat.Prime 180799 + 1 :=
    count_next _ _ hp0 (by norm_num) (by decide +kernel)
  have c2 : Nat.count Nat.Prime 180847 = Nat.count Nat.Prime 180811 + 1 :=
    count_next _ _ hp1 (by norm_num) (by decide +kernel)
  have c3 : Nat.count Nat.Prime 180871 = Nat.count Nat.Prime 180847 + 1 :=
    count_next _ _ hp2 (by norm_num) (by decide +kernel)
  have c4 : Nat.count Nat.Prime 180883 = Nat.count Nat.Prime 180871 + 1 :=
    count_next _ _ hp3 (by norm_num) (by decide +kernel)
  have c5 : Nat.count Nat.Prime 180907 = Nat.count Nat.Prime 180883 + 1 :=
    count_next _ _ hp4 (by norm_num) (by decide +kernel)
  have hj6 : j < 6 := by omega
  interval_cases j
  · rw [show Nat.count Nat.Prime 180799 + 0 = Nat.count Nat.Prime 180799 by omega,
      Nat.nth_count hp0]
    all_goals norm_num
  · rw [show Nat.count Nat.Prime 180799 + 1 = Nat.count Nat.Prime 180811 by omega,
      Nat.nth_count hp1]
    all_goals norm_num
  · rw [show Nat.count Nat.Prime 180799 + 2 = Nat.count Nat.Prime 180847 by omega,
      Nat.nth_count hp2]
    all_goals norm_num
  · rw [show Nat.count Nat.Prime 180799 + 3 = Nat.count Nat.Prime 180871 by omega,
      Nat.nth_count hp3]
    all_goals norm_num
  · rw [show Nat.count Nat.Prime 180799 + 4 = Nat.count Nat.Prime 180883 by omega,
      Nat.nth_count hp4]
    all_goals norm_num
  · rw [show Nat.count Nat.Prime 180799 + 5 = Nat.count Nat.Prime 180907 by omega,
      Nat.nth_count hp5]
    all_goals norm_num
