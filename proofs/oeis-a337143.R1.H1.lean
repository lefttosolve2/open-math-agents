import OMAReductions.R_oeis_a337143_R1
import Mathlib

/-!
A digit search by repeated division is shown to agree with membership in the digit list. For
each listed k the kernel then runs through all bases up to the square root bound and confirms
exactly which ones qualify; the divisor count of k + 1 is 2 when k + 1 passes trial division
and is evaluated directly in the six small composite cases.
-/

namespace A337143Bounded

open Finset

private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => (n % d != 0) && trial n (d + 1) len

private theorem trial_spec (n d len : ℕ) :
    trial n d len = true ↔ ∀ k : ℕ, d ≤ k → k < d + len → ¬ k ∣ n := by
  induction len generalizing d with
  | zero => simp only [trial, add_zero, true_iff]; omega
  | succ len ih =>
    simp only [trial, Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h, hs⟩ k lo hi
      by_cases eq : k = d
      · simpa [eq] using h
      · exact hs k (by omega) (by omega)
    · intro h
      exact ⟨h d (by omega) (by omega), fun k lo hi => h k (by omega) (by omega)⟩

private def sieve (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n 2 (n.sqrt - 1)

private theorem sieve_spec (n : ℕ) : sieve n = true ↔ n.Prime := by
  simp only [sieve, Bool.and_eq_true, decide_eq_true_eq, trial_spec]
  constructor
  · rintro ⟨hn, h⟩
    by_contra notPrime
    have fac := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) notPrime)
    exact h n.minFac fac.two_le (by omega) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, fun k lo hi => ?_⟩
    have sk := Nat.sqrt_lt_self hp.one_lt
    have : k < n := by omega
    exact (Nat.prime_def_lt'.mp hp).2 k lo this


private theorem prime_card (k : ℕ) (h : sieve (k + 1) = true) : (k + 1).divisors.card = 2 := by
  have hp : (k + 1).Prime := (sieve_spec _).mp h
  rw [hp.divisors, Finset.card_pair hp.one_lt.ne]

/-- Some digit of `q` in base `b`, among the lowest `f` ones, equals `d`. -/
private def hd (b d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q => (decide (q ≠ 0) && (q % b == d)) || hd b d f (q / b)

private theorem hd_spec (b d : ℕ) (hb : 2 ≤ b) :
    ∀ f q : ℕ, q < 2 ^ f → (hd b d f q = true ↔ d ∈ Nat.digits b q) := by
  intro f
  induction f with
  | zero =>
    intro q hq
    obtain rfl : q = 0 := by simpa using hq
    simp [hd]
  | succ f ih =>
    intro q hq
    simp only [hd, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    have hdiv : q / b < 2 ^ f := by
      have h1 : q / b ≤ q / 2 := Nat.div_le_div_left hb (by norm_num)
      have h2 : q / 2 < 2 ^ f := by
        rw [pow_succ] at hq
        omega
      omega
    rw [ih (q / b) hdiv]
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · simp
    · rw [Nat.digits_def' (by omega) hpos, List.mem_cons]
      constructor
      · rintro (⟨_, h⟩ | h)
        · exact Or.inl h.symm
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl ⟨by omega, h.symm⟩
        · exact Or.inr h

/-- For every base from 1 to the bound, qualifying agrees with membership in `B`. -/
private def tb (k : ℕ) (B : List ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 =>
    ((decide (2 ≤ m + 1) && decide (¬ (m + 1) ∣ k + 1) && hd (m + 1) m 20 k) ==
      decide (m + 1 ∈ B)) && tb k B m

private theorem tb_spec (k : ℕ) (B : List ℕ) : ∀ M : ℕ, tb k B M = true →
    ∀ b : ℕ, 1 ≤ b → b ≤ M → ((2 ≤ b ∧ ¬ b ∣ k + 1 ∧ hd b (b - 1) 20 k = true) ↔ b ∈ B) := by
  intro M
  induction M with
  | zero => intro _ b h1 h2; omega
  | succ m ih =>
    intro h b hb1 hbM
    simp only [tb, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hbM) with lt | rfl
    · exact ih h2 b hb1 (by omega)
    · rw [← decide_eq_true_iff (p := m + 1 ∈ B), ← h1]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.add_sub_cancel, and_assoc]

private def cert (k nd : ℕ) (B : List ℕ) : Bool :=
  decide (0 < k) && decide (k < 2 ^ 20) && tb k B (k.sqrt + 1) &&
    B.all (fun b => decide (1 ≤ b ∧ b ≤ k.sqrt + 1)) && decide B.Nodup && (nd + B.length == 4)

private theorem cert_sound (k nd : ℕ) (B : List ℕ) (h : cert k nd B = true)
    (hdv : (k + 1).divisors.card = nd) :
    0<k ∧ (k+1).divisors.card + ((Icc 2 (k.sqrt+1)).filter fun b => ¬ b ∣ k+1 ∧ b-1 ∈ Nat.digits b k).card=4 := by
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hk, hk2⟩, htb⟩, hall⟩, hnd⟩, hsum⟩ := h
  refine ⟨hk, ?_⟩
  have hf : ((Icc 2 (k.sqrt+1)).filter fun b => ¬ b ∣ k+1 ∧ b-1 ∈ Nat.digits b k) =
      B.toFinset := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset]
    constructor
    · rintro ⟨⟨h2, hM⟩, hnd', hdig⟩
      exact (tb_spec k B _ htb b (by omega) hM).mp
        ⟨h2, hnd', (hd_spec b (b - 1) h2 20 k hk2).mpr hdig⟩
    · intro hb
      obtain ⟨h1, hM⟩ := hall b hb
      obtain ⟨h2, hnd', hdig⟩ := (tb_spec k B _ htb b h1 hM).mpr hb
      exact ⟨⟨h2, hM⟩, hnd', (hd_spec b (b - 1) h2 20 k hk2).mp hdig⟩
  rw [hf, List.toFinset_card_of_nodup hnd, hdv, hsum]

end A337143Bounded

theorem OMA.solution : OMA.R_oeis_a337143_R1.H1 := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact A337143Bounded.cert_sound 5 4 [] (by decide +kernel)
      (by decide +kernel)
  · exact A337143Bounded.cert_sound 6 2 [2, 3] (by decide +kernel)
      (A337143Bounded.prime_card _ (by decide +kernel))
  · exact A337143Bounded.cert_sound 8 3 [2] (by decide +kernel)
      (by decide +kernel)
  · exact A337143Bounded.cert_sound 9 4 [] (by decide +kernel)
      (by decide +kernel)
  · exact A337143Bounded.cert_sound 12 2 [2, 4] (by decide +kernel)
      (A337143Bounded.prime_card _ (by decide +kernel))
  · exact A337143Bounded.cert_sound 16 2 [2, 3] (by decide +kernel)
      (A337143Bounded.prime_card _ (by decide +kernel))
  · exact A337143Bounded.cert_sound 18 2 [2, 3] (by decide +kernel)
      (A337143Bounded.prime_card _ (by decide +kernel))
  · exact A337143Bounded.cert_sound 28 2 [2, 4] (by decide +kernel)
      (A337143Bounded.prime_card _ (by decide +kernel))
  · exact A337143Bounded.cert_sound 37 4 [] (by decide +kernel)
      (by decide +kernel)
  · exact A337143Bounded.cert_sound 81 4 [] (by decide +kernel)
      (by decide +kernel)
  · exact A337143Bounded.cert_sound 85 4 [] (by decide +kernel)
      (by decide +kernel)
  · exact A337143Bounded.cert_sound 88 2 [2, 3] (by decide +kernel)
      (A337143Bounded.prime_card _ (by decide +kernel))
  · exact A337143Bounded.cert_sound 130 2 [2, 3] (by decide +kernel)
      (A337143Bounded.prime_card _ (by decide +kernel))
  · exact A337143Bounded.cert_sound 150 2 [2, 3] (by decide +kernel)
      (A337143Bounded.prime_card _ (by decide +kernel))
  · exact A337143Bounded.cert_sound 262 2 [2, 3] (by decide +kernel)
      (A337143Bounded.prime_card _ (by decide +kernel))
  · exact A337143Bounded.cert_sound 810 2 [2, 4] (by decide +kernel)
      (A337143Bounded.prime_card _ (by decide +kernel))
  · exact A337143Bounded.cert_sound 1030 2 [2, 3] (by decide +kernel)
      (A337143Bounded.prime_card _ (by decide +kernel))
  · exact A337143Bounded.cert_sound 1032 2 [2, 3] (by decide +kernel)
      (A337143Bounded.prime_card _ (by decide +kernel))
  · exact A337143Bounded.cert_sound 4132 2 [2, 3] (by decide +kernel)
      (A337143Bounded.prime_card _ (by decide +kernel))
  · exact A337143Bounded.cert_sound 9828 2 [2, 10] (by decide +kernel)
      (A337143Bounded.prime_card _ (by decide +kernel))
  · exact A337143Bounded.cert_sound 9832 2 [2, 10] (by decide +kernel)
      (A337143Bounded.prime_card _ (by decide +kernel))
  · exact A337143Bounded.cert_sound 10662 2 [2, 3] (by decide +kernel)
      (A337143Bounded.prime_card _ (by decide +kernel))
  · exact A337143Bounded.cert_sound 10666 2 [2, 3] (by decide +kernel)
      (A337143Bounded.prime_card _ (by decide +kernel))
  · exact A337143Bounded.cert_sound 562576 2 [2, 3] (by decide +kernel)
      (A337143Bounded.prime_card _ (by decide +kernel))
  · exact A337143Bounded.cert_sound 562578 2 [2, 3] (by decide +kernel)
      (A337143Bounded.prime_card _ (by decide +kernel))
