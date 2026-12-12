import OMAReductions.R_oeis_a087665_R1_H4_R1

/-!
Reduction of `oeis-a087665.R1.H4.R1.H1`.

A numerator which is at least `8` and even reaches an integer by the
half-denominator descent.  The finite `decidedEven` certificate tracks the
numerator map modulo powers of four and detects when such a numerator is
reached.  Kernel computation discharges six of the twelve residue classes.
The two hypotheses are the remaining classes, grouped according to their
residue modulo sixteen.
-/
-- Credit: @EN1AK

namespace OMA.R_oeis_a087665_R1_H4_R1_H1_R1

open OMA.S_oeis_a087665

/-- The persistent odd-orbit classes congruent to `7` modulo `16`. -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ({7, 103, 135} : Finset ℕ) → ∃ k : ℕ, (b n k).den = 1

/-- The persistent odd-orbit classes congruent to `15` modulo `16`. -/
def H2 : Prop := ∀ n : ℕ, 8 ≤ n →
  n % 1024 ∈ ({15, 47, 143} : Finset ℕ) → ∃ k : ℕ, (b n k).den = 1

lemma numerator_mod (N K : ℕ) :
    N * (N / 4) % 4 ^ K =
      (N % 4 ^ (K + 1)) * ((N % 4 ^ (K + 1)) / 4) % 4 ^ K := by
  have h1 : N % 4 ^ K = N % 4 ^ (K + 1) % 4 ^ K := by
    rw [Nat.mod_mod_of_dvd]
    exact pow_dvd_pow 4 (Nat.le_succ K)
  have h2 : (N / 4) % 4 ^ K = (N % 4 ^ (K + 1) / 4) % 4 ^ K := by
    rw [pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mod]
  rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]

lemma decidedEven_sound (d : ℕ → ℕ → Bool)
    (hd0 : ∀ r, d 0 r = false)
    (hds : ∀ K r, d (K + 1) r =
      (r % 2 == 0 || d K ((r * (r / 4)) % 4 ^ K))) : ∀ K N : ℕ,
    d K (N % 4 ^ K) = true →
      ∃ i : ℕ, i < K ∧ ((fun N : ℕ => N * (N / 4))^[i] N) % 2 = 0 := by
  intro K
  induction K with
  | zero => intro N h; rw [hd0] at h; contradiction
  | succ K ih =>
    intro N h
    rw [hds] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · have hmod : N % 4 ^ (K + 1) % 2 = N % 2 := by
        rw [Nat.mod_mod_of_dvd]
        exact ⟨2 * 4 ^ K, by ring⟩
      rw [hmod] at h
      exact ⟨0, by omega, by simpa using h⟩
    · rw [← numerator_mod] at h
      obtain ⟨i, hi, hd⟩ := ih (N * (N / 4)) h
      exact ⟨i + 1, by omega, by rw [Function.iterate_succ_apply]; exact hd⟩

lemma floor_fourth (N : ℕ) : ⌊((N : ℚ) / 4)⌋ = ((N / 4 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  have h := Nat.div_add_mod N 4
  have hr : N % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hq : ((N : ℕ) : ℚ) = 4 * ((N / 4 : ℕ) : ℚ) + ((N % 4 : ℕ) : ℚ) := by
    exact_mod_cast h.symm
  have hr' : ((N % 4 : ℕ) : ℚ) < 4 := by exact_mod_cast hr
  have hr0 : (0 : ℚ) ≤ ((N % 4 : ℕ) : ℚ) := by positivity
  rw [Int.cast_natCast]
  constructor
  · rw [hq]; linarith
  · rw [hq]; linarith

lemma b_step (n k N : ℕ) (h : b n k = (N : ℚ) / 4) :
    b n (k + 1) = ((N * (N / 4) : ℕ) : ℚ) / 4 := by
  rw [b, h, floor_fourth]
  simp only [Int.cast_natCast, Nat.cast_mul]
  ring

/-- Half-denominator descent, adapted from `oeis-a087665.R2`. -/
lemma even_case_aux (d : ℕ) :
    ∀ c n k : ℕ, 0 < d → Odd c →
      b n k = ((6 + 2 * d * c : ℕ) : ℚ) / 4 → ∃ j, (b n j).den = 1 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro c n k hd hc hb
    by_cases he : d % 2 = 0
    · let q := d / 2
      let u := q * c
      have hdq : d = 2 * q := by dsimp [q]; omega
      have hnum : 6 + 2 * d * c = 6 + 4 * u := by rw [hdq]; dsimp [u]; ring
      have hdiv : (6 + 4 * u) / 4 = 1 + u := by omega
      have hs := b_step n k _ hb
      rw [hnum, hdiv] at hs
      have hprod : (6 + 4 * u) * (1 + u) = 6 + 2 * q * (c * (5 + 2 * u)) := by
        dsimp [u]
        ring
      rw [hprod] at hs
      exact ih q (by dsimp [q]; omega) (c * (5 + 2 * u)) n (k + 1)
        (by dsimp [q]; omega) (hc.mul ⟨u + 2, by omega⟩) hs
    · have hodd : d = 2 * (d / 2) + 1 := by omega
      obtain ⟨j, hj⟩ := hc
      let z := 2 + d / 2 + d * j
      have hz : 6 + 2 * d * c = 4 * z := by
        dsimp [z]
        rw [hj]
        nlinarith only [hodd]
      have hcanc : ((4 * z : ℕ) : ℚ) / 4 = (z : ℚ) := by push_cast; ring
      exact ⟨k, by rw [hb, hz, hcanc, Rat.den_natCast]⟩

lemma even_close (n k N : ℕ) (hb : b n k = (N : ℚ) / 4)
    (hN : 8 ≤ N) (he : N % 2 = 0) : ∃ j, (b n j).den = 1 := by
  have hform : N = 6 + 2 * (N / 2 - 3) * 1 := by omega
  have hq : b n k = ((6 + 2 * (N / 2 - 3) * 1 : ℕ) : ℚ) / 4 :=
    hb.trans (congrArg (fun z : ℕ => (z : ℚ) / 4) hform)
  exact even_case_aux (N / 2 - 3) 1 n k (by omega) (by decide) hq

lemma reach_of_even_iter (n : ℕ) : ∀ i k N : ℕ,
    b n k = (N : ℚ) / 4 → 8 ≤ N →
      ((fun N : ℕ => N * (N / 4))^[i] N) % 2 = 0 →
      ∃ k' : ℕ, (b n k').den = 1 := by
  intro i
  induction i with
  | zero =>
    intro k N hb hN he
    exact even_close n k N hb hN (by simpa using he)
  | succ i ih =>
    intro k N hb hN he
    by_cases hcur : N % 2 = 0
    · exact even_close n k N hb hN hcur
    · have hdiv : 2 ≤ N / 4 := by omega
      have hmul : N * 2 ≤ N * (N / 4) := Nat.mul_le_mul_left N hdiv
      have hg : 8 ≤ N * (N / 4) := by omega
      rw [Function.iterate_succ_apply] at he
      exact ih (k + 1) (N * (N / 4)) (b_step n k N hb) hg he

lemma solve_residue (n r : ℕ) (d : ℕ → ℕ → Bool)
    (hd0 : ∀ r, d 0 r = false)
    (hds : ∀ K r, d (K + 1) r =
      (r % 2 == 0 || d K ((r * (r / 4)) % 4 ^ K)))
    (hn : 8 ≤ n) (hr : n % 1024 = r) (hc : d 5 r = true) :
      ∃ k : ℕ, (b n k).den = 1 := by
  have hnr : n % 4 ^ 5 = r := by norm_num; exact hr
  obtain ⟨i, -, hi⟩ := decidedEven_sound d hd0 hds 5 n (by rw [hnr]; exact hc)
  exact reach_of_even_iter n i 0 n (by rfl) hn hi

theorem main : H1 → H2 → OMA.R_oeis_a087665_R1_H4_R1.H1 := by
  intro h1 h2 n hn hmem
  let d : ℕ → ℕ → Bool := fun K => Nat.rec (fun _ => false)
    (fun K dK r => r % 2 == 0 || dK ((r * (r / 4)) % 4 ^ K)) K
  have hd0 : ∀ r, d 0 r = false := by intro r; rfl
  have hds : ∀ K r, d (K + 1) r =
      (r % 2 == 0 || d K ((r * (r / 4)) % 4 ^ K)) := by intro K r; rfl
  have solve : ∀ r, n % 1024 = r → d 5 r = true → ∃ k : ℕ, (b n k).den = 1 :=
    fun r hr hc => solve_residue n r d hd0 hds hn hr hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h
  · exact h1 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact solve 31 h (by dsimp [d]; decide +kernel)
  · exact h2 n hn (by simp [h])
  · exact solve 55 h (by dsimp [d]; decide +kernel)
  · exact solve 71 h (by dsimp [d]; decide +kernel)
  · exact solve 75 h (by dsimp [d]; decide +kernel)
  · exact h1 n hn (by simp [h])
  · exact h1 n hn (by simp [h])
  · exact h2 n hn (by simp [h])
  · exact solve 175 h (by dsimp [d]; decide +kernel)
  · exact solve 203 h (by dsimp [d]; decide +kernel)

end OMA.R_oeis_a087665_R1_H4_R1_H1_R1
