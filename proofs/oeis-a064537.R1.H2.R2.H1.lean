import OMAReductions.R_oeis_a064537_R1_H2_R2

/-!
Count the orbits of A064537 that survive a fixed number of steps. A shift
by `3^k` leaves the first `k` stopping tests unchanged and shifts the
orbit at time `k` by `5^k`. As this difference is a unit modulo three,
exactly two of the three lifts of each surviving residue survive again.
-/

namespace A064537Density

private def step (n : ℕ) :=
  if n % 3 = 1 then 5 * (n / 3) else 5 * (n / 3) + 3

private def orbit (k n : ℕ) := (step^[k]) n

private theorem orbit_succ (k n : ℕ) : orbit (k + 1) n = step (orbit k n) :=
  Function.iterate_succ_apply' step k n

private def live : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n => if orbit k n % 3 = 0 then 0 else live k n

private theorem step_shift (n j : ℕ) : step (n + 3 * j) = step n + 5 * j := by
  have hr : (n + 3 * j) % 3 = n % 3 := by omega
  have hq : (n + 3 * j) / 3 = n / 3 + j := by omega
  unfold step
  rw [hr, hq]
  split <;> omega

private theorem affine (k n j : ℕ) : orbit k (n + 3^k * j) = orbit k n + 5^k * j := by
  induction k generalizing n j with
  | zero => simp [orbit]
  | succ k ih =>
    have shift : n + 3^(k+1) * j = n + 3^k * (3*j) := by ring
    rw [shift, orbit_succ, ih, orbit_succ]
    rw [show 5^k * (3*j) = 3 * (5^k*j) by ring, step_shift]
    congr 1
    ring

private theorem live_periodic (k n j : ℕ) : live k (n + 3^k * j) = live k n := by
  induction k generalizing n j with
  | zero => rfl
  | succ k ih =>
    have shift : n + 3^(k+1)*j = n + 3^k * (3*j) := by ring
    rw [shift, live, live, affine, ih]
    have remn : (orbit k n + 5^k * (3*j)) % 3 = orbit k n % 3 := by
      rw [show 5^k * (3*j) = 5^k*j*3 by ring, Nat.add_mul_mod_self_right]
    rw [remn]

private theorem pow_remainder (k : ℕ) : 5^k % 3 = 1 ∨ 5^k % 3 = 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

private theorem lift_indicator (k n j : ℕ) :
    live (k+1) (n + 3^k*j) = if (orbit k n + 5^k*j) % 3 = 0 then 0 else live k n := by
  rw [live, affine, live_periodic]

private theorem three_lifts (k n : ℕ) :
    live (k+1) n + live (k+1) (n+3^k) + live (k+1) (n+(3^k+3^k)) = 2*live k n := by
  have a := lift_indicator k n 0
  have b := lift_indicator k n 1
  have c := lift_indicator k n 2
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at a b
  rw [Nat.mul_two (3^k)] at c
  rw [a, b, c]
  have shift₁ : (orbit k n + 5^k) % 3 = (orbit k n % 3 + 5^k % 3) % 3 :=
    Nat.add_mod _ _ _
  have shift₂ : (orbit k n + 5^k * 2) % 3 = (orbit k n % 3 + (5^k % 3)*2) % 3 := by
    rw [Nat.add_mod, Nat.mul_mod (5^k) 2 3]
    omega
  rw [shift₁, shift₂]
  rcases pow_remainder k with h | h <;> rw [h] <;> split_ifs <;> omega

/-- In a complete period of length `3^k`, exactly `2^k` starting residues survive. -/
theorem surviving_residues (k : ℕ) : ∑ n ∈ Finset.range (3^k), live k n = 2^k := by
  induction k with
  | zero => simp [live]
  | succ k ih =>
    have part : 3^(k+1) = (3^k+3^k)+3^k := by ring
    rw [part, Finset.sum_range_add, Finset.sum_range_add,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp_rw [show ∀ n : ℕ, 3^k+n=n+3^k from fun n => Nat.add_comm _ _,
      show ∀ n : ℕ, (3^k+3^k)+n=n+(3^k+3^k) from fun n => Nat.add_comm _ _, three_lifts]
    rw [← Finset.mul_sum, ih, pow_succ, Nat.mul_comm]

private def bad (n : ℕ) := ∀ j : ℕ, orbit j n % 3 ≠ 0

private theorem live_of_bad {n : ℕ} (h : bad n) (k : ℕ) : live k n = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [live, if_neg (h k), ih]

private noncomputable def exceptional (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter bad

private theorem blocks (k b : ℕ) : ∑ n ∈ Finset.range (3^k*b), live k n = b*2^k := by
  induction b with
  | zero => simp
  | succ b ih =>
    have shifted (n : ℕ) : live k (3^k*b+n) = live k n := by
      rw [Nat.add_comm]
      exact live_periodic k n b
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp_rw [shifted]
    rw [surviving_residues, Nat.succ_mul]

theorem exceptional_bound (k N : ℕ) : (exceptional N).card ≤ (N/3^k+1)*2^k := by
  classical
  have room : N ≤ 3^k * (N/3^k+1) := by
    have total := Nat.div_add_mod N (3^k)
    have remn := Nat.mod_lt N (by positivity : 0 < 3^k)
    rw [Nat.mul_succ]
    omega
  calc
    (exceptional N).card = ∑ n ∈ Finset.range N, if bad n then 1 else 0 := by
      unfold exceptional
      rw [Finset.card_filter]
    _ ≤ ∑ n ∈ Finset.range N, live k n := by
      apply Finset.sum_le_sum
      intro n _
      by_cases fail : bad n
      · simp [fail, live_of_bad fail]
      · simp [fail]
    _ ≤ ∑ n ∈ Finset.range (3^k*(N/3^k+1)), live k n :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) room))
        (by intros; omega)
    _ = _ := blocks k _

private theorem power_growth (k : ℕ) : (k+2)*2^k ≤ 2*3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, pow_succ]
    nlinarith only [ih, Nat.zero_le (k*2^k)]

theorem exceptional_density_zero (D : ℕ) :
    ∃ threshold : ℕ, ∀ N ≥ threshold, D*(exceptional N).card ≤ N := by
  let k := 4*D
  refine ⟨3^k, ?_⟩
  intro N hN
  have growth : 2*(D*2^k) ≤ 3^k := by
    have prior := power_growth k
    dsimp [k] at prior ⊢
    nlinarith only [prior, Nat.zero_le (2^(4*D))]
  let b := N/3^k+1
  have cover : b*3^k ≤ 2*N := by
    dsimp [b]
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self N (3^k)
    omega
  have cap : 2*(D*(b*2^k)) ≤ 2*N := calc
    _ = b*(2*(D*2^k)) := by ring
    _ ≤ b*3^k := Nat.mul_le_mul_left _ growth
    _ ≤ _ := cover
  have count := Nat.mul_le_mul_left D (exceptional_bound k N)
  change D*(exceptional N).card ≤ D*(b*2^k) at count
  omega

private theorem exceptional_orbit_grows {n : ℕ} (h : bad n) : n < step n := by
  have hstart : n % 3 ≠ 0 := h 0
  have hnext : step n % 3 ≠ 0 := h 1
  have hlarge : 2 ≤ n := by
    by_contra! hsmall
    interval_cases n
    · exact hstart (by decide)
    · exact hnext (by decide)
  unfold step
  split <;> omega

end A064537Density

/-- Exceptional starts have density zero and each exceptional orbit grows. -/
theorem OMA.solution : OMA.R_oeis_a064537_R1_H2_R2.H1 :=
  ⟨fun _ h => A064537Density.exceptional_orbit_grows h,
    A064537Density.exceptional_density_zero⟩
