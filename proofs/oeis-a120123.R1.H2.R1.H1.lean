import OMAReductions.R_oeis_a120123_R1_H2_R1

-- Step oeis-a120123.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a120123.R1.H2.R1
-- Credit: @markgoho
-- H1 := ∀ m : ℕ, 0 < m → IsDigitProductTotientSumFixedPoint m →     (Nat.digits 10 m).length ≤ 6 → 0 ∉ Nat.digits 10 m → m ≤ 139968

namespace OMAaux

def tbl : List ℕ := [0,1,1,2,2,4,2,6,4,6,4,10,4,12,6,8,8,16,6,18,8,12,10,22,8,20,12,18,12,28,8,30,16,20,16,24,12,36,18,24,16,40,12,42,20,24,22,46,16,42,20,32,24,52,18]

theorem tbl_ok : ∀ s : ℕ, s < 55 → Nat.totient s = tbl.getD s 0 := by decide +kernel

def chk (m : ℕ) : Bool :=
  !(Nat.beq m ((m % 10 * (m / 10 % 10) * (m / 10 / 10 % 10) * (m / 10 / 10 / 10 % 10) *
      (m / 10 / 10 / 10 / 10 % 10) * (m / 10 / 10 / 10 / 10 / 10 % 10)) *
    tbl.getD (m % 10 + m / 10 % 10 + m / 10 / 10 % 10 + m / 10 / 10 / 10 % 10 +
      m / 10 / 10 / 10 / 10 % 10 + m / 10 / 10 / 10 / 10 / 10 % 10) 0))

def loop (base : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => chk (base + k) && loop base k

theorem loop_sound (base : ℕ) : ∀ n : ℕ, loop base n = true → ∀ k : ℕ, k < n → chk (base + k) = true := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro h k hk
    simp only [loop, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | h1
    · exact ih h.2 k h1
    · rw [h1]; exact h.1

set_option maxHeartbeats 4000000 in
theorem c1 : loop 139969 110031 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem c2 : loop 250000 125000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem c3 : loop 375000 125000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem c4 : loop 500000 125000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem c5 : loop 625000 125000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem c6 : loop 750000 125000 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem c7 : loop 875000 125000 = true := by decide +kernel

theorem chk_all (m : ℕ) (h1 : 139968 < m) (h2 : m < 1000000) : chk m = true := by
  by_cases a1 : m < 250000
  · have := loop_sound 139969 110031 c1 (m - 139969) (by omega)
    rwa [show 139969 + (m - 139969) = m by omega] at this
  by_cases a2 : m < 375000
  · have := loop_sound 250000 125000 c2 (m - 250000) (by omega)
    rwa [show 250000 + (m - 250000) = m by omega] at this
  by_cases a3 : m < 500000
  · have := loop_sound 375000 125000 c3 (m - 375000) (by omega)
    rwa [show 375000 + (m - 375000) = m by omega] at this
  by_cases a4 : m < 625000
  · have := loop_sound 500000 125000 c4 (m - 500000) (by omega)
    rwa [show 500000 + (m - 500000) = m by omega] at this
  by_cases a5 : m < 750000
  · have := loop_sound 625000 125000 c5 (m - 625000) (by omega)
    rwa [show 625000 + (m - 625000) = m by omega] at this
  by_cases a6 : m < 875000
  · have := loop_sound 750000 125000 c6 (m - 750000) (by omega)
    rwa [show 750000 + (m - 750000) = m by omega] at this
  · have := loop_sound 875000 125000 c7 (m - 875000) (by omega)
    rwa [show 875000 + (m - 875000) = m by omega] at this

theorem digs (m : ℕ) (h1 : 100000 ≤ m) (h2 : m < 1000000) :
    Nat.digits 10 m = [m % 10, m / 10 % 10, m / 10 / 10 % 10, m / 10 / 10 / 10 % 10,
      m / 10 / 10 / 10 / 10 % 10, m / 10 / 10 / 10 / 10 / 10 % 10] := by
  rw [Nat.digits_def' (by decide) (by omega), Nat.digits_def' (by decide) (by omega),
    Nat.digits_def' (by decide) (by omega), Nat.digits_def' (by decide) (by omega),
    Nat.digits_def' (by decide) (by omega), Nat.digits_def' (by decide) (by omega)]
  have : m / 10 / 10 / 10 / 10 / 10 / 10 = 0 := by omega
  rw [this, Nat.digits_zero]

end OMAaux

theorem OMA.solution : OMA.R_oeis_a120123_R1_H2_R1.H1 := by
  intro m hpos hfix hlen _
  by_contra hgt
  have hgt : 139968 < m := by omega
  have hlt : m < 10 ^ 6 := by
    by_contra hge
    have := (Nat.le_length_digits_le 10 (10 ^ 6) m (by omega))
    have h7 : (Nat.digits 10 (10 ^ 6)).length = 7 := by norm_num
    omega
  have hlt : m < 1000000 := by omega
  have hc := OMAaux.chk_all m hgt hlt
  have hd := OMAaux.digs m (by omega) hlt
  unfold OMA.S_oeis_a120123.IsDigitProductTotientSumFixedPoint at hfix
  rw [hd] at hfix
  simp only [List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero] at hfix
  have hs : m % 10 + (m / 10 % 10 + (m / 10 / 10 % 10 + (m / 10 / 10 / 10 % 10 +
      (m / 10 / 10 / 10 / 10 % 10 + m / 10 / 10 / 10 / 10 / 10 % 10)))) < 55 := by omega
  rw [OMAaux.tbl_ok _ hs] at hfix
  unfold OMAaux.chk at hc
  have hb : Nat.beq m ((m % 10 * (m / 10 % 10) * (m / 10 / 10 % 10) * (m / 10 / 10 / 10 % 10) *
      (m / 10 / 10 / 10 / 10 % 10) * (m / 10 / 10 / 10 / 10 / 10 % 10)) *
    OMAaux.tbl.getD (m % 10 + m / 10 % 10 + m / 10 / 10 % 10 + m / 10 / 10 / 10 % 10 +
      m / 10 / 10 / 10 / 10 % 10 + m / 10 / 10 / 10 / 10 / 10 % 10) 0) = false := by
    simpa using hc
  apply Nat.ne_of_beq_eq_false hb
  refine hfix.trans ?_
  congr 1
  · ring
  · congr 1; ring
