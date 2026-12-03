import OMAReductions.R_oeis_a186255_R1

-- On each interval with trivial gcds the recurrence decreases by one.

open OMA.S_oeis_a186255

private def nextValue (n value : ℕ) : ℕ :=
  Int.natAbs ((value : ℤ) - (Nat.gcd value (3 * n + 2) : ℤ))

private theorem nextValue_eq (n : ℕ) (hn : 1 ≤ n) :
    nextValue n (u n) = u (n + 1) := by
  cases n with
  | zero => omega
  | succ k =>
      change Int.natAbs ((u (k + 1) : ℤ) - (Nat.gcd (u (k + 1)) (3 * (k + 1) + 2) : ℤ)) =
        Int.natAbs ((u (k + 1) : ℤ) - (Nat.gcd (u (k + 1)) (3 * (k + 2) - 1) : ℤ))
      rw [show 3 * (k + 2) - 1 = 3 * (k + 1) + 2 by omega]


private theorem linearValue {start value steps : ℕ} (hstart : 1 ≤ start)
    (hvalue : u start = value) (hsteps : steps ≤ value)
    (hcop : ∀ j < steps, Nat.Coprime (value - j) (3 * value + 3 * start + 2)) :
    ∀ j ≤ steps, u (start + j) = value - j := by
  intro j hj
  induction j with
  | zero => simpa using hvalue
  | succ j ih =>
      have hj' : j < steps := by omega
      have h := hcop j hj'
      change Nat.gcd (value - j) (3 * value + 3 * start + 2) = 1 at h
      rw [show 3 * value + 3 * start + 2 = 3 * (value - j) + (3 * (start + j) + 2) by omega,
        Nat.gcd_mul_right_add_right] at h
      rw [show start + (j + 1) = start + j + 1 by omega, ← nextValue_eq (start + j) (by omega),
        ih (by omega), nextValue, h]
      calc
        Int.natAbs (((value - j : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = Int.natAbs ((value - (j + 1) : ℕ) : ℤ) :=
          congrArg Int.natAbs (by omega)
        _ = value - (j + 1) := rfl

private theorem a186255LinearSegment {start last value : ℕ} (hstart : 1 ≤ start) (hle : start ≤ last)
    (hvalue : u start = value) (hlen : last - start ≤ value)
    (hcop : ∀ j : Fin (last - start), Nat.Coprime (value - (j : ℕ)) (3 * value + 3 * start + 2)) :
    (∀ n, start ≤ n → n ≤ last → u n = value - (n - start)) ∧
      u (last + 1) = nextValue last (value - (last - start)) := by
  have walk := linearValue hstart hvalue hlen (fun j hj => hcop ⟨j, hj⟩)
  have interval : ∀ n, start ≤ n → n ≤ last → u n = value - (n - start) := by
    intro n hlo hhi
    simpa only [show start + (n - start) = n by omega] using walk (n - start) (by omega)
  refine ⟨interval, ?_⟩
  rw [← nextValue_eq last (by omega), interval last hle (by omega)]

private theorem primeSegment {start last value : ℕ} (hstart : 1 ≤ start) (hle : start ≤ last)
    (hvalue : u start = value) (hlen : last - start ≤ value)
    (hp : (3 * value + 3 * start + 2).Prime) :
    (∀ n, start ≤ n → n ≤ last → u n = value - (n - start)) ∧
      u (last + 1) = nextValue last (value - (last - start)) := by
  apply a186255LinearSegment hstart hle hvalue hlen
  intro j
  have hj : (j : ℕ) < last - start := j.isLt
  apply Nat.Coprime.symm
  refine hp.coprime_iff_not_dvd.2 ?_
  intro hd
  have h := Nat.le_of_dvd (show 0 < value - (j : ℕ) by omega) hd
  omega

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a186255_R1.H1 := by
  intro n hn hupper hu
  have r1 := a186255LinearSegment (start := 1) (last := 2) (value := 1)
    (by decide) (by decide) (by rfl) (by decide) (by decide +kernel)
  have r2 := a186255LinearSegment (start := 3) (last := 4) (value := 8)
    (by decide) (by decide) r1.2 (by decide) (by decide +kernel)
  have r3 := primeSegment (start := 5) (last := 5) (value := 0)
    (by decide) (by decide) r2.2 (by decide) (by norm_num)
  have r4 := primeSegment (start := 6) (last := 23) (value := 17)
    (by decide) (by decide) r3.2 (by decide) (by norm_num)
  have r5 := a186255LinearSegment (start := 24) (last := 25) (value := 71)
    (by decide) (by decide) r4.2 (by decide) (by decide +kernel)
  have r6 := primeSegment (start := 26) (last := 89) (value := 63)
    (by decide) (by decide) r5.2 (by decide) (by norm_num)
  have r7 := a186255LinearSegment (start := 90) (last := 99) (value := 269)
    (by decide) (by decide) r6.2 (by decide) (by decide +kernel)
  have r8 := a186255LinearSegment (start := 100) (last := 102) (value := 247)
    (by decide) (by decide) r7.2 (by decide) (by decide +kernel)
  have r9 := a186255LinearSegment (start := 103) (last := 106) (value := 238)
    (by decide) (by decide) r8.2 (by decide) (by decide +kernel)
  have r10 := primeSegment (start := 107) (last := 337) (value := 230)
    (by decide) (by decide) r9.2 (by decide) (by norm_num)
  have r11 := a186255LinearSegment (start := 338) (last := 341) (value := 1013)
    (by decide) (by decide) r10.2 (by decide) (by decide +kernel)
  have r12 := a186255LinearSegment (start := 342) (last := 346) (value := 1005)
    (by decide) (by decide) r11.2 (by decide) (by decide +kernel)
  have r13 := primeSegment (start := 347) (last := 1335) (value := 988)
    (by decide) (by decide) r12.2 (by decide) (by norm_num)
  have r14 := a186255LinearSegment (start := 1336) (last := 1341) (value := 4007)
    (by decide) (by decide) r13.2 (by decide) (by decide +kernel)
  have r15 := a186255LinearSegment (start := 1342) (last := 1346) (value := 3979)
    (by decide) (by decide) r14.2 (by decide) (by decide +kernel)
  have r16 := a186255LinearSegment (start := 1347) (last := 1348) (value := 3970)
    (by decide) (by decide) r15.2 (by decide) (by decide +kernel)
  have r17 := a186255LinearSegment (start := 1349) (last := 1351) (value := 3962)
    (by decide) (by decide) r16.2 (by decide) (by decide +kernel)
  have r18 := primeSegment (start := 1352) (last := 3000) (value := 3955)
    (by decide) (by decide) r17.2 (by decide) (by norm_num)
  suffices n = 5 ∨ n = 23 ∨ n = 89 ∨ n = 337 ∨ n = 1335 by
    rcases this with hn5 | hn23 | hn89 | hn337 | hn1335 <;> subst n <;> norm_num
  by_cases h2 : n ≤ 4
  · have hvalue := r2.1 n (by omega) h2
    omega
  by_cases h3 : n ≤ 5
  · have hvalue := r3.1 n (by omega) h3
    omega
  by_cases h4 : n ≤ 23
  · have hvalue := r4.1 n (by omega) h4
    omega
  by_cases h5 : n ≤ 25
  · have hvalue := r5.1 n (by omega) h5
    omega
  by_cases h6 : n ≤ 89
  · have hvalue := r6.1 n (by omega) h6
    omega
  by_cases h7 : n ≤ 99
  · have hvalue := r7.1 n (by omega) h7
    omega
  by_cases h8 : n ≤ 102
  · have hvalue := r8.1 n (by omega) h8
    omega
  by_cases h9 : n ≤ 106
  · have hvalue := r9.1 n (by omega) h9
    omega
  by_cases h10 : n ≤ 337
  · have hvalue := r10.1 n (by omega) h10
    omega
  by_cases h11 : n ≤ 341
  · have hvalue := r11.1 n (by omega) h11
    omega
  by_cases h12 : n ≤ 346
  · have hvalue := r12.1 n (by omega) h12
    omega
  by_cases h13 : n ≤ 1335
  · have hvalue := r13.1 n (by omega) h13
    omega
  by_cases h14 : n ≤ 1341
  · have hvalue := r14.1 n (by omega) h14
    omega
  by_cases h15 : n ≤ 1346
  · have hvalue := r15.1 n (by omega) h15
    omega
  by_cases h16 : n ≤ 1348
  · have hvalue := r16.1 n (by omega) h16
    omega
  by_cases h17 : n ≤ 1351
  · have hvalue := r17.1 n (by omega) h17
    omega
  have hvalue := r18.1 n (by omega) hupper
  omega

