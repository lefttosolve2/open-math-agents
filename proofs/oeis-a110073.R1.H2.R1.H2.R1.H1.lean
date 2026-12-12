import OMAReductions.R_oeis_a110073_R1_H2_R1_H2_R1

-- Step oeis-a110073.R1.H2.R1.H2.R1.H1
-- Credit: @neurofoo
-- The parent reduction by @michaelgsw supplies the odd-prime restrictions.
-- https://github.com/lefttosolve2/open-math-agents/pull/177342

/-!
The case b = 3 is impossible modulo 64 after multiplying the equation by 5.
For larger b the equality gives 25t ≤ p+1. The four odd primes dividing p−1
are at least 11,17,23,29 in increasing order. Their Euler factors have
product at least 98560/124729 > 157/200, enough for a contradiction.
-/

/-- Extract the least remaining prime. All other factors are at least six larger. -/
private theorem extend_ratio {a n C D : ℕ}
    (tail : ∀ T : Finset ℕ, T.card = n → (∀ y ∈ T, a + 6 ≤ y ∧ y % 6 = 5) →
      C * (∏ y ∈ T, y) ≤ D * (∏ y ∈ T, (y - 1)))
    (S : Finset ℕ) (size : S.card = n + 1)
    (good : ∀ x ∈ S, a ≤ x ∧ x % 6 = 5) :
    ((a - 1) * C) * (∏ x ∈ S, x) ≤ (a * D) * (∏ x ∈ S, (x - 1)) := by
  have ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let x := S.min' ne
  have hx : x ∈ S := S.min'_mem ne
  obtain ⟨ax, rx⟩ := good x hx
  have len : (S.erase x).card = n := by rw [Finset.card_erase_of_mem hx, size]; omega
  have more : ∀ y ∈ S.erase x, a + 6 ≤ y ∧ y % 6 = 5 := by
    intro y hy
    obtain ⟨diff, mem⟩ := Finset.mem_erase.mp hy
    have low : x ≤ y := S.min'_le y mem
    have ry := (good y mem).2
    exact ⟨by omega, ry⟩
  have step : (a - 1) * x ≤ a * (x - 1) := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.one_mul, Nat.mul_one]
    omega
  rw [← Finset.mul_prod_erase _ (fun y => y) hx,
      ← Finset.mul_prod_erase _ (fun y => y - 1) hx]
  calc
    _ = ((a - 1) * x) * (C * (∏ y ∈ S.erase x, y)) := by ac_rfl
    _ ≤ (a * (x - 1)) * (D * (∏ y ∈ S.erase x, (y - 1))) :=
      Nat.mul_le_mul step (tail _ len more)
    _ = _ := by ac_rfl

private theorem four_factors (S : Finset ℕ) (size : S.card = 4)
    (good : ∀ x ∈ S, 11 ≤ x ∧ x % 6 = 5) :
    157 * (∏ x ∈ S, x) ≤ 200 * (∏ x ∈ S, (x - 1)) := by
  have empty : ∀ T : Finset ℕ, T.card = 0 → (∀ y ∈ T, 35 ≤ y ∧ y % 6 = 5) →
      1 * (∏ y ∈ T, y) ≤ 1 * (∏ y ∈ T, (y - 1)) := by
    intro T h _
    rw [Finset.card_eq_zero.mp h]
    simp
  have h29 := extend_ratio (a := 29) empty
  have h23 := extend_ratio (a := 23) h29
  have h17 := extend_ratio (a := 17) h23
  have h11 := extend_ratio (a := 11) h17 S size good
  change 98560 * (∏ x ∈ S, x) ≤ 124729 * (∏ x ∈ S, (x - 1)) at h11
  omega

private theorem totient_bound {N : ℕ} (ne : N ≠ 0) (evenN : 2 ∣ N)
    (factors : ∀ q : ℕ, q.Prime → q ∣ N → q = 2 ∨ (11 ≤ q ∧ q % 3 = 2))
    (size : N.primeFactors.card = 5) : 157 * N ≤ 400 * N.totient := by
  have two : 2 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, evenN, ne⟩
  let S := N.primeFactors.erase 2
  have len : S.card = 4 := by
    unfold S
    rw [Finset.card_erase_of_mem two, size]
  have good : ∀ x ∈ S, 11 ≤ x ∧ x % 6 = 5 := by
    intro x hx
    obtain ⟨diff, mem⟩ := Finset.mem_erase.mp hx
    have prime := Nat.prime_of_mem_primeFactors mem
    have odd := prime.eq_two_or_odd.resolve_left diff
    obtain ⟨lo, r⟩ := (factors x prime (Nat.dvd_of_mem_primeFactors mem)).resolve_left diff
    exact ⟨lo, by omega⟩
  have pos : 0 < ∏ x ∈ S, x :=
    Finset.prod_pos (fun x hx => by have := (good x hx).1; omega)
  have key := Nat.totient_mul_prod_primeFactors N
  rw [← Finset.mul_prod_erase _ (fun x => x) two,
      ← Finset.mul_prod_erase _ (fun x => x - 1) two] at key
  have eq : N.totient * (2 * (∏ x ∈ S, x)) = N * (∏ x ∈ S, (x - 1)) := by
    simpa [S] using key
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = N * (157 * (∏ x ∈ S, x)) := by ac_rfl
    _ ≤ N * (200 * (∏ x ∈ S, (x - 1))) := Nat.mul_le_mul_left _ (four_factors S len good)
    _ = 200 * (N * (∏ x ∈ S, (x - 1))) := by ac_rfl
    _ = _ := by rw [← eq]; ring

theorem OMA.solution : OMA.R_oeis_a110073_R1_H2_R1_H2_R1.H1 := by
  intro b p t hb hp hcop _ hpow factors size heq
  by_cases first : b = 3
  · subst b
    change 5 * t = p + 1 at hpow
    have impossible : 320 * (p - 1).totient + 1875 = 128 * p + 3 := by omega
    omega
  have power : 25 ≤ 5 ^ (b - 2) :=
    Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ b - 2)
  have ht := Nat.mul_le_mul_right t power
  rw [hpow] at ht
  have p2 : p ≠ 2 := by
    intro h
    subst p
    exact (by decide : ¬ Nat.Coprime 2 30030) hcop
  have odd := hp.eq_two_or_odd.resolve_left p2
  have large := hp.two_le
  have lower := totient_bound (N := p - 1) (by omega) (by omega) factors size
  omega
