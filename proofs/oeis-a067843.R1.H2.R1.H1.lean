import OMAReductions.R_oeis_a067843_R1_H2_R1

private lemma factorProductModThree (s : Finset ℕ)
    (h : ∀ p ∈ s, (p - 1) % 3 = 1) : (∏ p ∈ s, (p - 1)) % 3 = 1 := by
  induction s using Finset.induction_on with
  | empty => decide
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Nat.mul_mod, h p (Finset.mem_insert_self ..),
      ih (fun q hq => h q (Finset.mem_insert_of_mem hq))]

/-- An equality would make the input squarefree and force every prime divisor
to be 2 modulo 3. Euler's product would then be 1 modulo 3. -/
private theorem totient_obstruction (m : ℕ) (hm : 1 ≤ m) :
    Nat.totient (2 * 3 ^ m - 1) ≠ 3 ^ m - 1 := by
  intro heq
  let N := 2 * 3 ^ m - 1
  change N.totient = 3 ^ m - 1 at heq
  have hpow : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
  have hpos : 0 < 3 ^ m := pow_pos (by decide) _
  have hN : N = 2 * N.totient + 1 := by dsimp [N] at *; omega
  have hNmod : N % 3 = 2 := by dsimp [N]; omega
  have hphi : N.totient % 3 = 2 := by omega
  have hsf : Squarefree N := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hpp
    have hdiv := Nat.totient_dvd_of_dvd hpp
    rw [← sq, Nat.totient_prime_pow hp (by decide : 0 < 2)] at hdiv
    have hpt : p ∣ N.totient :=
      (show p ∣ p^(2-1) * (p-1) by simp).trans hdiv
    have hpn : p ∣ N := (dvd_mul_right p p).trans hpp
    rw [hN] at hpn
    have hone : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hpt 2)).mpr hpn
    exact hp.not_dvd_one hone
  have hall (p : ℕ) (hp : p ∈ N.primeFactors) : (p - 1) % 3 = 1 := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hf := Nat.totient_dvd_of_dvd hpn
    rw [Nat.totient_prime hpr] at hf
    have hzero : ¬ 3 ∣ p := fun h => by
      have := h.trans hpn
      omega
    have hone : ¬ 3 ∣ (p - 1) := fun h => by
      have := h.trans hf
      omega
    have := hpr.two_le
    omega
  have heuler := Nat.totient_eq_div_primeFactors_mul N
  rw [Nat.prod_primeFactors_of_squarefree hsf, Nat.div_self (by omega : 0 < N), one_mul] at heuler
  have hprod := factorProductModThree N.primeFactors hall
  omega

theorem OMA.solution : OMA.R_oeis_a067843_R1_H2_R1.H1 := totient_obstruction
