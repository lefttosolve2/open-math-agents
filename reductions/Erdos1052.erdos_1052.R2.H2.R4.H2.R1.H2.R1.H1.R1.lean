import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H2_R1_H1_R1

/- Fully expanding odd primes through their successors terminates and
gives a power of two majorizing the original integer. -/
def H1 : Prop :=
  ∃ f : ℕ →* ℕ, f 2 = 2 ∧ (∀ n, n ≤ f n) ∧
    (∀ q, Nat.Prime q → 3 ≤ q → f q = f (1+q)) ∧
    ∀ n, 0 < n → ∃ a : ℕ, f n = 2^a

/- Each layer lies strictly between two consecutive powers of two.
Every excess doubling of its image consumes a factor of two in the
uniform bound for the cumulative product. -/
def H2 : Prop :=
  ∀ (f : ℕ →* ℕ) (B k p : ℕ), p.Prime → Odd p →
    (∀ n, n ≤ f n) → (∀ n, 0 < n → ∃ a : ℕ, f n = 2^a) →
    (∀ e : ℕ, let x := (2^((2^k)*(p^e)) + 1) / (2^(2^k : ℕ) + 1)
      f x ≤ B * x) →
    ∃ J : ℕ, ∀ j ≥ J,
      let A := 2^((2^k)*(p^j))
      f ((A^p+1)/(A+1)) = A^(p-1)

/- For a single saturated layer, terminal Mersenne primes exceed
2^N-1 by the expansion ratio. Marking any large terminal bounds its
multiplicity by one. Summing the increments over the branches then
forces a terminal exponent within ten of N. -/
def H3 : Prop :=
  ∀ (f : ℕ →* ℕ) (C N p : ℕ), C < 2^N → 0 < N → p.Prime → Odd p →
    f 2 = 2 → (∀ n, n ≤ f n) →
    (∀ q, Nat.Prime q → 3 ≤ q → f q = f (1+q)) →
    let A := 2^N
    let y := (A^p+1)/(A+1)
    f y = A^(p-1) →
    (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
      (∀ q, Nat.Prime q → 3 ≤ q →
        g q ≤ (if q = r then 2 else 1) * g (1+q)) →
      (∀ n, 0 < n → n ≤ C → g n = 1) → g y ≤ 2) →
    ∃ t : ℕ, t.Prime ∧ N ≤ t ∧ t ≤ N+10

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H2_R1.H1 := by
  intro expand stabilize terminal c hc _ k p hp ho tests
  obtain ⟨f, hf, hmajor, heq, hdy⟩ := expand
  obtain ⟨J, hJ⟩ := stabilize f (2*f c) k p hp ho hmajor hdy (fun e =>
    (tests e).1 f hf hmajor (fun q hq h => (heq q hq h).le))
  refine ⟨max J c, ?_⟩
  intro j hj
  let N := 2^k*p^j
  have hN : 0 < N := by dsimp [N]; positivity [hp.pos]
  have hpj : j < p^j := Nat.lt_pow_self hp.one_lt
  have hjN : j < N := lt_of_lt_of_le hpj (Nat.le_mul_of_pos_left _ (by positivity))
  have hcA : c < 2^N := by
    have := Nat.lt_pow_self (a := 2) (n := N) (by decide)
    omega
  apply terminal f c N p hcA hN hp ho hf hmajor heq
  · exact hJ j (le_trans (le_max_left ..) hj)
  · intro r g hg hpos hmark hsmall
    have hcpos : 0 < c := by obtain ⟨m, hm⟩ := hc; omega
    have hb := (tests (j+1)).2 r g hg hpos hmark
    rw [hsmall c hcpos le_rfl, mul_one] at hb
    let a := 2^(2^k : ℕ)
    have hd : a+1 ∣ a^(p^j)+1 := by simpa using (show Odd (p^j) from ho.pow).nat_add_dvd_pow_add_pow a 1
    have he : a^(p^j)+1 ∣ (a^(p^j))^p+1 := by simpa using ho.nat_add_dvd_pow_add_pow (a^(p^j)) 1
    obtain ⟨d, hd'⟩ := hd
    obtain ⟨b, hb'⟩ := he
    have ha : 0 < a+1 := Nat.succ_pos _
    have hx : 0 < a^(p^j)+1 := by omega
    dsimp only [N]
    rw [pow_mul (2 : ℕ) (2^k) (p^j)]
    change g (((a^(p^j))^p+1)/(a^(p^j)+1)) ≤ 2
    change g ((2^(2^k*p^(j+1))+1)/(a+1)) ≤ 2 at hb
    rw [pow_succ p, ← Nat.mul_assoc, pow_mul (2 : ℕ) _ p,
      pow_mul (2 : ℕ) (2^k) (p^j)] at hb
    change g ((((a^(p^j))^p)+1)/(a+1)) ≤ 2 at hb
    rw [hb', hd', Nat.mul_assoc, Nat.mul_div_cancel_left _ ha, map_mul] at hb
    rw [hb', Nat.mul_div_cancel_left _ hx]
    have hdpos : 0 < d := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hd'
    exact le_trans (Nat.le_mul_of_pos_left _ (hpos d hdpos)) hb

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H2_R1_H1_R1
