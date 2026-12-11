import OMAStatements.S_oeis_a394782

namespace OMA.R_oeis_a394782_R1

open OMA.S_oeis_a394782

private theorem consecutive_primorials {n : ℕ} (hn : 1 ≤ n) :
    primorial (pr (n + 1)) = pr (n + 1) * primorial (pr n) := by
  have hnext : pr (n + 1) = Nat.nth Nat.Prime n := by simp [pr]
  have hlt : pr n < pr (n + 1) := by
    rw [hnext, pr]
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 (by omega)
  have hset : (pr (n + 1)).primesLE = insert (pr (n + 1)) (pr n).primesLE := by
    ext r
    simp only [Nat.mem_primesLE, Finset.mem_insert]
    constructor
    · rintro ⟨hle, hp⟩
      by_cases he : r = pr (n + 1)
      · exact Or.inl he
      right
      refine ⟨?_, hp⟩
      have hidx : Nat.count Nat.Prime r < n := by
        apply (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).1
        rw [Nat.nth_count hp, ← hnext]
        exact lt_of_le_of_ne hle he
      change r ≤ Nat.nth Nat.Prime (n - 1)
      rw [← Nat.nth_count hp]
      exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).2 (by omega)
    · rintro (rfl | ⟨hle, hp⟩)
      · exact ⟨le_rfl, hnext ▸ Nat.prime_nth_prime n⟩
      · exact ⟨hle.trans hlt.le, hp⟩
  simp only [primorial_eq_prod_primesLE, hset]
  exact Finset.prod_insert (fun h => hlt.not_ge (Nat.le_of_mem_primesLE h))

private theorem positive_factors {a b m : ℕ} (hab : a * b = m) (hm : 0 < m) :
    0 < a ∧ 0 < b := by
  have hprod : 0 < a * b := hab.symm ▸ hm
  exact ⟨Nat.pos_of_ne_zero (by intro ha; simp [ha] at hprod),
    Nat.pos_of_ne_zero (by intro hb; simp [hb] at hprod)⟩

private theorem mem_iff_factor {n x : ℕ} : x ∈ S n ↔
    x.Prime ∧ ∃ a b : ℕ, a * b = primorial (pr n) ∧ x = a + b := by
  constructor
  · rintro ⟨hp, d, hd, rfl⟩
    exact ⟨hp, d, primorial (pr n) / d,
      by simpa only [mul_comm] using Nat.div_mul_cancel hd, add_comm _ _⟩
  · rintro ⟨hp, a, b, hab, rfl⟩
    have ha := (positive_factors hab (primorial_pos (pr n))).1
    refine ⟨hp, a, ⟨b, hab.symm⟩, ?_⟩
    rw [← hab, Nat.mul_div_cancel_left b ha, add_comm]

private theorem factor_sum_upper {a b k : ℕ} (ha : k ≤ a) (hb : k ≤ b) :
    k * (a + b) ≤ a * b + k * k := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hb
  nlinarith only [Nat.zero_le (u * v)]

private theorem factor_sum_lower {P q a b k : ℕ} (hq : 1 < q) (hk : 0 < k) (hb : 0 < b)
    (hka : k ≤ a) (ha : a ≤ k * q) (hab : a * b = q * P) :
    P + k * k < k * (a + b) := by
  have hP : P ≤ k * b := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < q)
    calc
      q * P = a * b := hab.symm
      _ ≤ (k * q) * b := Nat.mul_le_mul_right b ha
      _ = q * (k * b) := by ring
  rcases eq_or_lt_of_le hka with he | hlt
  · have hka' : a < k * q := by
      rw [← he]
      simpa using Nat.mul_lt_mul_of_pos_left hq hk
    have hP' : P < k * b := by
      apply Nat.lt_of_mul_lt_mul_left
      calc
        q * P = a * b := hab.symm
        _ < (k * q) * b := Nat.mul_lt_mul_of_pos_right hka' hb
        _ = q * (k * b) := by ring
    rw [← he, mul_add]
    omega
  · have hk' := Nat.mul_lt_mul_of_pos_left hlt hk
    rw [mul_add]
    omega

/-- When the old primorial plus one is prime and the new one plus one is composite,
a prime sum for the new primorial can be obtained with a factor at most the new prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let P := primorial (pr n)
    let q := pr (n + 1)
    (P + 1).Prime → ¬ (q * P + 1).Prime →
    (∃ u v : ℕ, u * v = q * P ∧ (u + v).Prime) →
    ∃ a b : ℕ, a * b = q * P ∧ 2 ≤ a ∧ a ≤ q ∧ (a + b).Prime

/-- If neither endpoint is prime, the factor bound is twice the new prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let P := primorial (pr n)
    let q := pr (n + 1)
    ¬ (P + 1).Prime → ¬ (q * P + 1).Prime →
    (∃ u v : ℕ, u * v = q * P ∧ (u + v).Prime) →
    ∃ a b : ℕ, a * b = q * P ∧ 2 ≤ a ∧ a ≤ 2 * q ∧ (a + b).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394782.main := by
  intro endpoint_prime endpoint_composite n x y hn hx hy
  let P := primorial (pr n)
  let q := pr (n + 1)
  have hpos : 0 < P := primorial_pos (pr n)
  have hq : 1 < q := by
    change 1 < Nat.nth Nat.Prime (n + 1 - 1)
    exact (Nat.prime_nth_prime _).one_lt
  have hnext : primorial (pr (n + 1)) = q * P := consecutive_primorials hn
  have hnewpos : 0 < q * P := Nat.mul_pos (by omega) hpos
  obtain ⟨hx_prime, c, d, hcd, hsum⟩ := mem_iff_factor.mp hx.1
  change c * d = P at hcd
  obtain ⟨hc, hd⟩ := positive_factors hcd hpos
  have old_upper : x ≤ P + 1 := by
    simpa [hsum, hcd] using factor_sum_upper (k := 1) hc hd
  have new_le {a b : ℕ} (hab : a * b = q * P) (hp : (a + b).Prime) : a + b ≤ y :=
    hy.2 (mem_iff_factor.mpr ⟨hp, a, b, hab.trans hnext.symm, rfl⟩)
  by_cases hnew : (q * P + 1).Prime
  · have hle := new_le (a := q * P) (b := 1) (mul_one _) hnew
    have hgt : P < q * P := by simpa using Nat.mul_lt_mul_of_pos_right hq hpos
    omega
  obtain ⟨hy_prime, u, v, huv, hy_eq⟩ := mem_iff_factor.mp hy.1
  have has_new_prime : ∃ u v : ℕ, u * v = q * P ∧ (u + v).Prime :=
    ⟨u, v, huv.trans hnext, hy_eq ▸ hy_prime⟩
  by_cases hold : (P + 1).Prime
  · obtain ⟨a, b, hab, ha, haq, hp⟩ := endpoint_prime n hn hold hnew has_new_prime
    have hb := (positive_factors hab hnewpos).2
    have hgt := factor_sum_lower (k := 1) hq (by decide) hb (by omega) (by simpa using haq) hab
    have hle := new_le hab hp
    simp only [one_mul, mul_one] at hgt
    omega
  · have htwo : 2 ≤ c ∧ 2 ≤ d := by
      constructor
      · by_contra! h
        have he : c = 1 := by omega
        rw [he, one_mul] at hcd
        rw [hsum, he, hcd, add_comm] at hx_prime
        exact hold hx_prime
      · by_contra! h
        have he : d = 1 := by omega
        rw [he, mul_one] at hcd
        rw [hsum, he, hcd] at hx_prime
        exact hold hx_prime
    have hupper := factor_sum_upper htwo.1 htwo.2
    rw [← hsum, hcd] at hupper
    obtain ⟨a, b, hab, ha, haq, hp⟩ := endpoint_composite n hn hold hnew has_new_prime
    have hb := (positive_factors hab hnewpos).2
    have hgt := factor_sum_lower hq (by decide) hb ha haq hab
    have hle := new_le hab hp
    omega

end OMA.R_oeis_a394782_R1
