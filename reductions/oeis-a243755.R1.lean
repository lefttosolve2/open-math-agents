import OMAStatements.S_oeis_a243755

-- Reduction of Sun's mutual primitive-root conjecture for consecutive primes.
-- Statement credit: @niclorusso.
-- Pan and Sun, Acta Arith. 190 (2019), 209–220, prove the quadratic part and obtain
-- the full assertion under GRH. Here the remaining odd-order tests are separated.

namespace OMA.R_oeis_a243755_R1

open OMA.S_oeis_a243755 (nextPrime)

private theorem next_spec (p : ℕ) : p < nextPrime p ∧ (nextPrime p).Prime := by
  unfold nextPrime
  have h := Nat.find_spec (Nat.exists_infinite_primes (p + 1))
  exact ⟨by omega, h.2⟩

private theorem primitive_iff_tests {N : ℕ} [Fact N.Prime] {x : ZMod N} (hx : x ≠ 0) :
    IsPrimitiveRoot x (N - 1) ↔
      ∀ r : ℕ, r.Prime → r ∣ N - 1 → x ^ ((N - 1) / r) ≠ 1 := by
  have hN : 0 < N - 1 := by have := (Fact.out : N.Prime).two_le; omega
  constructor
  · intro h r hr hd he
    have hrle := Nat.le_of_dvd hN hd
    have hpos : 0 < (N - 1) / r := Nat.div_pos hrle hr.pos
    exact (Nat.not_le_of_lt (Nat.div_lt_self hN hr.one_lt))
      (Nat.le_of_dvd hpos ((h.pow_eq_one_iff_dvd _).mp he))
  · intro h
    apply IsPrimitiveRoot.iff_orderOf.mpr
    obtain ⟨k, hk⟩ := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)
    by_contra hne
    have hk1 : k ≠ 1 := by intro h1; apply hne; simpa [h1] using hk.symm
    obtain ⟨r, hr, t, ht⟩ := Nat.exists_prime_and_dvd hk1
    have he : N - 1 = r * (orderOf x * t) := by rw [hk, ht]; ac_rfl
    have hd : r ∣ N - 1 := ⟨_, he⟩
    have hquot : (N - 1) / r = orderOf x * t := by
      rw [he, Nat.mul_div_cancel_left _ hr.pos]
    exact h r hr hd ((IsPrimitiveRoot.orderOf x).pow_eq_one_iff_dvd _ |>.mpr
      ⟨t, hquot⟩)

private theorem primitive_iff_square_and_odd_tests {N : ℕ} [Fact N.Prime]
    (hN : N ≠ 2) {x : ZMod N} (hx : x ≠ 0) :
    IsPrimitiveRoot x (N - 1) ↔ ¬ IsSquare x ∧
      ∀ r : ℕ, r.Prime → 2 < r → r ∣ N - 1 → x ^ ((N - 1) / r) ≠ 1 := by
  have ho := (Fact.out : N.Prime).eq_two_or_odd.resolve_left hN
  have hdiv : 2 ∣ N - 1 := ⟨N / 2, by omega⟩
  have hquot : (N - 1) / 2 = N / 2 := by omega
  rw [primitive_iff_tests hx, ZMod.euler_criterion N hx]
  constructor
  · intro h
    exact ⟨by simpa only [hquot] using h 2 Nat.prime_two hdiv, fun r hr _ => h r hr⟩
  · intro h r hr hd
    by_cases he : r = 2
    · subst r; simpa only [hquot] using h.1
    · exact h.2 r hr (lt_of_le_of_ne hr.two_le (Ne.symm he)) hd

/-- For consecutive odd primes, the two primitive-root conditions require one quadratic test,
the exclusion of pairs both `3 mod 4`, and odd-prime-divisor power tests of the positive gap. -/
theorem mutual_iff_gap_tests {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    let q := nextPrime p
    let d := q - p
    (IsPrimitiveRoot (p : ZMod q) (q - 1) ∧ IsPrimitiveRoot (q : ZMod p) (p - 1)) ↔
      (p % 4 = 1 ∨ q % 4 = 1) ∧ ¬ IsSquare (d : ZMod p) ∧
      (∀ r : ℕ, r.Prime → 2 < r → r ∣ p - 1 → (d : ZMod p) ^ ((p - 1) / r) ≠ 1) ∧
      (∀ r : ℕ, r.Prime → 2 < r → r ∣ q - 1 → (d : ZMod q) ^ ((q - 1) / r) ≠ 1) := by
  dsimp only
  let q := nextPrime p
  let d := q - p
  change (IsPrimitiveRoot (p : ZMod q) (q - 1) ∧ IsPrimitiveRoot (q : ZMod p) (p - 1)) ↔ _
  obtain ⟨hpq, hq⟩ := next_spec p
  have hpq' : p < q := hpq
  have hq2 : 2 < q := hp2.trans hpq'
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hpo := hp.eq_two_or_odd.resolve_left (by omega : p ≠ 2)
  have hqo := hq.eq_two_or_odd.resolve_left (by omega : q ≠ 2)
  have hdp : (d : ZMod p) = q := by
    change ((q - p : ℕ) : ZMod p) = q
    rw [Nat.cast_sub (Nat.le_of_lt hpq'), ZMod.natCast_self, sub_zero]
  have hdq : (d : ZMod q) = -(p : ZMod q) := by
    change ((q - p : ℕ) : ZMod q) = -(p : ZMod q)
    rw [Nat.cast_sub (Nat.le_of_lt hpq'), ZMod.natCast_self, zero_sub]
  have hodd_q (r : ℕ) (hr : r.Prime) (hr2 : 2 < r) (hd : r ∣ q - 1) :
      (p : ZMod q) ^ ((q - 1) / r) = (d : ZMod q) ^ ((q - 1) / r) := by
    have he : 2 ∣ q - 1 := ⟨q / 2, by omega⟩
    have ht : 2 ∣ r * ((q - 1) / r) := by rwa [Nat.mul_div_cancel' hd]
    have hnot : ¬ 2 ∣ r := by
      intro h
      rcases (Nat.dvd_prime hr).mp h with h | h <;> omega
    have hEven : Even ((q - 1) / r) := even_iff_two_dvd.mpr
      ((Nat.prime_two.dvd_mul.mp ht).resolve_left hnot)
    rw [hdq, hEven.neg_pow]
  rw [primitive_iff_square_and_odd_tests (by omega : q ≠ 2)
      (ZMod.prime_ne_zero q p hpq'.ne.symm),
    primitive_iff_square_and_odd_tests (by omega : p ≠ 2)
      (ZMod.prime_ne_zero p q hpq'.ne)]
  change ((¬ IsSquare (p : ZMod q) ∧ _) ∧ (¬ IsSquare (q : ZMod p) ∧ _)) ↔
    (p % 4 = 1 ∨ q % 4 = 1) ∧ ¬ IsSquare (d : ZMod p) ∧ _ ∧ _
  constructor
  · rintro ⟨⟨hsq, htq⟩, ⟨hsp, htp⟩⟩
    have hfour : p % 4 = 1 ∨ q % 4 = 1 := by
      by_contra hn
      have hp3 : p % 4 = 3 := by omega
      have hq3 : q % 4 = 3 := by omega
      exact hsp ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp3 hq3 hpq'.ne).mpr hsq)
    refine ⟨hfour, by rwa [hdp], ?_, ?_⟩
    · intro r hr hr2 hd
      rw [hdp]
      exact htp r hr hr2 hd
    · intro r hr hr2 hd
      rw [← hodd_q r hr hr2 hd]
      exact htq r hr hr2 hd
  · rintro ⟨hf, hsp, htp, htq⟩
    rw [hdp] at hsp htp
    have he : IsSquare (q : ZMod p) ↔ IsSquare (p : ZMod q) := by
      rcases hf with hp1 | hq1
      · exact ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp1 (by omega)
      · exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq1 (by omega)).symm
    refine ⟨⟨fun hs => hsp (he.mpr hs), ?_⟩, ⟨hsp, htp⟩⟩
    intro r hr hr2 hd
    rw [hodd_q r hr hr2 hd]
    exact htq r hr hr2 hd

/-- There are arbitrarily large consecutive prime pairs passing the joint quadratic test
and the odd-order tests at the lower prime. -/
def H1 : Prop := ∀ B : ℕ, ∃ p > B, p.Prime ∧ 2 < p ∧
  let q := nextPrime p
  let d := q - p
  (p % 4 = 1 ∨ q % 4 = 1) ∧ ¬ IsSquare (d : ZMod p) ∧
  ∀ r : ℕ, r.Prime → 2 < r → r ∣ p - 1 → (d : ZMod p) ^ ((p - 1) / r) ≠ 1

/-- For arbitrarily high cutoffs the first pair passing the lower tests also passes the
odd-order tests at its upper prime. -/
def H2 : Prop := ∀ B : ℕ, ∃ C ≥ B, ∀ p > C, p.Prime → 2 < p →
  (p % 4 = 1 ∨ nextPrime p % 4 = 1) → ¬ IsSquare ((nextPrime p - p : ℕ) : ZMod p) →
  (∀ r : ℕ, r.Prime → 2 < r → r ∣ p - 1 →
    ((nextPrime p - p : ℕ) : ZMod p) ^ ((p - 1) / r) ≠ 1) →
  (∀ u > C, u.Prime → 2 < u →
    (u % 4 = 1 ∨ nextPrime u % 4 = 1) → ¬ IsSquare ((nextPrime u - u : ℕ) : ZMod u) →
    (∀ r : ℕ, r.Prime → 2 < r → r ∣ u - 1 →
      ((nextPrime u - u : ℕ) : ZMod u) ^ ((u - 1) / r) ≠ 1) → p ≤ u) →
  ∀ r : ℕ, r.Prime → 2 < r → r ∣ nextPrime p - 1 →
    ((nextPrime p - p : ℕ) : ZMod (nextPrime p)) ^ ((nextPrime p - 1) / r) ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a243755.main := by
  classical
  intro h₁ h₂
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨C, hBC, hs⟩ := h₂ B
  obtain ⟨hCp, hp, hp2, hf, hsq, hlo⟩ := Nat.find_spec (h₁ C)
  let p := Nat.find (h₁ C)
  have hhi := hs p hCp hp hp2 hf hsq hlo
    (fun u hu hpu hu2 hfu hsu htu => Nat.find_min' (h₁ C) ⟨hu, hpu, hu2, hfu, hsu, htu⟩)
  exact ⟨p, ⟨hp, (mutual_iff_gap_tests hp hp2).mpr ⟨hf, hsq, hlo, hhi⟩⟩,
    hBC.trans_lt hCp⟩

/-- The lower-prime cofinality and upper-prime lift together are equivalent to the conjecture. -/
theorem target_iff_gap_lift : (type_of% @OMA.S_oeis_a243755.main) ↔ H1 ∧ H2 := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  intro h
  constructor
  · intro B
    obtain ⟨p, ⟨hp, hroots⟩, hBp⟩ := h.exists_gt (max B 2)
    have hp2 : 2 < p := by omega
    obtain ⟨hf, hs, hlo, _⟩ := (mutual_iff_gap_tests hp hp2).mp hroots
    exact ⟨p, by omega, hp, hp2, hf, hs, hlo⟩
  · intro B
    obtain ⟨p, ⟨hp, hroots⟩, hBp⟩ := h.exists_gt (max B 2)
    have hp2 : 2 < p := by omega
    obtain ⟨hf, hs, hlo, hhi⟩ := (mutual_iff_gap_tests hp hp2).mp hroots
    refine ⟨p - 1, by omega, ?_⟩
    intro u hu _ _ _ _ _ hmin
    have hup := hmin p (by omega) hp hp2 hf hs hlo
    have he : u = p := by omega
    subst u
    exact hhi

end OMA.R_oeis_a243755_R1
