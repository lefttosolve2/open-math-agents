import OMAStatements.S_oeis_a242207

-- Reduction oeis-a242207.R1 of A242207.
-- Credit: @Dugongue
-- The Domb Lucas property is part of the literature on Apéry-like sequences.

namespace OMA.R_oeis_a242207_R1

open OMA.S_oeis_a242207 (domb)

private theorem choose_digits (p n k : ℕ) [Fact p.Prime] :
    (n.choose k : ZMod p) = ((n % p).choose (k % p) : ZMod p) *
      ((n / p).choose (k / p) : ZMod p) := by
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

private theorem digits (p a b : ℕ) (hp : 0 < p) (ha : a < p) :
    (a + p * b) % p = a ∧ (a + p * b) / p = b := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt ha, zero_add]
  exact ⟨rfl, rfl⟩

private theorem central_digits (p a b : ℕ) [Fact p.Prime] (ha : a < p) :
    ((2 * (a + p * b)).choose (a + p * b) : ZMod p) =
      ((2 * a).choose a : ZMod p) * ((2 * b).choose b : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨hm, hd⟩ := digits p a b hp ha
  conv_lhs => rw [choose_digits p, hm, hd]
  rw [show 2 * (a + p * b) = 2 * a + p * (2 * b) by ring,
    Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp]
  by_cases hb : 2 * a < p
  · rw [Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb, zero_add]
  · have he : 2 * a = (2 * a - p) + p * 1 := by omega
    have he' : (2 * a) % p = 2 * a - p := by
      conv_lhs => rw [he]
      exact (digits p (2 * a - p) 1 hp (by omega)).1
    have hz : (2 * a - p).choose a = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [he', hz]
    have hza : ((2 * a).choose a : ZMod p) = 0 := by
      rw [choose_digits p, he', Nat.mod_eq_of_lt ha, hz, Nat.cast_zero, zero_mul]
    rw [hza]
    simp

/-- A single base-`p` digit factors the Domb number modulo `p`. -/
theorem domb_lucas (p n : ℕ) (hpp : p.Prime) :
    domb n ≡ domb (n % p) * domb (n / p) [MOD p] := by
  let _ : Fact p.Prime := ⟨hpp⟩
  have hp := hpp.pos
  let A := n % p
  let B := n / p
  have hA : A < p := Nat.mod_lt _ hp
  have hn : n = A + p * B := (Nat.mod_add_div n p).symm
  let term (m k : ℕ) : ZMod p :=
    (m.choose k : ZMod p) ^ 2 * ((2 * k).choose k : ZMod p) *
      ((2 * (m - k)).choose (m - k) : ZMod p)
  have hdomb (m : ℕ) : (domb m : ZMod p) = ∑ k ∈ Finset.range (m + 1), term m k := by
    simp only [domb, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, term]
  let rect := Finset.range (A + 1) ×ˢ Finset.range (B + 1)
  let encode (x : ℕ × ℕ) := x.1 + p * x.2
  have hbds {x : ℕ × ℕ} (hx : x ∈ rect) : x.1 ≤ A ∧ x.2 ≤ B := by
    simpa [rect, Nat.lt_succ_iff] using hx
  have henc {x : ℕ × ℕ} (hx : x ∈ rect) : (encode x) % p = x.1 ∧ (encode x) / p = x.2 :=
    digits p x.1 x.2 hp ((hbds hx).1.trans_lt hA)
  have hrange : rect.image encode ⊆ Finset.range (n + 1) := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hxa, hxb⟩ := hbds hx
    apply Finset.mem_range.mpr
    have hmul := Nat.mul_le_mul_left p hxb
    dsimp [encode]
    omega
  have hsub (k : ℕ) (hk : k ∈ Finset.range (n + 1)) (hk' : k ∉ rect.image encode) : term n k = 0 := by
    have hkB : k / p ≤ B := Nat.div_le_div_right (by simpa [Nat.lt_succ_iff] using hk)
    have hkA : A < k % p := by
      by_contra! hle
      apply hk'
      refine Finset.mem_image.mpr ⟨(k % p, k / p), ?_, Nat.mod_add_div k p⟩
      simp [rect, hle, hkB]
    have hz : (n.choose k : ZMod p) = 0 := by
      rw [choose_digits p, Nat.choose_eq_zero_of_lt hkA, Nat.cast_zero, zero_mul]
    simp [term, hz]
  have hinj : Set.InjOn encode ↑rect := by
    intro x hx y hy he
    have hx' := henc hx
    have hy' := henc hy
    exact Prod.ext (hx'.1.symm.trans (he ▸ hy'.1)) (hx'.2.symm.trans (he ▸ hy'.2))
  have hterm (x : ℕ × ℕ) (hx : x ∈ rect) : term n (encode x) = term A x.1 * term B x.2 := by
    obtain ⟨hxa, hxb⟩ := hbds hx
    obtain ⟨hxm, hxd⟩ := henc hx
    have hchoose : (n.choose (encode x) : ZMod p) = (A.choose x.1 : ZMod p) * (B.choose x.2 : ZMod p) := by
      rw [choose_digits p, hxm, hxd]
    have hdiff : n - encode x = (A - x.1) + p * (B - x.2) := by
      rw [Nat.mul_sub_left_distrib, hn]
      have hmul := Nat.mul_le_mul_left p hxb
      dsimp [encode]
      omega
    have ha : A - x.1 < p := (Nat.sub_le ..).trans_lt hA
    simp only [term]
    rw [hchoose, hdiff, central_digits p _ _ ((hbds hx).1.trans_lt hA), central_digits p _ _ ha]
    ring
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, hdomb n, hdomb A, hdomb B, ← Finset.sum_subset hrange hsub, Finset.sum_image hinj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_product, Finset.sum_mul_sum]

/-- If a prime divides a positive Domb term, it divides one at a positive index below that prime. -/
theorem first_divisor_below_prime {p n : ℕ} (hpp : p.Prime) (hn : 0 < n) (hd : p ∣ domb n) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ k ≤ n ∧ p ∣ domb k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < p
    · exact ⟨n, hn, hs, le_rfl, hd⟩
    have hd' : p ∣ domb (n % p) * domb (n / p) := by
      have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (domb_lucas p n hpp)
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd] at h
      exact (ZMod.natCast_eq_zero_iff _ _).mp h.symm
    rcases hpp.dvd_mul.mp hd' with hmod | hdiv
    · have hpos : 0 < n % p := by
        by_contra! hz
        have he : n % p = 0 := by omega
        rw [he, show domb 0 = 1 by decide] at hmod
        exact hpp.not_dvd_one hmod
      exact ⟨_, hpos, Nat.mod_lt _ hpp.pos, Nat.mod_le .., hmod⟩
    · have hpos : 0 < n / p := Nat.div_pos (le_of_not_gt hs) hpp.pos
      have hlt : n / p < n := Nat.div_lt_self hn hpp.one_lt
      obtain ⟨k, hk, hkp, hkn, hkd⟩ := ih _ hlt hpos hdiv
      exact ⟨k, hk, hkp, hkn.trans hlt.le, hkd⟩

/-- A primitive prime divisor is larger than its first Domb index. -/
theorem index_lt_primitive {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ domb n)
    (hnew : ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ domb k) : n < p := by
  obtain ⟨k, hk, hkp, _, hkd⟩ := first_divisor_below_prime hp hn hd
  exact (le_of_not_gt fun hlt => hnew k hk hlt hkd).trans_lt hkp

private theorem small_cases {n : ℕ} (hn : 0 < n) (hb : n ≤ 6) :
    ((∃ p : ℕ, p.Prime ∧ p ∣ domb n ∧ ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ domb k) ↔ n ≠ 3) := by
  have h1 : domb 1 = 4 := by decide
  have h2 : domb 2 = 28 := by decide
  have h3 : domb 3 = 256 := by decide
  have h4 : domb 4 = 2716 := by decide
  have h5 : domb 5 = 31504 := by decide
  have h6 : domb 6 = 387136 := by decide
  interval_cases n
  · refine ⟨fun _ => by decide, fun _ => ?_⟩
    exact ⟨2, by decide, by rw [h1]; decide, fun k hk hlt => by omega⟩
  · refine ⟨fun _ => by decide, fun _ => ?_⟩
    exact ⟨7, by decide, by rw [h2]; decide, fun k hk hlt => by interval_cases k; rw [h1]; decide⟩
  · simp only [ne_eq, not_true_eq_false, iff_false]
    rintro ⟨p, hp, hd, hprev⟩
    rw [h3, show (256 : ℕ) = 2 ^ 8 by decide] at hd
    have he := (Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one
    subst p
    exact hprev 1 (by decide) (by decide) (by rw [h1]; decide)
  · refine ⟨fun _ => by decide, fun _ => ?_⟩
    refine ⟨97, by decide, by rw [h4]; decide, fun k hk hlt => ?_⟩
    interval_cases k <;> simp [h1, h2, h3]
  · refine ⟨fun _ => by decide, fun _ => ?_⟩
    refine ⟨11, by decide, by rw [h5]; decide, fun k hk hlt => ?_⟩
    interval_cases k <;> simp [h1, h2, h3, h4]
  · refine ⟨fun _ => by decide, fun _ => ?_⟩
    refine ⟨23, by decide, by rw [h6]; decide, fun k hk hlt => ?_⟩
    interval_cases k <;> simp [h1, h2, h3, h4, h5]

/-- A prime is absent from all earlier positive indices exactly when it misses their product. -/
theorem not_dvd_earlier_product {p n : ℕ} (hp : p.Prime) :
    (¬ p ∣ ∏ k ∈ Finset.Ico 1 n, domb k) ↔ ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ domb k := by
  rw [hp.prime.dvd_finsetProd_iff domb, not_exists]
  simp only [Finset.mem_Ico, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, not_and, and_imp]

/-- Primitive prime divisors above the index for the remaining even Domb terms. -/
def H1 : Prop := ∀ n : ℕ, 6 < n → Even n →
  ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ domb n ∧ ¬ p ∣ ∏ k ∈ Finset.Ico 1 n, domb k

/-- Primitive prime divisors above the index for the remaining odd Domb terms. -/
def H2 : Prop := ∀ n : ℕ, 6 < n → Odd n →
  ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ domb n ∧ ¬ p ∣ ∏ k ∈ Finset.Ico 1 n, domb k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242207.main := by
  intro h₁ h₂ n hn
  by_cases hb : n ≤ 6
  · exact small_cases hn hb
  constructor
  · intro _
    omega
  · intro _
    have hex := (Nat.even_or_odd n).elim (h₁ n (by omega)) (h₂ n (by omega))
    obtain ⟨p, hp, _, hd, hnew⟩ := hex
    exact ⟨p, hp, hd, (not_dvd_earlier_product hp).mp hnew⟩

/-- The exact conjecture implies both large-index conditions. -/
theorem conditions_of_target (h : type_of% @OMA.S_oeis_a242207.main) : H1 ∧ H2 := by
  have he (n : ℕ) (hn : 6 < n) :
      ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ domb n ∧ ¬ p ∣ ∏ k ∈ Finset.Ico 1 n, domb k := by
    obtain ⟨p, hp, hd, hnew⟩ := (h n (by omega)).mpr (by omega)
    exact ⟨p, hp, index_lt_primitive (by omega) hp hd hnew, hd, (not_dvd_earlier_product hp).mpr hnew⟩
  exact ⟨fun n hn _ => he n hn, fun n hn _ => he n hn⟩

end OMA.R_oeis_a242207_R1
