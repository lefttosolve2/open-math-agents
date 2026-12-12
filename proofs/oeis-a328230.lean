import OMAStatements.S_oeis_a328230

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
/-!
This shortens the proof for Gerasimov's conjecture. Related proofs by @npnelson and @artnoage
https://github.com/lefttosolve2/open-math-agents/pull/51219
https://github.com/lefttosolve2/open-math-agents/pull/43134
https://github.com/lefttosolve2/open-math-agents/pull/42830
Further predecessor by @eltociear
https://github.com/lefttosolve2/open-math-agents/pull/104422
The geometric-sum argument adapts work by @sebastianbachmaier
https://github.com/lefttosolve2/open-math-agents/blob/a9f5413c23e85b434e880f237d5d7141d302729b/proofs/Erdos977.erdos_977.variants.schinzel.lean .

Evaluate Φ_{2d} at k², where d is odd. Euler's theorem implies |Φ_{2d}(k²)| > 2d.
A prime dividing 2d can occur at most once, by Frobenius and a geometric sum.
Thus k has order 4d modulo some prime, uniformly even when d = 1 or k = 2.
-/

open Polynomial

private lemma no_square {k n q : ℕ} (hk : 1 < k) (hn : 0 < n) (hq : q.Prime) (hd : q ∣ n) :
    ¬ q * q ∣ (eval (↑(k^2 : ℕ)) (cyclotomic n ℤ)).natAbs := by
  intro h
  let a : ℤ := ↑(k^2 : ℕ)
  let C := eval a (cyclotomic n ℤ)
  have hc : (q : ℤ)^2 ∣ C := by rw [sq, ← Nat.cast_mul]; exact Int.natCast_dvd.mpr h
  obtain ⟨s, hs⟩ := hd
  rw [mul_comm] at hs
  have hs0 := Nat.pos_of_mul_pos_right (hs ▸ hn : 0 < s * q)
  have ht : s ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨q, hs⟩, hs.symm ▸ lt_mul_right hs0 hq.one_lt⟩
  have hd : (a^s - 1) * C ∣ (a^s)^q - 1 := by
    rw [← pow_mul, ← hs]
    simpa [C] using eval_dvd (x := a)
      (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ ht)
  have ha : 1 < a := by simpa [a] using hk
  have hg := hd
  rw [← mul_geom_sum (a^s), mul_dvd_mul_iff_left (sub_ne_zero.mpr
    (one_lt_pow₀ ha hs0.ne').ne')] at hg
  have H := hc.trans hg
  by_cases h2 : q = 2
  · subst q
    simp [Finset.sum_range_succ, a] at H
    have hu : 4 ∣ 1 + (k^s)^2 := by rw [Nat.pow_right_comm]; exact_mod_cast H
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod] at hu
    have := Nat.mod_lt (k^s) (by decide : 0 < 4)
    interval_cases k^s % 4 <;> contradiction
  have := Fact.mk hq
  -- In characteristic q, x^q = 1 gives x = 1 for x = a^s.
  have hf : (q : ℤ) ∣ a^s - 1 := by
    have hqC := (dvd_pow_self _ two_ne_zero).trans hc
    have hw := (hqC.trans (dvd_mul_left C (a^s - 1))).trans hd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hw ⊢
    push_cast at hw ⊢
    rwa [ZMod.pow_card] at hw
  have hq' : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr hq
  have he := emultiplicity_geom_sum₂_eq_one hq' (hq.odd_of_ne_two h2) hf
    (fun h => hq'.not_dvd_one (by simpa using dvd_sub h hf))
  apply ((emultiplicity_eq_coe (n := 1)).mp he).2
  simpa using H

private lemma next_prime {k d : ℕ} (hk : 1 < k) (hd : Odd d) :
    ∃ q : ℕ, q.Prime ∧ 2 * (2 * d) ∣ q - 1 ∧ q ∣ k^(2 * d) + 1 := by
  let n := 2 * d
  let N := (eval (↑(k^2 : ℕ)) (cyclotomic n ℤ)).natAbs
  have hd0 := hd.pos
  have hn : 1 < n := by omega
  have big : n < N := by
    have h := Nat.coprime_two_left.mpr hd
    -- d divides 2^φ(d) − 1, so 2d < 3^φ(d).
    have h1 := Nat.le_of_dvd (Nat.sub_pos_of_lt
      (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (Nat.totient_pos.mpr hd0).ne'))
      (Nat.ModEq.pow_totient h).symm.dvd'
    have growth (u : ℕ) : 2 * 2^u ≤ 3^u + 1 := by
      induction u with
      | zero => simp
      | succ u ih =>
        rw [pow_succ, pow_succ]
        have : 0 < 3^u := by positivity
        omega
    refine lt_of_le_of_lt ?_
      (sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn (show k^2 ≠ 1 by nlinarith))
    unfold n
    rw [Nat.totient_mul h, Nat.totient_two, one_mul]
    exact (show 2 * d ≤ 3^d.totient by have := growth d.totient; omega).trans
      (Nat.pow_le_pow_left (Nat.le_sub_of_add_le (by nlinarith)) _)
  -- If every prime factor also divided n, the whole squarefree N would divide n.
  obtain ⟨q, hq, hqN, hqn⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ ¬ q ∣ n := by
    by_contra! h
    have hs : Squarefree N := Nat.squarefree_iff_prime_squarefree.mpr
      fun p hp hh => no_square hk hn.pos hp (h p hp (dvd_of_mul_right_dvd hh)) hh
    apply (not_le_of_gt big) ∘ Nat.le_of_dvd hn.pos
    rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff hn.pos.ne']
    intro p hp
    obtain ⟨hp, hdp, _⟩ := Nat.mem_primeFactors.mp hp
    exact hp.mem_primeFactors (h p hp hdp) hn.pos.ne'
  have := Fact.mk hq
  have : NeZero (n : ZMod q) := ⟨by rwa [ne_eq, ZMod.natCast_eq_zero_iff]⟩
  have hr : IsPrimitiveRoot ((k : ZMod q)^2) n := by
    apply isRoot_cyclotomic_iff.mp
    have he := cyclotomic.eval_apply (↑(k^2 : ℕ) : ℤ) n (Int.castRingHom (ZMod q))
    simp [eq_intCast] at he
    rw [IsRoot.def, he, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.mpr hqN
  refine ⟨q, hq, ?_, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  · have h2 : 2 ∣ orderOf (k : ZMod q) :=
      (show 2 ∣ n from ⟨d, rfl⟩).trans (hr.eq_orderOf ▸ orderOf_pow_dvd 2)
    change 2 * n ∣ q - 1
    rw [hr.eq_orderOf, orderOf_pow_of_dvd (by decide) h2, Nat.mul_div_cancel' h2]
    exact ZMod.orderOf_dvd_card_sub_one (fun hk0 =>
      hr.ne_zero hn.pos.ne' (by simp [hk0]))
  · have hu : IsPrimitiveRoot (((k : ZMod q)^2)^d) 2 := hr.pow hn.pos (mul_comm 2 d)
    push_cast
    rw [pow_mul, hu.eq_neg_one_of_two_right, neg_add_cancel]

-- Given a solution m ≡ 1 mod 4, append a prime modulo which k has order 2(m + 1).
-- The new exponent is an odd multiple of the old one.
theorem OMA.solution : type_of% @OMA.S_oeis_a328230.main := by
  intro k hk
  replace hk : 1 < k := by omega
  suffices {m : ℕ | m % 4 = 1 ∧ m ∣ k^(m + 1) + 1}.Infinite from
    this.mono (by rintro m ⟨hm, hd⟩; exact ⟨by omega, hd⟩)
  apply Set.infinite_of_forall_exists_gt
  intro r
  induction r with
  | zero => exact ⟨1, ⟨rfl, one_dvd _⟩, by decide⟩
  | succ r ih =>
    obtain ⟨m, ⟨ht, hd⟩, hm⟩ := ih
    obtain ⟨q, hq, hdiv, he⟩ := next_prime hk (show Odd ((m + 1) / 2) from ⟨m / 4, by omega⟩)
    rw [show 2 * ((m + 1) / 2) = m + 1 by omega] at hdiv he
    have hp := hq.one_lt
    have hl := Nat.le_of_dvd (by omega : 0 < q - 1) hdiv
    have hn : ¬ q ∣ m := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hc := (hq.coprime_iff_not_dvd.mpr hn).symm
    have h4 : 4 ∣ q - 1 := dvd_trans (by omega) hdiv
    obtain ⟨v, hv⟩ := hdiv
    have hf : k^(m + 1) + 1 ∣ k^(m * q + 1) + 1 := by
      rw [show m * q + 1 = (m + 1) * (2 * (m * v) + 1) by
            rw [show q = 2 * (m + 1) * v + 1 by omega]; ring, pow_mul]
      have ho : Odd (2 * (m * v) + 1) := ⟨_, rfl⟩
      simpa using ho.nat_add_dvd_pow_add_pow (k^(m + 1)) 1
    exact ⟨m * q, ⟨by rw [Nat.mul_mod, ht, show q % 4 = 1 by omega],
      hc.mul_dvd_of_dvd_of_dvd (hd.trans hf) (he.trans hf)⟩,
      Nat.lt_of_le_of_lt hm (lt_mul_right (by omega) hp)⟩
