import OMAStatements.S_oeis_a137248

-- Reduction oeis-a137248.R1 of A137248: The smallest prime with digit sum n and maximum digit product (or 0 if no such prime exists).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a137248_R1

open OMA.S_oeis_a137248

/-- Exchange lemma (combinatorial, no primes involved): a digit list containing a digit outside
`{2, 3, 4}` has a smaller product than any `{2, 3, 4}`-list with the same sum and at most five
"2-units" (`#2 + 2 * #4 ≤ 5`). With `T n` the largest digit product for digit sum `n`, a list with
a digit `0, 1, 5, 6, 7, 8` or `9` has product at most `5/6 * T n` (`20/27 * T n` when `3 ∣ n`), while
such a `{2, 3, 4}`-list has product `T n` or `8/9 * T n`. Checked by brute force for all sums `≤ 45`. -/
def H1 : Prop :=
  ∀ q r : List ℕ, (∀ d ∈ q, d < 10) → (∃ d ∈ q, d ≠ 2 ∧ d ≠ 3 ∧ d ≠ 4) →
    (∀ d ∈ r, d = 2 ∨ d = 3 ∨ d = 4) → r.count 2 + 2 * r.count 4 ≤ 5 →
    q.sum = r.sum → q.prod < r.prod

/-- Restricted-digit primes (the open core): for `n > 4` with `3 ∤ n` some prime has all its digits
in `{2, 3, 4}`, digit sum `n`, and `#2 + 2 * #4 ≤ 5`, i.e. it lies in one of the top two
digit-product tiers (all `3`s except one `2`, one `4` or two `2`s, or three more 2-units).
Checked for every `n ≤ 600` with probable-prime tests; the top tier alone has no prime for 32 of
these `n` (first `n = 38, 46, 65, 94, 107`), so the second tier is needed. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → ¬ 3 ∣ n → ∃ p : ℕ, p.Prime ∧ dsum p = n ∧
    (∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 4) ∧
    (Nat.digits 10 p).count 2 + 2 * (Nat.digits 10 p).count 4 ≤ 5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a137248.main := by
  intro h1 h2 n hn ha
  -- digit products are bounded by `2 ^ digit sum`, since `d ≤ 2 ^ d`
  have hprod_le : ∀ L : List ℕ, L.prod ≤ 2 ^ L.sum := by
    intro L
    induction L with
    | nil => simp
    | cons x L ih =>
      rw [List.prod_cons, List.sum_cons, pow_add]
      exact Nat.mul_le_mul (Nat.lt_two_pow_self).le ih
  by_cases h3 : 3 ∣ n
  · -- every number with digit sum `n` is divisible by `3`, so no prime qualifies and `a n = 0`
    exfalso
    have hempty : {p : ℕ | p.Prime ∧ dsum p = n ∧ dprod p = maxProd n} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hp, hs, -⟩
      have h3p : 3 ∣ p := (Nat.three_dvd_iff p).mpr (by unfold dsum at hs; rw [hs]; exact h3)
      have h3eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
      subst h3eq
      have hd3 : dsum 3 = 3 := by norm_num [dsum]
      omega
    have ha0 : a n = 0 := by
      unfold a
      rw [hempty, Nat.sInf_empty]
    omega
  · obtain ⟨p, hp, hps, hpd, hpj⟩ := h2 n hn h3
    set V : Set ℕ := {v : ℕ | ∃ p : ℕ, p.Prime ∧ dsum p = n ∧ dprod p = v} with hV
    have hVne : V.Nonempty := ⟨dprod p, p, hp, hps, rfl⟩
    have hVbdd : BddAbove V := by
      refine ⟨2 ^ n, ?_⟩
      rintro v ⟨q, -, hqs, rfl⟩
      unfold dprod
      unfold dsum at hqs
      rw [← hqs]
      exact hprod_le _
    have hmaxdef : maxProd n = sSup V := rfl
    obtain ⟨p0, hp0, hp0s, hp0d⟩ : sSup V ∈ V := Nat.sSup_mem hVne hVbdd
    have hSne : {q : ℕ | q.Prime ∧ dsum q = n ∧ dprod q = maxProd n}.Nonempty :=
      ⟨p0, hp0, hp0s, by rw [hmaxdef]; exact hp0d⟩
    -- `a n` is itself a prime with digit sum `n` and digit product `maxProd n`
    obtain ⟨-, has, had⟩ : (a n).Prime ∧ dsum (a n) = n ∧ dprod (a n) = maxProd n :=
      Nat.sInf_mem hSne
    have hle : dprod p ≤ maxProd n := by
      rw [hmaxdef]
      exact le_csSup hVbdd ⟨p, hp, hps, rfl⟩
    intro d hd
    by_contra hbad
    have hbad' : d ≠ 2 ∧ d ≠ 3 ∧ d ≠ 4 := by omega
    have hsum : (Nat.digits 10 (a n)).sum = (Nat.digits 10 p).sum := by
      unfold dsum at has hps
      rw [has, hps]
    have hlt := h1 (Nat.digits 10 (a n)) (Nat.digits 10 p)
      (fun x hx => Nat.digits_lt_base (by norm_num) hx) ⟨d, hd, hbad'⟩ hpd hpj hsum
    unfold dprod at had hle
    omega

end OMA.R_oeis_a137248_R1
