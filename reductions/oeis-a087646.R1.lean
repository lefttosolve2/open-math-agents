import OMAStatements.S_oeis_a087646

-- Reduction oeis-a087646.R1 of A087646.
-- Credit: Sudharsan Rajendiran

namespace OMA.R_oeis_a087646_R1

open OMA.S_oeis_a087646 (IsPerfectPower HasRun)

/-- Every positive perfect power has a representation with a prime exponent. -/
theorem prime_exponent {m : ℕ} (h : IsPerfectPower m) :
    ∃ a p : ℕ, 1 ≤ a ∧ p.Prime ∧ m = a ^ p := by
  obtain ⟨a, e, ha, he, rfl⟩ := h
  obtain ⟨p, hp, hpe⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
  obtain ⟨k, rfl⟩ := hpe
  exact ⟨a ^ k, p, Nat.one_le_pow k a ha, hp, by rw [Nat.mul_comm p k, pow_mul]⟩

/-- For equal exponents, a positive difference of powers has square at least the smaller power. -/
theorem equal_exponent_gap {a b e d : ℕ} (he : 2 ≤ e) (hd : 0 < d)
    (hab : a ^ e + d = b ^ e) : a ^ e ≤ d ^ 2 := by
  by_cases ha : a = 0
  · simp [ha, Nat.ne_of_gt (show 0 < e by omega)]
  have hab' : a < b := by
    by_contra! h
    have := Nat.pow_le_pow_left h e
    omega
  have ha1 : a ^ e + a ^ (e - 1) ≤ b ^ e := by
    calc
      a ^ e + a ^ (e - 1) = (a + 1) * a ^ (e - 1) := by
        rw [show e = (e - 1) + 1 by omega, pow_succ]
        rw [show (e - 1 + 1 - 1) = e - 1 by omega]
        ring
      _ ≤ b * b ^ (e - 1) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hab'.le _)
      _ = b ^ e := by rw [← pow_succ', show e - 1 + 1 = e by omega]
  have hpow : a ^ (e - 1) ≤ d := by omega
  have hal : 1 ≤ a := by omega
  calc
    a ^ e ≤ a ^ ((e - 1) + (e - 1)) := Nat.pow_le_pow_right hal (by omega)
    _ = (a ^ (e - 1)) ^ 2 := by rw [pow_add, pow_two]
    _ ≤ d ^ 2 := Nat.pow_le_pow_left hpow _

/-- The nine excluded lengths have no run with left endpoint at most 2116. -/
theorem bounded_no_run : ∀ n ∈ ({5, 13, 21, 28, 30, 33, 41, 43, 45} : Finset ℕ),
    ∀ m ≤ 2116, IsPerfectPower m → IsPerfectPower (m + n + 1) →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ IsPerfectPower (m + j) := by
  let powers : List ℕ := (List.range 47).flatMap fun a =>
    (List.range 12).filterMap fun e =>
      if 1 ≤ a ∧ 2 ≤ e ∧ a ^ e ≤ 2162 then some (a ^ e) else none
  let lengths : List ℕ := [5, 13, 21, 28, 30, 33, 41, 43, 45]
  have hpowers (v : ℕ) (hv : v ≤ 2162) : IsPerfectPower v ↔ v ∈ powers := by
    constructor
    · rintro ⟨a, e, ha, he, rfl⟩
      have ha47 : a < 47 := by
        by_contra! h
        have hs := (Nat.pow_le_pow_left h 2).trans (Nat.pow_le_pow_right ha he)
        omega
      rcases eq_or_lt_of_le ha with rfl | ha2
      · simp only [one_pow]
        apply List.mem_flatMap.mpr
        refine ⟨1, by decide, List.mem_filterMap.mpr ⟨2, by decide, by decide⟩⟩
      · have he12 : e < 12 := by
          by_contra! h
          have hs := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
            (Nat.pow_le_pow_left (show 2 ≤ a by omega) e)
          omega
        exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha47,
          List.mem_filterMap.mpr ⟨e, List.mem_range.mpr he12, by simp [ha, he, hv]⟩⟩
    · intro h
      obtain ⟨a, _, hm⟩ := List.mem_flatMap.mp h
      obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hm
      split at he
      · rename_i h
        exact ⟨a, e, h.1, h.2.1, (Option.some.inj he).symm⟩
      · contradiction
  have hcert : ∀ m ∈ powers, ∀ n ∈ lengths,
      m ≤ 2116 → m + n + 1 ∈ powers →
        ∃ j ∈ List.range (n + 1), 1 ≤ j ∧ m + j ∈ powers := by
    decide
  intro n hn m hm hleft hright
  have hnList : n ∈ lengths := by simpa [lengths] using hn
  have hn45 : n ≤ 45 := by
    simp only [lengths, List.mem_cons, List.not_mem_nil, or_false] at hnList
    omega
  obtain ⟨j, hj, hj1, hjp⟩ := hcert m ((hpowers m (by omega)).mp hleft) n hnList hm
    ((hpowers (m + n + 1) (by omega)).mp hright)
  have hjn : j ≤ n := by have := List.mem_range.mp hj; omega
  exact ⟨j, hj1, hjn, (hpowers (m + j) (by omega)).mpr hjp⟩

/-- A square and a power of odd prime exponent with one of the listed gaps have a perfect power between them. -/
def H1 : Prop := ∀ n ∈ ({5, 13, 21, 28, 30, 33, 41, 43, 45} : Finset ℕ),
  ∀ a b p q : ℕ, 1 ≤ a → 1 ≤ b → p.Prime → q.Prime → p ≠ q → (p = 2 ∨ q = 2) →
    2116 < a ^ p → a ^ p + n + 1 = b ^ q →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ IsPerfectPower (a ^ p + j)

/-- Two powers of distinct odd prime exponents with one of the listed gaps have a perfect power between them. -/
def H2 : Prop := ∀ n ∈ ({5, 13, 21, 28, 30, 33, 41, 43, 45} : Finset ℕ),
  ∀ a b p q : ℕ, 1 ≤ a → 1 ≤ b → p.Prime → q.Prime → p ≠ q → 2 < p → 2 < q →
    2116 < a ^ p → a ^ p + n + 1 = b ^ q →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ IsPerfectPower (a ^ p + j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087646.main := by
  intro h₁ h₂ n hn hrun
  obtain ⟨m, hm, hu, hbetween⟩ := hrun
  by_cases hsmall : m ≤ 2116
  · obtain ⟨j, hj1, hjn, hj⟩ := bounded_no_run n hn m hsmall hm hu
    exact hbetween j hj1 hjn hj
  have hn45 : n ≤ 45 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  obtain ⟨a, p, ha, hp, rfl⟩ := prime_exponent hm
  obtain ⟨b, q, hb, hq, heq⟩ := prime_exponent hu
  have hpq : p ≠ q := by
    intro he
    subst q
    have hs := equal_exponent_gap hp.two_le (show 0 < n + 1 by omega)
      (show a ^ p + (n + 1) = b ^ p by simpa [← Nat.add_assoc] using heq)
    have hs' := Nat.pow_le_pow_left (show n + 1 ≤ 46 by omega) 2
    omega
  have hj : ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ IsPerfectPower (a ^ p + j) := by
    by_cases ht : p = 2 ∨ q = 2
    · exact h₁ n hn a b p q ha hb hp hq hpq ht (by omega) heq
    · push Not at ht
      exact h₂ n hn a b p q ha hb hp hq hpq (by have := hp.two_le; omega)
        (by have := hq.two_le; omega) (by omega) heq
  obtain ⟨j, hj1, hjn, hpow⟩ := hj
  exact hbetween j hj1 hjn hpow

/-- The original conjecture implies both reduced obligations. -/
theorem conditions_of_target (h : type_of% @OMA.S_oeis_a087646.main) : H1 ∧ H2 := by
  have hgap (n : ℕ) (hn : n ∈ ({5, 13, 21, 28, 30, 33, 41, 43, 45} : Finset ℕ))
      (a b p q : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : p.Prime) (hq : q.Prime)
      (he : a ^ p + n + 1 = b ^ q) : ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ IsPerfectPower (a ^ p + j) := by
    by_contra hnone
    apply h n hn
    exact ⟨a ^ p, ⟨a, p, ha, hp.two_le, rfl⟩, ⟨b, q, hb, hq.two_le, he⟩,
      fun j hj1 hjn hj => hnone ⟨j, hj1, hjn, hj⟩⟩
  exact ⟨fun n hn a b p q ha hb hp hq _ _ _ he => hgap n hn a b p q ha hb hp hq he,
    fun n hn a b p q ha hb hp hq _ _ _ _ he => hgap n hn a b p q ha hb hp hq he⟩

end OMA.R_oeis_a087646_R1
