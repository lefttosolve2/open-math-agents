import OMAStatements.S_oeis_a302920

/-!
Reduce the choice of x and y to a parity test on the prime factors of
p² - 3·2^z. The remaining question is the existence of a suitable exponent.
-/
namespace OMA.R_oeis_a302920_R1

/-- A small nonzero multiple from a collision modulo a split prime. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → (q % 8 = 1 ∨ q % 8 = 3) →
    ∃ a b : ℤ, 0 < a ^ 2 + 2 * b ^ 2 ∧ a ^ 2 + 2 * b ^ 2 < 3 * q ∧
      (q : ℤ) ∣ a ^ 2 + 2 * b ^ 2

/-- Descend from a multiple below 3n to n itself. -/
def H2 : Prop :=
  ∀ (n : ℕ) (a b : ℤ), 0 < n → 0 < a ^ 2 + 2 * b ^ 2 →
    a ^ 2 + 2 * b ^ 2 < 3 * n → (n : ℤ) ∣ a ^ 2 + 2 * b ^ 2 →
    ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = n

/-- Representations compose under multiplication. -/
def H3 : Prop :=
  ∀ m n : ℕ, (∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = m) →
    (∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = n) →
    ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (↑(m * n : ℕ) : ℤ)

/-- The open step only involves prime multiplicities in one difference. -/
def H4 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ z : ℕ, 3 * 2 ^ z < p ^ 2 ∧
    ∀ q : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) →
      Even ((p ^ 2 - 3 * 2 ^ z).factorization q)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a302920.main := by
  intro small descend compose chooseZ p hp
  obtain ⟨z, hz, parity⟩ := chooseZ p hp
  let n := p ^ 2 - 3 * 2 ^ z
  have hn : n ≠ 0 := Nat.sub_ne_zero_of_lt hz
  let R : ℕ → Prop := fun m => ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = m
  have unit : R 1 := ⟨1, 0, by norm_num⟩
  have powers (q : ℕ) (hq : R q) (e : ℕ) : R (q ^ e) := by
    induction e with
    | zero => simpa using unit
    | succ e ih => rw [pow_succ]; exact compose _ _ ih hq
  have rep : R n := by
    rw [Nat.prod_primeFactors_pow_factorization hn]
    apply Finset.prod_induction _ R compose unit
    intro q hq
    have prime := Nat.prime_of_mem_primeFactors hq
    by_cases he : q = 2
    · subst q
      exact powers 2 ⟨0, 1, by norm_num⟩ _
    by_cases hs : q % 8 = 1 ∨ q % 8 = 3
    · obtain ⟨a, b, hpos, hlt, hd⟩ := small q prime hs
      exact powers q (descend q a b prime.pos hpos hlt hd) _
    have odd := prime.mod_two_eq_one_iff_ne_two.mpr he
    have evenExp : Even (n.factorization q) := parity q prime (by omega)
    obtain ⟨t, ht⟩ := evenExp
    rw [ht, pow_add]
    exact ⟨(q ^ t : ℕ), 0, by push_cast; ring⟩
  obtain ⟨x, y, hxy⟩ := rep
  have hnat : x.natAbs ^ 2 + 2 * y.natAbs ^ 2 = n := by
    apply Int.ofNat_inj.mp
    push_cast
    simpa only [Int.natCast_natAbs, sq_abs] using hxy
  exact ⟨x.natAbs, y.natAbs, z, by rw [hnat]; exact Nat.sub_add_cancel hz.le⟩

end OMA.R_oeis_a302920_R1
