import Research.PrimePolynomialLocalFactors

/-! # Exact sieve counts for the polynomial pair in OEIS A283450

Chinese remaindering makes the count multiplicative. Admissibility at a
prime power depends only on reduction modulo its base prime.
-/

namespace PrimePolynomialLocalFactors

/-- Residues at which both input and output are units modulo m. -/
def survivors (m n : ℕ) :=
  {x : ZMod m // IsUnit (x * ((n : ZMod m) * (x ^ n - 1) + 1))}

/-- The sieve count is multiplicative in coprime moduli. -/
theorem survivors_mul {r s : ℕ} (h : r.Coprime s) (n : ℕ) :
    Nat.card (survivors (r * s) n) = Nat.card (survivors r n) * Nat.card (survivors s n) := by
  let e := ZMod.chineseRemainder h
  suffices he : survivors (r*s) n ≃ survivors r n × survivors s n by
    rw [Nat.card_congr he, Nat.card_prod]
  refine (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  rw [← MulEquiv.isUnit_map e]
  simp only [map_mul, map_add, map_sub, map_pow, map_natCast, map_one, Prod.isUnit_iff]
  rfl

/-- At a prime modulus the survivors are the units outside the explicitly counted
output roots. -/
theorem survivors_prime (p n : ℕ) [Fact p.Prime] :
    Nat.card (survivors p n) = (p-1) - Nat.card (excluded p n) := by
  classical
  let good := fun u : (ZMod p)ˣ => (n : ZMod p) * ((u : ZMod p)^n - 1) + 1 ≠ 0
  let e : survivors p n ≃ {u : (ZMod p)ˣ // good u} :=
    { toFun := fun x =>
        ⟨Units.mk0 x.1 (IsUnit.mul_iff.mp x.2).1.ne_zero, (IsUnit.mul_iff.mp x.2).2.ne_zero⟩
      invFun := fun u => ⟨u.1, u.1.isUnit.mul (isUnit_iff_ne_zero.mpr u.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => by ext; rfl }
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card, good, excluded, Fintype.card_subtype_compl,
    ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]

private def splitResidues (m t : ℕ) [NeZero m] [NeZero t] :
    ZMod (t * m) ≃ ZMod m × Fin t where
  toFun x := (x.val, ⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 x.val_lt⟩)
  invFun y := (y.1.val + m * y.2.val : ℕ)
  left_inv x := by simp only [ZMod.val_natCast, Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv y := by
    have hlt : y.1.val + m * y.2.val < t * m := by
      calc
        _ < m + m * y.2.val := Nat.add_lt_add_right y.1.val_lt _
        _ = (y.2.val + 1) * m := by ring
        _ ≤ t * m := Nat.mul_le_mul_right _ y.2.isLt
    apply Prod.ext
    · change ((((y.1.val + m * y.2.val : ℕ) : ZMod (t * m)).val : ℕ) : ZMod m) = y.1
      rw [ZMod.val_natCast_of_lt hlt]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    · apply Fin.ext
      change ((y.1.val + m * y.2.val : ℕ) : ZMod (t * m)).val / m = y.2.val
      rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_div_left _ _ (NeZero.pos m),
        Nat.div_eq_of_lt y.1.val_lt, Nat.zero_add]

/-- Every admissible class modulo p lifts to pᵏ admissible classes modulo pᵏ⁺¹. -/
theorem survivors_prime_pow (p k n : ℕ) [Fact p.Prime] :
    Nat.card (survivors (p ^ (k+1)) n) = Nat.card (survivors p n) * p ^ k := by
  have hp : p.Prime := Fact.out
  let f := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)
  have unit (z : ZMod (p ^ (k+1))) : IsUnit z ↔ IsUnit (f z) := by
    obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective z
    rw [map_natCast, ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime,
      Nat.coprime_pow_right_iff (Nat.succ_pos k)]
  let e : ZMod (p ^ (k+1)) ≃ ZMod p × Fin (p ^ k) :=
    (Equiv.cast (by rw [pow_succ])).trans (splitResidues p (p ^ k))
  have proj (x : ZMod (p ^ (k+1))) : (e x).1 = f x := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    rfl
  let good := fun x : ZMod p ↦ IsUnit (x * ((n : ZMod p) * (x^n - 1) + 1))
  have equiv : survivors (p ^ (k+1)) n ≃ survivors p n × Fin (p ^ k) := by
    refine (Equiv.subtypeEquiv e (p:=fun x => IsUnit (x * ((n : ZMod (p^(k+1))) * (x^n-1)+1)))
      (q:=fun xy => good xy.1) ?_).trans Equiv.prodSubtypeFstEquivSubtypeProd
    intro x
    rw [unit, proj]
    simp [good]
  rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_fin]

/-- The number of surviving classes at a prime, expressed in integer arithmetic. -/
def localCount (p n : ℕ) : ℕ :=
  let g := n.gcd (p - 1)
  let t := (p - 1) / g
  if p ∣ n ∨ p ∣ n - 1 then p - 1
  else if (n - 1) ^ t ≡ n ^ t [MOD p] then p - 1 - g else p - 1

theorem survivors_eq_localCount (p n : ℕ) [Fact p.Prime] :
    Nat.card (survivors p n) = localCount p n := by
  rw [survivors_prime, localCount]
  by_cases h0 : p ∣ n
  · have hz := (ZMod.natCast_eq_zero_iff n p).2 h0
    rw [if_pos (Or.inl h0), degenerate p n (Or.inl hz), Nat.sub_zero]
  have hn : 1 ≤ n := by
    by_contra! h
    have : n = 0 := by omega
    exact h0 (this ▸ dvd_zero p)
  have iff1 : p ∣ n - 1 ↔ (n : ZMod p) = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hn, Nat.cast_one, sub_eq_zero]
  by_cases h1 : p ∣ n - 1
  · rw [if_pos (Or.inr h1), degenerate p n (Or.inr (iff1.mp h1)), Nat.sub_zero]
  rw [if_neg (not_or.mpr ⟨h0,h1⟩), count p n ((ZMod.natCast_eq_zero_iff ..).not.mpr h0)
    (iff1.not.mp h1)]
  have test (t : ℕ) : (((n : ZMod p) - 1) / n) ^ t = 1 ↔
      (n - 1) ^ t ≡ n ^ t [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_sub hn, Nat.cast_one, div_pow, div_eq_one_iff_eq]
    exact pow_ne_zero _ ((ZMod.natCast_eq_zero_iff ..).not.mpr h0)
  simp only [test]
  split <;> simp

/-- Exact number of residue classes surviving the simultaneous sieve for any
positive modulus. Each local test requires only exponentiation modulo p. -/
theorem survivors_product (m n : ℕ) (hm : m ≠ 0) :
    Nat.card (survivors m n) =
      ∏ p ∈ m.primeFactors, p ^ (m.factorization p - 1) * localCount p n := by
  have one : Nat.card (survivors 1 n) = 1 := by
    have : Nonempty (survivors 1 n) := ⟨⟨1, by simp⟩⟩
    let : Subsingleton (survivors 1 n) := by unfold survivors; infer_instance
    exact Nat.card_unique
  rw [Nat.multiplicative_factorization (fun m => Nat.card (survivors m n))
        (fun _ _ h => survivors_mul h n) one hm]
  apply Finset.prod_congr rfl
  intro p hp
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hpos : 0 < m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  obtain ⟨k, he⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [he]
  change Nat.card (survivors (p^(k+1)) n) = p^k * localCount p n
  rw [survivors_prime_pow, survivors_eq_localCount, Nat.mul_comm]

/-- No exponent can exclude more than half the unit classes at a prime. If the
gcd is p−1, the power map is constant and the polynomial excludes no unit. -/
theorem half_units_survive (p n : ℕ) [Fact p.Prime] : p - 1 ≤ 2 * localCount p n := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  unfold localCount
  dsimp only
  split
  · omega
  rename_i h
  have hneq : ¬ p ∣ n := fun hn => h (Or.inl hn)
  have hn : 1 ≤ n := by
    by_contra! hn
    have : n = 0 := by omega
    exact hneq (this ▸ dvd_zero p)
  split
  · rename_i test
    have proper : n.gcd (p-1) ≠ p-1 := by
      intro he
      rw [he, Nat.div_self hpos, pow_one, pow_one, ← ZMod.natCast_eq_natCast_iff,
        Nat.cast_sub hn, Nat.cast_one] at test
      exact one_ne_zero (by linear_combination -test : (1 : ZMod p) = 0)
    have hg := Nat.gcd_pos_of_pos_right n hpos
    obtain ⟨d, hd⟩ := Nat.gcd_dvd_right n (p-1)
    have hd2 : 2 ≤ d := by
      by_contra! hsmall
      interval_cases d
      · rw [Nat.mul_zero] at hd
        omega
      · rw [Nat.mul_one] at hd
        exact proper hd.symm
    have hle := Nat.mul_le_mul_left (n.gcd (p-1)) hd2
    omega
  · omega

/-- For every modulus and every exponent, at least a fraction 1 / 2^ω(m) of the
unit classes survives the sieve. -/
theorem global_lower_bound (m n : ℕ) (hm : m ≠ 0) :
    m.totient ≤ 2 ^ m.primeFactors.card * Nat.card (survivors m n) := by
  rw [survivors_product m n hm, Nat.totient_eq_prod_factorization hm]
  rw [← Finset.prod_const (s := m.primeFactors) (b := 2), ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  simpa only [mul_left_comm] using Nat.mul_le_mul_left (p^(m.factorization p - 1)) (half_units_survive p n)

/-- For each odd prime p some exponent excludes exactly half of its units. -/
theorem sharp_at_odd_prime (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∃ n : ℕ, p - 1 = 2 * Nat.card (survivors p n) := by
  have hp : p.Prime := Fact.out
  obtain ⟨h, hh⟩ := hp.odd_iff.mpr hp3
  have hpos : 0 < h := by omega
  have hpred : p - 1 = 2 * h := by omega
  let n := h + (p-1)*(p-1)
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hg : n.gcd (p-1) = h := by
    dsimp [n]
    rw [Nat.gcd_add_mul_right_left, hpred]
    exact Nat.gcd_eq_left (dvd_mul_left _ _)
  have ht : (p - 1) / h = 2 := by rw [hpred, Nat.mul_div_cancel _ hpos]
  have he : (h : ZMod p) + h + 1 = 0 := by
    have heq : h + h + 1 = p := by omega
    exact_mod_cast (show ((h + h + 1 : ℕ) : ZMod p) = 0 by rw [heq, ZMod.natCast_self])
  have hnc : (n : ZMod p) = (h : ZMod p) + 1 := by
    simp [n, Nat.cast_sub hp.one_le]
  have neg : ((n - 1 : ℕ) : ZMod p) = -(n : ZMod p) := by
    rw [Nat.cast_sub hn, Nat.cast_one, hnc]
    linear_combination he
  have htwo : (n : ZMod p) + n = 1 := by rw [hnc]; linear_combination he
  have h0 : ¬ p ∣ n := by
    intro hd
    rw [(ZMod.natCast_eq_zero_iff ..).2 hd, zero_add] at htwo
    exact zero_ne_one htwo
  have h1 : ¬ p ∣ n - 1 := by
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff ..).2 hd
    rw [neg, neg_eq_zero] at hz
    exact h0 ((ZMod.natCast_eq_zero_iff ..).1 hz)
  have htest : (n-1)^2 ≡ n^2 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, neg, neg_sq]
  refine ⟨n, ?_⟩
  rw [survivors_eq_localCount, localCount, if_neg (not_or.mpr ⟨h0,h1⟩), hg, ht, if_pos htest]
  omega

end PrimePolynomialLocalFactors

#print axioms PrimePolynomialLocalFactors.survivors_mul
#print axioms PrimePolynomialLocalFactors.survivors_prime
#print axioms PrimePolynomialLocalFactors.survivors_prime_pow
#print axioms PrimePolynomialLocalFactors.survivors_product
#print axioms PrimePolynomialLocalFactors.global_lower_bound
#print axioms PrimePolynomialLocalFactors.sharp_at_odd_prime
