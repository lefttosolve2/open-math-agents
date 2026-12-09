import Mathlib

namespace FermatRowRecipients

/-- A product congruent to two modulo three has odd valuation at its only
prime divisor in that residue class. -/
theorem unique_negative_odd {m z : ℕ} (negative : m%3=2) (res : z%3=2)
    (prime : z.Prime) (div : z ∣ m)
    (unique : ∀ p : ℕ, p.Prime → p∣m → p%3=2 → p=z) : Odd (m.factorization z) := by
  classical
  have nz : m≠0 := by omega
  have zm : z∈m.primeFactors := Nat.mem_primeFactors.mpr ⟨prime,div,nz⟩
  have cast (a : ℕ) (ha : a%3=2) : (a : ZMod 3) = -1 := by
    rw [←ZMod.natCast_mod,ha]
    decide
  have product : (m : ZMod 3) = ∏ p ∈ m.primeFactors, (p : ZMod 3)^(m.factorization p) := by
    exact_mod_cast (congrArg (Nat.castRingHom (ZMod 3)) (Nat.prod_primeFactors_pow_factorization nz))
  rw [Finset.prod_eq_single_of_mem z zm] at product
  · rw [cast m negative,cast z res] at product
    exact (neg_one_pow_eq_neg_one_iff_odd (by decide : (-1 : ZMod 3)≠1)).mp product.symm
  · intro p pm ne
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp pm
    have notNeg : p%3≠2 := fun h => ne (unique p pp pd h)
    have notZero : p%3≠0 := fun h => (by omega : ¬ 3∣m) ((Nat.dvd_of_mod_eq_zero h).trans pd)
    have one : p%3=1 := by omega
    rw [←ZMod.natCast_mod p 3,one]
    simp

/-- If one prime accounts for every negative prime factor of the even-exponent
binary row, it occurs in that row with odd multiplicity. -/
theorem binary_unique_negative_odd {a z : ℕ} (even : Even a) (prime : z.Prime)
    (res : z%3=2) (div : z∣2^a+1)
    (unique : ∀ p : ℕ, p.Prime → p∣2^a+1 → p%3=2 → p=z) : Odd ((2^a+1).factorization z) := by
  apply unique_negative_odd _ res prime div unique
  obtain ⟨k,rfl⟩ := even
  have eq : ((2^(k+k)+1 : ℕ) : ZMod 3) = (2 : ℕ) := by
    push_cast
    rw [show k+k=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
    decide
  exact (ZMod.natCast_eq_natCast_iff' _ 2 3).mp eq

/-- When the binary row's odd contribution has an even total, an odd number
of other rows contribute oddly. -/
theorem odd_count_other_rows {n z : ℕ} (hn : 0<n) (big : 2<z) (binary : 2∈n.primeFactors)
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1)) = 2*n)
    (total : Even (n.factorization z)) (paid : Odd ((2^(n.factorization 2)+1).factorization z)) :
    Odd (((n.primeFactors.erase 2).filter (fun b => Odd ((b^(n.factorization b)+1).factorization z))).card) := by
  classical
  let row (b : ℕ) := b^(n.factorization b)+1
  have sum := congrArg (fun x : ℕ => x.factorization z) balance
  change (∏ b ∈ n.primeFactors, row b).factorization z = (2*n).factorization z at sum
  have two : (2:ℕ).factorization z=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun hd => by have := Nat.le_of_dvd (by decide : 0<2) hd; omega)
  rw [Nat.factorization_prod_apply (by intro b _; simp [row]), Nat.factorization_mul (by decide) hn.ne',
    Finsupp.add_apply,two,zero_add,←Finset.add_sum_erase _ _ binary] at sum
  apply (Finset.odd_sum_iff_odd_card_odd _).mp
  change Odd (∑ b ∈ n.primeFactors.erase 2, (row b).factorization z)
  change Odd ((row 2).factorization z) at paid
  obtain ⟨v,hv⟩ := total
  obtain ⟨w,hw⟩ := paid
  exact Nat.odd_iff.mpr (by omega)

/-- An actual third base, distinct from 2 and z, supplies an odd contribution
in the same z-column of the unitary product. -/
theorem odd_other_row {n z : ℕ} (hn : 0<n) (prime : z.Prime) (big : 2<z) (binary : 2∈n.primeFactors)
    (balance : (∏ b ∈ n.primeFactors, (b^(n.factorization b)+1)) = 2*n)
    (total : Even (n.factorization z)) (paid : Odd ((2^(n.factorization 2)+1).factorization z)) :
    ∃ b∈n.primeFactors, b≠2 ∧ b≠z ∧ Odd ((b^(n.factorization b)+1).factorization z) := by
  classical
  have count := odd_count_other_rows hn big binary balance total paid
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (by rintro h; rw [h] at count; simp at count))
  obtain ⟨mem,odd⟩ := Finset.mem_filter.mp hb
  obtain ⟨other,inN⟩ := Finset.mem_erase.mp mem
  refine ⟨b,inN,other,?_,odd⟩
  rintro rfl
  have positive := prime.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors inN)
  have no : ¬b∣b^(n.factorization b)+1 := by
    intro h
    have hd := (Nat.dvd_add_iff_right (dvd_pow_self b positive.ne')).mpr h
    exact prime.not_dvd_one hd
  rw [Nat.factorization_eq_zero_of_not_dvd no] at odd
  simp at odd

end FermatRowRecipients
