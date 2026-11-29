import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic

/-!
# Prime squares in the unitary divisor-sum factors

For an odd prime p and e > 0, a root of X^e = -1 modulo p either lifts
through all p classes above it (p divides e) or through a single class
modulo p squared. For a residue a, its canonical lift is a^p. If a has
order 2d, the lift contributes precisely at e congruent to d modulo 2d.
For exponents prime to p, the order-two class is q congruent to -1
modulo p squared. At each higher order the proof counts the lifted
classes exactly.

The distinction between divisibility of e and lifting of the base also
appears in @Masselorc's valuation observation in the problem brief.
-/

-- Credit: @yuka30240

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3

open Finset
open scoped Classical

/-- Raising two equal residues to a multiple of the modulus gains a second factor. -/
private theorem lift_multiple {p e : ℕ} {x y : ℤ}
    (h : x ≡ y [ZMOD p]) (he : p ∣ e) :
    x ^ e ≡ y ^ e [ZMOD (p : ℤ) ^ 2] := by
  have hdiff : (p : ℤ) ∣ x - y := h.symm.dvd
  have he' : (p : ℤ) ∣ (e : ℤ) := by exact_mod_cast he
  have hsum : (p : ℤ) ∣ ∑ i ∈ range e, x ^ i * y ^ (e - 1 - i) :=
    (dvd_geom_sum₂_iff_of_dvd_sub hdiff).mpr (dvd_mul_of_dvd_left he' _)
  apply Int.ModEq.symm
  apply Int.modEq_of_dvd
  rw [← geom_sum₂_mul x y e, pow_two]
  exact mul_dvd_mul hsum hdiff

/-- For a unit residue and an exponent prime to p, equality of powers lifts
precisely when the original residues agree to the same precision. -/
private theorem reflect_regular {p e : ℕ} (hp : p.Prime) {x y : ℤ}
    (h : x ≡ y [ZMOD p]) (hx : ¬ (p : ℤ) ∣ x) (he : ¬ p ∣ e)
    (hpow : x ^ e ≡ y ^ e [ZMOD (p : ℤ) ^ 2]) :
    x ≡ y [ZMOD (p : ℤ) ^ 2] := by
  have hdiff := h.symm.dvd
  have he' : ¬ (p : ℤ) ∣ (e : ℤ) := by exact_mod_cast he
  have hprime := Nat.prime_iff_prime_int.mp hp
  have hsum := not_dvd_geom_sum₂ hprime hdiff hx he'
  have hc := (hprime.coprime_iff_not_dvd.mpr hsum).pow_left (m := 2)
  apply Int.ModEq.symm
  apply Int.modEq_of_dvd
  apply hc.dvd_of_dvd_mul_left
  rw [geom_sum₂_mul]
  exact hpow.symm.dvd

private theorem root_iff {m x e : ℕ} :
    m ∣ 1 + x ^ e ↔ (x : ℤ) ^ e ≡ -1 [ZMOD m] := by
  rw [Int.modEq_comm, Int.modEq_iff_dvd, sub_neg_eq_add]
  exact_mod_cast (show m ∣ 1 + x ^ e ↔ m ∣ x ^ e + 1 by rw [add_comm])

private theorem root_unit {p x e : ℕ} (hp : p.Prime) (he : 0 < e)
    (h : p ∣ 1 + x ^ e) : ¬ p ∣ x := by
  intro hx
  have hpow := dvd_pow hx he.ne'
  exact hp.not_dvd_one ((Nat.dvd_add_left hpow).mp h)

/-- The canonical lift of a root of -1 is its p-th power. -/
theorem square_root_criterion {p q e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 0 < e) :
    p ^ 2 ∣ 1 + q ^ e ↔ p ∣ 1 + q ^ e ∧
      (p ∣ e ∨ q ≡ (q % p) ^ p [MOD p ^ 2]) := by
  let a := q % p
  have ha : (q : ℤ) ≡ (a : ℤ) [ZMOD p] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq q p).symm
  have hcan : (q : ℤ) ≡ (a : ℤ) ^ p [ZMOD p] :=
    ha.trans (Int.ModEq.pow_prime_eq_self hp _).symm
  have atRoot (h : p ∣ 1 + q ^ e) : ((a : ℤ) ^ p) ^ e ≡ -1 [ZMOD (p : ℤ) ^ 2] := by
    have hbase := (ha.pow e).symm.trans (root_iff.mp h)
    have hstrong := lift_multiple hbase (dvd_refl p)
    rw [← pow_mul, Nat.mul_comm, pow_mul] at hstrong
    simpa only [hodd.neg_one_pow] using hstrong
  have hcast : q ≡ a ^ p [MOD p ^ 2] ↔ (q : ℤ) ≡ (a : ℤ) ^ p [ZMOD (p : ℤ)^2] := by
    rw [← Int.natCast_modEq_iff]
    push_cast
    rfl
  constructor
  · intro hs
    have h : p ∣ 1 + q ^ e := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hs
    refine ⟨h, ?_⟩
    by_cases hpe : p ∣ e
    · exact Or.inl hpe
    · apply Or.inr
      apply hcast.mpr
      have hunit : ¬ (p : ℤ) ∣ (q : ℤ) := by exact_mod_cast root_unit hp he h
      apply reflect_regular hp hcan hunit hpe
      have hs' := root_iff.mp hs
      push_cast at hs'
      exact hs'.trans (atRoot h).symm
  · rintro ⟨h, hl | hl⟩
    · apply root_iff.mpr
      push_cast
      exact (lift_multiple hcan hl).trans (atRoot h)
    · apply root_iff.mpr
      push_cast
      exact ((hcast.mp hl).pow e).trans (atRoot h)

private theorem root_field {p q e : ℕ} :
    p ∣ 1 + q ^ e ↔ (q : ZMod p) ^ e = -1 := by
  rw [root_iff, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  rfl

/-- Remove the entire p-part of the exponent in the test modulo p. -/
private theorem strip_exponent {p q e : ℕ} (hp : p.Prime) :
    p ∣ 1 + q ^ e ↔ p ∣ 1 + q ^ (ordCompl[p] e) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [root_field, root_field]
  conv_lhs => lhs; rw [← Nat.ordProj_mul_ordCompl_eq_self e p, pow_mul, ZMod.pow_card_pow]

/-- In an odd prime field, a power equal to -1 is exactly halfway around
its multiplicative orbit. -/
private theorem half_order {p q e : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (he : 0 < e) (h : p ∣ 1 + q ^ e) :
    ∃ d : ℕ, 0 < d ∧ orderOf (q : ZMod p) = 2 * d ∧
      e % (2 * d) = d ∧ 2 * d ∣ p - 1 ∧ (q : ZMod p) ^ d = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2 < p) := ⟨hp2⟩
  let x := (q : ZMod p)
  let o := orderOf x
  let d := e % o
  have hx : x ≠ 0 := fun hz => root_unit hp he h ((ZMod.natCast_eq_zero_iff q p).mp hz)
  have ho : o ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hx
  have opos : 0 < o := Nat.pos_of_dvd_of_pos ho (by omega)
  have hd : x ^ d = -1 := (pow_mod_orderOf x e).trans (root_field.mp h)
  have hpos : 0 < d := by
    by_contra! hz
    have heq : d = 0 := by omega
    rw [heq, pow_zero] at hd
    exact ZMod.neg_one_ne_one hd.symm
  have hlt : d < o := Nat.mod_lt _ opos
  have hdiv : o ∣ d + d := orderOf_dvd_of_pow_eq_one (by rw [pow_add, hd]; ring)
  obtain ⟨k, hk⟩ := hdiv
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    omega
  have hk2 : k < 2 := by
    by_contra! hb
    have := Nat.mul_le_mul_left o hb
    omega
  have hk1 : k = 1 := by omega
  have heq : o = 2 * d := by rw [hk1, Nat.mul_one] at hk; omega
  exact ⟨d, hpos, heq, heq ▸ (rfl : e % o = d), heq ▸ ho, hd⟩

private theorem half_power {p a d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (ho : orderOf (a : ZMod p) = 2 * d) :
    (a : ZMod p) ^ d = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hs : ((a : ZMod p) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, ← ho, pow_orderOf_eq_one]
  apply (sq_eq_one_iff.mp hs).resolve_left
  intro h
  have hdiv := orderOf_dvd_of_pow_eq_one h
  rw [ho] at hdiv
  have := Nat.le_of_dvd hd hdiv
  omega

/-- The odd square divisors of a shifted positive power admit three tests.
For order greater than two, each residue of order 2d gives just one
progression modulo p squared, independently of the odd multiple of d. -/
theorem square_source_cases {p q e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e) :
    p ^ 2 ∣ 1 + q ^ e ↔
      (p ∣ e ∧ p ∣ 1 + q ^ (ordCompl[p] e)) ∨
      (Odd e ∧ p ^ 2 ∣ 1 + q) ∨
      (¬ p ∣ e ∧ ∃ d : ℕ, 2 ≤ d ∧ 2 * d ∣ p - 1 ∧ e % (2 * d) = d ∧
        ∃ a < p, orderOf (a : ZMod p) = 2 * d ∧ q ≡ a ^ p [MOD p ^ 2]) := by
  let : Fact p.Prime := ⟨hp⟩
  have podd := hp.odd_of_ne_two hp2
  have pgt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  constructor
  · intro hs
    obtain ⟨h, hcrit⟩ := (square_root_criterion hp podd he).mp hs
    by_cases hexp : p ∣ e
    · exact Or.inl ⟨hexp, (strip_exponent hp).mp h⟩
    have hcan := hcrit.resolve_left hexp
    obtain ⟨d, hd, ho, hr, hdiv, hminus⟩ := half_order hp pgt he h
    by_cases hsmall : d = 1
    · subst d
      have hodd : Odd e := Nat.odd_iff.mpr (by simpa using hr)
      have hfirst : (q : ℤ) ≡ -1 [ZMOD p] := by
        apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
        simpa using hminus
      have hpowers := root_iff.mp hs
      push_cast at hpowers
      have hunit : ¬ (p : ℤ) ∣ (q : ℤ) := by exact_mod_cast root_unit hp he h
      have hstrong := reflect_regular hp hfirst hunit hexp (by simpa [hodd.neg_one_pow] using hpowers)
      refine Or.inr (Or.inl ⟨hodd, ?_⟩)
      simpa only [pow_one] using ((root_iff (e := 1) (m := p^2) (x := q)).mpr (by simpa using hstrong))
    · right; right
      refine ⟨hexp, d, by omega, hdiv, hr, q % p, Nat.mod_lt _ hp.pos, ?_, hcan⟩
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (Nat.mod_modEq q p)
      rw [hcast, ho]
  · rintro (⟨hexp, h⟩ | ⟨hodd, h⟩ | ⟨hreg, d, hd, _, hr, a, ha, ho, hclass⟩)
    · exact (square_root_criterion hp podd he).mpr ⟨(strip_exponent hp).mpr h, Or.inl hexp⟩
    · have hmod : (q : ℤ) ≡ -1 [ZMOD ↑(p^2)] := by
        have h1 : p ^ 2 ∣ 1 + q ^ 1 := by simpa only [pow_one] using h
        simpa only [pow_one] using root_iff.mp h1
      exact root_iff.mpr (by simpa only [hodd.neg_one_pow] using hmod.pow e)
    · have hred : q ≡ a ^ p [MOD p] := hclass.of_dvd (dvd_pow_self p (by decide))
      have hcast : (q : ZMod p) = (a : ZMod p) := by
        simpa only [Nat.cast_pow, ZMod.pow_card] using
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr hred
      have hres : q % p = a := by
        have hab := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
        calc
          q % p = a % p := hab
          _ = a := Nat.mod_eq_of_lt ha
      apply (square_root_criterion hp podd he).mpr
      refine ⟨root_field.mpr ?_, Or.inr (by simpa only [hres] using hclass)⟩
      rw [hcast, ← pow_mod_orderOf (a : ZMod p) e, ho, hr]
      exact half_power hp (by omega) ho

/-- For m dividing p-1, the lifted residues of order m occupy exactly
Euler's totient of m classes modulo p squared. -/
theorem lifted_classes_card {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hd : m ∣ p - 1) :
    (((range p).filter (fun a : ℕ => orderOf (a : ZMod p) = m)).image
      (fun a => a ^ p % (p ^ 2))).card = m.totient := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let B := (range p).filter (fun a : ℕ => orderOf (a : ZMod p) = m)
  let U := (univ : Finset (ZMod p)ˣ).filter (fun u => orderOf u = m)
  have base_card : U.card = B.card := by
    apply card_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p).val)
    · intro u hu
      refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ?_⟩
      rw [ZMod.natCast_zmod_val, orderOf_units]
      exact (mem_filter.mp hu).2
    · intro u _ v _ h
      exact Units.ext (ZMod.val_injective p h)
    · intro a ha
      obtain ⟨har, hao⟩ := mem_filter.mp ha
      have ha0 : (a : ZMod p) ≠ 0 := by
        intro hz
        rw [hz, orderOf_zero] at hao
        omega
      let u := Units.mk0 (a : ZMod p) ha0
      refine ⟨u, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [← orderOf_units (y := u)]
        exact hao
      · exact ZMod.val_natCast_of_lt (mem_range.mp har)
  have unique_lifts : Set.InjOn (fun a : ℕ => a ^ p % (p ^ 2)) (↑B : Set ℕ) := by
    intro a ha b hb hab
    have hmod : a ^ p ≡ b ^ p [MOD p] :=
      (show a ^ p ≡ b ^ p [MOD p ^ 2] from hab).of_dvd (dvd_pow_self p (by decide))
    have hz : (a : ZMod p) = (b : ZMod p) := by
      simpa only [Nat.cast_pow, ZMod.pow_card] using
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    have hval := congrArg ZMod.val hz
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp ha).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hb).1)] using hval
  calc
    _ = B.card := card_image_of_injOn unique_lifts
    _ = U.card := base_card.symm
    _ = m.totient := IsCyclic.card_orderOf_eq_totient (by rwa [ZMod.card_units])

private theorem mem_square_support {n p : ℕ} :
    p ∈ n.primeFactors.biUnion (fun q => (1 + q ^ n.factorization q).primeFactors.filter
      (fun r => r ^ 2 ∣ 1 + q ^ n.factorization q)) ↔
      p.Prime ∧ ∃ q ∈ n.primeFactors, p ^ 2 ∣ 1 + q ^ n.factorization q := by
  constructor
  · intro h
    obtain ⟨q, hq, hmem⟩ := mem_biUnion.mp h
    obtain ⟨hprime, hs⟩ := mem_filter.mp hmem
    exact ⟨Nat.prime_of_mem_primeFactors hprime, q, hq, hs⟩
  · rintro ⟨hp, q, hq, hs⟩
    refine mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨?_, hs⟩⟩
    exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hs,
      by positivity⟩

private theorem half_index_dvd {e d : ℕ} (h : e % (2 * d) = d) : d ∣ e := by
  apply Nat.dvd_of_mod_eq_zero
  calc
    e % d = (e % (2 * d)) % d := (Nat.mod_mod_of_dvd e (dvd_mul_left d 2)).symm
    _ = 0 := by rw [h, Nat.mod_self]

/-- Count odd prime divisors of source exponents whose p-free exponent
already gives a root modulo p. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (n.primeFactors.biUnion (fun q =>
      let e := n.factorization q
      e.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 1 + q ^ (ordCompl[p] e)))).card ≤ K

/-- Count odd primes whose square divides q+1 for a source of odd exponent. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (S.filter (fun p => ∃ q ∈ n.primeFactors, Odd (n.factorization q) ∧ p ^ 2 ∣ 1 + q)).card ≤ K

/-- Count primes hit by a lifted class of order greater than two.
For a divisor d of e with e congruent to d modulo 2d, the table contains
exactly totient(2d) residues modulo p squared when 2d divides p-1. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (S.filter (fun p => ∃ q ∈ n.primeFactors,
      let e := n.factorization q
      ¬ p ∣ e ∧ ∃ d ∈ e.divisors, 2 ≤ d ∧ 2 * d ∣ p - 1 ∧ e % (2 * d) = d ∧
        q % (p ^ 2) ∈ (((range p).filter (fun a : ℕ => orderOf (a : ZMod p) = 2 * d)).image
          (fun a => a ^ p % (p ^ 2))))).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1.H2 := by
  classical
  rintro ⟨K₁, b₁⟩ ⟨K₂, b₂⟩ ⟨K₃, b₃⟩
  refine ⟨K₁ + K₂ + K₃ + 1, ?_⟩
  intro n hn hsq S hS hfail
  let e := n.factorization
  let A := n.primeFactors.biUnion (fun q => (e q).primeFactors.filter
    (fun p => p ≠ 2 ∧ p ∣ 1 + q ^ (ordCompl[p] (e q))))
  let B := S.filter (fun p => ∃ q ∈ n.primeFactors, Odd (e q) ∧ p ^ 2 ∣ 1 + q)
  let C := S.filter (fun p => ∃ q ∈ n.primeFactors, ¬ p ∣ e q ∧ ∃ d ∈ (e q).divisors,
    2 ≤ d ∧ 2 * d ∣ p - 1 ∧ e q % (2 * d) = d ∧
      q % (p ^ 2) ∈ (((range p).filter (fun a : ℕ => orderOf (a : ZMod p) = 2 * d)).image
        (fun a => a ^ p % (p ^ 2))))
  let V := n.primeFactors.biUnion (fun q => (1 + q ^ e q).primeFactors.filter
    (fun p => p ^ 2 ∣ 1 + q ^ e q))
  have pos (q : ℕ) (hq : q ∈ n.primeFactors) : 0 < e q :=
    (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hq)
  have partition : V.erase 2 = A ∪ B ∪ C := by
    ext p
    constructor
    · intro h
      obtain ⟨hp2, hV⟩ := mem_erase.mp h
      obtain ⟨hp, q, hq, hs⟩ := mem_square_support.mp hV
      have htotal : 1 + q ^ e q ∣ 2 * n := by
        rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
        exact dvd_prod_of_mem _ hq
      have hc := ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left 2
      have hS' := (hS p).mpr ⟨hp, hp2, hc.dvd_of_dvd_mul_left (hs.trans htotal)⟩
      rcases (square_source_cases hp hp2 (pos q hq)).mp hs with hexp | hlin | hclass
      · apply mem_union_left
        apply mem_union_left
        exact mem_biUnion.mpr ⟨q, hq, mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hp, hexp.1, (pos q hq).ne'⟩, hp2, hexp.2⟩⟩
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hS', q, hq, hlin⟩))
      · obtain ⟨hreg, d, hd, hdiv, hr, a, ha, ho, hlift⟩ := hclass
        apply mem_union_right
        refine mem_filter.mpr ⟨hS', q, hq, hreg, d, ?_, hd, hdiv, hr, ?_⟩
        · exact Nat.mem_divisors.mpr ⟨half_index_dvd hr, (pos q hq).ne'⟩
        · exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr ha, ho⟩, hlift.symm⟩
    · intro h
      rcases mem_union.mp h with hab | hC
      · rcases mem_union.mp hab with hA | hB
        · obtain ⟨q, hq, hmem⟩ := mem_biUnion.mp hA
          obtain ⟨hpf, hp2, hroot⟩ := mem_filter.mp hmem
          have hp := Nat.prime_of_mem_primeFactors hpf
          exact mem_erase.mpr ⟨hp2, mem_square_support.mpr ⟨hp, q, hq,
            (square_source_cases hp hp2 (pos q hq)).mpr
              (Or.inl ⟨Nat.dvd_of_mem_primeFactors hpf, hroot⟩)⟩⟩
        · obtain ⟨hmem, q, hq, hlin⟩ := mem_filter.mp hB
          obtain ⟨hp, hp2, _⟩ := (hS p).mp hmem
          exact mem_erase.mpr ⟨hp2, mem_square_support.mpr ⟨hp, q, hq,
            (square_source_cases hp hp2 (pos q hq)).mpr (Or.inr (Or.inl hlin))⟩⟩
      · obtain ⟨hmem, q, hq, hreg, d, _, hd, hdiv, hr, hlift⟩ := mem_filter.mp hC
        obtain ⟨hp, hp2, _⟩ := (hS p).mp hmem
        obtain ⟨a, ha, hclass⟩ := mem_image.mp hlift
        obtain ⟨har, ho⟩ := mem_filter.mp ha
        exact mem_erase.mpr ⟨hp2, mem_square_support.mpr ⟨hp, q, hq,
          (square_source_cases hp hp2 (pos q hq)).mpr (Or.inr (Or.inr
            ⟨hreg, d, hd, hdiv, hr, a, mem_range.mp har, ho, Eq.symm hclass⟩))⟩⟩
  have bA : A.card ≤ K₁ := b₁ n hn hsq S hS hfail
  have bB : B.card ≤ K₂ := b₂ n hn hsq S hS hfail
  have bC : C.card ≤ K₃ := b₃ n hn hsq S hS hfail
  have berase : V.card ≤ (V.erase 2).card + 1 := by
    by_cases h : 2 ∈ V
    · exact (card_erase_add_one h).symm.le
    · rw [erase_eq_of_notMem h]
      omega
  change V.card ≤ K₁ + K₂ + K₃ + 1
  rw [partition] at berase
  have hab := card_union_le A B
  have habc := card_union_le (A ∪ B) C
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3
