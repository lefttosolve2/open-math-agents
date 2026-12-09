import Mathlib.Data.Int.Fib.Lemmas
import Research.EmptyIndexFibonacci

namespace FibonacciPairReservations

/-- Catalan's identity at displacement two for an odd positive central index. -/
theorem odd_fibonacci_square_row {i : ℕ} (h : Odd i) (hi : 3 ≤ i) :
    i.fib^2 + 1 = (i-2).fib * (i+2).fib := by
  let k := i-2
  have hk : Odd k := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp h; dsimp [k]; omega)
  have mid : (k:ℤ)+2 = (i:ℤ) := by dsimp [k]; omega
  have top : (k:ℤ)+2*2 = ((i+2:ℕ):ℤ) := by dsimp [k]; omega
  have cat := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul (k:ℤ) 2
  rw [mid,top,Int.natAbs_natCast,hk.neg_one_pow] at cat
  simp only [Int.fib_natCast,Int.fib_two,one_pow,mul_one] at cat
  have row : (i.fib:ℤ)^2+1 = (k.fib:ℤ)*(i+2).fib := by linarith
  exact_mod_cast row

/-- The two square rows of a reciprocal pair are explicit integer products. -/
theorem odd_fibonacci_pair_rows {i : ℕ} (h : Odd i) (hi : 3 ≤ i) :
    i.fib^2 + 1 = (i-2).fib * (i+2).fib ∧
      (i+2).fib^2 + 1 = i.fib * (i+4).fib := by
  refine ⟨odd_fibonacci_square_row h hi,?_⟩
  have odd : Odd (i+2) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp h; omega)
  simpa only [Nat.add_sub_cancel, Nat.add_assoc] using odd_fibonacci_square_row odd (by omega)

/-- For the two positive index classes, the tripled-index Fibonacci
cofactor is two modulo forty-eight. -/
theorem good_three_fib_mod_forty_eight {d : ℕ} (good : d%8=1 ∨ d%8=7) :
    (3*d).fib%48=2 := by
  have r : (3*d)%24=3 ∨ (3*d)%24=21 := by omega
  have a := fibonacci_mod_sixteen (3*d)
  have b := FibonacciResidueRecipients.fibonacci_mod_three (3*d)
  rcases r with h|h
  · rw [h] at a
    rw [show 3*d%8=3 by omega] at b
    change (3*d).fib%16=2 at a
    change (3*d).fib%3=2 at b
    omega
  · rw [h] at a
    rw [show 3*d%8=5 by omega] at b
    change (3*d).fib%16=2 at a
    change (3*d).fib%3=2 at b
    omega

theorem odd_three_fib {d : ℕ} (good : d%8=1 ∨ d%8=7) :
    (3*d).fib%3=2 ∧ (3*d).fib.factorization 2=1 := by
  have residue := good_three_fib_mod_forty_eight good
  let c := (3*d).fib
  change c%48=2 at residue
  change c%3=2 ∧ c.factorization 2=1
  have nz : c ≠ 0 := by omega
  have lo := Nat.prime_two.factorization_pos_of_dvd nz (show 2∣c by omega)
  have hi : ¬ (2:ℕ)^2∣c := by omega
  have upper := mt (Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr hi
  exact ⟨by omega,by omega⟩

end FibonacciPairReservations

namespace FibonacciPairReservations.MaxPairFamily

open FibonacciQuarticDirections FibonacciResidueRecipients

variable {n x y l : ℕ} {I J S : Finset ℕ} (C : MaxPairFamily n x y I J S)
include C

/-- Every Fibonacci number at a divisor of the full cofactor index has even
exceptional-prime valuation, including the divisors that are multiples of three. -/
theorem empty_tripled_divisor_even (covers : CoversReducedIndices I J)
    (empty : negativeIndexPrimes (J.lcm id)=∅) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l) (neg : l%3=2)
    {u h : ℕ} (hu : u∈J) (three : ¬3∣u) (full : (3*u).fib∣2*n) (hh : h∣3*u) :
    Even (h.fib.factorization l) := by
  by_cases mul : 3∣h
  · obtain ⟨d,rfl⟩ := mul
    have du : d∣u := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) hh
    obtain ⟨res,one⟩ := odd_three_fib (C.index_divisor_mod_eight hu empty three du)
    have five : ¬5∣3*d := fun dv => C.indexNotFive u hu (Nat.mod_eq_zero_of_dvd
      (((show Nat.Prime 5 by decide).dvd_mul.mp dv).resolve_left (by decide) |>.trans du))
    have nf : ¬5∣(3*d).fib := by
      intro bad
      have cop : Nat.gcd (3*d).fib (Nat.fib 5)=1 := by
        rw [←Nat.fib_gcd,((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr five).symm.gcd_eq_one]
        decide
      have dv := Nat.dvd_gcd bad (show 5∣Nat.fib 5 by decide)
      rw [cop] at dv
      exact (by decide : ¬5∣1) dv
    have ch := C.empty_divisor_character covers empty active large four neg
      ((Nat.fib_dvd _ _ hh).trans full) (by omega) nf
    have minus : (((3*d).fib : ℕ) : ZMod 3) = -1 := by
      rw [←ZMod.natCast_mod (3*d).fib 3,res]; decide
    rw [minus,one,pow_add,pow_one] at ch
    have even : (-1 : ZMod 3)^((3*d).fib.factorization l)=1 := by linear_combination ch
    exact (neg_one_pow_eq_one_iff_even (by decide : (-1:ZMod 3)≠1)).mp even
  · have cop : h.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr mul).symm
    exact C.empty_index_fibonacci_even covers empty active large four neg hu three
      (cop.dvd_of_dvd_mul_left hh)

/-- For either square row of an actual pair, a payment to the exceptional
prime forces the Fibonacci–Wieferich condition, in the split and inert cases. -/
theorem empty_paired_square_wieferich (covers : CoversReducedIndices I J)
    (empty : negativeIndexPrimes (J.lcm id)=∅) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l) (neg : l%3=2)
    {i : ℕ} (hi : i∈I) :
    let r := if l%5=1 ∨ l%5=4 then l-1 else l+1
    (l∣i.fib^2+1 → ¬l∣i-2 ∧ l^2∣r.fib) ∧
      (l∣(i+2).fib^2+1 → ¬l∣i+4 ∧ l^2∣r.fib) := by
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  have branch := C.branch i hi
  have odd : Odd i := Nat.odd_iff.mpr (by omega)
  obtain ⟨left, right⟩ := odd_fibonacci_pair_rows odd (show 3 ≤ i by omega)
  have aux {p : ℕ} (hp : p∈pairPool I) : ¬l∣p ∧ p^2+1∣2*n := by
    have pm : p∈n.primeFactors := (Finsupp.mem_support_iff).mpr (by rw [C.exactTwo p hp]; decide)
    constructor
    · intro dvd
      have eq := (Nat.prime_dvd_prime_iff_eq lp (Nat.prime_of_mem_primeFactors pm)).mp dvd
      have pr := (C.empty_negative_pair_residues covers empty).2 p hp
      have other := (Finset.mem_filter.mp active).2
      omega
    · have row := Finset.dvd_prod_of_mem (fun b => b^(n.factorization b)+1) pm
      rw [C.balance, C.exactTwo p hp] at row
      exact row
  obtain ⟨notLeft,fullLeft⟩ := aux (Finset.mem_union_left _ (Finset.mem_image_of_mem Nat.fib hi) : i.fib∈pairPool I)
  obtain ⟨notRight,fullRight⟩ := aux (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j : ℕ => (j+2).fib) hi) : (i+2).fib∈pairPool I)
  have finish {k u : ℕ} (hu : u∈J) (index : k=3*u) (three : ¬3∣u) (full : k.fib∣2*n)
      (paid : l∣k.fib) := fibonacci_wieferich_of_even_at_divisors
        (show 0<k by have := C.indexPos u hu; omega) lp (show 5<l by omega) paid
        (fun d dv => C.empty_tripled_divisor_even covers empty active large four neg hu three
          (index ▸ full) (index ▸ dv))
  obtain ⟨hm,hp⟩ := covers i hi
  constructor
  · intro d
    rw [left] at d fullLeft
    exact finish hm (by omega : i-2 = 3*((i-2)/3)) (by omega)
      ((dvd_mul_right ..).trans fullLeft) ((lp.dvd_mul.mp d).resolve_right notRight)
  · intro d
    rw [right] at d fullRight
    exact finish hp (by omega : i+4 = 3*((i+4)/3)) (by omega)
      ((dvd_mul_left ..).trans fullRight) ((lp.dvd_mul.mp d).resolve_left notLeft)

end FibonacciPairReservations.MaxPairFamily
