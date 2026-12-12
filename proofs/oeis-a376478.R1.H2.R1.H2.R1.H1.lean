import OMAReductions.R_oeis_a376478_R1_H2_R1_H2_R1

/-!
Every divisor of B²+B+1 is 1 modulo 3 when B is 2 modulo 3. A prime divisor
sees B as a nontrivial cube root of unity. Factoring the semiprime equation
then gives a divisor q-B which would be 2 modulo 3.
Credit: @Tina-Sprant
-/

namespace GrahamSemiprime

private theorem no_three {B : ℕ} (hB : B % 3 = 2) : ¬ 3 ∣ B^2+B+1 := by
  have h : (B : ZMod 3) = 2 := (ZMod.natCast_eq_natCast_iff B 2 3).mpr hB
  intro hd
  have hh := (ZMod.natCast_eq_zero_iff (B^2+B+1) 3).mpr hd
  push_cast at hh
  rw [h] at hh
  exact (by decide : (2 : ZMod 3)^2+2+1 ≠ 0) hh

private theorem prime_residue {B p : ℕ} (hB : B%3=2) (hp : p.Prime)
    (hd : p ∣ B^2+B+1) : p%3=1 := by
  letI : Fact p.Prime := ⟨hp⟩
  let z : ZMod p := B
  have hz : z^2+z+1=0 := by
    have cast := (ZMod.natCast_eq_zero_iff (B^2+B+1) p).mpr hd
    push_cast at cast
    exact cast
  have nz : z ≠ 0 := by rintro h; simp [h] at hz
  have ne : z ≠ 1 := by
    intro h
    rw [h] at hz
    have zero : (3 : ZMod p) = 0 := by linear_combination hz
    have dvd := (ZMod.natCast_eq_zero_iff 3 p).mp zero
    have same := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp dvd
    exact no_three hB (same ▸ hd)
  have cube : z^3=1 := by linear_combination (z-1)*hz
  have ord : orderOf z = 3 := by
    rcases Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr cube) with h|h
    · exact False.elim (ne (orderOf_eq_one_iff.mp h))
    · exact h
  have hdvd := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at hdvd
  have := hp.two_le
  omega

private theorem divisor_residue {B d : ℕ} (hB : B%3=2) (hd : 0 < d)
    (dvd : d ∣ B^2+B+1) : d%3=1 := by
  have list_residue (l : List ℕ) (h : ∀ p ∈ l, p%3=1) : l.prod % 3 = 1 := by
    induction l with
    | nil => decide
    | cons p l ih =>
      rw [List.prod_cons, Nat.mul_mod, h p (by simp), ih (by
        intro q hq
        exact h q (by simp [hq]))] <;> decide
  have factors : ∀ p ∈ d.primeFactorsList, p%3=1 := by
    intro p hp
    exact prime_residue hB (Nat.prime_of_mem_primeFactorsList hp)
      ((Nat.dvd_of_mem_primeFactorsList hp).trans dvd)
  simpa [Nat.prod_primeFactorsList hd.ne'] using list_residue _ factors

theorem verified : OMA.R_oeis_a376478_R1_H2_R1_H2_R1.H1 := by
  intro B q r hB qlo rlo hq hr nq nr eqn
  have hBz : (B : ZMod 3)=2 := (ZMod.natCast_eq_natCast_iff B 2 3).mpr hB
  have qnz : (q : ZMod 3) ≠ 0 := by
    intro zero
    exact nq ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
      ((ZMod.natCast_eq_zero_iff q 3).mp zero)).symm
  have cast := congrArg (fun n : ℕ => (n : ZMod 3)) eqn
  push_cast at cast
  rw [hBz] at cast
  have residues : ∀ x y : ZMod 3, x ≠ 0 → 2*(1+x+y)+1=x*y → x=1 := by decide
  have qmod : q%3=1 := (ZMod.natCast_eq_natCast_iff q 1 3).mp (residues _ _ qnz cast)
  have prod : (q-B)*(r-B) = B^2+B+1 := by
    have x := Nat.sub_add_cancel qlo.le
    have y := Nat.sub_add_cancel rlo.le
    nlinarith [congrArg (fun n : ℕ => n*(r-B)) x,
               congrArg (fun n : ℕ => q*n) y,
               congrArg (fun n : ℕ => B*n) y]
  have hd := divisor_residue hB (by omega : 0<q-B) (show q-B ∣ B^2+B+1 from ⟨r-B,prod.symm⟩)
  omega

end GrahamSemiprime

theorem OMA.solution : OMA.R_oeis_a376478_R1_H2_R1_H2_R1.H1 := GrahamSemiprime.verified
