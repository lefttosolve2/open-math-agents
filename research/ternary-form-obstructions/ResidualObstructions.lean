import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

namespace TernaryObstructions

private theorem nonsum_iff {r : ℕ} :
    (¬∃ x y : ℕ, r=x^2+y^2) ↔ ∃ p∈r.primeFactors, p%4=3 ∧ Odd (padicValNat p r) := by
  rw [Nat.eq_sq_add_sq_iff]
  push Not
  simp only [Nat.not_even_iff_odd]

/-- Each nonnegative residual of a missing ternary representation has an inert
prime factor of odd valuation. The coefficient is arbitrary. -/
theorem residual_obstruction {n c : ℕ} (bad : ¬∃ x y z : ℕ, n=x^2+y^2+c*z^2)
    {z : ℕ} (fits : c*z^2 ≤ n) :
    ∃ p∈(n-c*z^2).primeFactors, p%4=3 ∧ Odd (padicValNat p (n-c*z^2)) := by
  apply nonsum_iff.mp
  rintro ⟨x,y,h⟩
  exact bad ⟨x,y,z,by omega⟩

private theorem square_mod_eight (x : ℕ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  rw [Nat.pow_mod]
  have small := Nat.mod_lt x (by decide : 0<8)
  interval_cases x%8 <;> decide

private theorem odd_square_mod_eight {x : ℕ} (odd : Odd x) : x^2%8=1 := by
  have one := Nat.odd_iff.mp (odd.pow (n:=2))
  rcases square_mod_eight x with h|h|h <;> omega

private theorem residue_six_nonsum {r : ℕ} (h : r%8=6) : ¬∃ x y : ℕ, r=x^2+y^2 := by
  rintro ⟨x,y,rfl⟩
  rw [Nat.add_mod] at h
  rcases square_mod_eight x with hx|hx|hx <;> rcases square_mod_eight y with hy|hy|hy <;> omega

/-- For a number congruent to 2 modulo 8, an inert prime of odd valuation
forces another. Removing that prime's full power leaves 6 modulo 8. -/
theorem second_obstruction {r p : ℕ} (hr : r%8=2) (hp : p∈r.primeFactors)
    (inert : p%4=3) (occurs : Odd (padicValNat p r)) :
    ∃ q∈r.primeFactors, p≠q ∧ q%4=3 ∧ Odd (padicValNat q r) := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have nz : r≠0 := by omega
  let m := ordCompl[p] r
  have pow3 : ordProj[p] r % 4 = 3 := by
    obtain ⟨a,ha⟩ := occurs
    rw [Nat.factorization_def r pp,ha,pow_succ,pow_mul]
    have p3 : p ≡ 3 [MOD 4] := inert
    have sq : p^2 ≡ 1 [MOD 4] := (p3.pow 2).trans (by decide)
    simpa [Nat.ModEq] using (sq.pow a).mul p3
  have rem : m%8=6 := by
    have fac : ordProj[p] r * m = r := Nat.ordProj_mul_ordCompl_eq_self r p
    have eq := congrArg (fun a : ℕ => a%8) fac
    change (ordProj[p] r*m)%8=r%8 at eq
    rw [Nat.mul_mod,hr] at eq
    have proj : ordProj[p] r%8=3 ∨ ordProj[p] r%8=7 := by omega
    rcases proj with h|h <;> rw [h] at eq <;> omega
  obtain ⟨q,hq,q3,qo⟩ := nonsum_iff.mp (residue_six_nonsum rem)
  have qprime := Nat.prime_of_mem_primeFactors hq
  have qdvd := Nat.dvd_of_mem_primeFactors hq
  have ne : p≠q := by
    rintro rfl
    exact Nat.not_dvd_ordCompl pp nz qdvd
  refine ⟨q,Nat.mem_primeFactors.mpr ⟨qprime,qdvd.trans (Nat.ordCompl_dvd r p),nz⟩,ne,q3,?_⟩
  rw [← Nat.factorization_def m qprime] at qo
  change Odd ((ordCompl[p] r).factorization q) at qo
  rwa [Nat.factorization_ordCompl,Finsupp.erase_ne ne.symm,Nat.factorization_def r qprime] at qo

/-- Each odd candidate for the third coordinate of an exceptional number
congruent to 7 modulo 8 has two distinct inert obstructions. -/
theorem two_residual_obstructions {n z : ℕ} (hn : n%8=7)
    (bad : ¬∃ x y w : ℕ, n=x^2+y^2+125*w^2) (hz : Odd z) (fits : 125*z^2≤n) :
    ∃ p∈(n-125*z^2).primeFactors, ∃ q∈(n-125*z^2).primeFactors,
      p≠q ∧ p%4=3 ∧ q%4=3 ∧ Odd (padicValNat p (n-125*z^2)) ∧
        Odd (padicValNat q (n-125*z^2)) := by
  have gap : 125*z^2%8=5 := by rw [Nat.mul_mod,odd_square_mod_eight hz]
  have rem : (n-125*z^2)%8=2 := by omega
  obtain ⟨p,hp,p3,o⟩ := residual_obstruction bad fits
  obtain ⟨q,hq,ne,q3,o'⟩ := second_obstruction rem hp p3 o
  exact ⟨p,hp,q,hq,ne,p3,q3,o,o'⟩

/-- At this congruence class it suffices to test the odd third coordinates. -/
theorem nonrepresentation_iff_odd_obstructions {n : ℕ} (hn : n%8=7) :
    (¬∃ x y z : ℕ, n=x^2+y^2+125*z^2) ↔
      ∀ z : ℕ, Odd z → 125*z^2≤n →
        ∃ p∈(n-125*z^2).primeFactors, p%4=3 ∧ Odd (padicValNat p (n-125*z^2)) := by
  constructor
  · exact fun bad _ _ fits => residual_obstruction bad fits
  · rintro cover ⟨x,y,z,hn'⟩
    have odd : Odd z := by
      by_contra ho
      have even := Nat.not_odd_iff_even.mp ho
      obtain ⟨k,rfl⟩ := even
      have zero : (k+k)^2%4=0 := by
        have h : (k+k)^2=4*k^2 := by ring
        simp [h]
      have eq := congrArg (fun a : ℕ => a%4) hn'
      change n%4 = (x^2+y^2+125*(k+k)^2)%4 at eq
      rw [Nat.add_mod,Nat.mul_mod,zero] at eq
      simp only [Nat.mul_zero,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at eq
      rw [Nat.add_mod] at eq
      rcases square_mod_eight x with h|h|h <;> rcases square_mod_eight y with g|g|g <;> omega
    exact (nonsum_iff.mpr (cover z odd (by omega))) ⟨x,y,by omega⟩

end TernaryObstructions
