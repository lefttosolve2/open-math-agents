import OMAReductions.R_OeisA242174_conjecture_1_R1

/- A primorial obstruction for smooth fourth-order Franel numbers.
Credit: @billylubanski. -/

namespace OMA.R_OeisA242174_conjecture_1_R1_H1_R2

open OeisA242174 Finset OMA.R_OeisA242174_conjecture_1_R1

/-- The contribution beyond the first copy of each prime up to the cutoff.
Neither smoothness nor a condition on larger prime divisors is required. -/
def H1 : Prop := ∀ n : ℕ, 1024 < n →
    (∏ p ∈ Nat.primesLE (4*(n-1)+1), p ^ ((franel 4 n).factorization p - 1)) ^ 3 ≤ 2 ^ n

/-- A bound on the distinct prime divisors above the automatic range and
below the cutoff that have appeared earlier. Multiplicities do not enter. -/
def H2 : Prop := ∀ n : ℕ, 1024 < n →
    (∏ p ∈ Nat.primesLE (4*(n-1)+1) with
      4*n/3 < p ∧ p ∣ franel 4 n ∧ p ∣ ∏ i ∈ range n, franel 4 i, p) ^ 3 ≤ 2 ^ n

theorem growth (n : ℕ) (hn : 17 ≤ n) : 11 ^ n < franel 4 n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    have hcoef : 11*(17+m+1)^3 <
        2*(2*(17+m)+1)*(3*(17+m)^2+3*(17+m)+1) := by
      ring_nf
      omega
    have hrec := fourth_order_recurrence (16+m)
    rw [show 16+m+2=17+m+1 by omega, show 16+m+1=17+m by omega] at hrec
    apply lt_of_mul_lt_mul_left' (a := (17+m+1)^3)
    rw [hrec, pow_succ]
    calc
      _ = (11*(17+m+1)^3) * 11^(17+m) := by ring
      _ < (2*(2*(17+m)+1)*(3*(17+m)^2+3*(17+m)+1)) * franel 4 (17+m) :=
        Nat.mul_lt_mul_of_lt_of_lt hcoef ih
      _ ≤ _ := Nat.le_add_right _ _

/-- Cover a positive smooth integer by its excess multiplicities and two
squarefree factors. The only required information about P is divisibility
by the medium primes of x. -/
theorem cover (x P t C : ℕ) (hx : x ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ C)
    (hold : ∀ p : ℕ, p.Prime → t < p → p ∣ x → p ∣ P) :
    x ∣ (∏ p ∈ Nat.primesLE C, p ^ (x.factorization p - 1)) *
      (primorial t * ∏ p ∈ Nat.primesLE C with t < p ∧ p ∣ x ∧ p ∣ P, p) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  by_cases hk : k = 0
  · simp [hk]
  have hpx := (dvd_pow_self p hk).trans hd
  have hmem := Nat.mem_primesLE.mpr ⟨hs p hp hpx,hp⟩
  have hk' := (hp.pow_dvd_iff_le_factorization hx).mp hd
  have hpow := (pow_dvd_pow p (Nat.sub_le_sub_right hk' 1)).trans
    (dvd_prod_of_mem (fun q => q ^ (x.factorization q - 1)) hmem)
  rw [show p^k=p^(k-1)*p by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]]
  apply mul_dvd_mul hpow
  by_cases hlo : p ≤ t
  · exact dvd_mul_of_dvd_left (hp.dvd_primorial_iff.mpr hlo) _
  · have hhi := Nat.lt_of_not_ge hlo
    exact dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun q : ℕ => q) (mem_filter.mpr ⟨hmem,hhi,hpx,hold p hp hhi hpx⟩)) _

theorem budget (n a b : ℕ) (ha : a^3 ≤ 2^n) (hb : b^3 ≤ 2^n) :
    a * (primorial (4*n/3) * b) ≤ 11^n := by
  have hprime : (primorial (4*n/3))^3 ≤ (4^4)^n := by
    calc
      _ ≤ (4^(4*n/3))^3 := Nat.pow_le_pow_left (primorial_le_four_pow _) _
      _ ≤ (4^4)^n := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [mul_pow,mul_pow]
  calc
    _ ≤ 2^n * ((4^4)^n * 2^n) := Nat.mul_le_mul ha (Nat.mul_le_mul hprime hb)
    _ = (2*(4^4*2))^n := by rw [mul_pow,mul_pow]
    _ ≤ (11^3)^n := Nat.pow_le_pow_left (by decide) _
    _ = (11^n)^3 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]

theorem main : H1 → H2 → OMA.R_OeisA242174_conjecture_1_R1.H1 := by
  intro hm hd n hn hs
  by_contra! hbad
  let x := franel 4 n
  let C := 4*(n-1)+1
  let P := ∏ i ∈ range n, franel 4 i
  let a := ∏ p ∈ Nat.primesLE C, p ^ (x.factorization p - 1)
  let b := ∏ p ∈ Nat.primesLE C with 4*n/3 < p ∧ p ∣ x ∧ p ∣ P, p
  have hx : 0 < x := lt_of_le_of_lt (Nat.zero_le _) (growth n (by omega))
  have hcover : x ∣ a * (primorial (4*n/3) * b) := by
    apply cover x P (4*n/3) C hx.ne' hs
    intro p hp hhi hpx
    obtain ⟨k,_,hkn,hpk⟩ := hbad p hp (by omega) (hs p hp hpx) hpx
    exact hpk.trans (dvd_prod_of_mem (franel 4) (mem_range.mpr hkn))
  have ha : 0 < a := prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primesLE hp).pos _
  have hb : 0 < b := prod_pos fun p hp =>
    (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos
  have hpos := Nat.mul_pos ha (Nat.mul_pos (primorial_pos (4*n/3)) hb)
  exact (growth n (by omega)).not_ge
    ((Nat.le_of_dvd hpos hcover).trans (budget n a b (hm n hn) (hd n hn)))

end OMA.R_OeisA242174_conjecture_1_R1_H1_R2
