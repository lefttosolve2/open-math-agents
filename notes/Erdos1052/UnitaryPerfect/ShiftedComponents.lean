import OMAReductions.R_Erdos1052_erdos_1052_R2
import OMAReductions.R_Erdos1052_erdos_1052_R1
/-!
# Shifted odd prime powers in a unitary perfect number

This argument extends the mod-three obstruction for the 19,181 core to
arbitrarily many repeated odd primes that are all 1 modulo 3. The prime and
multiplicity argument adapts a lemma in @bxzymy's public note at
https://github.com/bxzymy/open-math-agents/blob/de842c4466d41519fecf1feee036151e4d34e252/reductions/Erdos1052.erdos_1052.R2.H2.R7.H2.R1.lean .
The dyadic exclusions use explicit divisors checked by the kernel.
-/
namespace AnyCore
open Finset
private theorem prime_two_mod_three (n : ℕ) (hn : n % 3 = 2) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using induction_on_primes with
  | zero => omega
  | one => omega
  | prime_mul p m hp ih =>
    by_cases h2 : p % 3 = 2
    · exact ⟨p, hp, dvd_mul_right p m, h2⟩
    · rw [Nat.mul_mod] at hn
      have hm : m % 3 = 2 := by
        rcases (show p % 3 = 0 ∨ p % 3 = 1 by omega) with h | h <;> rw [h] at hn <;> omega
      obtain ⟨q, hq, hd, hr⟩ := ih hm
      exact ⟨q, hq, hd.mul_left p, hr⟩

theorem period_one {b t q : Nat} (hp : b^t % q = 1) (hq : 1 < q) (i : Nat) :
    b^(i*t) % q = 1 := by
  induction i with
  | zero => simp [Nat.mod_eq_of_lt hq]
  | succ i ih => rw [Nat.succ_mul, Nat.pow_add, Nat.mul_mod, ih, hp]; simp [Nat.mod_eq_of_lt hq]

theorem excluded_residue {b k d q : Nat} (hq : 1 < q) (odd : q%2=1) (bad : q%3=2)
    (at_d : (b^d+1)%q=0) (period : b^(2*d)%q=1)
    (allowed : ∀ u : Nat, u%2=1 → u%3=2 → ¬ u ∣ b^k+1) : k%(2*d) ≠ d := by
  intro h
  apply allowed q odd bad
  apply Nat.dvd_of_mod_eq_zero
  have split : k = (k/(2*d))*(2*d)+d := by
    have hs:= Nat.div_add_mod k (2*d)
    rw [Nat.mul_comm (2*d),h] at hs
    exact hs.symm
  conv => lhs; arg 1; arg 1; rw [split, Nat.pow_add]
  rw [Nat.add_mod,Nat.mul_mod,period_one period hq,Nat.one_mul,Nat.mod_mod]
  exact (Nat.add_mod _ _ _).symm.trans at_d

theorem high_nineteen {k : Nat} (high : 256 ∣ k)
    (allowed : ∀ u : Nat, u%2=1 → u%3=2 → ¬ u ∣ 19^k+1) : 8192 ∣ k := by
  have h₈ := excluded_residue (d:=256) (q:=295667201) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) allowed
  have h₉ := excluded_residue (d:=512) (q:=2191178753) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) allowed
  have h₁₀ := excluded_residue (d:=1024) (q:=3901455554561) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) allowed
  have h₁₁ := excluded_residue (d:=2048) (q:=286721) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) allowed
  have h₁₂ := excluded_residue (d:=4096) (q:=3141385388033) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) allowed
  omega

private theorem general_pair {S : Finset ℕ} {f : ℕ → ℕ} {p q x y : ℕ}
    (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) (xp : x ∣ f p) (yq : y ∣ f q) :
    x*y ∣ ∏ s ∈ S, f s := by
  have sub : ({p, q} : Finset ℕ) ⊆ S := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hp
    · rwa [Finset.mem_singleton.mp hs]
  have both := Finset.prod_dvd_prod_of_subset _ _ f sub
  rw [Finset.prod_pair hne] at both
  exact (mul_dvd_mul xp yq).trans both

/-- If all repeated odd prime bases are 1 modulo 3, each divisor of the
successor of an odd prime-power component of n has odd part free of primes 2 modulo 3. -/
theorem no_odd_component_bad_divisor {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (p2 : p ≠ 2)
    (clean : ∀ r, r.Prime → r ≠ 2 → 2 ≤ n.factorization r → r%3=1)
    {u : ℕ} (odd : u%2=1) (bad : u%3=2) : ¬u ∣ p^(n.factorization p)+1 := by
  let F := fun s : ℕ => 1+s^(n.factorization s)
  have balance : (∏ s ∈ n.primeFactors, F s) = 2*n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have cap {r : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (r3 : r%3≠1) : n.factorization r ≤ 1 := by
    by_contra! h
    exact r3 (clean _ rp r2 h)
  have mem {r : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (d : r ∣ 2*n) : r ∈ n.primeFactors := by
    have co : r.Coprime 2 := (Nat.coprime_primes rp Nat.prime_two).mpr r2
    exact Nat.mem_primeFactors.mpr ⟨rp, co.dvd_of_dvd_mul_left d, hn.2.ne'⟩
  have sq {r : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (r3 : r%3≠1) : ¬r*r ∣ 2*n := by
    intro d
    have co := (Nat.coprime_primes rp Nat.prime_two).mpr r2
    have sqn : r^2 ∣ n := by simpa [pow_two] using (co.mul_left co).dvd_of_dvd_mul_left d
    have := (rp.pow_dvd_iff_le_factorization hn.2.ne').mp sqn
    have := cap rp r2 r3
    omega
  have hit {r x : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (hx : x ∈ n.primeFactors) (dr : r ∣ F x) : r ∈ n.primeFactors :=
    mem rp r2 (balance ▸ dr.trans (Finset.dvd_prod_of_mem F hx))
  have small {r : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (r3 : r%3=2) (rm : r ∈ n.primeFactors) : 3 ∣ F r := by
    have pos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors rm)
    have := cap rp r2 (by omega : r%3 ≠ 1)
    have e : n.factorization r = 1 := by omega
    simp only [F,e,pow_one]; omega
  have no9 := sq Nat.prime_three (by decide) (by decide)
  intro d
  obtain ⟨q, hq, qu, qr⟩ := prime_two_mod_three u bad
  have q2 : q ≠ 2 := by rintro rfl; omega
  have qd : q ∣ F p := by simpa [F, Nat.add_comm] using (qu.trans d)
  have qm := hit hq q2 hp qd
  have qshift := small hq q2 qr qm
  have apositive := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors h2)
  by_cases hd : 3 ∣ F 2
  · exact no9 (balance ▸ general_pair qm h2 q2 qshift hd)
  have nr : ¬3 ∣ 2^(n.factorization 2) := Nat.prime_three.coprime_iff_not_dvd.mp ((by decide : Nat.Coprime 3 2).pow_right _)
  have res : F 2 % 3 = 2 := by dsimp [F] at hd ⊢; omega
  obtain ⟨r,hr,rd,rr⟩ := prime_two_mod_three (F 2) res
  have r2 : r ≠ 2 := by
    rintro rfl
    have := dvd_pow_self 2 apositive.ne'
    dsimp [F] at rd; omega
  by_cases eq : r = q
  · subst r
    exact sq hq q2 (by omega) (balance ▸ general_pair hp h2 p2 qd rd)
  · have rm := hit hr r2 h2 rd
    exact no9 (balance ▸ general_pair rm qm eq (small hr r2 rr rm) qshift)

/-- Under the same condition, 256 | v_19(n) forces 8192 | v_19(n). -/
theorem unrestricted_high_nineteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (clean : ∀ r, r.Prime → r ≠ 2 → 2 ≤ n.factorization r → r%3=1)
    (high : 256 ∣ n.factorization 19) : 8192 ∣ n.factorization 19 := by
  by_cases hz : n.factorization 19 = 0
  · simp [hz]
  have pd : (19:ℕ) ∣ n := by
    have hd := ((by norm_num : Nat.Prime 19).pow_dvd_iff_le_factorization (k:=1) hn.2.ne').mpr (by omega : 1 ≤ n.factorization 19)
    simpa using hd
  have p19 := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 19), pd,hn.2.ne'⟩
  have ha : 0 < n.factorization 2 := by
    by_contra! hz
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with he | he | he <;>
      rw [he] at pd <;> norm_num at pd
  have td := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1) hn.2.ne').mpr (by omega : 1 ≤ n.factorization 2)
  have p2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by simpa using td,hn.2.ne'⟩
  apply high_nineteen high
  intro u ou bu
  exact no_odd_component_bad_divisor hn p2 p19 (by decide) clean ou bu



theorem forbidden_by_period {b k d q : Nat} (hq : 1 < q)
    (at_d : (b^d+1)%q=0) (period : b^(2*d)%q=1)
    (absent : ¬ q ∣ b^k+1) : k%(2*d) ≠ d := by
  intro h
  apply absent
  apply Nat.dvd_of_mod_eq_zero
  have split : k = (k/(2*d))*(2*d)+d := by
    have hs := Nat.div_add_mod k (2*d)
    rw [Nat.mul_comm (2*d),h] at hs
    exact hs.symm
  conv => lhs; arg 1; arg 1; rw [split, Nat.pow_add]
  rw [Nat.add_mod,Nat.mul_mod,period_one period hq,Nat.one_mul,Nat.mod_mod]
  exact (Nat.add_mod _ _ _).symm.trans at_d

theorem strengthened_high_nineteen {k : Nat} (high : 256 ∣ k)
    (allowed : ∀ u : Nat, u%2=1 → u%3=2 → ¬ u ∣ 19^k+1)
    (forbidden₁ : ¬ 9509784532697089 ∣ 19^k+1)
    (forbidden₂ : ¬ 1209139201 ∣ 19^k+1) : 262144 ∣ k := by
  have h₁₃ := forbidden_by_period (d:=8192) (by decide +kernel) (by decide +kernel) (by decide +kernel) forbidden₁
  have h₁₄ := excluded_residue (d:=16384) (q:=65537) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) allowed
  have h₁₅ := forbidden_by_period (d:=32768) (by decide +kernel) (by decide +kernel) (by decide +kernel) forbidden₂
  have h₁₆ := excluded_residue (d:=65536) (q:=29616504833) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) allowed
  have h₁₇ := excluded_residue (d:=131072) (q:=52166657) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) allowed
  have h := high_nineteen high allowed
  omega

private theorem binary_pow {M : Type*} [Monoid M] (n : ℕ) (a : M) : npowBinRec n a = a ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem lucas_factors (p g : ℕ) (F : List (ℕ × ℕ))
    (primes : ∀ x ∈ F, Nat.Prime x.1)
    (certificate : (F.map (fun x => x.1 ^ x.2)).prod = p - 1 ∧
      npowBinRec (p - 1) (g : ZMod p) = 1 ∧
      ∀ x ∈ F, npowBinRec ((p - 1) / x.1) (g : ZMod p) ≠ 1) : p.Prime := by
  simp only [binary_pow] at certificate
  obtain ⟨factors, full, smaller⟩ := certificate
  apply lucas_primality p (g : ZMod p) full
  intro q hq hdiv
  rw [← factors] at hdiv
  obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  rw [(Nat.prime_dvd_prime_iff_eq hq (primes x hx)).mp (hq.dvd_of_dvd_pow hqy)]
  exact smaller x hx

set_option maxRecDepth 16000 in
private theorem prime_new_13 : Nat.Prime 9509784532697089 := by
  apply lucas_factors _ 31 [(2, 14), (3, 5), (191, 1), (631, 1), (19819, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_new_15 : Nat.Prime 1209139201 := by
  apply lucas_factors _ 31 [(2, 17), (3, 2), (5, 2), (41, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

/-- Handles an odd successor on one further level, including simple prime powers. -/
private theorem forbidden_parent {n p q r : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (two : 2 ∈ n.primeFactors)
    (p_in : p ∈ n.primeFactors) (prime : q.Prime) (q2 : q ≠ 2)
    (clean : ∀ s, s.Prime → s ≠ 2 → 2 ≤ n.factorization s → s%3=1)
    (parity : q ∣ n → Odd (n.factorization q)) (r2 : r%2=1) (r3 : r%3=2) (shift : r ∣ q+1) :
    ¬q ∣ p^(n.factorization p)+1 := by
  intro d
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have qd : q ∣ 2*n := by
    rw [← bal]
    exact (by simpa only [Nat.add_comm 1 (p^n.factorization p)] using d : q ∣ 1 + p^n.factorization p).trans
      (Finset.dvd_prod_of_mem (fun x : ℕ => 1+x^n.factorization x) p_in)
  have qn := ((Nat.coprime_primes prime Nat.prime_two).mpr q2).dvd_of_dvd_mul_left qd
  have qm := Nat.mem_primeFactors.mpr ⟨prime,qn,hn.2.ne'⟩
  have ds : q+1 ∣ q^(n.factorization q)+1 := by
    simpa only [one_pow] using (parity qn).nat_add_dvd_pow_add_pow q 1
  exact no_odd_component_bad_divisor hn two qm q2 clean r2 r3 (shift.trans ds)

/-- The full ten-level exclusion holds with arbitrarily many prime-power components.
The additional condition is automatic if the two displayed primes divide n at most once. -/
theorem general_high_nineteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (clean : ∀ r, r.Prime → r ≠ 2 → 2 ≤ n.factorization r → r%3=1)
    (parity : ∀ q ∈ [9509784532697089,1209139201], q ∣ n → Odd (n.factorization q))
    (high : 256 ∣ n.factorization 19) : 262144 ∣ n.factorization 19 := by
  by_cases hz : n.factorization 19 = 0
  · simp [hz]
  have hd := ((by norm_num : Nat.Prime 19).pow_dvd_iff_le_factorization (k:=1) hn.2.ne').mpr (by omega : 1 ≤ n.factorization 19)
  have pd : (19:ℕ) ∣ n := by simpa using hd
  have p19 := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 19),pd,hn.2.ne'⟩
  have ha : 0 < n.factorization 2 := by
    by_contra! hz
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with he | he | he <;>
      rw [he] at pd <;> norm_num at pd
  have td := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1) hn.2.ne').mpr (by omega : 1 ≤ n.factorization 2)
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by simpa using td,hn.2.ne'⟩
  apply strengthened_high_nineteen high
  · intro u hu h3
    exact no_odd_component_bad_divisor hn two p19 (by decide) clean hu h3
  · exact forbidden_parent (r:=5) hn two p19 prime_new_13 (by decide) clean (parity _ (by simp)) (by decide) (by decide) (by decide)
  · exact forbidden_parent (r:=47) hn two p19 prime_new_15 (by decide) clean (parity _ (by simp)) (by decide) (by decide) (by decide)

end AnyCore
