import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1_H2_R1

/-!
# Two complementary shifts for a common prime power
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

After stripping powers of two, let m be odd, d=p^(k+1) divide m,
and p divide the effective totient F. Put t=φ(d)F. If m<2t,
look at m+t and 2t−m. Any prime q≠p dividing m+t gives the
witness (q−1)t−m, divisible by dq. For q≠p dividing 2t−m,
that number itself is a witness. Failure therefore forces both
numbers to be powers of p, yet their sum is 3t. Modulo p−1 this
is impossible for p≥5. For p=3 use that 8 divides t and neither
1 nor 3 modulo 8 is the negative of a power of three.
-/

namespace SunDouble
open Finset

open private OMA.R_mo_303516_R1.few_primes from OMAReductions.R_mo_303516_R1

private theorem two_power {m k : ℕ} (ho : Odd m) (hk : k ≤ m.primeFactors.card) :
    2^k ∣ m.totient := by
  have each (p : ℕ) (hp : p ∈ m.primeFactors) : 2 ∣ p-1 := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 2 := by
      intro e
      exact ho.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors hp)
    rw [← Nat.totient_prime prime]
    exact (Nat.totient_even (by have := prime.two_le; omega : 2 < p)).two_dvd
  have dv := Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun p => p-1) each
  rw [Finset.prod_const] at dv
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 2 hk) dv) _

private theorem residue (x e : ℕ) (hx : x%2 = 1) :
    (x^e)%8 = if e%2 = 0 then 1 else x%8 := by
  have sq : x*x%8 = 1 := by
    rw [Nat.mul_mod]
    have : x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 5 ∨ x%8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [h]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases he : e%2 = 0
    · rw [if_pos he, if_neg (by omega : (e+1)%2 ≠ 0), one_mul, Nat.mod_mod]
    · rw [if_neg he, if_pos (by omega : (e+1)%2 = 0), ← Nat.mul_mod, sq]

private theorem incompatible {p k m F : ℕ} (hp : p.Prime) (ne : p≠2)
    (four : 4 ∣ F) (a b : ℕ)
    (left : m+(p^(k+1)).totient*F=p^a)
    (right : m+p^b=2*((p^(k+1)).totient*F)) : False := by
  rw [Nat.totient_prime_pow_succ hp k] at left right
  have sz := hp.two_le
  by_cases e : p=3
  · subst p
    have d : 8 ∣ 3^k*(3-1)*F := by
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left 2 four) _
    have r := residue 3 a (by decide)
    have s := residue 3 b (by decide)
    split_ifs at r s <;> norm_num at r s <;> omega
  have hi : 4 ≤ p := by omega
  have dv : p-1 ∣ p^k*(p-1)*F := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have d : p-1 ∣ p^a+p^b := by
    rw [show p^a+p^b=3*(p^k*(p-1)*F) by omega]
    exact dvd_mul_of_dvd_right dv _
  have unit : p ≡ 1 [MOD p-1] := by
    have e' : 1+(p-1) ≡ 1 [MOD p-1] := Nat.add_modEq_left_iff.mpr (dvd_refl _)
    rwa [show 1+(p-1)=p by omega] at e'
  have q := (unit.pow a).add (unit.pow b)
  rw [one_pow,one_pow] at q
  have small : p-1 ∣ 2 := Nat.modEq_zero_iff_dvd.mp
    (q.symm.trans (Nat.modEq_zero_iff_dvd.mpr d))
  have := Nat.le_of_dvd (by decide : 0 < 2) small
  omega

set_option maxHeartbeats 600000 in
private theorem solve_odd {m F p k : ℕ} (ho : Odd m) (four : 4 ∣ F)
    (hp : p.Prime) (ne : p ≠ 2) (dm : p^(k+1) ∣ m) (df : p ∣ F)
    (lt : m < 2*(p^(k+1)).totient*F) :
    ∃ n : ℕ, 0 < n ∧ (m+n) ∣ F*n.totient := by
  by_contra none
  let d := p^(k+1)
  let t := d.totient*F
  have bound : m < 2*t := by rw [mul_assoc] at lt; exact lt
  have even : 2 ∣ t := dvd_mul_of_dvd_right (by omega : 2 ∣ F) _
  have odd := ho.not_two_dvd_nat
  have dt : d ∣ t := by
    dsimp [t,d]
    rw [Nat.totient_prime_pow_succ hp k,pow_succ,mul_assoc]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right df _)
  have common {n q : ℕ} (hq : q.Prime) (neq : q ≠ p) (dn : d ∣ n) (qn : q ∣ n) :
      (q-1)*d.totient ∣ n.totient := by
    have cop : q.Coprime d := ((Nat.coprime_primes hq hp).mpr neq).pow_right _
    have raw := Nat.totient_dvd_of_dvd (cop.mul_dvd_of_dvd_of_dvd qn dn)
    rwa [Nat.totient_mul cop,Nat.totient_prime hq] at raw
  obtain ⟨a,ha⟩ : ∃ a : ℕ, m+t=p^a := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro q hq dv
    by_contra neq
    have q2 : ¬ 2 ∣ q := fun e => (by omega : ¬ 2 ∣ m+t) (e.trans dv)
    have low := hq.two_le
    have high : m < (q-1)*t := bound.trans_le (Nat.mul_le_mul_right t (by omega))
    let n := (q-1)*t-m
    have dn : d ∣ n := Nat.dvd_sub (dvd_mul_of_dvd_right dt _) dm
    have qn : q ∣ n := by
      have h := Nat.dvd_sub (dvd_mul_right q t) dv
      rwa [show n=q*t-(m+t) by dsimp [n]; rw [Nat.sub_mul,one_mul]; omega]
    have phi := common hq neq dn qn
    apply none
    refine ⟨n,by dsimp [n]; omega,?_⟩
    rw [show m+n=(q-1)*t by dsimp [n]; omega]
    dsimp [t]
    rw [← mul_assoc,mul_comm _ F]
    exact Nat.mul_dvd_mul_left _ phi
  obtain ⟨b,hb⟩ : ∃ b : ℕ, 2*t-m=p^b := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro q hq dv
    by_contra neq
    have q2 : ¬ 2 ∣ q := fun e => (by omega : ¬ 2 ∣ 2*t-m) (e.trans dv)
    have phi := common hq neq (Nat.dvd_sub (dvd_mul_of_dvd_right dt 2) dm) dv
    have two : 2*d.totient ∣ (2*t-m).totient :=
      (Nat.mul_dvd_mul (by omega : 2 ∣ q-1) (dvd_refl d.totient)).trans phi
    apply none
    refine ⟨2*t-m,by omega,?_⟩
    rw [Nat.add_sub_of_le bound.le]
    have dv := Nat.mul_dvd_mul_left F two
    rw [mul_comm F (2*d.totient),mul_assoc 2 d.totient] at dv
    exact dv
  exact incompatible (k:=k) hp ne four a b ha (by change m+p^b=2*t; omega)
private theorem big {s : ℕ} (ho : Odd s) (lo : 2*s.totient ≤ s) : 42 < s := by
  by_contra! sm
  exact (by decide +kernel : ∀ i : Fin 43, i.val%2=1 → ¬ 2*i.val.totient ≤ i.val)
    ⟨s,by omega⟩ (Nat.odd_iff.mp ho) lo

private theorem lift {s F : ℕ} (phi : (2*s).totient=2*F)
    (w : ∃ n : ℕ, 0 < n ∧ (s+n) ∣ F*n.totient) :
    ∃ n : ℕ, 0 < n ∧ (2*s+n) ∣ (2*s).totient*n.totient := by
  obtain ⟨n,hn,dv⟩ := w
  refine ⟨2*n,by omega,?_⟩
  rw [phi,← Nat.mul_add,mul_assoc]
  exact Nat.mul_dvd_mul_left 2 (dv.trans (Nat.mul_dvd_mul_left F
    (Nat.totient_dvd_of_dvd (dvd_mul_left n 2))))

private theorem eight {s : ℕ} (ho : Odd s) (lo : 2*s.totient ≤ s) :
    8 ∣ s.totient := by
  have high := big ho lo
  have many : 3 ≤ s.primeFactors.card := by
    by_contra! sm
    have h := OMA.R_mo_303516_R1.few_primes (by omega) ho (by omega)
    omega
  exact two_power ho many

theorem close : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro m _hm lo
  clear _hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro p k pr ne dm df lt
    have cop := (pr.odd_of_ne_two ne).coprime_two_right
    rcases Nat.even_or_odd m with he|ho
    · obtain ⟨s,rfl⟩ := he.two_dvd
      have ds := (cop.pow_left (k+1)).dvd_of_dvd_mul_left dm
      rcases Nat.even_or_odd s with se|so
      · have phi := Nat.totient_two_mul_of_even se
        rw [phi] at lo df lt
        have pos : s ≠ 0 := by intro e; subst s; simp at lt
        apply lift phi
        apply ih s (by omega) (by omega) p k pr ne ds (cop.dvd_of_dvd_mul_left df)
        rw [mul_left_comm] at lt
        omega
      · have phi := Nat.totient_two_mul_of_odd so
        have d := eight so (by omega)
        have half : (2*s).totient=2*(s.totient/2) := by omega
        rw [half] at df lt
        apply lift half
        apply solve_odd so (by omega) pr ne ds (cop.dvd_of_dvd_mul_left df)
        rw [mul_left_comm] at lt
        omega
    · have d := eight ho (by omega)
      exact solve_odd ho (by omega) pr ne dm df lt

end SunDouble

theorem OMA.solution : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1.H1 := SunDouble.close
