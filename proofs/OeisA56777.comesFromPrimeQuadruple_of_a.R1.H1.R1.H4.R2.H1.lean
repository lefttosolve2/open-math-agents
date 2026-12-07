import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H4_R2
import Mathlib

namespace TotientSigma

open scoped ArithmeticFunction.sigma

theorem totient_sigma_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    (p ^ a).totient * σ 1 (p ^ a) + p ^ (a - 1) = (p ^ a) ^ 2 := by
  have hp₁ : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  have hgeom : (p - 1) * (∑ i ∈ Finset.range (a + 1), p ^ i) + 1 = p ^ (a + 1) := by
    simpa only [hp₁, mul_comm (p - 1)] using geom_sum_mul_add (p - 1) (a + 1)
  calc
    _ = p ^ (a - 1) * p ^ (a + 1) := by
      rw [Nat.totient_prime_pow hp ha, ArithmeticFunction.sigma_one_apply_prime_pow hp]
      simpa only [mul_add, mul_one, mul_assoc] using
        congrArg (fun x : ℕ => p ^ (a - 1) * x) hgeom
    _ = _ := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega

private theorem totient_sigma_mul {x y : ℕ} (h : x.Coprime y) :
    (x * y).totient * σ 1 (x * y) = (x.totient * σ 1 x) * (y.totient * σ 1 y) := by
  rw [Nat.totient_mul h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]
  ring

theorem totient_sigma_le_sq (n : ℕ) : n.totient * σ 1 n ≤ n ^ 2 := by
  refine Nat.recOnPosPrimePosCoprime (motive := fun n => n.totient * σ 1 n ≤ n ^ 2)
    ?_ (by simp) (by simp) ?_ n
  · intro p a hp ha
    have h := totient_sigma_prime_pow hp ha
    omega
  · intro x y _ _ h hx hy
    rw [totient_sigma_mul h, mul_pow]
    exact Nat.mul_le_mul hx hy

theorem local_bound {n p a : ℕ} (hn : 0 < n) (hp : p.Prime)
    (ha : n.factorization p = a) (hapos : 0 < a) :
    n ^ 2 + (n.totient * σ 1 n) * p ^ (a + 1) ≤ n ^ 2 * p ^ (a + 1) := by
  let m := n / p ^ a
  have hsplit : p ^ a * m = n := by
    simpa only [m, ← ha] using Nat.ordProj_mul_ordCompl_eq_self n p
  have hm : p.Coprime m := by
    simpa only [m, ← ha] using Nat.coprime_ordCompl hp hn.ne'
  have hproduct : n.totient * σ 1 n ≤ ((p ^ a).totient * σ 1 (p ^ a)) * m ^ 2 := by
    conv_lhs => rw [← hsplit, totient_sigma_mul (hm.pow_left a)]
    exact Nat.mul_le_mul_left _ (totient_sigma_le_sq m)
  have hpow : p ^ (a - 1) * p ^ (a + 1) = (p ^ a) ^ 2 := by
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  have hlocal := congrArg (fun x : ℕ => x * p ^ (a + 1)) (totient_sigma_prime_pow hp hapos)
  simp only [add_mul, hpow] at hlocal
  calc
    n ^ 2 + (n.totient * σ 1 n) * p ^ (a + 1) ≤
        n ^ 2 + ((p ^ a).totient * σ 1 (p ^ a) * m ^ 2) * p ^ (a + 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hproduct) _
    _ = ((p ^ a).totient * σ 1 (p ^ a) * p ^ (a + 1) + (p ^ a) ^ 2) * m ^ 2 := by
      rw [← hsplit, mul_pow]
      ring
    _ = n ^ 2 * p ^ (a + 1) := by
      rw [hlocal, ← hsplit, mul_pow]
      ring

end TotientSigma

namespace TotientSigma

open scoped ArithmeticFunction.sigma

private theorem prime_pow_totient_sigma_scaled_le {p k c : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hc : c + 1 ≤ p ^ (k + 1)) :
    c * (p ^ k) ^ 2 ≤ (c + 1) * ((p ^ k).totient * σ 1 (p ^ k)) := by
  have hscale : (c + 1) * p ^ (k - 1) ≤ (p ^ k) ^ 2 := calc
    _ ≤ p ^ (k + 1) * p ^ (k - 1) := Nat.mul_le_mul_right _ hc
    _ = _ := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
  have heq := congrArg (fun x : ℕ => (c + 1) * x) (totient_sigma_prime_pow hp hk)
  simp only [mul_add, add_mul, one_mul] at hscale heq ⊢
  omega

private theorem sigma_prime_pow_scaled_le {p c : ℕ} (hp : p.Prime) (hc : c ≤ p - 1)
    (k : ℕ) : c * σ 1 (p ^ k) ≤ (c + 1) * p ^ k := by
  have hp₁ : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  have hgeom : (p - 1) * (∑ i ∈ Finset.range k, p ^ i) + 1 = p ^ k := by
    simpa only [hp₁, mul_comm (p - 1)] using geom_sum_mul_add (p - 1) k
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ, mul_add,
    add_mul, one_mul]
  have hsum := Nat.mul_le_mul_right (∑ i ∈ Finset.range k, p ^ i) hc
  omega

private theorem coprime_three_pow_q_pow {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q)
    (k l : ℕ) : (3 ^ k).Coprime (q ^ l) := by
  have h : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).2 (by omega)
  exact (h.pow_left k).pow_right l

theorem two_prime_totient_sigma_lower {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) (a b : ℕ) :
    let M := 3 ^ (a + 2) * q ^ (b + 1)
    94 * M ^ 2 ≤ 100 * (M.totient * σ 1 M) := by
  let x : ℕ := 3 ^ (a + 2)
  let y : ℕ := q ^ (b + 1)
  change 94 * (x * y) ^ 2 ≤ 100 * ((x * y).totient * σ 1 (x * y))
  have hcop : x.Coprime y := coprime_three_pow_q_pow hq hq7 _ _
  have h3 : 27 ≤ 3 ^ (a + 2 + 1) := by
    change 3 ^ 3 ≤ 3 ^ (a + 2 + 1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hq49 : 49 ≤ q ^ (b + 1 + 1) := calc
    49 = 7 ^ 2 := rfl
    _ ≤ q ^ 2 := Nat.pow_le_pow_left hq7 2
    _ ≤ _ := Nat.pow_le_pow_right hq.pos (by omega)
  have hx : 26 * x ^ 2 ≤ 27 * (x.totient * σ 1 x) :=
    prime_pow_totient_sigma_scaled_le Nat.prime_three (by omega) h3
  have hy : 48 * y ^ 2 ≤ 49 * (y.totient * σ 1 y) :=
    prime_pow_totient_sigma_scaled_le hq (by omega) hq49
  have hscaled : 1248 * (x * y) ^ 2 ≤ 1323 * ((x * y).totient * σ 1 (x * y)) := by
    rw [Nat.totient_mul hcop, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      mul_pow]
    convert Nat.mul_le_mul hx hy using 1 <;> ring
  omega

theorem two_prime_sigma_le {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) (a b : ℕ) :
    let M := 3 ^ (a + 2) * q ^ (b + 1)
    σ 1 M ≤ 2 * M := by
  let x : ℕ := 3 ^ (a + 2)
  let y : ℕ := q ^ (b + 1)
  change σ 1 (x * y) ≤ 2 * (x * y)
  have hcop : x.Coprime y := coprime_three_pow_q_pow hq hq7 _ _
  have hx : 2 * σ 1 x ≤ 3 * x := sigma_prime_pow_scaled_le Nat.prime_three (by decide) _
  have hy : 6 * σ 1 y ≤ 7 * y := sigma_prime_pow_scaled_le hq (by omega) _
  have hscaled : 12 * σ 1 (x * y) ≤ 21 * (x * y) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    convert Nat.mul_le_mul hx hy using 1 <;> ring
  omega

end TotientSigma

namespace TotientSigma

open scoped ArithmeticFunction.sigma

theorem lower_bound {n : ℕ} (hn : 0 < n) (hdiv : 9 ∣ n + 12) :
    9 * n.totient * σ 1 n ≤ 8 * n ^ 2 := by
  obtain ⟨k, hk⟩ := hdiv
  have hthree : 3 ∣ n := by omega
  have hnine : ¬ 9 ∣ n := by omega
  have hp := Nat.prime_three
  have hpos := (hp.dvd_iff_one_le_factorization hn.ne').mp hthree
  have hlt : ¬ 2 ≤ n.factorization 3 := by
    intro h
    exact hnine ((hp.pow_dvd_iff_le_factorization hn.ne').mpr h)
  have ha : n.factorization 3 = 1 := by omega
  have hlocal := local_bound hn hp ha Nat.one_pos
  change n ^ 2 + (n.totient * σ 1 n) * 9 ≤ n ^ 2 * 9 at hlocal
  rw [mul_assoc]
  omega

end TotientSigma

namespace TotientSigma
open scoped ArithmeticFunction.sigma

private theorem small_table : ∀ j : Fin 112,
    let n := 9*j.val-12
    ¬ (n.totient + 12 = (n+12).totient ∧ σ 1 n + 12 = σ 1 (n+12)) := by
  set_option maxRecDepth 8000 in
  set_option maxHeartbeats 8000000 in
  decide +kernel

theorem no_small {n : ℕ} (ha : OeisA56777.A n) (hd : 9 ∣ n+12) (hn : n+12 ≤ 1000) : False := by
  obtain ⟨j,hj⟩ := hd
  have h := small_table ⟨j,by omega⟩
  dsimp only at h
  rw [show 9*j-12=n by omega] at h
  exact h ⟨ha.2.2.1.symm,ha.2.2.2.symm⟩

theorem no_large {n : ℕ} (ha : OeisA56777.A n) (hb : 1000 < n+12)
    (hL : 9*n.totient*σ 1 n ≤ 8*n^2)
    (hU : 94*(n+12)^2 ≤ 100*(n+12).totient*σ 1 (n+12))
    (hS : σ 1 (n+12) ≤ 2*(n+12)) : False := by
  obtain ⟨_,_,hφ,hσ⟩ := ha
  rw [hφ,hσ] at hU; rw [hσ] at hS
  have ht := Nat.totient_le n
  nlinarith only [hU,hL,hS,ht, Nat.zero_le ((n-988)*n),
    Nat.mul_le_mul_right n (show 988 ≤ n by omega),hb]

end TotientSigma

open TotientSigma

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H4_R2.H1 := by
  intro n q a b hA hq h7 heq
  have hd : 9 ∣ n+12 := by rw [heq, pow_add]; exact ⟨3^a*q^(b+1), by ring⟩
  by_cases h : n+12 ≤ 1000
  · exact no_small hA hd h
  · apply no_large hA (by omega) (lower_bound (by have := hA.2.1; omega) hd)
    · simpa only [heq, mul_assoc] using two_prime_totient_sigma_lower hq h7 a b
    · simpa only [heq] using two_prime_sigma_le hq h7 a b
