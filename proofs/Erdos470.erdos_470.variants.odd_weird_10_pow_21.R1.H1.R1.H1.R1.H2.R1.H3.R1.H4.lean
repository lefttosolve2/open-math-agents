import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-! The 24–26 branch follows from prime-power size. Credit: @AlexZander-666 (#167637) for the adjacent three-adic branch. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace PrimitiveAbundant

private theorem scale_identity {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p - 1) * sigma 1 (p ^ k) + 1 = p ^ (k + 1) := by
  rw [sigma_one_apply_prime_pow hp]
  have h : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  induction k with
  | zero => simp [h]
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, add_right_comm, ih, pow_succ _ (k+1)]
    calc
      _ = p ^ (k+1) * (p - 1 + 1) := by ring
      _ = _ := by rw [h]

private theorem deficient_sigma {d : ℕ} (hd : d ≠ 0) (h : d.Deficient) :
    sigma 1 d < 2 * d := by
  have hn : d ∉ d.properDivisors := fun hm =>
    (lt_irrefl d) (Nat.mem_properDivisors.mp hm).2
  unfold Nat.Deficient at h
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hd, Finset.sum_insert hn]
  omega

private theorem scale_bound (p x c s t u : ℕ) (hp : 1 < p) (hx : 0 < x)
    (ht : (p-1)*t+1=p*x) (hu : (p-1)*u+1=p*p*x)
    (ha : 2*(p*(x*c)) < u*s) (hd : t*s < 2*(x*c)) (hs : s < 2*c) :
    p*x*x < 2*(p*(x*c)) := by
  let m := p-1
  have hmp : 0 < m := by dsimp [m]; omega
  have HA := Nat.mul_lt_mul_of_pos_left ha hmp
  have HD := Nat.mul_lt_mul_of_pos_left hd hmp
  have HU := congrArg (fun z : ℕ => z*s) hu
  have HT := congrArg (fun z : ℕ => z*s) ht
  change m*t+1=p*x at ht
  change m*u+1=p*p*x at hu
  change (m*u+1)*s=(p*p*x)*s at HU
  change (m*t+1)*s=(p*x)*s at HT
  have hratio : 2*m*c < p*s := by
    by_contra! h
    have H := Nat.mul_le_mul_left (p*x) h
    nlinarith only [HA,HU,H,Nat.zero_le s]
  have H := Nat.mul_le_mul_left x (show 2*m*c+1 ≤ p*s by omega)
  have hxs : x<s := by nlinarith only [HD,HT,H]
  calc
    p*x*x < (p*x)*(2*c) := Nat.mul_lt_mul_of_pos_left (hxs.trans hs) (Nat.mul_pos (by omega) hx)
    _ = _ := by ring

/-- A primitive abundant number has a quadratic size cost for every prime-power divisor. -/
theorem exponent_bound {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hk : n.factorization p = k+1) (ha : n.Abundant)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) :
    p ^ (2*k+1) < 2*n := by
  have hp1 := hp.one_lt
  let c : ℕ := n / p ^ n.factorization p
  let x : ℕ := p ^ k
  have hc : 0 < c := Nat.ordCompl_pos p hn
  have hcop : Nat.Coprime p c := Nat.coprime_ordCompl hp hn
  have hnc : n = p ^ (k + 1) * c := by
    have H : p ^ n.factorization p * c = n := Nat.ordProj_mul_ordCompl_eq_self n p
    rw [hk] at H
    exact H.symm
  have hx : 0 < x := pow_pos hp.pos _
  have hnxc : n = p*(x*c) := by rw [hnc,pow_succ]; dsimp [x]; ring
  have hcp : c ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hnxc]
    refine ⟨⟨p*x, by ring⟩, ?_⟩
    have h : c ≤ x*c := by
      simpa using Nat.mul_le_mul_right c (show 1 ≤ x by omega)
    exact h.trans_lt (by
      simpa using Nat.mul_lt_mul_of_pos_right hp1 (Nat.mul_pos hx hc))
  have hdp : x*c ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hnxc]
    exact ⟨⟨p, by ring⟩, by
      simpa using Nat.mul_lt_mul_of_pos_right hp1 (Nat.mul_pos hx hc)⟩
  have Hdef := deficient_sigma (Nat.mul_pos hx hc).ne' (hd _ hdp)
  change sigma 1 (p^k*c) < 2*(x*c) at Hdef
  rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left k)] at Hdef
  have HAb := Nat.abundant_iff_sum_divisors.mp ha
  rw [← sigma_one_apply, hnc, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left (k+1)),
    ← hnc, hnxc] at HAb
  have HT : (p-1)*sigma 1 (p^k)+1=p*x := by simpa [x,pow_succ'] using scale_identity hp k
  have HU : (p-1)*sigma 1 (p^(k+1))+1=p*p*x := by
    rw [scale_identity hp (k+1),pow_succ',pow_succ' p k]
    simp only [x,mul_assoc]
  have H := scale_bound p x c (sigma 1 c) (sigma 1 (p^k)) (sigma 1 (p^(k+1)))
    hp1 hx HT HU HAb Hdef (deficient_sigma hc.ne' (hd _ hcp))
  rw [show 2*k+1=k+k+1 by omega,pow_succ',pow_add]
  rwa [show p * (p^k*p^k)=p*x*x by unfold x; ring, hnxc]

end PrimitiveAbundant

namespace PrimitiveAbundant

theorem forbid_exponent {n p j N : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hj : 0 < j)
    (hbound : n < N) (ha : n.Abundant)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hcost : 2*N ≤ p^(2*j-1)) : n.factorization p < j := by
  by_contra! h
  obtain ⟨k,hk⟩ : ∃ k, n.factorization p = k+1 :=
    ⟨n.factorization p-1, by omega⟩
  have H := exponent_bound hn hp hk ha hd
  have HM := Nat.pow_le_pow_right hp.pos (show 2*j-1 ≤ 2*k+1 by omega)
  omega

end PrimitiveAbundant

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro b q h24 _ hb hq _ _ _
  dsimp only
  intro hbound _ ha hd
  have hb0 : b ≠ 0 := by omega
  have hn : b * q ≠ 0 := mul_ne_zero hb0 hq.ne_zero
  have p3 : Nat.Prime 3 := by decide
  have hpow : (3 : ℕ) ^ 24 ∣ b := (p3.pow_dvd_iff_le_factorization hb0).2 h24
  have he : 24 ≤ (b * q).factorization 3 :=
    (p3.pow_dvd_iff_le_factorization hn).1 (hpow.trans (dvd_mul_right b q))
  have hl := PrimitiveAbundant.forbid_exponent (j:=24) hn p3 (by decide)
    hbound ha hd (by decide)
  exact False.elim ((not_lt_of_ge he) hl)
