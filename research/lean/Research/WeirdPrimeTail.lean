import Mathlib

/-! Excluding weird numbers whose first four prime factors are 3, 5, 7, 11
to exponent one and whose four remaining distinct primes start at 1523.
The two abundant squarefree cores both have explicit pseudoperfect witnesses. -/

namespace FourPrimeTail
open Finset ArithmeticFunction
private theorem index_nonneg (n : ℕ) : 0 ≤ n.abundancyIndex := by
  unfold Nat.abundancyIndex
  positivity

private theorem index_mul {a b : ℕ} (h : a.Coprime b) :
    (a*b).abundancyIndex = a.abundancyIndex*b.abundancyIndex := by
  unfold Nat.abundancyIndex
  push_cast
  rw [←Nat.cast_sum, h.sum_divisors_mul]
  push_cast
  ring

theorem power_index_bound {p t : ℕ} (hp : p.Prime) (lo : 1 < t) (h : t ≤ p) (e : ℕ) :
    (p^e).abundancyIndex ≤ (t:ℚ)/(t-1) := by
  have p1 := hp.one_lt
  have sum := geom_sum_mul_add (p-1) (e+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ] at sum
  have hsum : (∑ j ∈ range (e+1), p^j) * (p-1) ≤ p^e*p := by omega
  have qsum : ((∑ j ∈ range (e+1), p^j : ℕ) : ℚ)*((p:ℚ)-1) ≤ (p:ℚ)^e*p := by
    have rc := (show ((∑ j ∈ range (e+1), p^j : ℕ) : ℚ)*((p-1:ℕ):ℚ) ≤ (p:ℚ)^e*p by exact_mod_cast hsum)
    simpa [Nat.cast_sub (by omega : 1 ≤ p)] using rc
  have pos : 0 < (p:ℚ)-1 := sub_pos.mpr (by exact_mod_cast p1)
  have pt : 0 < (t:ℚ)-1 := sub_pos.mpr (by exact_mod_cast lo)
  have pp : 0 < (p:ℚ)^e := pow_pos (by exact_mod_cast hp.pos) _
  calc
    (p^e).abundancyIndex ≤ (p:ℚ)/(p-1) := by
      unfold Nat.abundancyIndex
      rw [←ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp]
      rw [Nat.cast_pow]
      apply (div_le_div_iff₀ pp pos).mpr
      simpa only [mul_comm (p:ℚ)] using qsum
    _ ≤ _ := by
      apply (div_le_div_iff₀ pos pt).mpr
      have hq : (t:ℚ) ≤ p := by exact_mod_cast h
      nlinarith only [hq]

private theorem copy_big_coprime {p : ℕ} (hp : p.Prime) (h : 1155 < p) : Nat.Coprime 1155 p := by
  apply Nat.Coprime.symm
  exact hp.coprime_iff_not_dvd.mpr fun dv => (Nat.le_of_dvd (by decide) dv).not_gt h

/-- The four new primes are pairwise coprime and coprime to 1155. -/
theorem index_factorization {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (start : 1155 < p) (pq : p < q) (qr : q < r) (rs : r < s) (a b c d : ℕ) :
    (1155*p^a*q^b*r^c*s^d).abundancyIndex = (2304/1155:ℚ) *
      (p^a).abundancyIndex * (q^b).abundancyIndex * (r^c).abundancyIndex * (s^d).abundancyIndex := by
  have u1 : Nat.Coprime 1155 (p^a) := (copy_big_coprime hp (by omega)).pow_right _
  have u2 : Nat.Coprime (1155*p^a) (q^b) := Nat.Coprime.mul_left
    ((copy_big_coprime hq (by omega)).pow_right _) (((Nat.coprime_primes hp hq).mpr pq.ne).pow _ _)
  have u3 : Nat.Coprime (1155*p^a*q^b) (r^c) := Nat.Coprime.mul_left
    (Nat.Coprime.mul_left ((copy_big_coprime hr (by omega)).pow_right _) (((Nat.coprime_primes hp hr).mpr (by omega)).pow _ _))
    (((Nat.coprime_primes hq hr).mpr qr.ne).pow _ _)
  have u4 : Nat.Coprime (1155*p^a*q^b*r^c) (s^d) := Nat.Coprime.mul_left
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((copy_big_coprime hs (by omega)).pow_right _)
      (((Nat.coprime_primes hp hs).mpr (by omega)).pow _ _))
      (((Nat.coprime_primes hq hs).mpr (by omega)).pow _ _)) (((Nat.coprime_primes hr hs).mpr rs.ne).pow _ _)
  rw [index_mul u4,index_mul u3,index_mul u2,index_mul u1]
  have initial : Nat.abundancyIndex 1155 = 2304/1155 := by decide +kernel
  rw [initial]

/-- Multiply the prime-power abundancy bounds at four specified lower endpoints. -/
theorem index_envelope {p q r s i j k l : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (start : 1155 < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hi : 1 < i) (hj : 1 < j) (hk : 1 < k) (hl : 1 < l)
    (lp : i ≤ p) (lq : j ≤ q) (lr : k ≤ r) (ls : l ≤ s) (a b c d : ℕ) :
    (1155*p^a*q^b*r^c*s^d).abundancyIndex ≤ (2304/1155:ℚ) *
      ((i:ℚ)/((i:ℚ)-1)) * ((j:ℚ)/((j:ℚ)-1)) * ((k:ℚ)/((k:ℚ)-1)) * ((l:ℚ)/((l:ℚ)-1)) := by
  rw [index_factorization hp hq hr hs start pq qr rs a b c d]
  have A := power_index_bound hp hi lp a
  have B := power_index_bound hq hj lq b
  have C := power_index_bound hr hk lr c
  have D := power_index_bound hs hl ls d
  have m0 : (0:ℚ) ≤ 2304/1155 := by norm_num
  have ratio (u : ℕ) (hu : 1 < u) : 0 ≤ (u:ℚ)/((u:ℚ)-1) :=
    div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hu.le))
  have m1 := mul_le_mul_of_nonneg_left A m0
  have m2 := mul_le_mul m1 B (index_nonneg _) (mul_nonneg m0 (ratio i hi))
  have m3 := mul_le_mul m2 C (index_nonneg _) (mul_nonneg (mul_nonneg m0 (ratio i hi)) (ratio j hj))
  exact mul_le_mul m3 D (index_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg m0 (ratio i hi)) (ratio j hj)) (ratio k hk))

/-- A positive multiple of a pseudoperfect number remains pseudoperfect. -/
theorem pseudoperfect_of_dvd {m n : ℕ} (hm : m.Pseudoperfect) (hn : 0 < n) (dvd : m ∣ n) :
    n.Pseudoperfect := by
  obtain ⟨c,rfl⟩ := dvd
  obtain ⟨_,S,sub,total⟩ := hm
  have pos : 0 < c := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
  let f := fun x : ℕ => x*c
  have inj : Function.Injective f := fun u v eq => Nat.eq_of_mul_eq_mul_right pos eq
  refine ⟨hn,S.image f,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨du,lt⟩ := Nat.mem_properDivisors.mp (sub hu)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right du _,Nat.mul_lt_mul_of_pos_right lt pos⟩
  · rw [Finset.sum_image (fun u _ v _ eq => inj eq)]
    simp only [f,← Finset.sum_mul,total]

private theorem prime_sum (p : ℕ) (hp : p.Prime) : (∑ d ∈ p.divisors, d) = p+1 := by
  rw [Nat.Prime.divisors hp]
  simp [Ne.symm hp.ne_one, Nat.add_comm]

private theorem fixed_core_sum (s : ℕ) (hs : s.Prime)
    (cop : Nat.Coprime (1155*1523*1531*1543) s) :
    (∑ d ∈ (1155*1523*1531*1543*s).divisors, d) = 2304*1524*1532*1544*(s+1) := by
  have a : Nat.Coprime 1155 1523 := by decide
  have b : Nat.Coprime (1155*1523) 1531 := by decide
  have c : Nat.Coprime (1155*1523*1531) 1543 := by decide
  rw [cop.sum_divisors_mul,c.sum_divisors_mul,b.sum_divisors_mul,a.sum_divisors_mul,
    prime_sum 1523 (by norm_num),prime_sum 1531 (by norm_num),
    prime_sum 1543 (by norm_num),prime_sum s hs]
  have base : (∑ d ∈ (1155:ℕ).divisors, d)=2304 := by decide +kernel
  rw [base]

private theorem complement_witness (n total : ℕ) (S : Finset ℕ) (pos : 0 < n)
    (sub : S ⊆ n.properDivisors) (sumS : (∑ d ∈ S, d)=total)
    (sumN : (∑ d ∈ n.divisors,d) = 2*n+total) : n.Pseudoperfect := by
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at sumN
  refine ⟨pos,n.properDivisors \ S,Finset.sdiff_subset,?_⟩
  have h := Finset.sum_sdiff sub (f := id)
  change (∑ d ∈ n.properDivisors \ S,d)+(∑ d ∈ S,d)=(∑ d ∈ n.properDivisors,d) at h
  omega

private theorem core1549 : (1155*1523*1531*1543*1549:ℕ).Pseudoperfect := by
  let S : Finset ℕ := {18296269085,3611823437,908263895,391300635,16730749,5,7,11,15,21,33,55,77,165}
  apply complement_witness _ 23224388190 S (by decide)
  · intro x hx
    simp only [S,Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst x <;>
      rw [Nat.mem_properDivisors] <;> decide +kernel
  · decide +kernel
  · rw [fixed_core_sum _ (by norm_num) (by decide)]

private theorem core1553 : (1155*1523*1531*1543*1553:ℕ).Pseudoperfect := by
  let S : Finset ℕ := {922567415,910609315,2396279,597905,358743,54355,7765,1553,3,7,11,15,21,33,55,77,165,385}
  apply complement_witness _ 1836594102 S (by decide)
  · intro x hx
    simp only [S,Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst x <;>
      rw [Nat.mem_properDivisors] <;> decide +kernel
  · decide +kernel
  · rw [fixed_core_sum _ (by norm_num) (by decide)]

private theorem after_1523 {q : ℕ} (prime : q.Prime) (lo : 1523 < q) : 1531 ≤ q := by
  by_contra! small
  interval_cases q <;> norm_num at prime

private theorem after_1531 {q : ℕ} (prime : q.Prime) (lo : 1531 < q) : 1543 ≤ q := by
  by_contra! small
  interval_cases q <;> norm_num at prime

private theorem after_1543 {q : ℕ} (prime : q.Prime) (lo : 1543 < q) : 1549 ≤ q := by
  by_contra! small
  interval_cases q <;> norm_num at prime

private theorem after_1549 {q : ℕ} (prime : q.Prime) (lo : 1549 < q) : 1553 ≤ q := by
  by_contra! small
  interval_cases q <;> norm_num at prime

private theorem after_1553 {q : ℕ} (prime : q.Prime) (lo : 1553 < q) : 1559 ≤ q := by
  by_contra! small
  interval_cases q <;> norm_num at prime

/-- With fixed exponent-one primes 3,5,7,11 and four further distinct
prime divisors starting at 1523 or above, no positive choice of the four
exponents gives a weird number. No upper bound on the integer is required. -/
theorem not_weird_from_1523 {p q r s a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (start : 1523 ≤ p) (pq : p < q) (qr : q < r) (rs : r < s)
    (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (pd : 0 < d) :
    ¬ (1155*p^a*q^b*r^c*s^d).Weird := by
  intro weird
  have high := Nat.abundant_iff_two_lt_abundancyIndex.mp weird.1
  have cap := @index_envelope p q r s
  have inCore : 1155*p*q*r*s ∣ 1155*p^a*q^b*r^c*s^d :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _)
      (dvd_pow_self _ pa.ne')) (dvd_pow_self _ pb.ne')) (dvd_pow_self _ pc.ne')) (dvd_pow_self _ pd.ne')
  have pp := hp.pos
  have qp := hq.pos
  have rp := hr.pos
  have sp := hs.pos
  have fromCore (h : (1155*p*q*r*s).Pseudoperfect) : False :=
    weird.2 (pseudoperfect_of_dvd h (by positivity) inCore)
  by_cases p0 : p=1523
  · subst p
    have lq := after_1523 hq pq
    by_cases q0 : q=1531
    · subst q
      have lr := after_1531 hr qr
      by_cases r0 : r=1543
      · subst r
        have ls := after_1543 hs rs
        by_cases s0 : s=1549
        · subst s; exact fromCore core1549
        by_cases s1 : s=1553
        · subst s; exact fromCore core1553
        have ls1 := after_1549 hs (by omega)
        have ls2 := after_1553 hs (by omega)
        have h := @cap 1523 1531 1543 1559 hp hq hr hs (by omega) pq qr rs
          (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) a b c d
        exact (not_lt_of_ge (h.trans (by norm_num))) high
      · have lr1 := after_1543 hr (by omega)
        have ls := after_1549 hs (by omega)
        have h := @cap 1523 1531 1549 1553 hp hq hr hs (by omega) pq qr rs
          (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) a b c d
        exact (not_lt_of_ge (h.trans (by norm_num))) high
    · have lq1 := after_1531 hq (by omega)
      have lr := after_1543 hr (by omega)
      have ls := after_1549 hs (by omega)
      have h := @cap 1523 1543 1549 1553 hp hq hr hs (by omega) pq qr rs
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) a b c d
      exact (not_lt_of_ge (h.trans (by norm_num))) high
  · have lp := after_1523 hp (by omega)
    have lq := after_1531 hq (by omega)
    have lr := after_1543 hr (by omega)
    have ls := after_1549 hs (by omega)
    have h := @cap 1531 1543 1549 1553 hp hq hr hs (by omega) pq qr rs
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) a b c d
    exact (not_lt_of_ge (h.trans (by norm_num))) high

end FourPrimeTail
#print axioms FourPrimeTail.pseudoperfect_of_dvd
#print axioms FourPrimeTail.not_weird_from_1523
