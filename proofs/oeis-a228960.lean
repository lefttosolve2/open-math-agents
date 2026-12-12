import OMAStatements.S_oeis_a228960
import Mathlib

/-!
A two-factor reflection proof of the binomial congruence modulo p^(2r).
The final coefficient expansion is retained from the merged A228960 proof
credited to @yongukpark.
-/

namespace Reflection228960
open Finset

private def U (p k : ℕ) := (range k).filter (fun i => ¬p ∣ i)

private lemma multiples (p k : ℕ) (hp : 0 < p) :
    (range (p*k)).filter (fun i => p ∣ i) = (range k).image (p * ·) := by
  ext i
  simp only [mem_filter,mem_range,mem_image]
  constructor
  · rintro ⟨hi,j,rfl⟩
    exact ⟨j, (Nat.mul_lt_mul_left hp).mp hi, rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨(Nat.mul_lt_mul_left hp).mpr hj,dvd_mul_right _ _⟩

/-- Remove all indices divisible by p from a falling factorial. -/
private lemma splitDesc (p m k : ℕ) (hp : 0 < p) :
    (p*m).descFactorial (p*k) =
    p^k * (k.factorial * m.choose k) * ∏ i ∈ U p (p*k), (p*m-i) := by
  rw [Nat.descFactorial_eq_prod_range,← prod_filter_mul_prod_filter_not _
    (fun i => p ∣ i), multiples _ _ hp,prod_image]
  · simp only [← Nat.mul_sub_left_distrib,prod_mul_distrib,prod_const,card_range,
      ← Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_factorial_mul_choose,U]
  exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp e

private lemma cleared (p m k : ℕ) (hp : 0 < p) :
    (p*m).choose (p*k) * (∏ i ∈ U p (p*k), (p*k-i)) =
    m.choose k * (∏ i ∈ U p (p*k), (p*m-i)) := by
  have d := splitDesc p m k hp
  have f := splitDesc p k k hp
  rw [Nat.descFactorial_self,Nat.choose_self,mul_one] at f
  rw [Nat.descFactorial_eq_factorial_mul_choose,f] at d
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p^k * k.factorial by positivity)
  calc
    _ = p^k * k.factorial * (∏ i ∈ U p (p*k), (p*k-i)) * (p*m).choose (p*k) := by ring
    _ = _ := d
    _ = _ := by ring

/-- Pair i and K-i. Their factors have products differing by N(N-K),
independently of i. No harmonic-sum estimates are needed. -/
private lemma paired {p N K : ℕ} (hp : p.Prime) (ho : 2 < p) (hk : p ∣ K) (h : K ≤ N) :
    (∏ i ∈ U p K, (N-i)) ≡ (∏ i ∈ U p K, (K-i)) [MOD N*(N-K)] := by
  let L := (U p K).filter (fun i => i < K-i)
  have back {i : ℕ} (hi : i ∈ U p K) : K-i ∈ U p K := by
    obtain ⟨hlt,nd⟩ := mem_filter.mp hi
    have lt := mem_range.mp hlt
    have pos : i ≠ 0 := fun e => nd (e ▸ dvd_zero _)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),mt (Nat.dvd_sub_iff_right lt.le hk).mp nd⟩
  have bound {i : ℕ} (hi : i ∈ L) : i < K-i ∧ i < K := by
    exact ⟨(mem_filter.mp hi).2,mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1⟩
  have split : U p K = L ∪ L.image (K - ·) := by
    ext i
    rw [mem_union,mem_image]
    constructor
    · intro hi
      have lt := mem_range.mp (mem_filter.mp hi).1
      rcases lt_trichotomy i (K-i) with h|h|h
      · exact .inl (mem_filter.mpr ⟨hi,h⟩)
      · have h2 : p ∣ 2*i := by rwa [show 2*i=K by omega]
        exact False.elim ((hp.dvd_mul.mp h2).elim (Nat.not_dvd_of_pos_of_lt (by decide) ho)
          (mem_filter.mp hi).2)
      · exact .inr ⟨_,mem_filter.mpr ⟨back hi,by omega⟩,by omega⟩
    · rintro (hi|⟨j,hj,rfl⟩)
      · exact (mem_filter.mp hi).1
      · exact back (mem_filter.mp hj).1
  have hd : Disjoint L (L.image (K - ·)) := by
    apply disjoint_left.mpr
    intro i hi he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    have := bound hi
    have := bound hj
    omega
  have pair (f : ℕ → ℕ) : ∏ i ∈ U p K, f i = ∏ i ∈ L, (f i * f (K-i)) := by
    rw [split,prod_union hd,prod_image,prod_mul_distrib]
    intro i hi j hj he
    change K-i=K-j at he
    have := bound hi
    have := bound hj
    omega
  rw [pair (fun i => N-i),pair (fun i => K-i)]
  apply Nat.ModEq.prod
  intro i hi
  obtain ⟨hi,hk⟩ := bound hi
  have e : (N-i)*(N-(K-i)) = (K-i)*(K-(K-i)) + N*(N-K) := by
    zify [show i ≤ N by omega, show K-i ≤ N by omega, hk.le, h, Nat.sub_le K i]
    ring
  rw [e]
  exact Nat.add_modEq_left_iff.mpr dvd_rfl


private lemma absorb (n k : ℕ) : n ∣ n.choose k * k := by
  by_cases hk : 1 ≤ k
  · have e := Nat.choose_mul (n:=n) hk
    simp only [Nat.choose_one_right] at e
    rw [e]
    exact dvd_mul_right _ _
  · simp [show k=0 by omega]

/-- An odd prime and arbitrary lower index suffice. The smaller binomial
absorbs the factor K left over from the product reflection. -/
theorem scale {p r m : ℕ} (hp : p.Prime) (ho : 2 < p) (hr : p^r ∣ p*m) (k : ℕ) :
    (p*m).choose (p*k) ≡ m.choose k [MOD p^(2*r)] := by
  by_cases h : k ≤ m
  swap
  · rw [Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_left (not_le.mp h) hp.pos),
        Nat.choose_eq_zero_of_lt (not_le.mp h)]
  have hc : Nat.Coprime p (∏ i ∈ U p (p*k), (p*k-i)) := by
    apply Nat.Coprime.prod_right
    intro i hi
    obtain ⟨hi,nd⟩ := mem_filter.mp hi
    exact hp.coprime_iff_not_dvd.mpr (mt (Nat.dvd_sub_iff_right
      (mem_range.mp hi).le (dvd_mul_right _ _)).mp nd)
  apply Nat.ModEq.cancel_right_of_coprime (hc.pow_left (2*r))
  rw [cleared p m k hp.pos]
  apply Nat.ModEq.of_dvd _ ((paired hp ho (dvd_mul_right p k)
    (Nat.mul_le_mul_left p h)).mul_left' (m.choose k))
  have e : p*m ∣ m.choose k * (p*m-p*k) := by
    rw [Nat.mul_sub_left_distrib]
    apply Nat.dvd_sub (dvd_mul_left _ _)
    rw [mul_left_comm]
    exact mul_dvd_mul_left _ (absorb m k)
  rw [mul_left_comm (m.choose k), two_mul,pow_add]
  exact mul_dvd_mul hr (hr.trans e)

private lemma unit {p r m k : ℕ} (hp : p.Prime) (hr : p^r ∣ m) (hk : ¬p ∣ k) :
    p^r ∣ m.choose k := by
  have hc := (hp.coprime_iff_not_dvd.mpr hk).pow_left r
  exact hc.dvd_of_dvd_mul_right (hr.trans (absorb m k))

/-- Two binomial factors, with any strides prime to p. -/
theorem stride {p r m a b : ℕ} (hp : p.Prime) (ho : 2 < p) (hr : p^r ∣ p*m)
    (ha : ¬p ∣ a) (hb : ¬p ∣ b) (L : ℕ) :
    ∑ j ∈ range (p*L), (((p*m).choose (a*j) : ℤ) * (p*m).choose (b*j)) ≡
    ∑ j ∈ range L, ((m.choose (a*j) : ℤ) * m.choose (b*j)) [ZMOD (p:ℤ)^(2*r)] := by
  rw [← sum_filter_add_sum_filter_not _ (fun i => p ∣ i),multiples _ _ hp.pos,
    sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp.pos e)]
  conv_rhs => rw [← add_zero (∑ j ∈ range L, ((m.choose (a*j) : ℤ) * m.choose (b*j)))]
  apply Int.ModEq.add
  · apply Int.ModEq.sum
    intro j _
    rw [mul_left_comm a p, mul_left_comm b p]
    have h (k : ℕ) : ((p*m).choose (p*k) : ℤ) ≡ (m.choose k : ℤ) [ZMOD (p:ℤ)^(2*r)] := by
      rw [← Nat.cast_pow,Int.natCast_modEq_iff]
      exact scale hp ho hr k
    exact (h _).mul (h _)
  · rw [Int.modEq_zero_iff_dvd]
    apply dvd_sum
    intro j hj
    have hj := (mem_filter.mp hj).2
    rw [two_mul,pow_add]
    exact_mod_cast mul_dvd_mul (unit hp hr (mt hp.dvd_mul.mp (not_or.mpr ⟨ha,hj⟩)))
      (unit hp hr (mt hp.dvd_mul.mp (not_or.mpr ⟨hb,hj⟩)))


open Polynomial

private lemma a_eq (m L : ℕ) (hL : m + 1 ≤ L) :
    OMA.S_oeis_a228960.a m =
      ∑ j ∈ Finset.range L, (m.choose (3 * j) : ℤ) * (m.choose j : ℤ) := by
  unfold OMA.S_oeis_a228960.a
  have hfac : (1 + X + X ^ 3 + X ^ 4 : ℤ[X]) = (1 + X) * (1 + X ^ 3) := by ring
  rw [hfac, mul_pow]
  have h3 : ((1 : ℤ[X]) + X ^ 3) ^ m =
      ∑ j ∈ Finset.range (m + 1), C (m.choose j : ℤ) * X ^ (3 * j) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, ← pow_mul, C_eq_natCast]
    ring
  rw [h3, Finset.mul_sum, finsetSum_coeff]
  have hz : ∑ j ∈ Finset.range (m + 1), (m.choose (3 * j) : ℤ) * (m.choose j : ℤ) =
      ∑ j ∈ Finset.range L, (m.choose (3 * j) : ℤ) * (m.choose j : ℤ) := by
    apply Finset.sum_subset (Finset.range_mono hL)
    intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega : m < j)]; simp
  rw [← hz]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ((1 : ℤ[X]) + X) ^ m * (C (m.choose j : ℤ) * X ^ (3 * j)) =
      C (m.choose j : ℤ) * (X ^ (3 * j) * (1 + X) ^ m) := by ring
  rw [e, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with h
  · rw [add_comm (1 : ℤ[X]) X, coeff_X_add_one_pow, Nat.choose_symm h]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < 3 * j)]; simp

theorem result : type_of% @OMA.S_oeis_a228960.main := by
  intro n r p _ hr hp h5
  let m := n * p^(r-1)
  have hN : n*p^r = p*m := by
    dsimp [m]
    rw [mul_left_comm p,← pow_succ',Nat.sub_add_cancel hr]
  have hd : p^r ∣ p*m := hN ▸ dvd_mul_left _ _
  have q := stride hp (by omega) hd (a:=3) (b:=1)
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) hp.not_dvd_one (m+1)
  rw [hN, a_eq (p*m) (p*(m+1)) (by nlinarith), a_eq m (m+1) le_rfl]
  simpa only [one_mul] using q

end Reflection228960

theorem OMA.solution : type_of% @OMA.S_oeis_a228960.main := Reflection228960.result

