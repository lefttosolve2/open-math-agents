import OMAStatements.S_oeis_a132303
import Mathlib

/-!
Reflection and power series. The binomial step pairs i with K-i, giving
a direct proof modulo p^(2r). For any integral power series, differentiation
supplies p^r at indices prime to p. In products the off-grid contributions
therefore vanish modulo p^(2r). Cancellation with a series of constant
coefficient one transfers the congruence to geometric polynomials.
-/

namespace OMA.Tri132303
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

open PowerSeries

variable {p m r : ℕ}

private lemma splitSum {A : Type*} [AddCommMonoid A] (hp : 0 < p) (j : ℕ) (f : ℕ → A) :
    (∑ i ∈ range (p*j+1), f i) = (∑ i ∈ range (j+1), f (p*i)) +
      ∑ i ∈ U p (p*j), f i := by
  rw [sum_range_succ,sum_range_succ,← sum_filter_add_sum_filter_not _ (fun i => p ∣ i),
    multiples _ _ hp,sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp e)]
  unfold U
  ac_rfl

/-- The derivative identity gives a divisor for every unaligned index. -/
theorem off (hp : p.Prime) (hr : p^r ∣ p*m) (f : PowerSeries ℤ) (i : ℕ) (hi : ¬p ∣ i) :
    (p:ℤ)^r ∣ coeff i (f^(p*m)) := by
  cases i with
  | zero => exact False.elim (hi (dvd_zero _))
  | succ i =>
    have h := ((hp.coprime_iff_not_dvd.mpr hi).pow_left r).isCoprime
    rw [← Nat.cast_pow]
    apply h.dvd_of_dvd_mul_right
    rw [Nat.cast_succ, ← coeff_derivative,derivative_pow,mul_assoc]
    rw [← map_natCast (PowerSeries.C (R:=ℤ)), coeff_C_mul]
    exact (Nat.cast_dvd_cast hr).trans (dvd_mul_right _ _)

def Good (p r m : ℕ) (f : PowerSeries ℤ) : Prop :=
  ∀ j, coeff (p*j) (f^(p*m)) ≡ coeff j (f^m) [ZMOD (p:ℤ)^(2*r)]

/-- Sample the Cauchy product at multiples of p. -/
lemma sample (hp : p.Prime) (hr : p^r ∣ p*m) (f g : PowerSeries ℤ) (j : ℕ) :
    coeff (p*j) ((f*g)^(p*m)) ≡
      ∑ i ∈ range (j+1), coeff (p*i) (f^(p*m)) * coeff (p*(j-i)) (g^(p*m))
        [ZMOD (p:ℤ)^(2*r)] := by
  rw [mul_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, splitSum hp.pos]
  simp only [← Nat.mul_sub_left_distrib]
  apply Int.add_modEq_left_iff.mpr
  apply dvd_sum
  intro i hi
  obtain ⟨hlt,hd⟩ := mem_filter.mp hi
  have h' := mt (Nat.dvd_sub_iff_right (mem_range.mp hlt).le (dvd_mul_right _ _)).mp hd
  rw [two_mul,pow_add]
  exact mul_dvd_mul (off hp hr f i hd) (off hp hr g _ h')

lemma Good.mul (hp : p.Prime) (hr : p^r ∣ p*m) {f g : PowerSeries ℤ}
    (hf : Good p r m f) (hg : Good p r m g) : Good p r m (f*g) := by
  intro j
  apply (sample hp hr f g j).trans
  rw [mul_pow,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Int.ModEq.sum fun i _ => (hf i).mul (hg (j-i))

lemma cancel (hp : p.Prime) (hr : p^r ∣ p*m) {f g : PowerSeries ℤ}
    (hg0 : constantCoeff g = 1) (hg : Good p r m g) (hfg : Good p r m (f*g)) :
    Good p r m f := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have e := (sample hp hr f g j).symm.trans (hfg j)
    rw [mul_pow,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    simp only [sum_range_succ,Nat.sub_self,mul_zero,coeff_zero_eq_constantCoeff_apply,
      map_pow,hg0,one_pow,mul_one] at e
    exact Int.ModEq.add_left_cancel (Int.ModEq.sum fun i hi =>
      (ih i (mem_range.mp hi)).mul (hg (j-i))) e

lemma linear (hp : p.Prime) (ho : 2 < p) (hr : p^r ∣ p*m) :
    Good p r m (1 + X) := by
  intro j
  have coef (n i : ℕ) : coeff i ((1+X:PowerSeries ℤ)^n) = (n.choose i:ℤ) := by
    simpa only [Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_add, Polynomial.coe_pow]
      using (Polynomial.coeff_coe ((1+Polynomial.X : Polynomial ℤ)^n) i).trans
        (Polynomial.coeff_one_add_X_pow ℤ n i)
  rw [coef,coef,← Nat.cast_pow,Int.natCast_modEq_iff]
  exact scale hp ho hr j

lemma minus (hp : p.Prime) (ho : 2 < p) (hr : p^r ∣ p*m) :
    Good p r m (1 - X) := by
  have e : (1-X : PowerSeries ℤ) = rescale (-1:ℤ) (1+X) := by
    rw [map_add,map_one,rescale_X,map_neg,map_one,neg_one_mul,sub_eq_add_neg]
  intro j
  rw [e,← map_pow,← map_pow,coeff_rescale,coeff_rescale,pow_mul (-1:ℤ) p j,
    (hp.odd_of_ne_two (by omega)).neg_one_pow]
  exact (linear hp ho hr j).mul_left _

lemma substitution {f : PowerSeries ℤ} (hf : Good p r m f) (d : ℕ) (hd : d ≠ 0)
    (hcop : d.Coprime p) : Good p r m (expand d hd f) := by
  intro j
  rw [← map_pow,← map_pow]
  by_cases h : d ∣ j
  · obtain ⟨a,rfl⟩ := h
    rw [mul_left_comm p d, coeff_expand_mul,coeff_expand_mul]
    exact hf a
  · rw [coeff_expand_of_not_dvd _ _ _ (mt hcop.dvd_of_dvd_mul_left h),
      coeff_expand_of_not_dvd _ _ _ h]

lemma tri (hp : p.Prime) (h5 : 5 ≤ p) (hr : p^r ∣ p*m) :
    Good p r m (1 + X + X^2) := by
  have h := minus hp (by omega) hr
  apply cancel hp hr (g:=1-X) (by simp) h
  have h3 := substitution h 3 (by decide)
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  rw [map_sub,map_one,expand_X] at h3
  rwa [show (1+X+X^2 : PowerSeries ℤ)*(1-X)=1-X^3 by ring]

/-- All integral moments of order at least two, for any series enjoying
the sampled congruence. Neither range must exhaust the whole support. -/
theorem moments (hp : p.Prime) (hr : p^r ∣ p*m) {f : PowerSeries ℤ}
    (hf : Good p r m f) (e : ℕ) (he : 2 ≤ e) (k : ℕ) :
    ∑ i ∈ range (p*k+1), (coeff i (f^(p*m)))^e ≡
    ∑ i ∈ range (k+1), (coeff i (f^m))^e [ZMOD (p:ℤ)^(2*r)] := by
  rw [splitSum hp.pos]
  have h : ∑ i ∈ U p (p*k), (coeff i (f^(p*m)))^e ≡ 0 [ZMOD (p:ℤ)^(2*r)] := by
    apply Int.modEq_zero_iff_dvd.mpr
    apply dvd_sum
    intro i hi
    rw [mul_comm 2 r, pow_mul]
    exact (pow_dvd_pow_of_dvd (off hp hr _ _ (mem_filter.mp hi).2) 2).trans
      (pow_dvd_pow _ he)
  simpa only [add_zero] using (Int.ModEq.sum (s:=range (k+1))
    (fun i _ => (hf i).pow e)).add h

open OMA.S_oeis_a132303

lemma coe_tri (n i : ℕ) :
    coeff i ((1+X+X^2 : PowerSeries ℤ)^n) = (trinomial n i:ℤ) := by
  have e := Polynomial.coeff_map (p:=((1+Polynomial.X+Polynomial.X^2 : Polynomial ℕ)^n))
    (Nat.castRingHom ℤ) i
  simp only [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_X,Polynomial.map_one,
    Nat.coe_castRingHom] at e
  rw [← Polynomial.coeff_coe] at e
  simpa only [trinomial,Polynomial.coe_one,Polynomial.coe_X,Polynomial.coe_add,Polynomial.coe_pow] using e

end OMA.Tri132303

open OMA.Tri132303 in
theorem OMA.solution : type_of% @OMA.S_oeis_a132303.main := by
  intro p n k hp h5 _ hk
  let m := n*p^(k-1)
  have hn : n*p^k = p*m := by
    dsimp [m]
    rw [mul_left_comm p,← pow_succ',Nat.sub_add_cancel hk]
  have hr : p^k ∣ p*m := hn ▸ dvd_mul_left _ _
  have h := moments hp hr (tri hp h5 hr) 3 (by decide) (2*m)
  rw [← Int.natCast_modEq_iff,hn]
  unfold OMA.S_oeis_a132303.a
  simp only [Nat.cast_sum,Nat.cast_pow]
  simpa only [coe_tri, mul_left_comm p 2] using h

