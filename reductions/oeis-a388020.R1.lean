import OMAStatements.S_oeis_a388020
import Mathlib

/-!
The identity in A388020 is equivalent to the nonexistence of odd perfect
numbers. In particular, doubling any odd perfect number gives an explicit
discrepancy. The sufficiency uses the strict increase of the abundancy index
along proper multiples and a bound on the divisor sum of a primitive odd
abundant number.
-/

namespace OMA.R_oeis_a388020_R1

open OMA.S_oeis_a388020 Finset

private theorem image_sum (p m : ℕ) (hp : 0 < p) :
    (∑ x ∈ m.divisors.image (p * ·), x) = p * sigma m := by
  rw [Finset.sum_image, sigma, Finset.mul_sum]
  · exact (mul_right_injective₀ hp.ne').injOn

private theorem prime_factorsum {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    sigma (p*m) ≤ (p+1)*sigma m := by
  let A := m.divisors
  let B := A.image (p * ·)
  have cover : (p*m).divisors ⊆ A ∪ B := by
    intro x hx
    have hd := (Nat.mem_divisors.mp hx).1
    apply Finset.mem_union.mpr
    by_cases hpx : p ∣ x
    · obtain ⟨q,rfl⟩ := hpx
      exact Or.inr (Finset.mem_image.mpr ⟨q,Nat.mem_divisors.mpr
        ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hd,hm⟩,rfl⟩)
    · exact Or.inl (Nat.mem_divisors.mpr ⟨(hp.coprime_iff_not_dvd.mpr hpx).symm.dvd_of_dvd_mul_left hd,hm⟩)
  have total := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun x : ℕ => x)
  have first : (∑ x ∈ A, x) = sigma m := rfl
  have second : (∑ x ∈ B, x) = p*sigma m := image_sum p m hp.pos
  have bound : sigma (p*m) ≤ ∑ x ∈ A∪B, x := Finset.sum_le_sum_of_subset cover
  rw [first,second] at total
  rw [Nat.add_mul,one_mul]
  omega

private theorem strict_multiple {d k : ℕ} (hd : 0 < d) (hk : 1 < k) :
    k*sigma d < sigma (k*d) := by
  let A := d.divisors.image (k * ·)
  have absent : 1 ∉ A := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact (by omega : k ≠ 1) (Nat.eq_one_of_dvd_one ⟨i,hi.symm⟩)
  have subset : insert 1 A ⊆ (k*d).divisors := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by positivity⟩
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k (Nat.mem_divisors.mp hu).1, by positivity⟩
  have bound : (∑ i ∈ insert 1 A, i) ≤ sigma (k*d) := Finset.sum_le_sum_of_subset subset
  rw [Finset.sum_insert absent] at bound
  have hs : (∑ i ∈ A,i) = k*sigma d := image_sum k d (by omega)
  omega

private theorem perfect_proper {m d : ℕ} (perf : m.Perfect) (hd : d ∈ m.properDivisors) :
    sigma d < 2*d := by
  have dm := (Nat.mem_properDivisors.mp hd).1
  have hfac : m = (m/d)*d := (Nat.div_mul_cancel dm).symm
  have lower := strict_multiple (Nat.pos_of_mem_properDivisors hd) (Nat.one_lt_div_of_mem_properDivisors hd)
  rw [← hfac] at lower
  have exactSum : sigma m = 2*m := (Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf
  by_contra! h
  have hm := Nat.mul_le_mul_left (m/d) h
  nlinarith only [hm,lower,exactSum,hfac]

private theorem double_sum {m : ℕ} (hm : Odd m) : sigma (2*m) = 3*sigma m := by
  have h := hm.coprime_two_left.sum_divisors_mul
  have h2 : sigma 2 = 3 := by decide
  change sigma (2*m) = sigma 2 * sigma m at h
  rwa [h2] at h

private theorem below_three {m : ℕ} (oddm : Odd m) (large : 2*m < sigma m)
    (prim : ∀ d ∈ m.properDivisors, sigma d ≤ 2*d) : sigma m < 3*m := by
  have hm1 : m ≠ 1 := by rintro rfl; norm_num [sigma] at large
  have hm0 : m ≠ 0 := by rintro rfl; simp at oddm
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨b,eq⟩ := hpm
  have hb : 0 < b := by
    by_contra! h
    have zero : b=0 := Nat.eq_zero_of_le_zero h
    exact hm0 (by simpa only [zero,Nat.mul_zero] using eq)
  have hp3 : 3 ≤ p := by
    have hp2 := hp.two_le
    by_contra! h2
    have : p=2 := by omega
    have not_two := Nat.prime_two.coprime_iff_not_dvd.mp oddm.coprime_two_left
    exact not_two ⟨b,by simpa only [this] using eq⟩
  have hd : b ∈ m.properDivisors := Nat.mem_properDivisors.mpr
    ⟨eq ▸ dvd_mul_left _ _, eq ▸ (by nlinarith : b < p*b)⟩
  have upper := prime_factorsum hp hb.ne'
  rw [← eq] at upper
  have scaled := Nat.mul_le_mul_left (p+1) (prim b hd)
  nlinarith only [upper,scaled,eq,Nat.mul_le_mul_right b hp3,hb]

private theorem odd_divisor {m d : ℕ} (hm : Odd m) (hd : d ∣ m) : Odd d :=
  Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_right hd hm.coprime_two_left)

private theorem double_criterion {m : ℕ} (hm : Odd m) :
    inA388020 (2*m) ↔ 2*m ≤ sigma m ∧ sigma m < 3*m ∧
      ∀ d ∈ m.properDivisors, sigma d < 2*d := by
  have pos : 0 < m := by obtain ⟨i,hi⟩ := hm; omega
  have par : 2*m % 4 = 2 := by obtain ⟨i,hi⟩ := hm; omega
  constructor
  · rintro ⟨_,big,small⟩
    rw [double_sum hm] at big
    have mprop : m ∈ (2*m).properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩
    refine ⟨by omega,small m mprop,?_⟩
    intro d hd
    obtain ⟨dm,dl⟩ := Nat.mem_properDivisors.mp hd
    have := small (2*d) (Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left 2 dm,by omega⟩)
    rw [double_sum (odd_divisor hm dm)] at this
    omega
  · rintro ⟨big,limit,small⟩
    refine ⟨par,by rw [double_sum hm]; omega,?_⟩
    intro d hd
    obtain ⟨dm,dl⟩ := Nat.mem_properDivisors.mp hd
    by_cases evenD : 2 ∣ d
    · obtain ⟨b,rfl⟩ := evenD
      have bm : b ∣ m := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dm
      have h := small b (Nat.mem_properDivisors.mpr ⟨bm,by omega⟩)
      rw [double_sum (odd_divisor hm bm)]
      omega
    · have dm' : d ∣ m := (Nat.prime_two.coprime_iff_not_dvd.mpr evenD).symm.dvd_of_dvd_mul_left dm
      rcases eq_or_lt_of_le (Nat.le_of_dvd pos dm') with rfl | hl
      · exact limit
      · have := small d (Nat.mem_properDivisors.mpr ⟨dm',hl⟩)
        omega

/-- Each odd perfect number produces a discrepancy precisely at its double. -/
theorem odd_perfect_witness {m : ℕ} (hm : Odd m) (hp : m.Perfect) :
    inA388020 (2*m) ∧ ¬ ∃ d, inA006038 d ∧ 2*m=2*d := by
  have exactSum : sigma m=2*m := (Nat.perfect_iff_sum_divisors_eq_two_mul hp.2).mp hp
  refine ⟨(double_criterion hm).mpr ⟨exactSum.ge,by have := hp.2; omega,fun _ hd => perfect_proper hp hd⟩,?_⟩
  rintro ⟨d,hd,he⟩
  have : d=m := by omega
  subst d
  exact hd.2.1.ne exactSum.symm

/-- The exact set identity in the statement is equivalent to the usual
odd-perfect-number problem. -/
theorem characterized :
    (∀ n : ℕ, inA388020 n ↔ ∃ m : ℕ, inA006038 m ∧ n=2*m) ↔
      ∀ m : ℕ, Odd m → ¬ m.Perfect := by
  constructor
  · intro h m hm hp
    obtain ⟨left,right⟩ := odd_perfect_witness hm hp
    exact right ((h _).mp left)
  · intro none n
    constructor
    · intro h
      obtain ⟨m,hm,hn⟩ : ∃ m : ℕ, Odd m ∧ n=2*m := by
        have mod4 := h.1
        exact ⟨n/2,⟨n/4,by omega⟩,by omega⟩
      obtain ⟨big,_,small⟩ := (double_criterion hm).mp (hn ▸ h)
      have pos : 0 < m := by obtain ⟨u,hu⟩ := hm; omega
      have different : sigma m ≠ 2*m := fun he => none m hm ((Nat.perfect_iff_sum_divisors_eq_two_mul pos).mpr he)
      exact ⟨m,⟨hm,by omega,fun d hd => (small d hd).le⟩,hn⟩
    · rintro ⟨m,⟨hm,big,prim⟩,rfl⟩
      refine (double_criterion hm).mpr ⟨big.le,below_three hm big prim,?_⟩
      intro d hd
      have od := odd_divisor hm (Nat.mem_properDivisors.mp hd).1
      have weak := prim d hd
      have different : sigma d ≠ 2*d := fun he => none d od
        ((Nat.perfect_iff_sum_divisors_eq_two_mul (Nat.pos_of_mem_properDivisors hd)).mpr he)
      omega

def H1 : Prop := ∀ m : ℕ, Odd m → 3 ∣ m → ¬ m.Perfect

def H2 : Prop := ∀ m : ℕ, Odd m → ¬ 3 ∣ m → ¬ m.Perfect

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a388020.main := by
  intro h₁ h₂
  apply characterized.mpr
  intro m oddm
  by_cases ht : 3 ∣ m
  · exact h₁ m oddm ht
  · exact h₂ m oddm ht

end OMA.R_oeis_a388020_R1
