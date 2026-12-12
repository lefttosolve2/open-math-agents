import OMAReductions.R_oeis_a295169_R1
import Mathlib

/-!
# Almost-prime divisor sums in Ordowski's conjecture

For each n there is a uniform bound on the number of prime factors, counted with
multiplicity, needed in step H1. For every requested roughness bound there is an
odd squarefree k with n prime factors for which the two conditions in H1 hold.
The separate passage from bounded almost primes to primes in H2 remains open.

For a fixed odd squarefree seed s, sift the product of the two quadratics
4d² + e²q² and 4d²q² + e² over de = s and prime arguments q. The modular
root count on units is multiplicative and at most 4 times the divisor count
of s at primes p > 2s. The reduction supplies a surviving unit at every p.
Abel summation and Chebyshev's upper bound give a finite sieve dimension and
a logarithmic bound for the sum of the squared root count divided by φ(d).
A weighted Bombieri–Vinogradov estimate at X = D¹⁶ controls the remainder.
The lower beta sieve then produces q ≤ z^v for an exponent depending on s.

The prime-argument sieve follows C. S. Franze and P. H. Kao, Lemma 6.1,
https://arxiv.org/abs/1812.11280. Thomas Ordowski posed the original conjecture.
@JeremyDevs supplied the OMA statement. @jh005479-sudo supplied the admissibility
and arithmetic transfer, https://github.com/lefttosolve2/open-math-agents/pull/162883.

The finite beta-sieve code below is adapted to Lean 4.33.1 from Google DeepMind's
Apache-2.0 PaperLib modules Defs, DualDensity, BetaSieve and BetaSieveLemma.
https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/NumberTheory/Sieve
The OAI.LargePrimeGaps Bombieri–Vinogradov proof and the prime-power comparison
come from @mattdax's merged proof,
https://github.com/lefttosolve2/open-math-agents/pull/261760.
Its provenance through @LordMike, @Kay0k1, @mucoucah, and OpenAI's
OAI.NumberTheory.PrimeGaps at 3344da59991ed94f9ba711217b29c1d760badfa6
is retained in the source section. Both repositories use Apache-2.0.
-/

/-! PaperLib, Defs. -/
section
namespace BoundingSieve

def IsLowerMoebius (muMinus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∑ d ∈ n.divisors, muMinus d ≤ if n = 1 then 1 else 0

@[simp]
lemma isUpperMoebius_iff {muPlus : ℕ → ℝ} :
    IsUpperMoebius muPlus ↔ ∀ n : ℕ, (if n = 1 then (1 : ℝ) else 0) ≤ ∑ d ∈ n.divisors, muPlus d :=
  Iff.rfl

@[simp]
lemma isLowerMoebius_iff {muMinus : ℕ → ℝ} :
    IsLowerMoebius muMinus ↔
      ∀ n : ℕ, ∑ d ∈ n.divisors, muMinus d ≤ if n = 1 then (1 : ℝ) else 0 :=
  Iff.rfl

lemma isUpperMoebius_iff_forall_one_le {w : ℕ → ℝ} :
    IsUpperMoebius w ↔
      ∀ n : ℕ, 1 ≤ n → (if n = 1 then (1 : ℝ) else 0) ≤ ∑ d ∈ n.divisors, w d := by
  rw [isUpperMoebius_iff]
  refine ⟨fun hw n _ ↦ hw n, fun hw n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact hw n hn

lemma isLowerMoebius_iff_forall_one_le {w : ℕ → ℝ} :
    IsLowerMoebius w ↔
      ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, w d ≤ if n = 1 then (1 : ℝ) else 0 := by
  rw [isLowerMoebius_iff]
  refine ⟨fun hw n _ ↦ hw n, fun hw n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact hw n hn

lemma IsUpperMoebius.le_sum_divisors {w : ℕ → ℝ} (hw : IsUpperMoebius w) (n : ℕ) :
    (if n = 1 then (1 : ℝ) else 0) ≤ ∑ d ∈ n.divisors, w d :=
  hw n

lemma IsUpperMoebius.one_le_apply_one {w : ℕ → ℝ} (hw : IsUpperMoebius w) : 1 ≤ w 1 := by
  simpa using hw.le_sum_divisors 1

lemma IsUpperMoebius.sum_divisors_nonneg_of_one_lt {w : ℕ → ℝ} (hw : IsUpperMoebius w) {n : ℕ}
    (hn : 1 < n) : 0 ≤ ∑ d ∈ n.divisors, w d := by
  simpa [hn.ne'] using hw.le_sum_divisors n

lemma IsUpperMoebius.sum_divisors_nonneg {w : ℕ → ℝ} (hw : IsUpperMoebius w) (n : ℕ) :
    0 ≤ ∑ d ∈ n.divisors, w d := by
  refine le_trans ?_ (hw.le_sum_divisors n)
  split_ifs <;> norm_num

lemma IsUpperMoebius.of_one_le_of_sum_divisors_nonneg {w : ℕ → ℝ} (hw1 : 1 ≤ w 1)
    (hwn : ∀ n : ℕ, 1 < n → 0 ≤ ∑ d ∈ n.divisors, w d) :
    IsUpperMoebius w := by
  rw [isUpperMoebius_iff_forall_one_le]
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simpa using hw1
  · simpa [hlt.ne'] using hwn n hlt

theorem isUpperMoebius_iff_one_le_and_sum_divisors_nonneg {w : ℕ → ℝ} :
    IsUpperMoebius w ↔ 1 ≤ w 1 ∧ ∀ n : ℕ, 1 < n → 0 ≤ ∑ d ∈ n.divisors, w d :=
  ⟨fun hw ↦ ⟨hw.one_le_apply_one, fun _ hn ↦ hw.sum_divisors_nonneg_of_one_lt hn⟩,
    fun ⟨hw1, hwn⟩ ↦ IsUpperMoebius.of_one_le_of_sum_divisors_nonneg hw1 hwn⟩

lemma IsLowerMoebius.sum_divisors_le {w : ℕ → ℝ} (hw : IsLowerMoebius w) (n : ℕ) :
    ∑ d ∈ n.divisors, w d ≤ if n = 1 then (1 : ℝ) else 0 :=
  hw n

lemma IsLowerMoebius.apply_one_le_one {w : ℕ → ℝ} (hw : IsLowerMoebius w) : w 1 ≤ 1 := by
  simpa using hw.sum_divisors_le 1

lemma IsLowerMoebius.sum_divisors_nonpos_of_one_lt {w : ℕ → ℝ} (hw : IsLowerMoebius w) {n : ℕ}
    (hn : 1 < n) : ∑ d ∈ n.divisors, w d ≤ 0 := by
  simpa [hn.ne'] using hw.sum_divisors_le n

lemma IsLowerMoebius.sum_divisors_le_one {w : ℕ → ℝ} (hw : IsLowerMoebius w) (n : ℕ) :
    ∑ d ∈ n.divisors, w d ≤ 1 := by
  refine (hw.sum_divisors_le n).trans ?_
  split_ifs <;> norm_num

lemma IsLowerMoebius.of_le_one_of_sum_divisors_nonpos {w : ℕ → ℝ} (hw1 : w 1 ≤ 1)
    (hwn : ∀ n : ℕ, 1 < n → ∑ d ∈ n.divisors, w d ≤ 0) :
    IsLowerMoebius w := by
  rw [isLowerMoebius_iff_forall_one_le]
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simpa using hw1
  · simpa [hlt.ne'] using hwn n hlt

theorem isLowerMoebius_iff_le_one_and_sum_divisors_nonpos {w : ℕ → ℝ} :
    IsLowerMoebius w ↔ w 1 ≤ 1 ∧ ∀ n : ℕ, 1 < n → ∑ d ∈ n.divisors, w d ≤ 0 :=
  ⟨fun hw ↦ ⟨hw.apply_one_le_one, fun _ hn ↦ hw.sum_divisors_nonpos_of_one_lt hn⟩,
    fun ⟨hw1, hwn⟩ ↦ IsLowerMoebius.of_le_one_of_sum_divisors_nonpos hw1 hwn⟩

lemma isUpperMoebius_ite_one : IsUpperMoebius (fun d ↦ if d = 1 then (1 : ℝ) else 0) := by
  rw [isUpperMoebius_iff_forall_one_le]
  intro n hn
  split_ifs <;> simp [Nat.ne_of_gt hn]

lemma isUpperMoebius_const_one : IsUpperMoebius (fun _ ↦ (1 : ℝ)) :=
  IsUpperMoebius.of_one_le_of_sum_divisors_nonneg le_rfl
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ zero_le_one)

lemma exists_isUpperMoebius : ∃ w : ℕ → ℝ, IsUpperMoebius w :=
  ⟨fun _ ↦ 1, isUpperMoebius_const_one⟩

lemma not_isUpperMoebius_zero : ¬ IsUpperMoebius (fun _ ↦ (0 : ℝ)) :=
  fun hw ↦ by linarith [hw.one_le_apply_one]

lemma exists_not_isUpperMoebius : ∃ w : ℕ → ℝ, ¬ IsUpperMoebius w :=
  ⟨fun _ ↦ 0, not_isUpperMoebius_zero⟩

lemma isLowerMoebius_zero : IsLowerMoebius (fun _ ↦ (0 : ℝ)) :=
  IsLowerMoebius.of_le_one_of_sum_divisors_nonpos zero_le_one (fun _ _ ↦ by simp)

lemma isLowerMoebius_const_neg_one : IsLowerMoebius (fun _ ↦ (-1 : ℝ)) :=
  IsLowerMoebius.of_le_one_of_sum_divisors_nonpos (by norm_num)
    (fun _ _ ↦ Finset.sum_nonpos fun _ _ ↦ by norm_num)

lemma exists_isLowerMoebius : ∃ w : ℕ → ℝ, IsLowerMoebius w :=
  ⟨fun _ ↦ -1, isLowerMoebius_const_neg_one⟩

lemma not_isLowerMoebius_const_one : ¬ IsLowerMoebius (fun _ ↦ (1 : ℝ)) := fun hw ↦ by
  have h2 := hw.sum_divisors_nonpos_of_one_lt one_lt_two
  simp [Nat.prime_two.divisors] at h2
  linarith

lemma exists_not_isLowerMoebius : ∃ w : ℕ → ℝ, ¬ IsLowerMoebius w :=
  ⟨fun _ ↦ 1, not_isLowerMoebius_const_one⟩

end BoundingSieve

namespace Finset

section SiftedSumAndSelbergForms

variable {ι : Type*}

def siftedSum (I : Finset ι) (a : ι → ℝ) (g : ι → ℕ) : ℝ :=
  ∑ i ∈ I with g i = 1, a i

lemma siftedSum_def (I : Finset ι) (a : ι → ℝ) (g : ι → ℕ) :
    I.siftedSum a g = ∑ i ∈ I with g i = 1, a i :=
  rfl

@[simp]
lemma siftedSum_empty (a : ι → ℝ) (g : ι → ℕ) : (∅ : Finset ι).siftedSum a g = 0 := by
  simp [siftedSum_def]

@[simp]
lemma siftedSum_zero (I : Finset ι) (g : ι → ℕ) : I.siftedSum 0 g = 0 := by
  simp [siftedSum_def]

@[simp]
lemma siftedSum_const (I : Finset ι) (c : ℝ) (g : ι → ℕ) :
    I.siftedSum (fun _ ↦ c) g = #{i ∈ I | g i = 1} * c := by
  simp [siftedSum_def]

lemma siftedSum_one (I : Finset ι) (g : ι → ℕ) :
    I.siftedSum (fun _ ↦ 1) g = (#{i ∈ I | g i = 1} : ℝ) := by
  simp

lemma siftedSum_eq_sum_mul_ite (I : Finset ι) (a : ι → ℝ) (g : ι → ℕ) :
    I.siftedSum a g = ∑ i ∈ I, a i * if g i = 1 then 1 else 0 := by
  rw [siftedSum_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring
end SiftedSumAndSelbergForms
end Finset
end

/-! PaperLib, DualDensity. -/
section
namespace Nat

def IsMultiplicativeOnDivisors {R : Type*} [MulOneClass R] (P : ℕ) (g : ℕ → R) : Prop :=
  g 1 = 1 ∧ ∀ ⦃a b : ℕ⦄, a ∣ P → b ∣ P → Nat.Coprime a b → g (a * b) = g a * g b

@[simp]
lemma isMultiplicativeOnDivisors_iff {R : Type*} [MulOneClass R] {P : ℕ} {g : ℕ → R} :
    IsMultiplicativeOnDivisors P g ↔
      g 1 = 1 ∧ ∀ ⦃a b : ℕ⦄, a ∣ P → b ∣ P → Nat.Coprime a b → g (a * b) = g a * g b :=
  Iff.rfl

lemma _root_.ArithmeticFunction.IsMultiplicative.isMultiplicativeOnDivisors {R : Type*}
    [Semiring R] {g : ArithmeticFunction R} (hg : g.IsMultiplicative) (P : ℕ) :
    IsMultiplicativeOnDivisors P g :=
  ⟨hg.map_one, fun _ _ _ _ hcop ↦ hg.map_mul_of_coprime hcop⟩

lemma isMultiplicativeOnDivisors_const_one {R : Type*} [MulOneClass R] (P : ℕ) :
    IsMultiplicativeOnDivisors P (fun _ ↦ (1 : R)) :=
  ⟨rfl, fun _ _ _ _ _ ↦ (mul_one 1).symm⟩

lemma isMultiplicativeOnDivisors_ite_one {R : Type*} [MulZeroOneClass R] (P : ℕ) :
    IsMultiplicativeOnDivisors P (fun n ↦ if n = 1 then (1 : R) else 0) := by
  refine ⟨by simp, fun a b _ _ _ ↦ ?_⟩
  by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [ha, hb, mul_eq_one]

lemma exists_isMultiplicativeOnDivisors {R : Type*} [MulZeroOneClass R] [Nontrivial R] (P : ℕ) :
    ∃ g : ℕ → R, IsMultiplicativeOnDivisors P g ∧ g 2 ≠ g 1 :=
  ⟨fun n ↦ if n = 1 then 1 else 0, isMultiplicativeOnDivisors_ite_one P, by simp⟩

lemma not_isMultiplicativeOnDivisors_zero {R : Type*} [MulZeroOneClass R] [Nontrivial R] (P : ℕ) :
    ¬ IsMultiplicativeOnDivisors P (fun _ ↦ (0 : R)) :=
  fun h ↦ zero_ne_one h.1

lemma exists_not_isMultiplicativeOnDivisors {R : Type*} [MulZeroOneClass R] [Nontrivial R]
    (P : ℕ) : ∃ g : ℕ → R, ¬ IsMultiplicativeOnDivisors P g :=
  ⟨fun _ ↦ 0, not_isMultiplicativeOnDivisors_zero P⟩

lemma IsMultiplicativeOnDivisors.mono_dvd {R : Type*} [MulOneClass R] {P Q : ℕ} {g : ℕ → R}
    (hg : IsMultiplicativeOnDivisors P g) (hQP : Q ∣ P) :
    IsMultiplicativeOnDivisors Q g :=
  ⟨hg.1, fun _ _ ha hb hcop ↦ hg.2 (ha.trans hQP) (hb.trans hQP) hcop⟩

lemma IsMultiplicativeOnDivisors.eq_prod_primeFactors {R : Type*} [CommMonoid R] {P d : ℕ}
    {g : ℕ → R} (hP : Squarefree P) (hg : IsMultiplicativeOnDivisors P g) (hd : d ∣ P) :
    g d = ∏ p ∈ d.primeFactors, g p := by
  have hd_sq : Squarefree d := hP.squarefree_of_dvd hd
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
  have hsub : ∀ p ∈ d.primeFactors, p.Prime ∧ p ∣ P := fun p hp ↦
    ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hd⟩
  have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ∣ P) →
      (∏ p ∈ S, p) ∣ P ∧ g (∏ p ∈ S, p) = ∏ p ∈ S, g p := by
    intro S
    induction S using Finset.cons_induction with
    | empty => intro _; exact ⟨one_dvd P, hg.1⟩
    | cons p s hps ih =>
      intro hS
      have hp := hS p (Finset.mem_cons_self p s)
      obtain ⟨hsP, ihg⟩ := ih fun q hq ↦ hS q (Finset.mem_cons_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right fun q hq ↦ hp.1.coprime_iff_not_dvd.mpr fun hdvd ↦ hps <| by
          have hq' := (hS q (Finset.mem_cons_of_mem hq)).1
          exact (((Nat.dvd_prime hq').mp hdvd).resolve_left hp.1.ne_one) ▸ hq
      rw [Finset.prod_cons, Finset.prod_cons]
      exact ⟨hcop.mul_dvd_of_dvd_of_dvd hp.2 hsP, by rw [hg.2 hp.2 hsP hcop, ihg]⟩
  exact (hprod d.primeFactors hsub).2

noncomputable def sieveDualDensity (g : ℕ → ℝ) (d : ℕ) : ℝ :=
  if Squarefree d ∧ ∀ p ∈ d.primeFactors, g p ≠ 1 then
    ∏ p ∈ d.primeFactors, (g p / (1 - g p))
  else 0

lemma sieveDualDensity_def (g : ℕ → ℝ) (d : ℕ) :
    sieveDualDensity g d =
      if Squarefree d ∧ ∀ p ∈ d.primeFactors, g p ≠ 1 then
        ∏ p ∈ d.primeFactors, (g p / (1 - g p))
      else 0 :=
  rfl

@[simp]
lemma sieveDualDensity_zero (g : ℕ → ℝ) : sieveDualDensity g 0 = 0 := by
  simp [sieveDualDensity_def]

@[simp]
lemma sieveDualDensity_one (g : ℕ → ℝ) : sieveDualDensity g 1 = 1 := by
  simp [sieveDualDensity_def]

lemma sieveDualDensity_of_not_squarefree (g : ℕ → ℝ) {d : ℕ} (hd : ¬ Squarefree d) :
    sieveDualDensity g d = 0 := by
  simp [sieveDualDensity_def, hd]

lemma sieveDualDensity_of_squarefree (g : ℕ → ℝ) {d : ℕ} (hd : Squarefree d)
    (hg : ∀ p ∈ d.primeFactors, g p ≠ 1) :
    sieveDualDensity g d = ∏ p ∈ d.primeFactors, (g p / (1 - g p)) := by
  rw [sieveDualDensity_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hd, hg⟩)

lemma sieveDualDensity_prime (g : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (hg : g p ≠ 1) :
    sieveDualDensity g p = g p / (1 - g p) := by
  rw [sieveDualDensity_of_squarefree g hp.squarefree (by simpa [hp.primeFactors] using hg),
    hp.primeFactors, Finset.prod_singleton]

theorem sieveDualDensity_mul_of_coprime (g : ℕ → ℝ) {a b : ℕ} (hcop : Nat.Coprime a b) :
    sieveDualDensity g (a * b) = sieveDualDensity g a * sieveDualDensity g b := by
  by_cases ha : Squarefree a ∧ ∀ p ∈ a.primeFactors, g p ≠ 1
  · by_cases hb : Squarefree b ∧ ∀ p ∈ b.primeFactors, g p ≠ 1
    · have hab_sq : Squarefree (a * b) := Nat.squarefree_mul_iff.mpr ⟨hcop, ha.1, hb.1⟩
      have hab_ne : ∀ p ∈ (a * b).primeFactors, g p ≠ 1 := fun p hp ↦ by
        rw [hcop.primeFactors_mul] at hp
        exact (Finset.mem_union.mp hp).elim (ha.2 p) (hb.2 p)
      rw [sieveDualDensity_of_squarefree g hab_sq hab_ne,
        sieveDualDensity_of_squarefree g ha.1 ha.2,
        sieveDualDensity_of_squarefree g hb.1 hb.2, hcop.primeFactors_mul,
        Finset.prod_union hcop.disjoint_primeFactors]
    · have hab : ¬ (Squarefree (a * b) ∧ ∀ p ∈ (a * b).primeFactors, g p ≠ 1) := fun h ↦
        hb ⟨(Nat.squarefree_mul_iff.mp h.1).2.2,
          fun p hp ↦ h.2 p (hcop.primeFactors_mul ▸ Finset.mem_union_right _ hp)⟩
      simp only [sieveDualDensity_def, hb, hab, ↓reduceIte, mul_zero]
  · have hab : ¬ (Squarefree (a * b) ∧ ∀ p ∈ (a * b).primeFactors, g p ≠ 1) := fun h ↦
      ha ⟨(Nat.squarefree_mul_iff.mp h.1).2.1,
        fun p hp ↦ h.2 p (hcop.primeFactors_mul ▸ Finset.mem_union_left _ hp)⟩
    simp only [sieveDualDensity_def, ha, hab, ↓reduceIte, zero_mul]

lemma isMultiplicativeOnDivisors_sieveDualDensity (g : ℕ → ℝ) (P : ℕ) :
    IsMultiplicativeOnDivisors P (sieveDualDensity g) :=
  ⟨sieveDualDensity_one g, fun _ _ _ _ hcop ↦ sieveDualDensity_mul_of_coprime g hcop⟩

lemma sieveDualDensity_nonneg {g : ℕ → ℝ} {d : ℕ}
    (hg : ∀ p ∈ d.primeFactors, 0 ≤ g p ∧ g p < 1) : 0 ≤ sieveDualDensity g d := by
  by_cases hd : Squarefree d
  · rw [sieveDualDensity_of_squarefree g hd fun p hp ↦ (hg p hp).2.ne]
    exact Finset.prod_nonneg fun p hp ↦ div_nonneg (hg p hp).1 (by linarith [(hg p hp).2])
  · rw [sieveDualDensity_of_not_squarefree g hd]

noncomputable def shiftedSieveDensity (g₁ g₂ : ℕ → ℝ) (d : ℕ) : ℝ :=
  if Squarefree d ∧ ∀ p ∈ d.primeFactors, g₂ p ≠ 1 then
    ∏ p ∈ d.primeFactors, (g₁ p / (1 - g₂ p))
  else 0

lemma shiftedSieveDensity_def (g₁ g₂ : ℕ → ℝ) (d : ℕ) :
    shiftedSieveDensity g₁ g₂ d =
      if Squarefree d ∧ ∀ p ∈ d.primeFactors, g₂ p ≠ 1 then
        ∏ p ∈ d.primeFactors, (g₁ p / (1 - g₂ p))
      else 0 :=
  rfl

@[simp]
lemma shiftedSieveDensity_zero (g₁ g₂ : ℕ → ℝ) : shiftedSieveDensity g₁ g₂ 0 = 0 := by
  simp [shiftedSieveDensity_def]

@[simp]
lemma shiftedSieveDensity_one (g₁ g₂ : ℕ → ℝ) : shiftedSieveDensity g₁ g₂ 1 = 1 := by
  simp [shiftedSieveDensity_def]

lemma shiftedSieveDensity_of_not_squarefree (g₁ g₂ : ℕ → ℝ) {d : ℕ} (hd : ¬ Squarefree d) :
    shiftedSieveDensity g₁ g₂ d = 0 := by
  simp [shiftedSieveDensity_def, hd]

lemma shiftedSieveDensity_of_squarefree (g₁ g₂ : ℕ → ℝ) {d : ℕ} (hd : Squarefree d)
    (hg₂ : ∀ p ∈ d.primeFactors, g₂ p ≠ 1) :
    shiftedSieveDensity g₁ g₂ d = ∏ p ∈ d.primeFactors, (g₁ p / (1 - g₂ p)) := by
  rw [shiftedSieveDensity_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hd, hg₂⟩)

lemma shiftedSieveDensity_prime (g₁ g₂ : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (hg₂ : g₂ p ≠ 1) :
    shiftedSieveDensity g₁ g₂ p = g₁ p / (1 - g₂ p) := by
  rw [shiftedSieveDensity_of_squarefree g₁ g₂ hp.squarefree
    (by simpa [hp.primeFactors] using hg₂), hp.primeFactors, Finset.prod_singleton]

theorem shiftedSieveDensity_mul_of_coprime (g₁ g₂ : ℕ → ℝ) {a b : ℕ} (hcop : Nat.Coprime a b) :
    shiftedSieveDensity g₁ g₂ (a * b) =
      shiftedSieveDensity g₁ g₂ a * shiftedSieveDensity g₁ g₂ b := by
  by_cases ha : Squarefree a ∧ ∀ p ∈ a.primeFactors, g₂ p ≠ 1
  · by_cases hb : Squarefree b ∧ ∀ p ∈ b.primeFactors, g₂ p ≠ 1
    · have hab_sq : Squarefree (a * b) := Nat.squarefree_mul_iff.mpr ⟨hcop, ha.1, hb.1⟩
      have hab_ne : ∀ p ∈ (a * b).primeFactors, g₂ p ≠ 1 := fun p hp ↦ by
        rw [hcop.primeFactors_mul] at hp
        exact (Finset.mem_union.mp hp).elim (ha.2 p) (hb.2 p)
      rw [shiftedSieveDensity_of_squarefree g₁ g₂ hab_sq hab_ne,
        shiftedSieveDensity_of_squarefree g₁ g₂ ha.1 ha.2,
        shiftedSieveDensity_of_squarefree g₁ g₂ hb.1 hb.2, hcop.primeFactors_mul,
        Finset.prod_union hcop.disjoint_primeFactors]
    · have hab : ¬ (Squarefree (a * b) ∧ ∀ p ∈ (a * b).primeFactors, g₂ p ≠ 1) := fun h ↦
        hb ⟨(Nat.squarefree_mul_iff.mp h.1).2.2,
          fun p hp ↦ h.2 p (hcop.primeFactors_mul ▸ Finset.mem_union_right _ hp)⟩
      simp only [shiftedSieveDensity_def, hb, hab, ↓reduceIte, mul_zero]
  · have hab : ¬ (Squarefree (a * b) ∧ ∀ p ∈ (a * b).primeFactors, g₂ p ≠ 1) := fun h ↦
      ha ⟨(Nat.squarefree_mul_iff.mp h.1).2.1,
        fun p hp ↦ h.2 p (hcop.primeFactors_mul ▸ Finset.mem_union_left _ hp)⟩
    simp only [shiftedSieveDensity_def, ha, hab, ↓reduceIte, zero_mul]

lemma isMultiplicativeOnDivisors_shiftedSieveDensity (g₁ g₂ : ℕ → ℝ) (P : ℕ) :
    IsMultiplicativeOnDivisors P (shiftedSieveDensity g₁ g₂) :=
  ⟨shiftedSieveDensity_one g₁ g₂,
    fun _ _ _ _ hcop ↦ shiftedSieveDensity_mul_of_coprime g₁ g₂ hcop⟩

lemma shiftedSieveDensity_nonneg {g₁ g₂ : ℕ → ℝ} {d : ℕ}
    (hg : ∀ p ∈ d.primeFactors, 0 ≤ g₁ p ∧ g₂ p < 1) : 0 ≤ shiftedSieveDensity g₁ g₂ d := by
  by_cases hd : Squarefree d
  · rw [shiftedSieveDensity_of_squarefree g₁ g₂ hd fun p hp ↦ (hg p hp).2.ne]
    exact Finset.prod_nonneg fun p hp ↦ div_nonneg (hg p hp).1 (by linarith [(hg p hp).2])
  · rw [shiftedSieveDensity_of_not_squarefree g₁ g₂ hd]

theorem sieveDualDensity_shiftedSieveDensity_prime {g₁ g₂ : ℕ → ℝ} {p : ℕ} (hp : p.Prime)
    (hg₂ : g₂ p ≠ 1) (hg₁₂ : 1 - g₁ p - g₂ p ≠ 0) :
    sieveDualDensity (shiftedSieveDensity g₁ g₂) p = g₁ p / (1 - g₁ p - g₂ p) := by
  have hsub : 1 - g₂ p ≠ 0 := sub_ne_zero.mpr hg₂.symm
  have hshift_ne : shiftedSieveDensity g₁ g₂ p ≠ 1 := by
    rw [shiftedSieveDensity_prime g₁ g₂ hp hg₂]
    intro heq
    have h1 : g₁ p = 1 - g₂ p := (div_eq_one_iff_eq hsub).mp heq
    exact hg₁₂ (by linarith)
  rw [sieveDualDensity_prime _ hp hshift_ne, shiftedSieveDensity_prime _ _ hp hg₂]
  have hden : 1 - g₁ p / (1 - g₂ p) = (1 - g₁ p - g₂ p) / (1 - g₂ p) := by
    rw [one_sub_div hsub]
    ring
  rw [hden, div_div_div_cancel_right₀ hsub]

lemma squarefree_induction {P : ℕ → Prop} (h1 : P 1)
    (hmul : ∀ p m : ℕ, p.Prime → ¬ p ∣ m → Squarefree m → P m → P (p * m))
    {Q : ℕ} (hQ : Squarefree Q) : P Q := by
  rw [← Nat.prod_primeFactors_of_squarefree hQ]
  have hS : ∀ p ∈ Q.primeFactors, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  revert hS
  induction Q.primeFactors using Finset.cons_induction with
  | empty => intro _; exact h1
  | cons p s hps ih =>
    intro hS
    have hp : p.Prime := hS p (Finset.mem_cons_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_cons_of_mem hq)
    have hndvd : ¬ p ∣ ∏ q ∈ s, q := by
      rw [Prime.dvd_finsetProd_iff hp.prime]
      rintro ⟨q, hq, hpq⟩
      exact hps ((((Nat.dvd_prime (hs_prime q hq)).mp hpq).resolve_left hp.ne_one) ▸ hq)
    have hsq_s : Squarefree (∏ q ∈ s, q) := by
      clear ih hps hp hndvd hS
      revert hs_prime
      induction s using Finset.cons_induction with
      | empty => intro _; exact squarefree_one
      | cons q t hqt iht =>
        intro hs_prime
        have hq : q.Prime := hs_prime q (Finset.mem_cons_self q t)
        have ht_prime : ∀ r ∈ t, r.Prime := fun r hr ↦ hs_prime r (Finset.mem_cons_of_mem hr)
        have hcop : Nat.Coprime q (∏ r ∈ t, r) :=
          Nat.Coprime.prod_right fun r hr ↦ hq.coprime_iff_not_dvd.mpr fun hd ↦
            hqt ((((Nat.dvd_prime (ht_prime r hr)).mp hd).resolve_left hq.ne_one) ▸ hr)
        rw [Finset.prod_cons, Nat.squarefree_mul_iff]
        exact ⟨hcop, hq.squarefree, iht ht_prime⟩
    rw [Finset.prod_cons]
    exact hmul p (∏ q ∈ s, q) hp hndvd hsq_s (ih hs_prime)

theorem sum_coprime_divisors_mul_prod_one_sub_sub_eq_one {R : Type*} [CommRing R] {Q : ℕ}
    (hQ : Squarefree Q) {g₁ g₂ : ℕ → R} (hg₁ : IsMultiplicativeOnDivisors Q g₁)
    (hg₂ : IsMultiplicativeOnDivisors Q g₂) :
    (∑ c ∈ (Q.divisors ×ˢ Q.divisors).filter (fun c ↦ Nat.Coprime c.1 c.2),
      g₁ c.1 * g₂ c.2 *
        ∏ p ∈ Q.primeFactors with ¬ p ∣ c.1 * c.2, (1 - g₁ p - g₂ p)) = 1 := by
  revert hg₁ hg₂
  refine squarefree_induction
    (P := fun Q ↦ ∀ {g₁ g₂ : ℕ → R},
      IsMultiplicativeOnDivisors Q g₁ → IsMultiplicativeOnDivisors Q g₂ →
        (∑ c ∈ (Q.divisors ×ˢ Q.divisors).filter (fun c ↦ Nat.Coprime c.1 c.2),
          g₁ c.1 * g₂ c.2 *
            ∏ p ∈ Q.primeFactors with ¬ p ∣ c.1 * c.2, (1 - g₁ p - g₂ p)) = 1)
    ?_ ?_ hQ
  · intro g₁ g₂ hg₁ hg₂
    have hflt1 : (({(1, 1)} : Finset (ℕ × ℕ)).filter fun c ↦ Nat.Coprime c.1 c.2) =
        {(1, 1)} := by decide
    simp only [Nat.divisors_one, Finset.singleton_product_singleton, hflt1,
      Finset.sum_singleton, Nat.primeFactors_one, Finset.filter_empty, Finset.prod_empty,
      hg₁.1, hg₂.1, mul_one]
  · intro p m hp hpm hm ih g₁ g₂ hg₁ hg₂
    have hcop_pm : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
    have hm0 : m ≠ 0 := hm.ne_zero
    have hp0 : p ≠ 0 := hp.ne_zero
    have hpm0 : p * m ≠ 0 := mul_ne_zero hp0 hm0
    have hg₁m : IsMultiplicativeOnDivisors m g₁ := hg₁.mono_dvd (dvd_mul_left m p)
    have hg₂m : IsMultiplicativeOnDivisors m g₂ := hg₂.mono_dvd (dvd_mul_left m p)
    have hpf : (p * m).primeFactors = insert p m.primeFactors := by
      rw [hcop_pm.primeFactors_mul, hp.primeFactors, Finset.singleton_union]
    have hp_not_mem : p ∉ m.primeFactors := fun hmem ↦ hpm (Nat.dvd_of_mem_primeFactors hmem)
    let S := (m.divisors ×ˢ m.divisors).filter (fun c : ℕ × ℕ ↦ Nat.Coprime c.1 c.2)
    let f₀ : ℕ × ℕ → ℕ × ℕ := fun c ↦ (c.1, c.2)
    let f₁ : ℕ × ℕ → ℕ × ℕ := fun c ↦ (p * c.1, c.2)
    let f₂ : ℕ × ℕ → ℕ × ℕ := fun c ↦ (c.1, p * c.2)
    have hbij : ((p * m).divisors ×ˢ (p * m).divisors).filter (fun c ↦ Nat.Coprime c.1 c.2) =
        S.image f₀ ∪ S.image f₁ ∪ S.image f₂ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, Finset.mem_union,
        Finset.mem_image, Prod.exists, S, f₀, f₁, f₂]
      constructor
      · rintro ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hab⟩
        by_cases hpa : p ∣ a
        · rcases hpa with ⟨a', rfl⟩
          have ha'm : a' ∣ m := (Nat.mul_dvd_mul_iff_left hp.pos).mp ha
          have hpb : ¬ p ∣ b := fun hpb ↦
            Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, dvd_mul_right p a', hpb⟩ hab
          have hbm : b ∣ m := (hp.coprime_iff_not_dvd.mpr hpb).symm.dvd_of_dvd_mul_left hb
          exact Or.inl (Or.inr ⟨a', b,
            ⟨⟨⟨ha'm, hm0⟩, ⟨hbm, hm0⟩⟩, (Nat.coprime_mul_iff_left.mp hab).2⟩, rfl⟩)
        · have ham : a ∣ m := (hp.coprime_iff_not_dvd.mpr hpa).symm.dvd_of_dvd_mul_left ha
          by_cases hpb : p ∣ b
          · rcases hpb with ⟨b', rfl⟩
            have hb'm : b' ∣ m := (Nat.mul_dvd_mul_iff_left hp.pos).mp hb
            exact Or.inr ⟨a, b',
              ⟨⟨⟨ham, hm0⟩, ⟨hb'm, hm0⟩⟩, (Nat.coprime_mul_iff_right.mp hab).2⟩, rfl⟩
          · have hbm : b ∣ m := (hp.coprime_iff_not_dvd.mpr hpb).symm.dvd_of_dvd_mul_left hb
            exact Or.inl (Or.inl ⟨a, b, ⟨⟨⟨ham, hm0⟩, ⟨hbm, hm0⟩⟩, hab⟩, rfl⟩)
      · rintro ((⟨a', b', ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hcop⟩, heq⟩ |
            ⟨a', b', ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hcop⟩, heq⟩) |
            ⟨a', b', ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hcop⟩, heq⟩) <;>
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        · exact ⟨⟨⟨ha.trans (dvd_mul_left m p), hpm0⟩, ⟨hb.trans (dvd_mul_left m p), hpm0⟩⟩, hcop⟩
        · exact ⟨⟨⟨mul_dvd_mul_left p ha, hpm0⟩, ⟨hb.trans (dvd_mul_left m p), hpm0⟩⟩,
            (hcop_pm.coprime_dvd_right hb).mul_left hcop⟩
        · exact ⟨⟨⟨ha.trans (dvd_mul_left m p), hpm0⟩, ⟨mul_dvd_mul_left p hb, hpm0⟩⟩,
            (hcop_pm.coprime_dvd_right ha).symm.mul_right hcop⟩
    have hndvd_m : ∀ {x : ℕ}, x ∈ m.divisors → ¬ p ∣ x := fun hx hpx ↦
      hpm (hpx.trans (Nat.dvd_of_mem_divisors hx))
    have hdisj₀₁ : Disjoint (S.image f₀) (S.image f₁) := by
      refine Finset.disjoint_left.mpr ?_
      rintro _ ha hb
      rcases Finset.mem_image.mp ha with ⟨c, hc, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨d, _, heq⟩
      exact hndvd_m (Finset.mem_product.mp (Finset.mem_filter.mp hc).1).1
        ⟨d.1, (Prod.mk.inj heq).1.symm⟩
    have hdisj₀₁_₂ : Disjoint (S.image f₀ ∪ S.image f₁) (S.image f₂) := by
      refine Finset.disjoint_left.mpr ?_
      rintro _ hab hc
      rcases Finset.mem_image.mp hc with ⟨d, _, heq⟩
      rcases Finset.mem_union.mp hab with ha | hb
      · rcases Finset.mem_image.mp ha with ⟨c, hc', rfl⟩
        exact hndvd_m (Finset.mem_product.mp (Finset.mem_filter.mp hc').1).2
          ⟨d.2, (Prod.mk.inj heq).2.symm⟩
      · rcases Finset.mem_image.mp hb with ⟨c, hc', rfl⟩
        exact hndvd_m (Finset.mem_product.mp (Finset.mem_filter.mp hc').1).2
          ⟨d.2, (Prod.mk.inj heq).2.symm⟩
    have hinj₀ : Set.InjOn f₀ S := fun _ _ _ _ h ↦ h
    have hinj₁ : Set.InjOn f₁ S := fun x _ y _ h ↦
      Prod.ext (mul_left_cancel₀ hp0 (Prod.mk.inj h).1) (Prod.mk.inj h).2
    have hinj₂ : Set.InjOn f₂ S := fun x _ y _ h ↦
      Prod.ext (Prod.mk.inj h).1 (mul_left_cancel₀ hp0 (Prod.mk.inj h).2)
    rw [hbij, Finset.sum_union hdisj₀₁_₂, Finset.sum_union hdisj₀₁,
      Finset.sum_image hinj₀, Finset.sum_image hinj₁, Finset.sum_image hinj₂,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hterm : ∀ c ∈ S,
        g₁ c.1 * g₂ c.2 * (∏ q ∈ (p * m).primeFactors with ¬ q ∣ c.1 * c.2, (1 - g₁ q - g₂ q)) +
        g₁ (p * c.1) * g₂ c.2 *
          (∏ q ∈ (p * m).primeFactors with ¬ q ∣ p * c.1 * c.2, (1 - g₁ q - g₂ q)) +
        g₁ c.1 * g₂ (p * c.2) *
          (∏ q ∈ (p * m).primeFactors with ¬ q ∣ c.1 * (p * c.2), (1 - g₁ q - g₂ q)) =
        g₁ c.1 * g₂ c.2 * (∏ q ∈ m.primeFactors with ¬ q ∣ c.1 * c.2, (1 - g₁ q - g₂ q)) := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcm, _⟩
      rcases Finset.mem_product.mp hcm with ⟨hc1, hc2⟩
      have hc1m := Nat.dvd_of_mem_divisors hc1
      have hc2m := Nat.dvd_of_mem_divisors hc2
      have hpc1 : ¬ p ∣ c.1 := hndvd_m hc1
      have hpc2 : ¬ p ∣ c.2 := hndvd_m hc2
      have hpc12 : ¬ p ∣ c.1 * c.2 := fun hdvd ↦
        (hp.dvd_mul.mp hdvd).elim hpc1 hpc2
      have hgm1 : g₁ (p * c.1) = g₁ p * g₁ c.1 :=
        hg₁.2 (dvd_mul_right p m) (hc1m.trans (dvd_mul_left m p)) (hcop_pm.coprime_dvd_right hc1m)
      have hgm2 : g₂ (p * c.2) = g₂ p * g₂ c.2 :=
        hg₂.2 (dvd_mul_right p m) (hc2m.trans (dvd_mul_left m p)) (hcop_pm.coprime_dvd_right hc2m)
      have hflt0 : ((p * m).primeFactors.filter fun q ↦ ¬ q ∣ c.1 * c.2) =
          insert p (m.primeFactors.filter fun q ↦ ¬ q ∣ c.1 * c.2) := by
        ext q; simp only [hpf, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hqm, hqd⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hqm, hqd⟩
        · rintro (rfl | ⟨hqm, hqd⟩)
          · exact ⟨Or.inl rfl, hpc12⟩
          · exact ⟨Or.inr hqm, hqd⟩
      have hflt1 : ((p * m).primeFactors.filter fun q ↦ ¬ q ∣ p * c.1 * c.2) =
          m.primeFactors.filter fun q ↦ ¬ q ∣ c.1 * c.2 := by
        ext q; simp only [hpf, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hqm, hqd⟩
          · exact False.elim (hqd (dvd_mul_of_dvd_left (dvd_mul_right q c.1) c.2))
          · exact ⟨hqm, fun hd ↦ hqd (mul_assoc p c.1 c.2 ▸ dvd_mul_of_dvd_right hd p)⟩
        · rintro ⟨hqm, hqd⟩
          have hqp : q ≠ p := fun h ↦ hp_not_mem (h ▸ hqm)
          have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqm
          refine ⟨Or.inr hqm, fun hd ↦ hqd ?_⟩
          rw [mul_assoc] at hd
          exact (hqprime.dvd_mul.mp hd).resolve_left fun hqp' ↦
            hqp (((Nat.dvd_prime hp).mp hqp').resolve_left hqprime.ne_one)
      have hflt2 : ((p * m).primeFactors.filter fun q ↦ ¬ q ∣ c.1 * (p * c.2)) =
          m.primeFactors.filter fun q ↦ ¬ q ∣ c.1 * c.2 := by
        rw [show c.1 * (p * c.2) = p * c.1 * c.2 by ring]
        exact hflt1
      have hp_not_flt : p ∉ m.primeFactors.filter fun q ↦ ¬ q ∣ c.1 * c.2 :=
        fun h ↦ hp_not_mem (Finset.mem_filter.mp h).1
      rw [hgm1, hgm2, hflt0, Finset.prod_insert hp_not_flt, hflt1, hflt2]
      ring
    rw [Finset.sum_congr rfl hterm]
    exact ih hg₁m hg₂m

theorem sum_coprime_divisors_mul_eq_sum_divisorSum_mul_prod {R : Type*} [CommRing R] {P : ℕ}
    (hP : Squarefree P) (w₁ w₂ : ℕ → R) {g₁ g₂ : ℕ → R}
    (hg₁ : IsMultiplicativeOnDivisors P g₁) (hg₂ : IsMultiplicativeOnDivisors P g₂) :
    (∑ d ∈ (P.divisors ×ˢ P.divisors).filter (fun d ↦ Nat.Coprime d.1 d.2),
      w₁ d.1 * w₂ d.2 * g₁ d.1 * g₂ d.2) =
    ∑ b ∈ (P.divisors ×ˢ P.divisors).filter (fun b ↦ Nat.Coprime b.1 b.2),
      (∑ d₁ ∈ b.1.divisors, w₁ d₁) * (∑ d₂ ∈ b.2.divisors, w₂ d₂) * g₁ b.1 * g₂ b.2 *
        ∏ p ∈ P.primeFactors with ¬ p ∣ b.1 * b.2, (1 - g₁ p - g₂ p) := by
  have hP0 : P ≠ 0 := hP.ne_zero
  let Pairs := (P.divisors ×ˢ P.divisors).filter (fun d : ℕ × ℕ ↦ Nat.Coprime d.1 d.2)
  symm
  calc ∑ b ∈ Pairs, (∑ d₁ ∈ b.1.divisors, w₁ d₁) * (∑ d₂ ∈ b.2.divisors, w₂ d₂) *
        g₁ b.1 * g₂ b.2 * ∏ p ∈ P.primeFactors with ¬ p ∣ b.1 * b.2, (1 - g₁ p - g₂ p)
      = ∑ b ∈ Pairs, ∑ d ∈ b.1.divisors ×ˢ b.2.divisors,
          w₁ d.1 * w₂ d.2 * g₁ b.1 * g₂ b.2 *
            ∏ p ∈ P.primeFactors with ¬ p ∣ b.1 * b.2, (1 - g₁ p - g₂ p) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul, Finset.sum_mul,
          Finset.sum_mul]
    _ = ∑ b ∈ Pairs, ∑ d ∈ Pairs with d.1 ∣ b.1 ∧ d.2 ∣ b.2,
          w₁ d.1 * w₂ d.2 * g₁ b.1 * g₂ b.2 *
            ∏ p ∈ P.primeFactors with ¬ p ∣ b.1 * b.2, (1 - g₁ p - g₂ p) := by
        refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
        rcases Finset.mem_filter.mp hb with ⟨hbP, hbcop⟩
        rcases Finset.mem_product.mp hbP with ⟨hb1, hb2⟩
        have hb1P := Nat.dvd_of_mem_divisors hb1
        have hb2P := Nat.dvd_of_mem_divisors hb2
        have hb10 : b.1 ≠ 0 := fun h ↦ hP0 (zero_dvd_iff.mp (h ▸ hb1P))
        have hb20 : b.2 ≠ 0 := fun h ↦ hP0 (zero_dvd_iff.mp (h ▸ hb2P))
        ext ⟨d₁, d₂⟩
        simp only [Finset.mem_product, Nat.mem_divisors, Finset.mem_filter, Pairs]
        refine ⟨fun ⟨⟨hd1, _⟩, ⟨hd2, _⟩⟩ ↦ ⟨⟨⟨⟨hd1.trans hb1P, hP0⟩, ⟨hd2.trans hb2P, hP0⟩⟩,
          (hbcop.coprime_dvd_left hd1).coprime_dvd_right hd2⟩, hd1, hd2⟩,
          fun ⟨_, hd1, hd2⟩ ↦ ⟨⟨hd1, hb10⟩, ⟨hd2, hb20⟩⟩⟩
    _ = ∑ d ∈ Pairs, ∑ b ∈ Pairs with d.1 ∣ b.1 ∧ d.2 ∣ b.2,
          w₁ d.1 * w₂ d.2 * g₁ b.1 * g₂ b.2 *
            ∏ p ∈ P.primeFactors with ¬ p ∣ b.1 * b.2, (1 - g₁ p - g₂ p) := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
    _ = ∑ d ∈ Pairs, w₁ d.1 * w₂ d.2 * g₁ d.1 * g₂ d.2 := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rcases Finset.mem_filter.mp hd with ⟨hdP, hdcop⟩
        rcases Finset.mem_product.mp hdP with ⟨hd1, hd2⟩
        have hd1P := Nat.dvd_of_mem_divisors hd1
        have hd2P := Nat.dvd_of_mem_divisors hd2
        have hd10 : d.1 ≠ 0 := fun h ↦ hP0 (zero_dvd_iff.mp (h ▸ hd1P))
        have hd20 : d.2 ≠ 0 := fun h ↦ hP0 (zero_dvd_iff.mp (h ▸ hd2P))
        have hd12P : d.1 * d.2 ∣ P := hdcop.mul_dvd_of_dvd_of_dvd hd1P hd2P
        rcases hd12P with ⟨Q, hPQ⟩
        have hQ0 : Q ≠ 0 := fun h ↦ hP0 (by simp [hPQ, h])
        have hP_sq : Nat.Coprime (d.1 * d.2) Q ∧ Squarefree (d.1 * d.2) ∧ Squarefree Q :=
          Nat.squarefree_mul_iff.mp (hPQ ▸ hP)
        have hcop1Q : Nat.Coprime d.1 Q := (Nat.coprime_mul_iff_left.mp hP_sq.1).1
        have hcop2Q : Nat.Coprime d.2 Q := (Nat.coprime_mul_iff_left.mp hP_sq.1).2
        let SQ := (Q.divisors ×ˢ Q.divisors).filter (fun c : ℕ × ℕ ↦ Nat.Coprime c.1 c.2)
        let pairMap : ℕ × ℕ → ℕ × ℕ := fun c ↦ (d.1 * c.1, d.2 * c.2)
        have hbij : (Pairs.filter fun b ↦ d.1 ∣ b.1 ∧ d.2 ∣ b.2) = SQ.image pairMap := by
          ext ⟨b₁, b₂⟩
          simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, Finset.mem_image,
            Prod.exists, Pairs, SQ, pairMap]
          constructor
          · rintro ⟨⟨⟨⟨hb1P, _⟩, ⟨hb2P, _⟩⟩, hbcop⟩, ⟨c₁, rfl⟩, ⟨c₂, rfl⟩⟩
            have hmulP : (d.1 * d.2) * (c₁ * c₂) ∣ (d.1 * d.2) * Q := by
              rw [← hPQ, show (d.1 * d.2) * (c₁ * c₂) = (d.1 * c₁) * (d.2 * c₂) by ring]
              exact hbcop.mul_dvd_of_dvd_of_dvd hb1P hb2P
            have hc12Q : c₁ * c₂ ∣ Q :=
              (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (mul_ne_zero hd10 hd20))).mp hmulP
            have hccop : Nat.Coprime c₁ c₂ :=
              (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hbcop).2).2
            exact ⟨c₁, c₂, ⟨⟨⟨(dvd_mul_right c₁ c₂).trans hc12Q, hQ0⟩,
              ⟨(dvd_mul_left c₂ c₁).trans hc12Q, hQ0⟩⟩, hccop⟩, rfl⟩
          · rintro ⟨c₁, c₂, ⟨⟨⟨hc1Q, _⟩, ⟨hc2Q, _⟩⟩, hccop⟩, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            have hb1P : d.1 * c₁ ∣ P := by
              rcases hc1Q with ⟨u₁, h1⟩; rw [hPQ, h1]; exact ⟨d.2 * u₁, by ring⟩
            have hb2P : d.2 * c₂ ∣ P := by
              rcases hc2Q with ⟨u₂, h2⟩; rw [hPQ, h2]; exact ⟨d.1 * u₂, by ring⟩
            have hbcop : Nat.Coprime (d.1 * c₁) (d.2 * c₂) :=
              (hdcop.mul_right (hcop1Q.coprime_dvd_right hc2Q)).mul_left
                ((hcop2Q.coprime_dvd_right hc1Q).symm.mul_right hccop)
            exact ⟨⟨⟨⟨hb1P, hP0⟩, ⟨hb2P, hP0⟩⟩, hbcop⟩,
              dvd_mul_right d.1 c₁, dvd_mul_right d.2 c₂⟩
        have hinj : Set.InjOn pairMap SQ := fun x _ y _ h ↦
          Prod.ext (mul_left_cancel₀ hd10 (Prod.mk.inj h).1)
            (mul_left_cancel₀ hd20 (Prod.mk.inj h).2)
        rw [hbij, Finset.sum_image hinj]
        have hinner : ∀ c ∈ SQ,
            w₁ d.1 * w₂ d.2 * g₁ (d.1 * c.1) * g₂ (d.2 * c.2) *
              (∏ p ∈ P.primeFactors with ¬ p ∣ (d.1 * c.1) * (d.2 * c.2), (1 - g₁ p - g₂ p)) =
            (w₁ d.1 * w₂ d.2 * g₁ d.1 * g₂ d.2) *
              (g₁ c.1 * g₂ c.2 *
                ∏ p ∈ Q.primeFactors with ¬ p ∣ c.1 * c.2, (1 - g₁ p - g₂ p)) := by
          intro c hc
          rcases Finset.mem_filter.mp hc with ⟨hcQ, _⟩
          rcases Finset.mem_product.mp hcQ with ⟨hc1Q, hc2Q⟩
          have hc1d := Nat.dvd_of_mem_divisors hc1Q
          have hc2d := Nat.dvd_of_mem_divisors hc2Q
          have hg1_mul : g₁ (d.1 * c.1) = g₁ d.1 * g₁ c.1 :=
            hg₁.2 hd1P (hPQ ▸ hc1d.trans (dvd_mul_left Q (d.1 * d.2)))
              (hcop1Q.coprime_dvd_right hc1d)
          have hg2_mul : g₂ (d.2 * c.2) = g₂ d.2 * g₂ c.2 :=
            hg₂.2 hd2P (hPQ ▸ hc2d.trans (dvd_mul_left Q (d.1 * d.2)))
              (hcop2Q.coprime_dvd_right hc2d)
          have hflt : (P.primeFactors.filter fun p ↦ ¬ p ∣ (d.1 * c.1) * (d.2 * c.2)) =
              Q.primeFactors.filter fun p ↦ ¬ p ∣ c.1 * c.2 := by
            ext p
            rw [hPQ, hP_sq.1.primeFactors_mul]
            simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hpd | hpQ, hnd⟩
              · exfalso
                apply hnd
                exact (Nat.dvd_of_mem_primeFactors hpd).trans ⟨c.1 * c.2, by ring⟩
              · refine ⟨hpQ, fun hd ↦ hnd (hd.trans ⟨d.1 * d.2, by ring⟩)⟩
            · rintro ⟨hpQ, hnd⟩
              have hp_prime := Nat.prime_of_mem_primeFactors hpQ
              have hp_ndvd_d : ¬ p ∣ d.1 * d.2 := fun hd ↦
                Nat.Prime.not_coprime_iff_dvd.mpr
                  ⟨p, hp_prime, hd, Nat.dvd_of_mem_primeFactors hpQ⟩ hP_sq.1
              refine ⟨Or.inr hpQ, fun hd ↦ hnd ?_⟩
              rw [show (d.1 * c.1) * (d.2 * c.2) = (d.1 * d.2) * (c.1 * c.2) by ring] at hd
              exact (hp_prime.dvd_mul.mp hd).resolve_left hp_ndvd_d
          rw [hg1_mul, hg2_mul, hflt]
          ring
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
          sum_coprime_divisors_mul_prod_one_sub_sub_eq_one hP_sq.2.2
            (hg₁.mono_dvd (hPQ ▸ dvd_mul_left Q (d.1 * d.2)))
            (hg₂.mono_dvd (hPQ ▸ dvd_mul_left Q (d.1 * d.2))), mul_one]

theorem sum_divisors_mul_eq_sum_divisorSum_mul_prod {R : Type*} [CommRing R] {P : ℕ}
    (hP : Squarefree P) (w : ℕ → R) {g : ℕ → R} (hg : IsMultiplicativeOnDivisors P g) :
    ∑ d ∈ P.divisors, w d * g d =
      ∑ b ∈ P.divisors, (∑ d ∈ b.divisors, w d) * g b *
        ∏ p ∈ P.primeFactors with ¬ p ∣ b, (1 - g p) := by
  let δ : ℕ → R := fun n ↦ if n = 1 then 1 else 0
  have hδ : IsMultiplicativeOnDivisors P δ := isMultiplicativeOnDivisors_ite_one P
  have h2 := sum_coprime_divisors_mul_eq_sum_divisorSum_mul_prod hP w δ hg hδ
  have hP0 : P ≠ 0 := hP.ne_zero
  let Pairs := (P.divisors ×ˢ P.divisors).filter (fun d : ℕ × ℕ ↦ Nat.Coprime d.1 d.2)
  have hsub : P.divisors.image (fun x ↦ (x, 1)) ⊆ Pairs := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨d₁, hd₁, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, Nat.coprime_one_right d₁⟩
    exact ⟨hd₁, Nat.mem_divisors.mpr ⟨one_dvd P, hP0⟩⟩
  have hlhs : (∑ d ∈ Pairs, w d.1 * δ d.2 * g d.1 * δ d.2) = ∑ d₁ ∈ P.divisors, w d₁ * g d₁ := by
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1]
      exact Finset.sum_congr rfl fun d₁ _ ↦ by simp [δ]
    · intro d hdP hdnot
      have hd2 : d.2 ≠ 1 := fun h2' ↦ hdnot <| Finset.mem_image.mpr
        ⟨d.1, (Finset.mem_product.mp (Finset.mem_filter.mp hdP).1).1, Prod.ext rfl h2'.symm⟩
      simp [δ, hd2]
  have hrhs : (∑ b ∈ Pairs, (∑ d₁ ∈ b.1.divisors, w d₁) * (∑ d₂ ∈ b.2.divisors, δ d₂) *
      g b.1 * δ b.2 * ∏ p ∈ P.primeFactors with ¬ p ∣ b.1 * b.2, (1 - g p - δ p)) =
      ∑ b₁ ∈ P.divisors, (∑ d₁ ∈ b₁.divisors, w d₁) * g b₁ *
        ∏ p ∈ P.primeFactors with ¬ p ∣ b₁, (1 - g p) := by
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      have hprod_eq : (∏ p ∈ P.primeFactors with ¬ p ∣ b₁ * 1, (1 - g p - δ p)) =
          ∏ p ∈ P.primeFactors with ¬ p ∣ b₁, (1 - g p) := by
        rw [mul_one]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp1 : p ≠ 1 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_one
        simp [δ, hp1]
      rw [hprod_eq]
      simp [δ]
    · intro b hbP hbnot
      have hb2 : b.2 ≠ 1 := fun h2' ↦ hbnot <| Finset.mem_image.mpr
        ⟨b.1, (Finset.mem_product.mp (Finset.mem_filter.mp hbP).1).1, Prod.ext rfl h2'.symm⟩
      simp [δ, hb2]
  rw [← hlhs, h2, hrhs]

theorem sum_divisors_mul_eq_prod_mul_sum_sieveDualDensity {P : ℕ} (hP : Squarefree P)
    (w : ℕ → ℝ) {g : ℕ → ℝ} (hg : IsMultiplicativeOnDivisors P g)
    (hg1 : ∀ p ∈ P.primeFactors, g p ≠ 1) :
    ∑ d ∈ P.divisors, w d * g d =
      (∏ p ∈ P.primeFactors, (1 - g p)) *
        ∑ b ∈ P.divisors, (∑ d ∈ b.divisors, w d) * sieveDualDensity g b := by
  rw [sum_divisors_mul_eq_sum_divisorSum_mul_prod hP w hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hbP : b ∣ P := Nat.dvd_of_mem_divisors hb
  have hb_sq : Squarefree b := hP.squarefree_of_dvd hbP
  have hgb : g b = ∏ p ∈ b.primeFactors, g p := hg.eq_prod_primeFactors hP hbP
  have hpart : P.primeFactors.filter (· ∣ b) = b.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨hp, _, _⟩, hpb⟩ ↦ ⟨hp, hpb, hb_sq.ne_zero⟩,
      fun ⟨hp, hpb, _⟩ ↦ ⟨⟨hp, hpb.trans hbP, hP.ne_zero⟩, hpb⟩⟩
  have hprod_split : (∏ p ∈ P.primeFactors, (1 - g p)) =
      (∏ p ∈ b.primeFactors, (1 - g p)) * ∏ p ∈ P.primeFactors with ¬ p ∣ b, (1 - g p) := by
    rw [← hpart, Finset.prod_filter_mul_prod_filter_not P.primeFactors (· ∣ b)]
  have hcancel : (∏ p ∈ b.primeFactors, (1 - g p)) * sieveDualDensity g b = g b := by
    have hgb_ne : ∀ p ∈ b.primeFactors, g p ≠ 1 := fun p hp ↦ by
      rw [← hpart] at hp
      exact hg1 p (Finset.mem_filter.mp hp).1
    rw [sieveDualDensity_of_squarefree g hb_sq hgb_ne, hgb, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpP : p ∈ P.primeFactors := by
      rw [← hpart] at hp
      exact (Finset.mem_filter.mp hp).1
    exact mul_div_cancel₀ (g p) (sub_ne_zero.mpr (hg1 p hpP).symm)
  rw [hprod_split]
  calc (∑ d ∈ b.divisors, w d) * g b * ∏ p ∈ P.primeFactors with ¬ p ∣ b, (1 - g p)
      = (∑ d ∈ b.divisors, w d) * ((∏ p ∈ b.primeFactors, (1 - g p)) * sieveDualDensity g b) *
          ∏ p ∈ P.primeFactors with ¬ p ∣ b, (1 - g p) := by rw [hcancel]
    _ = ((∏ p ∈ b.primeFactors, (1 - g p)) * ∏ p ∈ P.primeFactors with ¬ p ∣ b, (1 - g p)) *
          ((∑ d ∈ b.divisors, w d) * sieveDualDensity g b) := by ring

end Nat
end

/-! PaperLib, BetaSieve. -/
section
namespace Nat

open scoped ArithmeticFunction.Moebius

def IsBetaSieveDivisor (upper : Bool) (D β : ℝ) (d : ℕ) : Prop :=
  Squarefree d ∧ ∀ p ∈ d.primeFactors,
    (if upper then Even (d.primeFactors.filter (p < ·)).card
     else Odd (d.primeFactors.filter (p < ·)).card) →
      (∏ q ∈ d.primeFactors with p < q, (q : ℝ)) * (p : ℝ) ^ (β + 1) < D

@[simp]
lemma isBetaSieveDivisor_iff {upper : Bool} {D β : ℝ} {d : ℕ} :
    IsBetaSieveDivisor upper D β d ↔ Squarefree d ∧ ∀ p ∈ d.primeFactors,
      (if upper then Even (d.primeFactors.filter (p < ·)).card
       else Odd (d.primeFactors.filter (p < ·)).card) →
        (∏ q ∈ d.primeFactors with p < q, (q : ℝ)) * (p : ℝ) ^ (β + 1) < D := Iff.rfl

noncomputable instance instDecidableIsBetaSieveDivisor (upper : Bool) (D β : ℝ) (d : ℕ) :
    Decidable (IsBetaSieveDivisor upper D β d) :=
  Classical.dec _

lemma isBetaSieveDivisor_one (upper : Bool) (D β : ℝ) : IsBetaSieveDivisor upper D β 1 :=
  ⟨squarefree_one, by simp⟩

lemma not_isBetaSieveDivisor_zero (upper : Bool) (D β : ℝ) : ¬ IsBetaSieveDivisor upper D β 0 :=
  fun h ↦ not_squarefree_zero h.1

lemma exists_isBetaSieveDivisor (upper : Bool) (D β : ℝ) :
    ∃ d : ℕ, IsBetaSieveDivisor upper D β d := ⟨1, isBetaSieveDivisor_one upper D β⟩

lemma exists_not_isBetaSieveDivisor (upper : Bool) (D β : ℝ) :
    ∃ d : ℕ, ¬ IsBetaSieveDivisor upper D β d := ⟨0, not_isBetaSieveDivisor_zero upper D β⟩

theorem isBetaSieveDivisor_mul_prime_iff {upper : Bool} {D β : ℝ} {a p : ℕ} (ha : Squarefree a)
    (hp : p.Prime) (hgt : ∀ q ∈ a.primeFactors, p < q) :
    IsBetaSieveDivisor upper D β (a * p) ↔
      IsBetaSieveDivisor upper D β a ∧
        ((if upper then Even a.primeFactors.card else Odd a.primeFactors.card) →
          (a : ℝ) * (p : ℝ) ^ (β + 1) < D) := by
  have hp_not_mem : p ∉ a.primeFactors := fun hm ↦ lt_irrefl p (hgt p hm)
  have hndvd : ¬ p ∣ a := fun hd ↦ hp_not_mem (Nat.mem_primeFactors.mpr ⟨hp, hd, ha.ne_zero⟩)
  have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hap_sq : Squarefree (a * p) := Nat.squarefree_mul_iff.mpr ⟨hcop, ha, hp.squarefree⟩
  have hpf : (a * p).primeFactors = insert p a.primeFactors := by
    rw [hcop.primeFactors_mul, hp.primeFactors, Finset.union_comm, Finset.singleton_union]
  have hflt_p : (insert p a.primeFactors).filter (p < ·) = a.primeFactors := by
    ext q; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hq, hlt⟩ ↦ hq.resolve_left (ne_of_gt hlt), fun hq ↦ ⟨Or.inr hq, hgt q hq⟩⟩
  have hflt_q : ∀ r ∈ a.primeFactors,
      (insert p a.primeFactors).filter (r < ·) = a.primeFactors.filter (r < ·) := fun r hr ↦ by
    have hpr : p < r := hgt r hr
    ext q; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hq, hlt⟩ ↦ ⟨hq.resolve_left (by omega), hlt⟩, fun ⟨hq, hlt⟩ ↦ ⟨Or.inr hq, hlt⟩⟩
  have hprod_a : (∏ q ∈ a.primeFactors, (q : ℝ)) = (a : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree ha]
  simp only [isBetaSieveDivisor_iff, hap_sq, ha, true_and, hpf, Finset.forall_mem_insert]
  rw [hflt_p, hprod_a]
  exact ⟨fun ⟨hp_c, ha_c⟩ ↦ ⟨fun r hr ↦ by rw [← hflt_q r hr]; exact ha_c r hr, hp_c⟩,
    fun ⟨ha_c, hp_c⟩ ↦ ⟨hp_c, fun r hr ↦ by rw [hflt_q r hr]; exact ha_c r hr⟩⟩

lemma isBetaSieveDivisor_true_six : IsBetaSieveDivisor true 10 1 6 := by
  have h3 : IsBetaSieveDivisor true 10 1 3 := by
    rw [show (3 : ℕ) = 1 * 3 by rfl,
      isBetaSieveDivisor_mul_prime_iff squarefree_one Nat.prime_three (by simp)]
    exact ⟨isBetaSieveDivisor_one _ _ _, fun _ ↦ by norm_num⟩
  rw [show (6 : ℕ) = 3 * 2 by rfl,
    isBetaSieveDivisor_mul_prime_iff Nat.prime_three.squarefree Nat.prime_two
      (by simp [Nat.prime_three.primeFactors])]
  exact ⟨h3, fun h ↦ by simp [Nat.prime_three.primeFactors] at h⟩

lemma isBetaSieveDivisor_false_thirty : IsBetaSieveDivisor false 50 1 30 := by
  have hp5 : Nat.Prime 5 := by decide
  have h5 : IsBetaSieveDivisor false 50 1 5 := by
    rw [show (5 : ℕ) = 1 * 5 by rfl,
      isBetaSieveDivisor_mul_prime_iff squarefree_one hp5 (by simp)]
    exact ⟨isBetaSieveDivisor_one _ _ _, fun h ↦ by simp at h⟩
  have hcop53 : Nat.Coprime 5 3 := by decide
  have h15_sq : Squarefree 15 :=
    Nat.squarefree_mul_iff.mpr ⟨hcop53, hp5.squarefree, Nat.prime_three.squarefree⟩
  have h15_pf : (15 : ℕ).primeFactors = {5, 3} := by
    rw [show (15 : ℕ) = 5 * 3 by rfl, hcop53.primeFactors_mul, hp5.primeFactors,
      Nat.prime_three.primeFactors]; rfl
  have h15 : IsBetaSieveDivisor false 50 1 15 := by
    rw [show (15 : ℕ) = 5 * 3 by rfl,
      isBetaSieveDivisor_mul_prime_iff hp5.squarefree Nat.prime_three (by simp [hp5.primeFactors])]
    exact ⟨h5, fun _ ↦ by norm_num⟩
  rw [show (30 : ℕ) = 15 * 2 by rfl,
    isBetaSieveDivisor_mul_prime_iff h15_sq Nat.prime_two (by simp [h15_pf])]
  exact ⟨h15, fun h ↦ absurd (h15_pf ▸ h) (by decide)⟩

lemma exists_mul_minFac_of_squarefree_ne_one {d : ℕ} (hd : Squarefree d) (hd1 : d ≠ 1) :
    ∃ a p : ℕ, d = a * p ∧ p = d.minFac ∧ p.Prime ∧ Squarefree a ∧
      (∀ q ∈ a.primeFactors, p < q) ∧ d.primeFactors.card = a.primeFactors.card + 1 := by
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime hd1
  rcases Nat.minFac_dvd d with ⟨a, hd_eq⟩
  rw [mul_comm] at hd_eq
  change d = a * p at hd_eq
  have hap_sq : Nat.Coprime a p ∧ Squarefree a ∧ Squarefree p :=
    Nat.squarefree_mul_iff.mp (hd_eq ▸ hd)
  have hgt : ∀ q ∈ a.primeFactors, p < q := fun q hq ↦ by
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ d := hd_eq.symm ▸ (Nat.dvd_of_mem_primeFactors hq).trans (dvd_mul_right a p)
    have hle : p ≤ q := Nat.minFac_le_of_dvd hqp.two_le hqd
    have hne : p ≠ q := fun heq ↦ Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, heq ▸ Nat.dvd_of_mem_primeFactors hq, dvd_rfl⟩ hap_sq.1
    omega
  have hcard : d.primeFactors.card = a.primeFactors.card + 1 := by
    rw [hd_eq, hap_sq.1.primeFactors_mul,
      Finset.card_union_of_disjoint hap_sq.1.disjoint_primeFactors, hp.primeFactors,
      Finset.card_singleton]
  exact ⟨a, p, hd_eq, rfl, hp, hap_sq.2.1, hgt, hcard⟩

private lemma lt_of_isBetaSieveDivisor_aux {upper : Bool} {D β : ℝ} {d : ℕ} (hD : 1 < D)
    (hβ : 1 ≤ β) (hd : IsBetaSieveDivisor upper D β d) (hnp : upper = false → ¬ d.Prime) :
    (d : ℝ) < D := by
  by_cases hd1 : d = 1
  · subst hd1; simpa using hD
  · obtain ⟨a, p, rfl, -, hp, ha_sq, hgt, -⟩ :=
      exists_mul_minFac_of_squarefree_ne_one hd.1 hd1
    obtain ⟨ha_div, hp_cond⟩ := (isBetaSieveDivisor_mul_prime_iff ha_sq hp hgt).mp hd
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha_sq.ne_zero
    by_cases hpar : if upper then Even a.primeFactors.card else Odd a.primeFactors.card
    · have hpow : (p : ℝ) < (p : ℝ) ^ (β + 1) := by
        conv_lhs => rw [← Real.rpow_one (p : ℝ)]
        exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
      calc ((a * p : ℕ) : ℝ) = (a : ℝ) * (p : ℝ) := by push_cast; ring
        _ < (a : ℝ) * (p : ℝ) ^ (β + 1) := mul_lt_mul_of_pos_left hpow ha_pos
        _ < D := hp_cond hpar
    · have ha1 : a ≠ 1 := by
        rintro rfl
        cases upper
        · exact hnp rfl (by simpa using hp)
        · simp at hpar
      obtain ⟨a', q, rfl, -, hq, ha'_sq, hgt', hcard'⟩ :=
        exists_mul_minFac_of_squarefree_ne_one ha_sq ha1
      obtain ⟨_, hq_cond⟩ := (isBetaSieveDivisor_mul_prime_iff ha'_sq hq hgt').mp ha_div
      have hpar' : if upper then Even a'.primeFactors.card else Odd a'.primeFactors.card := by
        cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpar ⊢
        · rcases Nat.not_odd_iff_even.mp hpar with ⟨m, hm⟩
          rw [hcard'] at hm; exact ⟨m - 1, by omega⟩
        · rcases Nat.not_even_iff_odd.mp hpar with ⟨m, hm⟩
          rw [hcard'] at hm; exact ⟨m, by omega⟩
      have hpq : (p : ℝ) < (q : ℝ) := by
        exact_mod_cast hgt q (Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q a', ha_sq.ne_zero⟩)
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.pos
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
      have ha'_pos : (0 : ℝ) < (a' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha'_sq.ne_zero
      have hmul_lt : (q : ℝ) * (p : ℝ) < (q : ℝ) ^ (β + 1) := by
        calc (q : ℝ) * (p : ℝ) < (q : ℝ) * (q : ℝ) := mul_lt_mul_of_pos_left hpq hq_pos
          _ = (q : ℝ) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; ring
          _ ≤ (q : ℝ) ^ (β + 1) := Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num; linarith)
      calc ((a' * q * p : ℕ) : ℝ) = (a' : ℝ) * ((q : ℝ) * (p : ℝ)) := by push_cast; ring
        _ < (a' : ℝ) * (q : ℝ) ^ (β + 1) := mul_lt_mul_of_pos_left hmul_lt ha'_pos
        _ < D := hq_cond hpar'

theorem lt_of_isBetaSieveDivisor_true {D β : ℝ} {d : ℕ} (hD : 1 < D) (hβ : 1 ≤ β)
    (hd : IsBetaSieveDivisor true D β d) : (d : ℝ) < D :=
  lt_of_isBetaSieveDivisor_aux hD hβ hd (by simp)

theorem lt_of_isBetaSieveDivisor_false_of_not_prime {D β : ℝ} {d : ℕ} (hD : 1 < D) (hβ : 1 ≤ β)
    (hd : IsBetaSieveDivisor false D β d) (hd_prime : ¬ d.Prime) : (d : ℝ) < D :=
  lt_of_isBetaSieveDivisor_aux hD hβ hd fun _ ↦ hd_prime

theorem lt_of_isBetaSieveDivisor_false {D β : ℝ} {d : ℕ} (hD : 1 < D) (hβ : 1 ≤ β)
    (hd : IsBetaSieveDivisor false D β d) (hpD : ∀ p ∈ d.primeFactors, (p : ℝ) < D) :
    (d : ℝ) < D := by
  by_cases hdp : d.Prime
  · exact hpD d (Nat.mem_primeFactors.mpr ⟨hdp, dvd_rfl, hdp.ne_zero⟩)
  · exact lt_of_isBetaSieveDivisor_false_of_not_prime hD hβ hd hdp

noncomputable def betaSieveWeight (upper : Bool) (P : ℕ) (D β : ℝ) (d : ℕ) : ℝ :=
  if d ∣ P ∧ IsBetaSieveDivisor upper D β d then (μ d : ℝ) else 0

lemma betaSieveWeight_def (upper : Bool) (P : ℕ) (D β : ℝ) (d : ℕ) :
    betaSieveWeight upper P D β d =
      if d ∣ P ∧ IsBetaSieveDivisor upper D β d then (μ d : ℝ) else 0 := rfl

@[simp]
lemma betaSieveWeight_zero (upper : Bool) (P : ℕ) (D β : ℝ) :
    betaSieveWeight upper P D β 0 = 0 := by simp [betaSieveWeight_def]

@[simp]
lemma betaSieveWeight_one (upper : Bool) (P : ℕ) (D β : ℝ) :
    betaSieveWeight upper P D β 1 = 1 := by simp [betaSieveWeight_def]

lemma betaSieveWeight_of_not_dvd {upper : Bool} {P d : ℕ} {D β : ℝ} (hd : ¬ d ∣ P) :
    betaSieveWeight upper P D β d = 0 := by simp [betaSieveWeight_def, hd]

lemma betaSieveWeight_of_not_squarefree {upper : Bool} {P d : ℕ} {D β : ℝ} (hd : ¬ Squarefree d) :
    betaSieveWeight upper P D β d = 0 := by
  rw [betaSieveWeight_def]; split_ifs with h
  · exact False.elim (hd h.2.1)
  · rfl

private lemma abs_cast_moebius_le_one (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  by_cases hd : Squarefree d
  · rw [← Int.cast_abs, ArithmeticFunction.abs_moebius_eq_one_of_squarefree hd, Int.cast_one]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd, Int.cast_zero, abs_zero]
    exact zero_le_one

theorem abs_betaSieveWeight_le_one (upper : Bool) (P : ℕ) (D β : ℝ) (d : ℕ) :
    |betaSieveWeight upper P D β d| ≤ 1 := by
  rw [betaSieveWeight_def]; split_ifs
  · exact abs_cast_moebius_le_one d
  · simp

theorem betaSieveWeight_true_eq_zero_of_le {P d : ℕ} {D β : ℝ} (hD : 1 < D) (hβ : 1 ≤ β)
    (hd : D ≤ (d : ℝ)) : betaSieveWeight true P D β d = 0 := by
  rw [betaSieveWeight_def]; split_ifs with h
  · exact False.elim (not_lt_of_ge hd (lt_of_isBetaSieveDivisor_true hD hβ h.2))
  · rfl

theorem betaSieveWeight_false_eq_zero_of_le {P d : ℕ} {D β : ℝ} (hP : P ≠ 0) (hD : 1 < D)
    (hβ : 1 ≤ β) (hpD : ∀ p ∈ P.primeFactors, (p : ℝ) < D) (hd : D ≤ (d : ℝ)) :
    betaSieveWeight false P D β d = 0 := by
  rw [betaSieveWeight_def]; split_ifs with h
  · exact False.elim (not_lt_of_ge hd (lt_of_isBetaSieveDivisor_false hD hβ h.2 fun p hp ↦
      hpD p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans h.1, hP⟩)))
  · rfl

theorem sum_divisors_betaSieveWeight_true_eq_filter_lt {P : ℕ} {D β : ℝ} (hD : 1 < D) (hβ : 1 ≤ β)
    (f : ℕ → ℝ) :
    ∑ d ∈ P.divisors, betaSieveWeight true P D β d * f d =
      ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), betaSieveWeight true P D β d * f d := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot ↦ ?_
  have hge : D ≤ (d : ℝ) := le_of_not_gt fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨hd, hlt⟩)
  rw [betaSieveWeight_true_eq_zero_of_le hD hβ hge, zero_mul]

theorem sum_divisors_betaSieveWeight_false_eq_filter_lt {P : ℕ} {D β : ℝ} (hP : P ≠ 0)
    (hD : 1 < D) (hβ : 1 ≤ β) (hpD : ∀ p ∈ P.primeFactors, (p : ℝ) < D) (f : ℕ → ℝ) :
    ∑ d ∈ P.divisors, betaSieveWeight false P D β d * f d =
      ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), betaSieveWeight false P D β d * f d := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot ↦ ?_
  have hge : D ≤ (d : ℝ) := le_of_not_gt fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨hd, hlt⟩)
  rw [betaSieveWeight_false_eq_zero_of_le hP hD hβ hpD hge, zero_mul]

theorem sum_divisors_betaSieveWeight_eq_gcd (upper : Bool) {P n : ℕ} (hP : P ≠ 0) (hn : n ≠ 0)
    (D β : ℝ) :
    ∑ d ∈ n.divisors, betaSieveWeight upper P D β d =
      ∑ d ∈ (Nat.gcd n P).divisors, betaSieveWeight upper P D β d := by
  have hgcd0 : Nat.gcd n P ≠ 0 := Nat.gcd_ne_zero_right hP
  have hsub : (Nat.gcd n P).divisors ⊆ n.divisors := fun d hd ↦
    Nat.mem_divisors.mpr ⟨(Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd)).1, hn⟩
  rw [← Finset.sum_subset hsub]
  intro d hdn hdnot
  exact betaSieveWeight_of_not_dvd fun hdP ↦
    hdnot (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.dvd_of_mem_divisors hdn) hdP, hgcd0⟩)

def IsBetaSieveStoppedPair (upper : Bool) (D β : ℝ) (a p : ℕ) : Prop :=
  IsBetaSieveDivisor upper D β a ∧ p.Prime ∧
    (if upper then Even a.primeFactors.card else Odd a.primeFactors.card) ∧
    D ≤ (a : ℝ) * (p : ℝ) ^ (β + 1)

@[simp]
lemma isBetaSieveStoppedPair_iff {upper : Bool} {D β : ℝ} {a p : ℕ} :
    IsBetaSieveStoppedPair upper D β a p ↔ IsBetaSieveDivisor upper D β a ∧ p.Prime ∧
      (if upper then Even a.primeFactors.card else Odd a.primeFactors.card) ∧
      D ≤ (a : ℝ) * (p : ℝ) ^ (β + 1) := Iff.rfl

noncomputable instance instDecidableIsBetaSieveStoppedPair (upper : Bool) (D β : ℝ) (a p : ℕ) :
    Decidable (IsBetaSieveStoppedPair upper D β a p) :=
  Classical.dec _

lemma isBetaSieveStoppedPair_true_one_two : IsBetaSieveStoppedPair true 2 1 1 2 :=
  ⟨isBetaSieveDivisor_one true 2 1, Nat.prime_two, by simp, by norm_num⟩

lemma isBetaSieveStoppedPair_true_six_two : IsBetaSieveStoppedPair true 10 1 6 2 := by
  have hcop : Nat.Coprime 2 3 := by decide
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, hcop.primeFactors_mul, Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors]; rfl
  exact ⟨isBetaSieveDivisor_true_six, Nat.prime_two, by simp [hpf], by norm_num⟩

lemma isBetaSieveStoppedPair_false_thirty_two : IsBetaSieveStoppedPair false 50 1 30 2 := by
  have hp5 : Nat.Prime 5 := by decide
  have hcop53 : Nat.Coprime 5 3 := by decide
  have hcop152 : Nat.Coprime 15 2 := by decide
  have hpf : (30 : ℕ).primeFactors = {5, 3, 2} := by
    rw [show (30 : ℕ) = 5 * 3 * 2 by rfl, hcop152.primeFactors_mul, hcop53.primeFactors_mul,
      hp5.primeFactors, Nat.prime_three.primeFactors, Nat.prime_two.primeFactors]; rfl
  refine ⟨isBetaSieveDivisor_false_thirty, Nat.prime_two, ?_, by norm_num⟩
  rw [hpf]; decide

lemma exists_isBetaSieveStoppedPair (upper : Bool) :
    ∃ (D β : ℝ) (a p : ℕ), IsBetaSieveStoppedPair upper D β a p := by
  cases upper
  · exact ⟨50, 1, 30, 2, isBetaSieveStoppedPair_false_thirty_two⟩
  · exact ⟨10, 1, 6, 2, isBetaSieveStoppedPair_true_six_two⟩

lemma not_isBetaSieveStoppedPair_zero (upper : Bool) (D β : ℝ) (p : ℕ) :
    ¬ IsBetaSieveStoppedPair upper D β 0 p := fun h ↦ not_isBetaSieveDivisor_zero upper D β h.1

lemma exists_not_isBetaSieveStoppedPair (upper : Bool) (D β : ℝ) :
    ∃ a p : ℕ, ¬ IsBetaSieveStoppedPair upper D β a p :=
  ⟨0, 2, not_isBetaSieveStoppedPair_zero upper D β 2⟩

private lemma cast_moebius_of_squarefree {d : ℕ} (hd : Squarefree d) :
    (μ d : ℝ) = (-1 : ℝ) ^ d.primeFactors.card := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hd,
    ← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hd.ne_zero).mpr hd,
    show ArithmeticFunction.cardDistinctFactors d = d.primeFactors.card from rfl]
  norm_cast

private lemma sum_divisors_mul_prime_eq {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hndvd : ¬ p ∣ m)
    (f : ℕ → ℝ) :
    ∑ d ∈ (m * p).divisors, f d = ∑ a ∈ m.divisors, (f a + f (a * p)) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hmp0 : m * p ≠ 0 := mul_ne_zero hm0 hp0
  have hdiv_union : (m * p).divisors = m.divisors ∪ m.divisors.image (· * p) := by
    ext d; simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    refine ⟨fun ⟨hd, _⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hpd : p ∣ d
      · rcases hpd with ⟨a, rfl⟩
        rw [mul_comm] at hd ⊢
        exact Or.inr ⟨a, ⟨(Nat.mul_dvd_mul_iff_right hp.pos).mp hd, hm0⟩, rfl⟩
      · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_right hd, hm0⟩
    · rcases h with ⟨hd, _⟩ | ⟨a, ⟨ha, _⟩, rfl⟩
      · exact ⟨hd.trans (dvd_mul_right m p), hmp0⟩
      · exact ⟨mul_dvd_mul_right ha p, hmp0⟩
  have hdisj : Disjoint m.divisors (m.divisors.image (· * p)) := by
    refine Finset.disjoint_left.mpr fun d hd himg ↦ ?_
    rcases Finset.mem_image.mp himg with ⟨a, _, rfl⟩
    exact hndvd ((dvd_mul_left p a).trans (Nat.dvd_of_mem_divisors hd))
  have hinj : Set.InjOn (· * p) (m.divisors : Set ℕ) := fun _ _ _ _ h ↦ mul_right_cancel₀ hp0 h
  rw [hdiv_union, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]

private lemma betaSieve_pair_mul_add_eq {upper : Bool} {D β : ℝ} {a p : ℕ} {g : ℕ → ℝ}
    (ha_sq : Squarefree a) (hp : p.Prime) (hgt : ∀ q ∈ a.primeFactors, p < q)
    (hgap : g (a * p) = g a * g p) :
    (if IsBetaSieveDivisor upper D β a then (μ a : ℝ) else 0) * g a +
      (if IsBetaSieveDivisor upper D β (a * p) then (μ (a * p) : ℝ) else 0) * g (a * p) =
    (1 - g p) * ((if IsBetaSieveDivisor upper D β a then (μ a : ℝ) else 0) * g a) +
      (if IsBetaSieveStoppedPair upper D β a p then
        (if upper then (1 : ℝ) else -1) * g p * g a else 0) := by
  have hp_not_mem : p ∉ a.primeFactors := fun hm ↦ lt_irrefl p (hgt p hm)
  have hndvd : ¬ p ∣ a := fun hd ↦ hp_not_mem (Nat.mem_primeFactors.mpr ⟨hp, hd, ha_sq.ne_zero⟩)
  have hcop_ap : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hap_sq : Squarefree (a * p) := Nat.squarefree_mul_iff.mpr ⟨hcop_ap, ha_sq, hp.squarefree⟩
  have hmu_ap : (μ (a * p) : ℝ) = -(μ a : ℝ) := by
    rw [cast_moebius_of_squarefree hap_sq, cast_moebius_of_squarefree ha_sq,
      hcop_ap.primeFactors_mul, Finset.card_union_of_disjoint hcop_ap.disjoint_primeFactors,
      hp.primeFactors, Finset.card_singleton, pow_succ, mul_neg_one]
  have hiff := isBetaSieveDivisor_mul_prime_iff (upper := upper) (D := D) (β := β) ha_sq hp hgt
  rw [hgap]
  by_cases ha_div : IsBetaSieveDivisor upper D β a
  · by_cases hpar : (if upper then Even a.primeFactors.card else Odd a.primeFactors.card)
    · by_cases hlt : (a : ℝ) * (p : ℝ) ^ (β + 1) < D
      · have hap_div : IsBetaSieveDivisor upper D β (a * p) := hiff.mpr ⟨ha_div, fun _ ↦ hlt⟩
        have hnot_stop : ¬ IsBetaSieveStoppedPair upper D β a p :=
          fun hs ↦ not_lt_of_ge hs.2.2.2 hlt
        simp only [ha_div, hap_div, hnot_stop, ↓reduceIte, hmu_ap]; ring
      · have hap_ndiv : ¬ IsBetaSieveDivisor upper D β (a * p) :=
          fun h ↦ hlt ((hiff.mp h).2 hpar)
        have hstop : IsBetaSieveStoppedPair upper D β a p :=
          ⟨ha_div, hp, hpar, le_of_not_gt hlt⟩
        have hmu_eq : (μ a : ℝ) = if upper then (1 : ℝ) else -1 := by
          rw [cast_moebius_of_squarefree ha_sq]
          cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpar ⊢ <;>
            exact hpar.neg_one_pow
        simp only [ha_div, hap_ndiv, hstop, ↓reduceIte, hmu_eq]; ring
    · have hap_div : IsBetaSieveDivisor upper D β (a * p) :=
        hiff.mpr ⟨ha_div, fun hp' ↦ False.elim (hpar hp')⟩
      have hnot_stop : ¬ IsBetaSieveStoppedPair upper D β a p := fun hs ↦ hpar hs.2.2.1
      simp only [ha_div, hap_div, hnot_stop, ↓reduceIte, hmu_ap]; ring
  · have hap_ndiv : ¬ IsBetaSieveDivisor upper D β (a * p) := fun h ↦ ha_div (hiff.mp h).1
    have hnot_stop : ¬ IsBetaSieveStoppedPair upper D β a p := fun hs ↦ ha_div hs.1
    simp only [ha_div, hap_ndiv, hnot_stop, ↓reduceIte]; ring

theorem sum_divisors_mul_prime_betaSieveWeight {upper : Bool} {P m p : ℕ} {D β : ℝ}
    (hm_sq : Squarefree m) (hp : p.Prime) (hgt : ∀ q ∈ m.primeFactors, p < q) (hmP : m * p ∣ P) :
    ∑ d ∈ (m * p).divisors, betaSieveWeight upper P D β d =
      ∑ a ∈ m.divisors with IsBetaSieveStoppedPair upper D β a p,
        (if upper then (1 : ℝ) else -1) := by
  have hp_not_mem : p ∉ m.primeFactors := fun hm ↦ lt_irrefl p (hgt p hm)
  have hndvd : ¬ p ∣ m := fun hd ↦ hp_not_mem (Nat.mem_primeFactors.mpr ⟨hp, hd, hm_sq.ne_zero⟩)
  rw [sum_divisors_mul_prime_eq hm_sq.ne_zero hp hndvd, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha_mem ↦ ?_
  have ham : a ∣ m := Nat.dvd_of_mem_divisors ha_mem
  have ha_sq : Squarefree a := hm_sq.squarefree_of_dvd ham
  have haP : a ∣ P := ham.trans ((dvd_mul_right m p).trans hmP)
  have hapP : a * p ∣ P := (mul_dvd_mul_right ham p).trans hmP
  have hgt_a : ∀ q ∈ a.primeFactors, p < q := fun q hq ↦
    hgt q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
      (Nat.dvd_of_mem_primeFactors hq).trans ham, hm_sq.ne_zero⟩)
  have hw_a : betaSieveWeight upper P D β a =
      if IsBetaSieveDivisor upper D β a then (μ a : ℝ) else 0 := by
    simp only [betaSieveWeight_def, haP, true_and]
  have hw_ap : betaSieveWeight upper P D β (a * p) =
      if IsBetaSieveDivisor upper D β (a * p) then (μ (a * p) : ℝ) else 0 := by
    simp only [betaSieveWeight_def, hapP, true_and]
  have hpair := betaSieve_pair_mul_add_eq (upper := upper) (D := D) (β := β)
    (g := fun _ ↦ (1 : ℝ)) ha_sq hp hgt_a (by ring)
  simp only [mul_one, sub_self, zero_mul, zero_add] at hpair
  rw [hw_a, hw_ap, hpair]

theorem sum_divisors_betaSieveWeight_true_nonneg {P b : ℕ} {D β : ℝ} (hP : Squarefree P)
    (hbP : b ∣ P) (hb2 : 2 ≤ b) :
    0 ≤ ∑ d ∈ b.divisors, betaSieveWeight true P D β d := by
  obtain ⟨m, p, rfl, -, hp, hm_sq, hgt, -⟩ :=
    exists_mul_minFac_of_squarefree_ne_one (hP.squarefree_of_dvd hbP) (by omega)
  rw [sum_divisors_mul_prime_betaSieveWeight hm_sq hp hgt hbP]
  exact Finset.sum_nonneg fun _ _ ↦ by norm_num

theorem sum_divisors_betaSieveWeight_false_nonpos {P b : ℕ} {D β : ℝ} (hP : Squarefree P)
    (hbP : b ∣ P) (hb2 : 2 ≤ b) :
    ∑ d ∈ b.divisors, betaSieveWeight false P D β d ≤ 0 := by
  obtain ⟨m, p, rfl, -, hp, hm_sq, hgt, -⟩ :=
    exists_mul_minFac_of_squarefree_ne_one (hP.squarefree_of_dvd hbP) (by omega)
  rw [sum_divisors_mul_prime_betaSieveWeight hm_sq hp hgt hbP]
  exact Finset.sum_nonpos fun _ _ ↦ by norm_num

theorem sum_divisors_gcd_betaSieveWeight_false_le {P : ℕ} (hP : Squarefree P) (D β : ℝ)
    (n : ℕ) :
    ∑ d ∈ (Nat.gcd n P).divisors, betaSieveWeight false P D β d ≤
      if Nat.Coprime n P then 1 else 0 := by
  have hgP : Nat.gcd n P ∣ P := Nat.gcd_dvd_right n P
  have hg0 : Nat.gcd n P ≠ 0 := Nat.gcd_ne_zero_right hP.ne_zero
  split_ifs with hcop
  · rw [show Nat.gcd n P = 1 from hcop]; simp
  · exact sum_divisors_betaSieveWeight_false_nonpos hP hgP (by omega)

theorem le_sum_divisors_gcd_betaSieveWeight_true {P : ℕ} (hP : Squarefree P) (D β : ℝ)
    (n : ℕ) :
    (if Nat.Coprime n P then (1 : ℝ) else 0) ≤
      ∑ d ∈ (Nat.gcd n P).divisors, betaSieveWeight true P D β d := by
  have hgP : Nat.gcd n P ∣ P := Nat.gcd_dvd_right n P
  have hg0 : Nat.gcd n P ≠ 0 := Nat.gcd_ne_zero_right hP.ne_zero
  split_ifs with hcop
  · rw [show Nat.gcd n P = 1 from hcop]; simp
  · exact sum_divisors_betaSieveWeight_true_nonneg hP hgP (by omega)

theorem sum_divisors_betaSieveWeight_false_le {P : ℕ} (hP : Squarefree P) (D β : ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, betaSieveWeight false P D β d ≤ if Nat.Coprime n P then 1 else 0 := by
  rw [sum_divisors_betaSieveWeight_eq_gcd false hP.ne_zero (by omega) D β]
  exact sum_divisors_gcd_betaSieveWeight_false_le hP D β n

theorem le_sum_divisors_betaSieveWeight_true {P : ℕ} (hP : Squarefree P) (D β : ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    (if Nat.Coprime n P then (1 : ℝ) else 0) ≤
      ∑ d ∈ n.divisors, betaSieveWeight true P D β d := by
  rw [sum_divisors_betaSieveWeight_eq_gcd true hP.ne_zero (by omega) D β]
  exact le_sum_divisors_gcd_betaSieveWeight_true hP D β n

theorem isUpperMoebius_betaSieveWeight_true {P : ℕ} (hP : Squarefree P) (D β : ℝ) :
    BoundingSieve.IsUpperMoebius (betaSieveWeight true P D β) := by
  refine BoundingSieve.IsUpperMoebius.of_one_le_of_sum_divisors_nonneg (by simp) fun n hn ↦ ?_
  refine le_trans ?_ (le_sum_divisors_betaSieveWeight_true hP D β hn.le)
  split_ifs <;> norm_num

theorem sum_divisors_betaSieveWeight_mul_sub_prod {upper : Bool} {P : ℕ} (hP : Squarefree P)
    (D β : ℝ) {g : ℕ → ℝ} (hg : IsMultiplicativeOnDivisors P g) :
    (∑ d ∈ P.divisors, betaSieveWeight upper P D β d * g d) -
      (∏ q ∈ P.primeFactors, (1 - g q)) =
      (if upper then (1 : ℝ) else -1) *
        ∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
          ∑ a ∈ (∏ q ∈ P.primeFactors with p < q, q).divisors with
            IsBetaSieveStoppedPair upper D β a p, g a := by
  have hlhs_eq : (∑ d ∈ P.divisors, betaSieveWeight upper P D β d * g d) =
      ∑ d ∈ P.divisors, (if IsBetaSieveDivisor upper D β d then (μ d : ℝ) else 0) * g d :=
    Finset.sum_congr rfl fun d hd ↦ by
      simp only [betaSieveWeight_def, Nat.dvd_of_mem_divisors hd, true_and]
  rw [hlhs_eq]
  suffices ∀ (n : ℕ) (Q : ℕ), Q.primeFactors.card = n → Squarefree Q →
      IsMultiplicativeOnDivisors Q g →
      (∑ d ∈ Q.divisors, (if IsBetaSieveDivisor upper D β d then (μ d : ℝ) else 0) * g d) -
        (∏ q ∈ Q.primeFactors, (1 - g q)) =
        (if upper then (1 : ℝ) else -1) *
          ∑ p ∈ Q.primeFactors, g p * (∏ q ∈ Q.primeFactors with q < p, (1 - g q)) *
            ∑ a ∈ (∏ q ∈ Q.primeFactors with p < q, q).divisors with
              IsBetaSieveStoppedPair upper D β a p, g a from
    this P.primeFactors.card P rfl hP hg
  intro n
  induction n with
  | zero =>
    intro Q h0 hQ hgQ
    have hQ1 : Q = 1 := by
      rw [← Nat.prod_primeFactors_of_squarefree hQ, Finset.card_eq_zero.mp h0, Finset.prod_empty]
    subst hQ1; simp [hgQ.1]
  | succ n ih =>
    intro Q hcard hQ hgQ
    have hQne1 : Q ≠ 1 := by rintro rfl; simp at hcard
    obtain ⟨m, p₀, rfl, -, hp₀, hm_sq, hgt, hcard_eq⟩ :=
      exists_mul_minFac_of_squarefree_ne_one hQ hQne1
    have hcard_m : m.primeFactors.card = n := by omega
    have hgm : IsMultiplicativeOnDivisors m g := hgQ.mono_dvd (dvd_mul_right m p₀)
    have hp₀_not_mem : p₀ ∉ m.primeFactors := fun hm ↦ lt_irrefl p₀ (hgt p₀ hm)
    have hndvd : ¬ p₀ ∣ m := fun hd ↦
      hp₀_not_mem (Nat.mem_primeFactors.mpr ⟨hp₀, hd, hm_sq.ne_zero⟩)
    have hcop : Nat.Coprime m p₀ := (hp₀.coprime_iff_not_dvd.mpr hndvd).symm
    have hpf_mp : (m * p₀).primeFactors = insert p₀ m.primeFactors := by
      rw [hcop.primeFactors_mul, hp₀.primeFactors, Finset.union_comm, Finset.singleton_union]
    have hpair_step : ∀ a ∈ m.divisors,
        (if IsBetaSieveDivisor upper D β a then (μ a : ℝ) else 0) * g a +
          (if IsBetaSieveDivisor upper D β (a * p₀) then (μ (a * p₀) : ℝ) else 0) * g (a * p₀) =
        (1 - g p₀) * ((if IsBetaSieveDivisor upper D β a then (μ a : ℝ) else 0) * g a) +
          (if IsBetaSieveStoppedPair upper D β a p₀ then
            (if upper then (1 : ℝ) else -1) * g p₀ * g a else 0) := fun a ha_mem ↦ by
      have ham := Nat.dvd_of_mem_divisors ha_mem
      exact betaSieve_pair_mul_add_eq (hm_sq.squarefree_of_dvd ham) hp₀
        (fun q hq ↦ hgt q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
          (Nat.dvd_of_mem_primeFactors hq).trans ham, hm_sq.ne_zero⟩))
        (hgQ.2 (ham.trans (dvd_mul_right m p₀)) (dvd_mul_left p₀ m) (hcop.coprime_dvd_left ham))
    have hlhs_split :
        (∑ d ∈ (m * p₀).divisors,
          (if IsBetaSieveDivisor upper D β d then (μ d : ℝ) else 0) * g d) -
          (∏ q ∈ (m * p₀).primeFactors, (1 - g q)) =
        (1 - g p₀) * ((∑ a ∈ m.divisors,
          (if IsBetaSieveDivisor upper D β a then (μ a : ℝ) else 0) * g a) -
            ∏ q ∈ m.primeFactors, (1 - g q)) +
          (if upper then (1 : ℝ) else -1) * (g p₀ *
            ∑ a ∈ m.divisors with IsBetaSieveStoppedPair upper D β a p₀, g a) := by
      rw [sum_divisors_mul_prime_eq hm_sq.ne_zero hp₀ hndvd,
        Finset.sum_congr rfl hpair_step, Finset.sum_add_distrib, ← Finset.mul_sum,
        hpf_mp, Finset.prod_insert hp₀_not_mem, Finset.sum_filter]
      have hpull : (∑ a ∈ m.divisors, if IsBetaSieveStoppedPair upper D β a p₀ then
          (if upper then (1 : ℝ) else -1) * g p₀ * g a else 0) =
          (if upper then (1 : ℝ) else -1) * (g p₀ *
            ∑ a ∈ m.divisors, if IsBetaSieveStoppedPair upper D β a p₀ then g a else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      rw [hpull]; ring
    rw [hlhs_split, ih m hcard_m hm_sq hgm, hpf_mp, Finset.sum_insert hp₀_not_mem]
    have hflt_lt_p₀ : (insert p₀ m.primeFactors).filter (· < p₀) = ∅ := by
      ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false]
      rintro ⟨rfl | hqm, hlt⟩
      · exact lt_irrefl q hlt
      · exact lt_asymm hlt (hgt q hqm)
    have hflt_gt_p₀ : (insert p₀ m.primeFactors).filter (p₀ < ·) = m.primeFactors := by
      ext q; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hq, hlt⟩ ↦ hq.resolve_left (ne_of_gt hlt), fun hq ↦ ⟨Or.inr hq, hgt q hq⟩⟩
    have hm_prod : ∏ q ∈ m.primeFactors, q = m := Nat.prod_primeFactors_of_squarefree hm_sq
    have hrest : ∀ p ∈ m.primeFactors,
        (1 - g p₀) * (g p * (∏ q ∈ m.primeFactors with q < p, (1 - g q)) *
          ∑ a ∈ (∏ q ∈ m.primeFactors with p < q, q).divisors with
            IsBetaSieveStoppedPair upper D β a p, g a) =
        g p * (∏ q ∈ insert p₀ m.primeFactors with q < p, (1 - g q)) *
          ∑ a ∈ (∏ q ∈ insert p₀ m.primeFactors with p < q, q).divisors with
            IsBetaSieveStoppedPair upper D β a p, g a := fun p hp ↦ by
      have hp₀p : p₀ < p := hgt p hp
      have hlt_ins : (insert p₀ m.primeFactors).filter (· < p) =
          insert p₀ (m.primeFactors.filter (· < p)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hq, hlt⟩ ↦ hq.elim Or.inl (fun h ↦ Or.inr ⟨h, hlt⟩),
          fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, h1 ▸ hp₀p⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
      have hgt_ins : (insert p₀ m.primeFactors).filter (p < ·) =
          m.primeFactors.filter (p < ·) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hq, hlt⟩ ↦ ⟨hq.resolve_left (by omega), hlt⟩,
          fun ⟨hq, hlt⟩ ↦ ⟨Or.inr hq, hlt⟩⟩
      have hp₀_nmem : p₀ ∉ m.primeFactors.filter (· < p) :=
        fun h ↦ hp₀_not_mem (Finset.mem_filter.mp h).1
      rw [hlt_ins, Finset.prod_insert hp₀_nmem, hgt_ins]; ring
    rw [hflt_lt_p₀, Finset.prod_empty, mul_one, hflt_gt_p₀, hm_prod]
    have hmul_sum : (1 - g p₀) * ((if upper then (1 : ℝ) else -1) *
        ∑ p ∈ m.primeFactors, g p * (∏ q ∈ m.primeFactors with q < p, (1 - g q)) *
          ∑ a ∈ (∏ q ∈ m.primeFactors with p < q, q).divisors with
            IsBetaSieveStoppedPair upper D β a p, g a) =
        (if upper then (1 : ℝ) else -1) *
          ∑ p ∈ m.primeFactors, g p * (∏ q ∈ insert p₀ m.primeFactors with q < p, (1 - g q)) *
            ∑ a ∈ (∏ q ∈ insert p₀ m.primeFactors with p < q, q).divisors with
              IsBetaSieveStoppedPair upper D β a p, g a := by
      rw [← mul_assoc, mul_comm (1 - g p₀), mul_assoc, Finset.mul_sum,
        Finset.sum_congr rfl hrest]
    rw [hmul_sum]; ring

theorem prod_mul_sum_divisors_betaSieveWeight_sub_one {upper : Bool} {P : ℕ} (hP : Squarefree P)
    (D β : ℝ) {g : ℕ → ℝ} (hg : IsMultiplicativeOnDivisors P g)
    (hg1 : ∀ p ∈ P.primeFactors, g p ≠ 1) :
    (∏ q ∈ P.primeFactors, (1 - g q)) *
      ((∑ b ∈ P.divisors,
        (∑ d ∈ b.divisors, betaSieveWeight upper P D β d) * sieveDualDensity g b) - 1) =
      (if upper then (1 : ℝ) else -1) *
        ∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
          ∑ a ∈ (∏ q ∈ P.primeFactors with p < q, q).divisors with
            IsBetaSieveStoppedPair upper D β a p, g a := by
  rw [mul_sub, mul_one,
    ← sum_divisors_mul_eq_prod_mul_sum_sieveDualDensity hP (betaSieveWeight upper P D β) hg hg1,
    sum_divisors_betaSieveWeight_mul_sub_prod hP D β hg]

theorem sum_divisors_card_primeFactors_le_pow_div_factorial {Q : ℕ} (hQ : Squarefree Q)
    {g : ℕ → ℝ} (hg : IsMultiplicativeOnDivisors Q g) (hg_nn : ∀ q ∈ Q.primeFactors, 0 ≤ g q)
    (m : ℕ) :
    (∑ a ∈ Q.divisors with a.primeFactors.card = m, g a) ≤
      (∑ q ∈ Q.primeFactors, g q) ^ m / (m.factorial : ℝ) := by
  have hbinom_step : ∀ (x y : ℝ) (k : ℕ), 0 ≤ x → 0 ≤ y →
      x ^ (k + 1) + (k + 1 : ℝ) * y * x ^ k ≤ (x + y) ^ (k + 1) := by
    intro x y k hx hy
    induction k with
    | zero => simp
    | succ k ih =>
      have hsq : 0 ≤ ((k : ℝ) + 1) * y ^ 2 * x ^ k := by positivity
      have hmul := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
      push_cast at ih hmul ⊢
      calc x ^ (k + 1 + 1) + ((k : ℝ) + 1 + 1) * y * x ^ (k + 1)
          = (x ^ (k + 1) + ((k : ℝ) + 1) * y * x ^ k) * (x + y) -
              ((k : ℝ) + 1) * y ^ 2 * x ^ k := by ring
        _ ≤ (x + y) ^ (k + 1) * (x + y) - 0 := sub_le_sub hmul hsq
        _ = (x + y) ^ (k + 1 + 1) := by ring
  have hpowset : ∀ (S : Finset ℕ), (∀ q ∈ S, 0 ≤ g q) → ∀ k : ℕ,
      (∑ A ∈ S.powersetCard k, ∏ q ∈ A, g q) ≤ (∑ q ∈ S, g q) ^ k / (k.factorial : ℝ) := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      intro _ k; cases k
      · simp
      · rw [Finset.powersetCard_eq_empty.mpr (by simp)]; simp
    | cons q s hqs ih =>
      intro hnn k
      have hq_nn := hnn q (Finset.mem_cons_self q s)
      have hs_nn : ∀ r ∈ s, 0 ≤ g r := fun r hr ↦ hnn r (Finset.mem_cons_of_mem hr)
      cases k with
      | zero => simp
      | succ k =>
        rw [Finset.cons_eq_insert, Finset.powersetCard_succ_insert hqs]
        have hdisj : Disjoint (s.powersetCard (k + 1))
            ((s.powersetCard k).image (insert q)) := by
          refine Finset.disjoint_left.mpr fun A hA1 hA2 ↦ ?_
          rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
          exact hqs ((Finset.mem_powersetCard.mp hA1).1 (Finset.mem_insert_self q B))
        have hinj : Set.InjOn (insert q) (s.powersetCard k : Set (Finset ℕ)) :=
          fun B₁ hB₁ B₂ hB₂ heq ↦ by
            have h1 : q ∉ B₁ := fun h ↦ hqs ((Finset.mem_powersetCard.mp hB₁).1 h)
            have h2 : q ∉ B₂ := fun h ↦ hqs ((Finset.mem_powersetCard.mp hB₂).1 h)
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
              congrArg (fun T : Finset ℕ ↦ T.erase q) heq
        rw [Finset.sum_union hdisj, Finset.sum_image hinj]
        have hprod_ins : ∀ B ∈ s.powersetCard k,
            (∏ r ∈ insert q B, g r) = g q * ∏ r ∈ B, g r := fun B hB ↦
          Finset.prod_insert fun h ↦ hqs ((Finset.mem_powersetCard.mp hB).1 h)
        rw [Finset.sum_congr rfl hprod_ins, ← Finset.mul_sum, Finset.sum_insert hqs]
        have ih1 := ih hs_nn (k + 1)
        have ih0 := mul_le_mul_of_nonneg_left (ih hs_nn k) hq_nn
        have hcomb : (∑ r ∈ s, g r) ^ (k + 1) / ((k + 1).factorial : ℝ) +
            g q * ((∑ r ∈ s, g r) ^ k / (k.factorial : ℝ)) ≤
            (g q + ∑ r ∈ s, g r) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
          have heq : (∑ r ∈ s, g r) ^ (k + 1) / (((k : ℝ) + 1) * (k.factorial : ℝ)) +
              g q * ((∑ r ∈ s, g r) ^ k / (k.factorial : ℝ)) =
              ((∑ r ∈ s, g r) ^ (k + 1) + ((k : ℝ) + 1) * g q * (∑ r ∈ s, g r) ^ k) /
                (((k : ℝ) + 1) * (k.factorial : ℝ)) := by field_simp
          rw [heq, add_comm (g q)]
          exact div_le_div_of_nonneg_right
            (hbinom_step _ _ k (Finset.sum_nonneg hs_nn) hq_nn) (by positivity)
        exact le_trans (by linarith) hcomb
  have hbij : (∑ a ∈ Q.divisors with a.primeFactors.card = m, g a) =
      ∑ A ∈ Q.primeFactors.powersetCard m, ∏ q ∈ A, g q := by
    refine Finset.sum_bij (fun a _ ↦ a.primeFactors) ?_ ?_ ?_ ?_
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haQ, hcard⟩
      refine Finset.mem_powersetCard.mpr ⟨fun q hq ↦ ?_, hcard⟩
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
        (Nat.dvd_of_mem_primeFactors hq).trans (Nat.dvd_of_mem_divisors haQ), hQ.ne_zero⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have hsq1 := hQ.squarefree_of_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha₁).1)
      have hsq2 := hQ.squarefree_of_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha₂).1)
      rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2,
        heq]
    · intro A hA
      rcases Finset.mem_powersetCard.mp hA with ⟨hAQ, hcard⟩
      have hAdvd : (∏ q ∈ A, q) ∣ Q := by
        conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hQ]
        exact Finset.prod_dvd_prod_of_subset A Q.primeFactors id hAQ
      have hApf : (∏ q ∈ A, q).primeFactors = A :=
        Nat.primeFactors_prod fun q hq ↦ Nat.prime_of_mem_primeFactors (hAQ hq)
      exact ⟨∏ q ∈ A, q, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hAdvd, hQ.ne_zero⟩, by rw [hApf, hcard]⟩, hApf⟩
    · intro a ha
      exact hg.eq_prod_primeFactors hQ (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1)
  rw [hbij]
  exact hpowset Q.primeFactors hg_nn m

theorem le_rpow_mul_rpow_of_isBetaSieveDivisor_active_parity {upper : Bool} {D β z : ℝ}
    (hD : 0 < D) (hz : 0 < z) (hβ : 1 < β) :
    ∀ (j : ℕ) {a : ℕ}, IsBetaSieveDivisor upper D β a →
      (if upper then Even a.primeFactors.card else Odd a.primeFactors.card) →
      2 * j ≤ a.primeFactors.card →
      (∀ q ∈ a.primeFactors, (q : ℝ) < z) →
      (a : ℝ) ≤ D ^ (1 - ((β - 1) / (β + 1)) ^ j) *
        z ^ (((β - 1) / (β + 1)) ^ j * ((a.primeFactors.card - 2 * j : ℕ) : ℝ)) := by
  intro j
  induction j with
  | zero =>
    intro a ha _ _ hqz
    simp only [pow_zero, sub_self, Real.rpow_zero, one_mul, mul_zero, tsub_zero,
      Real.rpow_natCast]
    have ha_prod : (a : ℝ) = ∏ q ∈ a.primeFactors, (q : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree ha.1]
    rw [ha_prod, ← Finset.prod_const]
    gcongr with q hq
    exact (hqz q hq).le
  | succ j ih =>
    intro a ha hpar h2j hqz
    have hm2 : 2 ≤ a.primeFactors.card := by omega
    have ha1 : a ≠ 1 := by rintro rfl; simp at hm2
    obtain ⟨a₁, q₁, rfl, -, hq₁, ha₁_sq, hgt₁, hcard₁⟩ :=
      exists_mul_minFac_of_squarefree_ne_one ha.1 ha1
    obtain ⟨ha₁_div, -⟩ := (isBetaSieveDivisor_mul_prime_iff ha₁_sq hq₁ hgt₁).mp ha
    have ha₁_1 : a₁ ≠ 1 := by
      rintro rfl; rw [Nat.primeFactors_one, Finset.card_empty] at hcard₁; omega
    obtain ⟨a₂, q₂, rfl, -, hq₂, ha₂_sq, hgt₂, hcard₂⟩ :=
      exists_mul_minFac_of_squarefree_ne_one ha₁_sq ha₁_1
    obtain ⟨ha₂_div, hq₂_cond⟩ := (isBetaSieveDivisor_mul_prime_iff ha₂_sq hq₂ hgt₂).mp ha₁_div
    have hpar₂ : (if upper then Even a₂.primeFactors.card else Odd a₂.primeFactors.card) := by
      rw [hcard₁, hcard₂] at hpar
      cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpar ⊢ <;>
        rcases hpar with ⟨k, hk⟩ <;> exact ⟨k - 1, by omega⟩
    have h2j' : 2 * j ≤ a₂.primeFactors.card := by omega
    have hqz₂ : ∀ r ∈ a₂.primeFactors, (r : ℝ) < z := fun r hr ↦
      hqz r (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
        ((Nat.dvd_of_mem_primeFactors hr).trans (dvd_mul_right a₂ q₂)).trans
          (dvd_mul_right (a₂ * q₂) q₁), ha.1.ne_zero⟩)
    have ih₂ := ih ha₂_div hpar₂ h2j' hqz₂
    have hbound₂ : (a₂ : ℝ) * (q₂ : ℝ) ^ (β + 1) < D := hq₂_cond hpar₂
    have ha₂_pos : (0 : ℝ) < (a₂ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha₂_sq.ne_zero
    have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂.pos
    have hq₁₂ : (q₁ : ℝ) < (q₂ : ℝ) := by
      exact_mod_cast hgt₁ q₂ (Nat.mem_primeFactors.mpr ⟨hq₂, dvd_mul_left q₂ a₂, ha₁_sq.ne_zero⟩)
    have hsub_eq : ((a₂ * q₂ * q₁).primeFactors.card - 2 * (j + 1) : ℕ) =
        a₂.primeFactors.card - 2 * j := by omega
    rw [hsub_eq]
    set θ := (β - 1) / (β + 1)
    have hθ_nn : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have h1_sub_θ : 1 - θ = 2 / (β + 1) := by simp only [θ]; field_simp; ring
    have h1_nn : 0 ≤ 1 - θ := by rw [h1_sub_θ]; positivity
    have ha_le : ((a₂ * q₂ * q₁ : ℕ) : ℝ) ≤ (a₂ : ℝ) * (q₂ : ℝ) ^ (2 : ℝ) := by
      have h2eq : (q₂ : ℝ) ^ (2 : ℝ) = (q₂ : ℝ) * (q₂ : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      push_cast; rw [h2eq]
      linarith [mul_le_mul_of_nonneg_left hq₁₂.le (mul_pos ha₂_pos hq₂_pos).le]
    have hcomb_id : (a₂ : ℝ) * (q₂ : ℝ) ^ (2 : ℝ) =
        ((a₂ : ℝ) * (q₂ : ℝ) ^ (β + 1)) ^ (1 - θ) * (a₂ : ℝ) ^ θ := by
      rw [Real.mul_rpow ha₂_pos.le (Real.rpow_nonneg hq₂_pos.le _), ← Real.rpow_mul hq₂_pos.le,
        show (β + 1) * (1 - θ) = 2 by rw [h1_sub_θ]; field_simp,
        show (a₂ : ℝ) ^ (1 - θ) * (q₂ : ℝ) ^ (2 : ℝ) * (a₂ : ℝ) ^ θ =
          ((a₂ : ℝ) ^ (1 - θ) * (a₂ : ℝ) ^ θ) * (q₂ : ℝ) ^ (2 : ℝ) by ring,
        ← Real.rpow_add ha₂_pos, sub_add_cancel, Real.rpow_one]
    have hf1 : ((a₂ : ℝ) * (q₂ : ℝ) ^ (β + 1)) ^ (1 - θ) ≤ D ^ (1 - θ) :=
      Real.rpow_le_rpow (mul_pos ha₂_pos (Real.rpow_pos_of_pos hq₂_pos _)).le hbound₂.le h1_nn
    set m₂ := ((a₂.primeFactors.card - 2 * j : ℕ) : ℝ)
    have hf2 : (a₂ : ℝ) ^ θ ≤ D ^ ((1 - θ ^ j) * θ) * z ^ (θ ^ (j + 1) * m₂) := by
      calc (a₂ : ℝ) ^ θ ≤ (D ^ (1 - θ ^ j) * z ^ (θ ^ j * m₂)) ^ θ :=
            Real.rpow_le_rpow ha₂_pos.le ih₂ hθ_nn
        _ = (D ^ (1 - θ ^ j)) ^ θ * (z ^ (θ ^ j * m₂)) ^ θ :=
            Real.mul_rpow (Real.rpow_nonneg hD.le _) (Real.rpow_nonneg hz.le _)
        _ = D ^ ((1 - θ ^ j) * θ) * z ^ (θ ^ (j + 1) * m₂) := by
            rw [← Real.rpow_mul hD.le, ← Real.rpow_mul hz.le,
              show θ ^ j * m₂ * θ = θ ^ (j + 1) * m₂ by ring]
    calc ((a₂ * q₂ * q₁ : ℕ) : ℝ)
        ≤ ((a₂ : ℝ) * (q₂ : ℝ) ^ (β + 1)) ^ (1 - θ) * (a₂ : ℝ) ^ θ := hcomb_id ▸ ha_le
      _ ≤ D ^ (1 - θ) * (D ^ ((1 - θ ^ j) * θ) * z ^ (θ ^ (j + 1) * m₂)) :=
          mul_le_mul hf1 hf2 (Real.rpow_nonneg ha₂_pos.le _) (Real.rpow_nonneg hD.le _)
      _ = (D ^ (1 - θ) * D ^ ((1 - θ ^ j) * θ)) * z ^ (θ ^ (j + 1) * m₂) := by ring
      _ = D ^ (1 - θ ^ (j + 1)) * z ^ (θ ^ (j + 1) * m₂) := by
          rw [← Real.rpow_add hD, show 1 - θ + (1 - θ ^ j) * θ = 1 - θ ^ (j + 1) by ring]

theorem log_le_of_isBetaSieveDivisor_active_parity {upper : Bool} {D β z : ℝ}
    (hD : 0 < D) (hz : 0 < z) (hβ : 1 < β) :
    ∀ (j : ℕ) {a : ℕ}, IsBetaSieveDivisor upper D β a →
      (if upper then Even a.primeFactors.card else Odd a.primeFactors.card) →
      2 * j ≤ a.primeFactors.card →
      (∀ q ∈ a.primeFactors, (q : ℝ) < z) →
      Real.log (a : ℝ) ≤ (1 - ((β - 1) / (β + 1)) ^ j) * Real.log D +
        ((β - 1) / (β + 1)) ^ j * ((a.primeFactors.card - 2 * j : ℕ) : ℝ) * Real.log z := by
  intro j a ha hpar h2j hqz
  have hmult := le_rpow_mul_rpow_of_isBetaSieveDivisor_active_parity hD hz hβ j ha hpar h2j hqz
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha.1.ne_zero
  have hlog := Real.log_le_log ha_pos hmult
  rwa [Real.log_mul (Real.rpow_pos_of_pos hD _).ne' (Real.rpow_pos_of_pos hz _).ne',
    Real.log_rpow hD, Real.log_rpow hz] at hlog

end Nat

namespace Finset

theorem sum_mul_prod_lt_eq_one_sub_prod {R : Type*} [CommRing R] (S : Finset ℕ) (f : ℕ → R) :
    (∑ p ∈ S, f p * ∏ q ∈ S with q < p, (1 - f q)) = 1 - ∏ q ∈ S, (1 - f q) := by
  suffices ∀ n : ℕ, ∀ S : Finset ℕ, S.card = n →
      (∑ p ∈ S, f p * ∏ q ∈ S with q < p, (1 - f q)) = 1 - ∏ q ∈ S, (1 - f q) from
    this S.card S rfl
  intro n
  induction n with
  | zero => intro S h0; rw [Finset.card_eq_zero.mp h0]; simp
  | succ n ih =>
    intro S hcard
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let p₀ := S.max' hne
    have hp₀ : p₀ ∈ S := Finset.max'_mem S hne
    let S' := S.erase p₀
    have hcard' : S'.card = n := by rw [Finset.card_erase_of_mem hp₀, hcard]; omega
    rw [← Finset.sum_erase_add _ _ hp₀, ← Finset.mul_prod_erase _ _ hp₀]
    have hflt_p₀ : S.filter (· < p₀) = S' := by
      ext q; simp only [Finset.mem_filter, Finset.mem_erase, S']
      exact ⟨fun ⟨hq, hlt⟩ ↦ ⟨ne_of_lt hlt, hq⟩,
        fun ⟨hne', hq⟩ ↦ ⟨hq, lt_of_le_of_ne (Finset.le_max' S q hq) hne'⟩⟩
    have hcongr : ∀ p ∈ S', S.filter (· < p) = S'.filter (· < p) := fun p hp' ↦ by
      have hpp₀ : p < p₀ := lt_of_le_of_ne (Finset.le_max' S p (Finset.mem_erase.mp hp').2)
        (Finset.mem_erase.mp hp').1
      ext q; simp only [Finset.mem_filter, Finset.mem_erase, S']
      exact ⟨fun ⟨hq, hqp⟩ ↦ ⟨⟨ne_of_lt (hqp.trans hpp₀), hq⟩, hqp⟩,
        fun ⟨⟨_, hq⟩, hqp⟩ ↦ ⟨hq, hqp⟩⟩
    have hsum' : (∑ p ∈ S', f p * ∏ q ∈ S with q < p, (1 - f q)) =
        ∑ p ∈ S', f p * ∏ q ∈ S' with q < p, (1 - f q) :=
      Finset.sum_congr rfl fun p hp' ↦ by rw [hcongr p hp']
    rw [hsum', ih S' hcard', hflt_p₀]; ring

end Finset
end

/-! PaperLib, BetaSieveLemma. -/
section
namespace Nat

def IsOneSidedSieveDimension (P : ℕ) (g : ℕ → ℝ) (κ K : ℝ) : Prop :=
  0 < κ ∧ 1 ≤ K ∧ IsMultiplicativeOnDivisors P g ∧
    (∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1) ∧
    ∀ ⦃w z : ℝ⦄, 2 ≤ w → w ≤ z →
      (∏ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - g p)⁻¹) ≤
        K * (Real.log z / Real.log w) ^ κ

@[simp]
lemma isOneSidedSieveDimension_iff {P : ℕ} {g : ℕ → ℝ} {κ K : ℝ} :
    IsOneSidedSieveDimension P g κ K ↔ 0 < κ ∧ 1 ≤ K ∧ IsMultiplicativeOnDivisors P g ∧
      (∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1) ∧ ∀ ⦃w z : ℝ⦄, 2 ≤ w → w ≤ z →
        (∏ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - g p)⁻¹) ≤
          K * (Real.log z / Real.log w) ^ κ := Iff.rfl

lemma isOneSidedSieveDimension_ite_eq_one (P : ℕ) {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    IsOneSidedSieveDimension P (fun d ↦ if d = 1 then 1 else 0) κ K := by
  refine ⟨hκ, hK, isMultiplicativeOnDivisors_ite_one P, fun p hp ↦ ?_, fun w z hw hwz ↦ ?_⟩
  · simp [(Nat.prime_of_mem_primeFactors hp).ne_one]
  · rw [Finset.prod_eq_one fun p hp ↦ by
      simp [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_one]]
    exact one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow
      ((one_le_div (Real.log_pos (by linarith))).mpr (Real.log_le_log (by linarith) hwz)) hκ.le)

lemma exists_isOneSidedSieveDimension (P : ℕ) :
    ∃ (g : ℕ → ℝ) (κ K : ℝ), IsOneSidedSieveDimension P g κ K :=
  ⟨fun d ↦ if d = 1 then 1 else 0, 1, 1, isOneSidedSieveDimension_ite_eq_one P zero_lt_one le_rfl⟩

lemma isOneSidedSieveDimension_two_half :
    IsOneSidedSieveDimension 2
      (fun d ↦ if d = 1 then 1 else if d = 2 then (1 / 2 : ℝ) else 0) 1 2 := by
  set g : ℕ → ℝ := fun d ↦ if d = 1 then 1 else if d = 2 then (1 / 2 : ℝ) else 0
  have hmult : IsMultiplicativeOnDivisors 2 g := by
    refine ⟨by simp [g], fun a b ha hb hcop ↦ ?_⟩
    have ha_mem : a ∈ ({1, 2} : Finset ℕ) := by
      simpa [show (2 : ℕ).divisors = {1, 2} by decide] using Nat.mem_divisors.mpr ⟨ha, by decide⟩
    have hb_mem : b ∈ ({1, 2} : Finset ℕ) := by
      simpa [show (2 : ℕ).divisors = {1, 2} by decide] using Nat.mem_divisors.mpr ⟨hb, by decide⟩
    rcases Finset.mem_insert.mp ha_mem with rfl | ha2; · simp [g]
    rcases Finset.mem_insert.mp hb_mem with rfl | hb2; · simp [g]
    rw [Finset.mem_singleton.mp ha2, Finset.mem_singleton.mp hb2] at hcop
    exact absurd hcop (by decide)
  refine ⟨by norm_num, by norm_num, hmult, fun p hp ↦ ?_, fun w z hw hwz ↦ ?_⟩
  · rw [Nat.prime_two.primeFactors, Finset.mem_singleton] at hp; subst hp; simp only [g]; norm_num
  · rw [Nat.prime_two.primeFactors, Finset.filter_singleton]
    have hdiv1 : 1 ≤ Real.log z / Real.log w :=
      (one_le_div (Real.log_pos (by linarith))).mpr (Real.log_le_log (by linarith) hwz)
    split_ifs
    · rw [Finset.prod_singleton, Real.rpow_one]; simp only [g]; norm_num; linarith
    · rw [Finset.prod_empty, Real.rpow_one]; linarith

lemma not_isOneSidedSieveDimension_zero (P : ℕ) (κ K : ℝ) :
    ¬ IsOneSidedSieveDimension P (fun _ ↦ 0) κ K :=
  fun h ↦ not_isMultiplicativeOnDivisors_zero P h.2.2.1

lemma exists_not_isOneSidedSieveDimension (P : ℕ) (κ K : ℝ) :
    ∃ g : ℕ → ℝ, ¬ IsOneSidedSieveDimension P g κ K :=
  ⟨fun _ ↦ 0, not_isOneSidedSieveDimension_zero P κ K⟩

lemma sum_primeFactors_ge_le_of_isOneSidedSieveDimension {P : ℕ} {g : ℕ → ℝ} {κ K w z : ℝ}
    (hdim : IsOneSidedSieveDimension P g κ K) (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z)
    (hw : 2 ≤ w) (hwz : w ≤ z) :
    (∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)), g p) ≤
      Real.log K + κ * Real.log (Real.log z / Real.log w) := by
  rcases hdim with ⟨_, hK, _, hgp, hprod_le⟩
  have hflt : P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z) =
      P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)) := by
    ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hp, hw', _⟩ ↦ ⟨hp, hw'⟩, fun ⟨hp, hw'⟩ ↦ ⟨hp, hw', hpz p hp⟩⟩
  have hexp_le : Real.exp (∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)), g p) ≤
      K * (Real.log z / Real.log w) ^ κ := by
    rw [Real.exp_sum, ← hflt]; refine le_trans ?_ (hprod_le hw hwz)
    gcongr with p hp
    have h1 : 0 < 1 - g p := sub_pos.mpr (hgp p (Finset.mem_filter.mp hp).1).2
    exact (le_inv_comm₀ (Real.exp_pos (g p)) h1).mpr
      (Real.exp_neg (g p) ▸ by linarith [Real.add_one_le_exp (-g p)])
  have hdiv_pos : 0 < Real.log z / Real.log w :=
    _root_.div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
  have hK_pos : 0 < K := by linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rwa [Real.log_exp, Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hdiv_pos _).ne',
    Real.log_rpow hdiv_pos] at hlog

lemma sum_mul_prod_lt_ge_le_of_isOneSidedSieveDimension {P : ℕ} {g : ℕ → ℝ} {κ K w z : ℝ}
    (hdim : IsOneSidedSieveDimension P g κ K) (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z)
    (hw : 2 ≤ w) (hwz : w ≤ z) :
    (∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
      g p * ∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) ≤
      (∏ q ∈ P.primeFactors, (1 - g q)) * (K * (Real.log z / Real.log w) ^ κ - 1) := by
  rcases hdim with ⟨_, _, _, hgp, hprod_le⟩
  let Sw := P.primeFactors.filter fun p : ℕ ↦ w ≤ (p : ℝ)
  let Slt := P.primeFactors.filter fun p : ℕ ↦ (p : ℝ) < w
  have hpart : P.primeFactors = Slt ∪ Sw := by
    ext q; simp only [Finset.mem_union, Finset.mem_filter, Slt, Sw]
    exact ⟨fun hq ↦ (lt_or_ge (q : ℝ) w).imp (fun h ↦ ⟨hq, h⟩) (fun h ↦ ⟨hq, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint Slt Sw := Finset.disjoint_left.mpr fun q h1 h2 ↦
    not_lt_of_ge (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hsplit_p : ∀ p ∈ Sw, P.primeFactors.filter (· < p) = Slt ∪ Sw.filter (· < p) :=
    fun p hp ↦ by
      have hwp : w ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2
      ext q; simp only [Finset.mem_filter, Finset.mem_union, Slt, Sw]
      refine ⟨fun ⟨hq, hqp⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases lt_or_ge (q : ℝ) w with hqw | hqw
        · exact Or.inl ⟨hq, hqw⟩
        · exact Or.inr ⟨⟨hq, hqw⟩, hqp⟩
      · rcases h with ⟨hq, hqw⟩ | ⟨⟨hq, _⟩, hqp⟩
        · exact ⟨hq, by exact_mod_cast hqw.trans_le hwp⟩
        · exact ⟨hq, hqp⟩
  have hrew : (∑ p ∈ Sw, g p * ∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) =
      (∏ q ∈ Slt, (1 - g q)) * ∑ p ∈ Sw, g p * ∏ q ∈ Sw.filter (· < p), (1 - g q) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hsplit_p p hp, Finset.prod_union (hdisj.mono_right (Finset.filter_subset _ _))]; ring
  rw [hrew, Sw.sum_mul_prod_lt_eq_one_sub_prod g]
  have hprod_P : (∏ q ∈ P.primeFactors, (1 - g q)) =
      (∏ q ∈ Slt, (1 - g q)) * ∏ q ∈ Sw, (1 - g q) := by
    conv_lhs => rw [hpart]; exact Finset.prod_union hdisj
  have hinv_Sw : (∏ q ∈ Sw, (1 - g q)) * (∏ q ∈ Sw, (1 - g q)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun q hq ↦
      mul_inv_cancel₀ (sub_pos.mpr (hgp q (Finset.mem_filter.mp hq).1).2).ne'
  have hident : (∏ q ∈ Slt, (1 - g q)) * (1 - ∏ q ∈ Sw, (1 - g q)) =
      (∏ q ∈ P.primeFactors, (1 - g q)) * ((∏ q ∈ Sw, (1 - g q)⁻¹) - 1) := by
    rw [hprod_P]; linear_combination -(∏ q ∈ Slt, (1 - g q)) * hinv_Sw
  rw [hident]
  have hflt : P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z) = Sw := by
    ext p; simp only [Finset.mem_filter, Sw]
    exact ⟨fun ⟨hp, hw', _⟩ ↦ ⟨hp, hw'⟩, fun ⟨hp, hw'⟩ ↦ ⟨hp, hw', hpz p hp⟩⟩
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hflt ▸ hprod_le hw hwz) 1)
    (Finset.prod_nonneg fun q hq ↦ (sub_pos.mpr (hgp q hq).2).le)

private lemma exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith

private lemma div_le_exp_neg_one : (1000 / 2729 : ℝ) ≤ Real.exp (-1) := by
  have hp := pow_le_pow_left₀ (by norm_num)
    (show (127 / 128 : ℝ) ≤ Real.exp (-1 / 128) by linarith [Real.add_one_le_exp (-1 / 128)]) 128
  rw [← Real.exp_nat_mul, show (128 : ℕ) * (-1 / 128 : ℝ) = -1 by norm_num] at hp
  exact le_trans (by norm_num) hp

private lemma sq_div_le_exp_neg_two : (1000 / 2729 : ℝ) ^ 2 ≤ Real.exp (-2) := by
  have hp := pow_le_pow_left₀ (by norm_num) div_le_exp_neg_one 2
  rwa [← Real.exp_nat_mul, show (2 : ℕ) * (-1 : ℝ) = -2 by norm_num] at hp

private lemma exp_twenty_ninths_div_le : Real.exp (20 / 9) / 36 ≤ 265 / 1000 := by
  have hp := pow_le_pow_left₀ (by norm_num)
    (show (35 / 36 : ℝ) ≤ Real.exp (-1 / 36) by linarith [Real.add_one_le_exp (-1 / 36)]) 80
  rw [← Real.exp_nat_mul, show (80 : ℕ) * (-1 / 36 : ℝ) = -20 / 9 by norm_num] at hp
  have hm := mul_le_mul_of_nonneg_right hp (Real.exp_pos (20 / 9)).le
  rw [← Real.exp_add, show (-20 / 9 : ℝ) + 20 / 9 = 0 by norm_num, Real.exp_zero] at hm
  have hnum : (1000 / (265 * 36) : ℝ) ≤ (35 / 36 : ℝ) ^ 80 := by norm_num
  nlinarith [Real.exp_pos (20 / 9)]

private lemma exp_ten_mul_div_nine_le {θ : ℝ} (hθ2 : θ ≤ 2) :
    Real.exp (10 * θ / 9) ≤ (9 / 7 : ℝ) * Real.exp θ := by
  have h9pos : 0 < 9 - θ := by linarith
  have hm := mul_le_mul_of_nonneg_right
    (show (9 - θ) / 9 ≤ Real.exp (-θ / 9) by linarith [Real.add_one_le_exp (-θ / 9)])
    (Real.exp_pos (θ / 9)).le
  rw [← Real.exp_add, show -θ / 9 + θ / 9 = 0 by ring, Real.exp_zero] at hm
  have hexp_th9 : Real.exp (θ / 9) ≤ 9 / (9 - θ) := (le_div_iff₀ h9pos).mpr (by linarith)
  have hexp_th9' : Real.exp (θ / 9) ≤ 9 / 7 :=
    hexp_th9.trans ((div_le_div_iff₀ h9pos (by norm_num)).mpr (by linarith))
  calc Real.exp (10 * θ / 9) = Real.exp (θ / 9) * Real.exp θ := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ (9 / 7 : ℝ) * Real.exp θ := mul_le_mul_of_nonneg_right hexp_th9' (Real.exp_pos θ).le

private lemma exp_sub_one_mul_pow_div_factorial_le {X : ℝ} {m : ℕ} (hX : 0 ≤ X) (hm1 : 1 ≤ m) :
    (Real.exp X - 1) * X ^ m / (m.factorial : ℝ) ≤
      (4 / 27 : ℝ) * (1 / 6 : ℝ) ^ m * Real.exp (10 * X) := by
  have hm_geom : ((m : ℝ) + 1) ≤ (4 / 3 : ℝ) * (3 / 2 : ℝ) ^ m := by
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · norm_num
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have ih' := ih (by omega)
        have hpow1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k' := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2)
        push_cast at ih' ⊢
        rw [_root_.pow_succ] at ih'; rw [_root_.pow_succ, _root_.pow_succ]; linarith
  have hpow_fac := Real.pow_div_factorial_le_exp (9 * X) (by positivity) (m + 1)
  have hstep1 : (Real.exp X - 1) * X ^ m / (m.factorial : ℝ) ≤
      X ^ (m + 1) * Real.exp X / (m.factorial : ℝ) :=
    div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (exp_sub_one_le_mul_exp X)
      (pow_nonneg hX m)).trans_eq (by rw [_root_.pow_succ]; ring)) (by positivity)
  have hstep2 : X ^ (m + 1) / (m.factorial : ℝ) = ((m : ℝ) + 1) * (1 / 9 : ℝ) ^ (m + 1) *
      ((9 * X) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow 9 X (m + 1),
      one_div, inv_pow]
    have : (9 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    have : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hstep3 : ((m : ℝ) + 1) * (1 / 9 : ℝ) ^ (m + 1) ≤ (4 / 27 : ℝ) * (1 / 6 : ℝ) ^ m := by
    calc ((m : ℝ) + 1) * (1 / 9 : ℝ) ^ (m + 1)
        ≤ ((4 / 3 : ℝ) * (3 / 2 : ℝ) ^ m) * ((1 / 9 : ℝ) * (1 / 9 : ℝ) ^ m) := by
          rw [_root_.pow_succ']; exact mul_le_mul_of_nonneg_right hm_geom (by positivity)
      _ = (4 / 27 : ℝ) * ((3 / 2 * (1 / 9) : ℝ) ^ m) := by rw [mul_pow]; ring
      _ = (4 / 27 : ℝ) * (1 / 6 : ℝ) ^ m := by norm_num
  calc (Real.exp X - 1) * X ^ m / (m.factorial : ℝ)
      ≤ (X ^ (m + 1) / (m.factorial : ℝ)) * Real.exp X := by simpa [mul_div_right_comm] using hstep1
    _ = ((m : ℝ) + 1) * (1 / 9 : ℝ) ^ (m + 1) *
          ((9 * X) ^ (m + 1) / ((m + 1).factorial : ℝ)) * Real.exp X := by rw [hstep2]
    _ ≤ ((4 / 27 : ℝ) * (1 / 6 : ℝ) ^ m) * Real.exp (9 * X) * Real.exp X := by gcongr
    _ = (4 / 27 : ℝ) * (1 / 6 : ℝ) ^ m * Real.exp (10 * X) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma geom_sum_le_one_div_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
  simpa [one_div, tsum_geometric_of_lt_one hr0 hr1] using
    (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range N) fun _ _ ↦ pow_nonneg hr0 _

private lemma beta_sieve_slice_term_le {K θ : ℝ} (hK : 1 ≤ K) (hθ0 : 0 ≤ θ) {ms j : ℕ}
    (hms : 1 ≤ ms + 2 * j) :
    (Real.exp (Real.log K + (θ + 2 * (j : ℝ)) / 9) - 1) *
      (Real.log K + (θ + 2 * (j : ℝ)) / 9) ^ (ms + 2 * j) / ((ms + 2 * j).factorial : ℝ) ≤
      (4 / 27 : ℝ) * (1 / 6 : ℝ) ^ ms * K ^ 10 * Real.exp (10 * θ / 9) *
        (Real.exp (20 / 9) / 36) ^ j := by
  have hK_pos : 0 < K := by linarith
  refine (exp_sub_one_mul_pow_div_factorial_le
    (add_nonneg (Real.log_nonneg hK) (by positivity)) hms).trans (le_of_eq ?_)
  rw [show 10 * (Real.log K + (θ + 2 * (j : ℝ)) / 9) =
      (10 : ℕ) * Real.log K + 10 * θ / 9 + (j : ℝ) * (20 / 9) by push_cast; ring,
    Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log hK_pos, Real.exp_nat_mul,
    _root_.pow_add, _root_.pow_mul, div_pow]; norm_num; ring

lemma beta_sieve_elementary_series_le {K θ : ℝ} (hK : 1 ≤ K) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    (ms M : ℕ) :
    (∑ j ∈ Finset.range M,
      (Real.exp (Real.log K + (θ + 2 * (j : ℝ)) / 9) - 1) *
        (Real.log K + (θ + 2 * (j : ℝ)) / 9) ^ (ms + 2 * j) / ((ms + 2 * j).factorial : ℝ)) ≤
      Real.exp (θ - (ms : ℝ) - 2) * K ^ 10 := by
  have hK_pos : 0 < K := by linarith
  set r6 := Real.exp (20 / 9) / 36
  have hr6_le : r6 ≤ 265 / 1000 := exp_twenty_ninths_div_le
  have hr6_nn : 0 ≤ r6 := div_nonneg (Real.exp_pos _).le (by norm_num)
  have hr6_lt1 : r6 < 1 := by linarith
  by_cases hms0 : ms = 0
  · subst hms0
    cases M with
    | zero => rw [Finset.range_zero, Finset.sum_empty]; positivity
    | succ M' =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, add_zero, _root_.pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, mul_one, sub_zero]
      have hK_poly : (K - 1) * K ≤ (1 / 23 : ℝ) * K ^ 10 := by
        set y := K - 1; have hy : 0 ≤ y := by linarith
        rw [show K = 1 + y by simp [y]]
        have hsos : (1 + y) ^ 9 - (387420489 / 16777216 : ℝ) * y =
            (8 * y - 1) ^ 2 * (1 + (32009911 / 16777216 : ℝ) * y +
              (2649783 / 1048576 : ℝ) * y ^ 2 + (609317 / 262144 : ℝ) * y ^ 3 +
              (11959 / 8192 : ℝ) * y ^ 4 + (2451 / 4096 : ℝ) * y ^ 5 +
              (37 / 256 : ℝ) * y ^ 6 + (1 / 64 : ℝ) * y ^ 7) := by ring
        have hnn : 0 ≤ (1 + y) ^ 9 - (387420489 / 16777216 : ℝ) * y := by rw [hsos]; positivity
        have hmul := mul_le_mul_of_nonneg_right (by nlinarith : 23 * y ≤ (1 + y) ^ 9)
          (by linarith : 0 ≤ 1 + y)
        rw [← _root_.pow_succ] at hmul; norm_num at hmul; linarith
      have ht0 : Real.exp (Real.log K + θ / 9) - 1 ≤
          (1 / 23 + θ / 9) * Real.exp (θ / 9) * K ^ 10 := by
        have hlogK_le : Real.log K ≤ K - 1 := Real.log_le_sub_one_of_pos hK_pos
        have hK_le10 : K ≤ K ^ 10 := le_self_pow₀ hK (by norm_num)
        have hsum_K : (K - 1) * K + (θ / 9) * K ≤ (1 / 23) * K ^ 10 + (θ / 9) * K ^ 10 := by
          linarith [mul_le_mul_of_nonneg_left hK_le10 (show 0 ≤ θ / 9 by positivity)]
        have hexpX0 : Real.exp (Real.log K + θ / 9) = K * Real.exp (θ / 9) := by
          rw [Real.exp_add, Real.exp_log hK_pos]
        calc Real.exp (Real.log K + θ / 9) - 1
            ≤ ((K - 1) + θ / 9) * (K * Real.exp (θ / 9)) := by
              rw [← hexpX0]
              exact (exp_sub_one_le_mul_exp _).trans
                (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
          _ = ((K - 1) * K + (θ / 9) * K) * Real.exp (θ / 9) := by ring
          _ ≤ ((1 / 23) * K ^ 10 + (θ / 9) * K ^ 10) * Real.exp (θ / 9) :=
              mul_le_mul_of_nonneg_right hsum_K (Real.exp_pos _).le
          _ = (1 / 23 + θ / 9) * Real.exp (θ / 9) * K ^ 10 := by ring
      have htail : (∑ k ∈ Finset.range M',
          (Real.exp (Real.log K + (θ + 2 * ((k + 1 : ℕ) : ℝ)) / 9) - 1) *
            (Real.log K + (θ + 2 * ((k + 1 : ℕ) : ℝ)) / 9) ^ (0 + 2 * (k + 1)) /
              ((0 + 2 * (k + 1)).factorial : ℝ)) ≤
          (4 / 27 : ℝ) * (r6 / (1 - r6)) * Real.exp (10 * θ / 9) * K ^ 10 := by
        refine (Finset.sum_le_sum (g := fun k ↦
          (4 / 27 : ℝ) * K ^ 10 * Real.exp (10 * θ / 9) * r6 * r6 ^ k) fun k _ ↦ ?_).trans ?_
        · have hb := beta_sieve_slice_term_le hK hθ0 (ms := 0) (j := k + 1) (by omega)
          change _ ≤ (4 / 27 : ℝ) * (1 / 6) ^ 0 * K ^ 10 * Real.exp (10 * θ / 9) *
            r6 ^ (k + 1) at hb
          simp only [_root_.pow_zero, one_mul, _root_.pow_succ] at hb
          exact hb.trans_eq (by ring)
        · rw [← Finset.mul_sum]
          have hg := mul_le_mul_of_nonneg_left (geom_sum_le_one_div_one_sub hr6_nn hr6_lt1 M')
            (a := (4 / 27 : ℝ) * K ^ 10 * Real.exp (10 * θ / 9) * r6) (by positivity)
          linarith [show (4 / 27 : ℝ) * K ^ 10 * Real.exp (10 * θ / 9) * r6 * (1 / (1 - r6)) =
            (4 / 27 : ℝ) * (r6 / (1 - r6)) * Real.exp (10 * θ / 9) * K ^ 10 by ring]
      have hp1 : (1 / 23 + θ / 9) * Real.exp (θ / 9) ≤ (131 / 2000 : ℝ) * Real.exp θ := by
        have hs := Real.sum_le_exp_of_nonneg (x := 8 * θ / 9) (by positivity) 4
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one] at hs
        norm_num [Nat.factorial] at hs
        have hsos : (131 / 2000 : ℝ) *
            (1 + 8 * θ / 9 + (8 * θ / 9) ^ 2 / 2 + (8 * θ / 9) ^ 3 / 6) - (1 / 23 + θ / 9) =
            (2096 / 273375 : ℝ) * θ * (θ - 3 / 4) ^ 2 +
              (3406 / 91125 : ℝ) * (θ - 10425 / 13624) ^ 2 +
              (1733143 / 12690756000 : ℝ) := by ring
        have hpoly : (1 / 23 + θ / 9) ≤ (131 / 2000 : ℝ) * Real.exp (8 * θ / 9) := by
          have : 0 ≤ (131 / 2000 : ℝ) *
              (1 + 8 * θ / 9 + (8 * θ / 9) ^ 2 / 2 + (8 * θ / 9) ^ 3 / 6) -
                (1 / 23 + θ / 9) := by rw [hsos]; positivity
          linarith
        exact (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans_eq
          (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
      have hr_frac : r6 / (1 - r6) ≤ 265 / 735 := by
        rw [div_le_iff₀ (by linarith : 0 < 1 - r6)]; linarith
      have hp2 : (4 / 27 : ℝ) * (r6 / (1 - r6)) * Real.exp (10 * θ / 9) ≤
          (4 / 27 : ℝ) * (265 / 735) * (9 / 7) * Real.exp θ :=
        (mul_le_mul (show (4 / 27 : ℝ) * (r6 / (1 - r6)) ≤ (4 / 27) * (265 / 735) by linarith)
          (exp_ten_mul_div_nine_le hθ2) (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
      have hcomb_th : (1 / 23 + θ / 9) * Real.exp (θ / 9) +
          (4 / 27 : ℝ) * (r6 / (1 - r6)) * Real.exp (10 * θ / 9) ≤ Real.exp (θ - 2) := by
        have hconst : (131 / 2000 : ℝ) + (4 / 27 : ℝ) * (265 / 735) * (9 / 7) ≤
            (1000 / 2729 : ℝ) ^ 2 := by norm_num
        exact (show _ ≤ (1000 / 2729 : ℝ) ^ 2 * Real.exp θ by nlinarith [Real.exp_pos θ]).trans
          ((mul_le_mul_of_nonneg_right sq_div_le_exp_neg_two (Real.exp_pos θ).le).trans_eq
            (by rw [← Real.exp_add]; congr 1; ring))
      nlinarith [htail, ht0, hcomb_th, pow_pos hK_pos 10]
  · refine (Finset.sum_le_sum fun j _ ↦
      beta_sieve_slice_term_le hK hθ0 (ms := ms) (j := j) (by omega)).trans ?_
    change ∑ j ∈ Finset.range M,
      (4 / 27 : ℝ) * (1 / 6 : ℝ) ^ ms * K ^ 10 * Real.exp (10 * θ / 9) * r6 ^ j ≤ _
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (geom_sum_le_one_div_one_sub hr6_nn hr6_lt1 M)
      (by positivity)).trans ?_
    have hexp_ms : (1 / 6 : ℝ) ^ ms ≤ (2729 / 6000 : ℝ) * Real.exp (-(ms : ℝ)) := by
      have hp : (1000 / 2729 : ℝ) ^ ms ≤ Real.exp (-(ms : ℝ)) := by
        have := pow_le_pow_left₀ (by norm_num) div_le_exp_neg_one ms
        rwa [← Real.exp_nat_mul, show (ms : ℝ) * (-1) = -(ms : ℝ) by ring] at this
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hms0
      have hrat : (1 / 6 : ℝ) ^ (k + 1) ≤ (2729 / 6000 : ℝ) * (1000 / 2729 : ℝ) ^ (k + 1) := by
        rw [_root_.pow_succ', _root_.pow_succ']
        linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 6)
          (by norm_num : (1 / 6 : ℝ) ≤ 1000 / 2729) k]
      exact hrat.trans (mul_le_mul_of_nonneg_left hp (by norm_num))
    have h1_r6 : 1 / (1 - r6) ≤ 1000 / 735 := by
      rw [div_le_div_iff₀ (by linarith : 0 < 1 - r6) (by norm_num)]; linarith
    have hexp10 := exp_ten_mul_div_nine_le hθ2
    have hconst : (4 / 27 : ℝ) * (2729 / 6000) * (9 / 7) * (1000 / 735) ≤
        (1000 / 2729 : ℝ) ^ 2 := by norm_num
    have hexp_neg2 := sq_div_le_exp_neg_two
    calc (4 / 27 : ℝ) * (1 / 6 : ℝ) ^ ms * K ^ 10 * Real.exp (10 * θ / 9) * (1 / (1 - r6))
        ≤ ((4 / 27 : ℝ) * ((2729 / 6000 : ℝ) * Real.exp (-(ms : ℝ))) *
            ((9 / 7 : ℝ) * Real.exp θ) * (1000 / 735)) * K ^ 10 := by
          rw [show (4 / 27 : ℝ) * (1 / 6 : ℝ) ^ ms * K ^ 10 * Real.exp (10 * θ / 9) *
            (1 / (1 - r6)) = ((4 / 27 : ℝ) * (1 / 6 : ℝ) ^ ms * Real.exp (10 * θ / 9) *
              (1 / (1 - r6))) * K ^ 10 by ring]; gcongr
      _ = ((4 / 27 : ℝ) * (2729 / 6000) * (9 / 7) * (1000 / 735)) *
            (Real.exp (-(ms : ℝ)) * Real.exp θ) * K ^ 10 := by ring
      _ ≤ Real.exp (-2) * (Real.exp (-(ms : ℝ)) * Real.exp θ) * K ^ 10 := by
          gcongr; exact hconst.trans hexp_neg2
      _ = Real.exp (θ - (ms : ℝ) - 2) * K ^ 10 := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

private lemma mul_log_le_mul_log_of_isBetaSieveStoppedPair {upper : Bool} {D β z s : ℝ} {a p : ℕ}
    (hD_pos : 0 < D) (hz1 : 1 < z) (hβ1 : 1 < β) (hD : z ^ s ≤ D)
    (hstop : IsBetaSieveStoppedPair upper D β a p) (j : ℕ) (h2j : 2 * j ≤ a.primeFactors.card)
    (hqz : ∀ q ∈ a.primeFactors, (q : ℝ) < z) :
    ((β - 1) / (β + 1)) ^ j * (s - ((a.primeFactors.card - 2 * j : ℕ) : ℝ)) * Real.log z ≤
      (β + 1) * Real.log (p : ℝ) := by
  have hz_pos : 0 < z := by linarith
  have hrec := log_le_of_isBetaSieveDivisor_active_parity hD_pos hz_pos hβ1 j
    hstop.1 hstop.2.2.1 h2j hqz
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hstop.1.1.ne_zero
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hstop.2.1.pos
  have hlog_stop : Real.log D ≤ Real.log (a : ℝ) + (β + 1) * Real.log (p : ℝ) := by
    have := Real.log_le_log hD_pos hstop.2.2.2
    rwa [Real.log_mul ha_pos.ne' (Real.rpow_pos_of_pos hp_pos _).ne', Real.log_rpow hp_pos] at this
  have hlogD_ge : s * Real.log z ≤ Real.log D := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hz_pos s) hD
    rwa [Real.log_rpow hz_pos] at this
  set γ := (β - 1) / (β + 1)
  have hγ_pos : 0 < γ := _root_.div_pos (by linarith) (by linarith)
  change Real.log (a : ℝ) ≤
    (1 - γ ^ j) * Real.log D + γ ^ j * ((a.primeFactors.card - 2 * j : ℕ) : ℝ) * Real.log z at hrec
  linarith [mul_le_mul_of_nonneg_left hlogD_ge (show 0 ≤ γ ^ j by positivity)]

private lemma log_div_le_sub_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (a / b) ≤ (a - b) / b :=
  (Real.log_le_sub_one_of_pos (_root_.div_pos ha hb)).trans_eq (div_sub_one hb.ne')

private lemma prod_primeFactors_gt_dvd {P : ℕ} (hP : Squarefree P) (p : ℕ) :
    (∏ q ∈ P.primeFactors with p < q, q) ∣ P := by
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hP]
  exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)

private lemma nonneg_of_isOneSidedSieveDimension_of_dvd {P : ℕ} (hP : Squarefree P) {g : ℕ → ℝ}
    {κ K : ℝ} (hdim : IsOneSidedSieveDimension P g κ K) {a : ℕ} (haP : a ∣ P) : 0 ≤ g a := by
  rw [hdim.2.2.1.eq_prod_primeFactors hP haP]
  exact Finset.prod_nonneg fun q hq ↦ (hdim.2.2.2.1 q (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hq, (Nat.dvd_of_mem_primeFactors hq).trans haP,
      hP.ne_zero⟩)).1

lemma betaSieve_stoppedPair_slice_le (upper : Bool) {P : ℕ} (hP : Squarefree P) {g : ℕ → ℝ}
    {κ K z s D : ℝ} (hdim : IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hD : z ^ s ≤ D) (ms j : ℕ)
    (hθ_pos : 0 < (ms : ℝ) + 2 + 9 * κ - s) (hθ_le2 : (ms : ℝ) + 2 + 9 * κ - s ≤ 2) :
    (∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
      ∑ a ∈ (∏ q ∈ P.primeFactors with p < q, q).divisors with
        IsBetaSieveStoppedPair upper D (9 * κ + 1) a p ∧
          a.primeFactors.card = ms + 2 * j, g a) ≤
    (∏ q ∈ P.primeFactors, (1 - g q)) *
      ((Real.exp (Real.log K + ((ms : ℝ) + 2 + 9 * κ - s + 2 * (j : ℝ)) / 9) - 1) *
        (Real.log K + ((ms : ℝ) + 2 + 9 * κ - s + 2 * (j : ℝ)) / 9) ^ (ms + 2 * j) /
          ((ms + 2 * j).factorial : ℝ)) := by
  rcases hdim with ⟨hκ, hK, hg_m, hgp, hprod_le⟩
  have hdim : IsOneSidedSieveDimension P g κ K := ⟨hκ, hK, hg_m, hgp, hprod_le⟩
  set β := 9 * κ + 1
  set θ := (ms : ℝ) + 2 + 9 * κ - s
  set VP := ∏ q ∈ P.primeFactors, (1 - g q)
  have hVP_nn : 0 ≤ VP := Finset.prod_nonneg fun q hq ↦ (sub_pos.mpr (hgp q hq).2).le
  have hz1 : 1 < z := by linarith
  have hD_pos : 0 < D := (Real.rpow_pos_of_pos (by linarith) s).trans_le hD
  have hβ1 : 1 < β := by simp only [β]; linarith
  let Qgt : ℕ → ℕ := fun p ↦ ∏ q ∈ P.primeFactors with p < q, q
  set γ := (β - 1) / (β + 1)
  have hγ_pos : 0 < γ := _root_.div_pos (by linarith) (by linarith)
  have hs_sub_ms : 9 * κ ≤ s - (ms : ℝ) := by simp only [θ] at hθ_le2; linarith
  have hs_ms_pos : 0 < s - (ms : ℝ) := by linarith
  set uj := γ ^ j * (s - (ms : ℝ)) / (β + 1)
  have huj_pos : 0 < uj := by positivity
  have hinner_zero : ∀ p ∈ P.primeFactors, ¬ (uj * Real.log z ≤ Real.log (p : ℝ)) →
      (∑ a ∈ (Qgt p).divisors with
        IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a) = 0 :=
    fun p _ hnot_le ↦ Finset.sum_eq_zero fun a ha ↦ False.elim <| hnot_le <| by
      rcases Finset.mem_filter.mp ha with ⟨haQ, hstop, hcj⟩
      have haP : a ∣ P := (Nat.dvd_of_mem_divisors haQ).trans (prod_primeFactors_gt_dvd hP p)
      have hlog := mul_log_le_mul_log_of_isBetaSieveStoppedPair hD_pos hz1 hβ1 hD hstop j
        (by omega) fun q hq ↦ hpz q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
          (Nat.dvd_of_mem_primeFactors hq).trans haP, hP.ne_zero⟩)
      rw [show a.primeFactors.card - 2 * j = ms by omega] at hlog
      rw [show uj * Real.log z = γ ^ j * (s - (ms : ℝ)) * Real.log z / (β + 1) by
        simp only [uj]; ring]
      exact (div_le_iff₀ (by linarith)).mpr (by change γ ^ j * _ * _ ≤ _ at hlog; linarith)
  set Xj := Real.log K + (θ + 2 * (j : ℝ)) / 9
  have hXj_nn : 0 ≤ Xj := add_nonneg (Real.log_nonneg hK) (by positivity)
  by_cases huj1 : 1 ≤ uj
  · rw [Finset.sum_eq_zero fun p hpP ↦ by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hpP).pos
      rw [hinner_zero p hpP (by
        linarith [Real.log_lt_log hp_pos (hpz p hpP),
          le_mul_of_one_le_left (Real.log_pos hz1).le huj1]),
        mul_zero]]
    exact mul_nonneg hVP_nn (div_nonneg (mul_nonneg (by linarith [Real.add_one_le_exp Xj])
      (pow_nonneg hXj_nn _)) (by positivity))
  · have huj1' : uj < 1 := lt_of_not_ge huj1
    let w := max 2 (z ^ uj)
    have hw2 : 2 ≤ w := le_max_left 2 _
    have hwz : w ≤ z := max_le hz (by
      conv_rhs => rw [← Real.rpow_one z]
      exact Real.rpow_le_rpow_of_exponent_le hz1.le huj1'.le)
    have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
    have hratio_le : Real.log z / Real.log w ≤ 1 / uj := by
      rw [div_le_div_iff₀ hlogw_pos huj_pos, one_mul, mul_comm]
      have h2 := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) uj) (le_max_right 2 (z ^ uj))
      rwa [Real.log_rpow (by linarith)] at h2
    have hlog_inv_uj : κ * Real.log (1 / uj) ≤ (θ + 2 * (j : ℝ)) / 9 := by
      have hd2_pos : 0 < (9 * κ + 2) / (9 * κ) := by positivity
      have hinv_eq : 1 / uj = ((9 * κ + 2) / (s - (ms : ℝ))) * ((9 * κ + 2) / (9 * κ)) ^ j := by
        have hsms_ne : s - (ms : ℝ) ≠ 0 := hs_ms_pos.ne'
        simp only [uj, γ, β, show 9 * κ + 1 - 1 = 9 * κ by ring,
          show 9 * κ + 1 + 1 = 9 * κ + 2 by ring, div_pow]; field_simp
      rw [hinv_eq, Real.log_mul (by positivity) (pow_pos hd2_pos j).ne', Real.log_pow]
      have hb1 : κ * Real.log ((9 * κ + 2) / (s - (ms : ℝ))) ≤ θ / 9 := by
        have hl := (log_div_le_sub_div (by positivity) hs_ms_pos).trans
          (show (9 * κ + 2 - (s - (ms : ℝ))) / (s - (ms : ℝ)) ≤ θ / (9 * κ) by
            rw [show 9 * κ + 2 - (s - (ms : ℝ)) = θ by simp only [θ]; ring]
            exact div_le_div_of_nonneg_left hθ_pos.le (by positivity) hs_sub_ms)
        exact (mul_le_mul_of_nonneg_left hl hκ.le).trans_eq (by field_simp)
      have hb2 : κ * ((j : ℝ) * Real.log ((9 * κ + 2) / (9 * κ))) ≤ 2 * (j : ℝ) / 9 := by
        have hl := mul_le_mul_of_nonneg_left
          (log_div_le_sub_div (a := 9 * κ + 2) (b := 9 * κ) (by positivity) (by positivity))
          (mul_nonneg hκ.le (Nat.cast_nonneg j))
        calc κ * ((j : ℝ) * Real.log ((9 * κ + 2) / (9 * κ)))
            = κ * (j : ℝ) * Real.log ((9 * κ + 2) / (9 * κ)) := by ring
          _ ≤ κ * (j : ℝ) * ((9 * κ + 2 - 9 * κ) / (9 * κ)) := hl
          _ = 2 * (j : ℝ) / 9 := by field_simp; ring
      linarith
    have hlog_ratio_Xj : Real.log K + κ * Real.log (Real.log z / Real.log w) ≤ Xj := by
      have hl := Real.log_le_log (_root_.div_pos (Real.log_pos hz1) hlogw_pos) hratio_le
      simp only [Xj]; linarith [mul_le_mul_of_nonneg_left hl hκ.le]
    have hprod_Xj : K * (Real.log z / Real.log w) ^ κ ≤ Real.exp Xj := by
      have hdiv_pos : 0 < Real.log z / Real.log w := _root_.div_pos (Real.log_pos hz1) hlogw_pos
      rw [show K * (Real.log z / Real.log w) ^ κ =
        Real.exp (Real.log K + κ * Real.log (Real.log z / Real.log w)) by
        rw [Real.exp_add, Real.exp_log (by linarith), mul_comm κ, Real.exp_mul,
          Real.exp_log hdiv_pos]]
      exact Real.exp_le_exp.mpr hlog_ratio_Xj
    have hvanish : (∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) *
        ∑ a ∈ (Qgt p).divisors with
          IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a) =
        ∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)), g p *
          (∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) *
          ∑ a ∈ (Qgt p).divisors with
            IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p hpP hnot ↦ ?_
      have hpw : (p : ℝ) < w := lt_of_not_ge fun hge ↦ hnot (Finset.mem_filter.mpr ⟨hpP, hge⟩)
      have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr (Nat.prime_of_mem_primeFactors hpP).two_le
      rw [hinner_zero p hpP fun hlow ↦ not_le_of_gt hpw (max_le hp2 (by
        rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_log (by linarith : (0 : ℝ) < p)]
        exact Real.exp_le_exp.mpr (by linarith))), mul_zero]
    have hp_restrict : (∑ p ∈ P.primeFactors, g p *
        (∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) *
        ∑ a ∈ (Qgt p).divisors with
          IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a) ≤
        (∑ p ∈ P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ)),
          g p * ∏ q ∈ P.primeFactors.filter (· < p), (1 - g q)) *
          (Xj ^ (ms + 2 * j) / ((ms + 2 * j).factorial : ℝ)) := by
      rw [hvanish, Finset.sum_mul]; refine Finset.sum_le_sum fun p hp_flt ↦ ?_
      rcases Finset.mem_filter.mp hp_flt with ⟨hpP, hwp⟩
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hgp p hpP).1 (Finset.prod_nonneg fun q hq ↦
        (sub_pos.mpr (hgp q (Finset.mem_filter.mp hq).1).2).le))
      have hQgt_pf : (Qgt p).primeFactors = P.primeFactors.filter (p < ·) :=
        Nat.primeFactors_prod fun _ hq ↦
          Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have ha_mult := sum_divisors_card_primeFactors_le_pow_div_factorial
        (hP.squarefree_of_dvd (prod_primeFactors_gt_dvd hP p))
        (hdim.2.2.1.mono_dvd (prod_primeFactors_gt_dvd hP p))
        (fun q hq ↦ (hgp q (Finset.mem_filter.mp (hQgt_pf ▸ hq)).1).1) (ms + 2 * j)
      have hsum_q_le : (∑ q ∈ (Qgt p).primeFactors, g q) ≤ Xj := by
        rw [hQgt_pf]
        exact (Finset.sum_le_sum_of_subset_of_nonneg
          (fun q hq ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
            hwp.trans (Nat.cast_le.mpr (Finset.mem_filter.mp hq).2.le)⟩)
          fun q hq _ ↦ (hgp q (Finset.mem_filter.mp hq).1).1).trans
          ((sum_primeFactors_ge_le_of_isOneSidedSieveDimension hdim hpz hw2 hwz).trans
            hlog_ratio_Xj)
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (fun a ha ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,
          (Finset.mem_filter.mp ha).2.2⟩)
        fun a ha _ ↦ nonneg_of_isOneSidedSieveDimension_of_dvd hP hdim
          ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1).trans
            (prod_primeFactors_gt_dvd hP p))).trans (ha_mult.trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Finset.sum_nonneg fun q hq ↦
          (hgp q (Finset.mem_filter.mp (hQgt_pf ▸ hq)).1).1) hsum_q_le _) (by positivity)))
    have htele' := (sum_mul_prod_lt_ge_le_of_isOneSidedSieveDimension hdim hpz hw2 hwz).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hprod_Xj 1) hVP_nn)
    exact hp_restrict.trans ((mul_le_mul_of_nonneg_right htele'
      (div_nonneg (pow_nonneg hXj_nn _) (by positivity))).trans_eq (by ring))

theorem one_le_sum_divisors_betaSieveWeight_true_sieveDualDensity {P : ℕ} (hP : Squarefree P)
    (D β : ℝ) {g : ℕ → ℝ} (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1) :
    1 ≤ ∑ b ∈ P.divisors,
      (∑ d ∈ b.divisors, betaSieveWeight true P D β d) * sieveDualDensity g b := by
  rw [← Finset.sum_erase_add _ _ (Nat.mem_divisors.mpr ⟨one_dvd P, hP.ne_zero⟩)]
  simp only [Nat.divisors_one, Finset.sum_singleton, betaSieveWeight_one, sieveDualDensity_one,
    mul_one]
  refine le_add_of_nonneg_left (Finset.sum_nonneg fun b hb ↦ ?_)
  rcases Finset.mem_erase.mp hb with ⟨hb1', hb_div⟩
  have hbP := Nat.dvd_of_mem_divisors hb_div
  have hb0 := (hP.squarefree_of_dvd hbP).ne_zero
  exact mul_nonneg (sum_divisors_betaSieveWeight_true_nonneg hP hbP (by omega))
    (sieveDualDensity_nonneg fun p hp ↦ hgp p (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hbP, hP.ne_zero⟩))

theorem sum_divisors_betaSieveWeight_false_sieveDualDensity_le_one {P : ℕ} (hP : Squarefree P)
    (D β : ℝ) {g : ℕ → ℝ} (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1) :
    ∑ b ∈ P.divisors,
      (∑ d ∈ b.divisors, betaSieveWeight false P D β d) * sieveDualDensity g b ≤ 1 := by
  rw [← Finset.sum_erase_add _ _ (Nat.mem_divisors.mpr ⟨one_dvd P, hP.ne_zero⟩)]
  simp only [Nat.divisors_one, Finset.sum_singleton, betaSieveWeight_one, sieveDualDensity_one,
    mul_one]
  refine add_le_of_nonpos_left (Finset.sum_nonpos fun b hb ↦ ?_)
  rcases Finset.mem_erase.mp hb with ⟨hb1', hb_div⟩
  have hbP := Nat.dvd_of_mem_divisors hb_div
  have hb0 := (hP.squarefree_of_dvd hbP).ne_zero
  exact mul_nonpos_of_nonpos_of_nonneg (sum_divisors_betaSieveWeight_false_nonpos hP hbP (by omega))
    (sieveDualDensity_nonneg fun p hp ↦ hgp p (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hbP, hP.ne_zero⟩))

theorem prod_one_sub_le_sum_divisors_betaSieveWeight_true_mul {P : ℕ} (hP : Squarefree P)
    (D β : ℝ) {g : ℕ → ℝ} (hg : IsMultiplicativeOnDivisors P g)
    (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1) :
    (∏ p ∈ P.primeFactors, (1 - g p)) ≤ ∑ d ∈ P.divisors, betaSieveWeight true P D β d * g d := by
  rw [sum_divisors_mul_eq_prod_mul_sum_sieveDualDensity hP _ hg fun p hp ↦ (hgp p hp).2.ne]
  exact le_mul_of_one_le_right (Finset.prod_nonneg fun p hp ↦ (sub_pos.mpr (hgp p hp).2).le)
    (one_le_sum_divisors_betaSieveWeight_true_sieveDualDensity hP D β hgp)

theorem sum_divisors_betaSieveWeight_false_mul_le_prod_one_sub {P : ℕ} (hP : Squarefree P)
    (D β : ℝ) {g : ℕ → ℝ} (hg : IsMultiplicativeOnDivisors P g)
    (hgp : ∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p < 1) :
    ∑ d ∈ P.divisors, betaSieveWeight false P D β d * g d ≤ ∏ p ∈ P.primeFactors, (1 - g p) := by
  rw [sum_divisors_mul_eq_prod_mul_sum_sieveDualDensity hP _ hg fun p hp ↦ (hgp p hp).2.ne]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun p hp ↦ (sub_pos.mpr (hgp p hp).2).le)
    (sum_divisors_betaSieveWeight_false_sieveDualDensity_le_one hP D β hgp)

theorem abs_sum_divisors_betaSieveWeight_mul_sub_prod_le (upper : Bool) {P : ℕ}
    (hP : Squarefree P) {g : ℕ → ℝ} {κ K z s D : ℝ}
    (hdim : IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hs : 9 * κ + 1 ≤ s) (hD : z ^ s ≤ D) :
    |(∑ d ∈ P.divisors, betaSieveWeight upper P D (9 * κ + 1) d * g d) -
      (∏ p ∈ P.primeFactors, (1 - g p))| ≤
      Real.exp (9 * κ - s) * K ^ 10 * ∏ p ∈ P.primeFactors, (1 - g p) := by
  rcases hdim with ⟨hκ, hK, hg, hgp, hprod_le⟩
  have hdim : IsOneSidedSieveDimension P g κ K := ⟨hκ, hK, hg, hgp, hprod_le⟩
  set β := 9 * κ + 1
  have hβ1 : 1 < β := by simp only [β]; linarith
  have hz1 : 1 < z := by linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos hz1
  have hD_pos : 0 < D := (Real.rpow_pos_of_pos (by linarith) s).trans_le hD
  rw [sum_divisors_betaSieveWeight_mul_sub_prod hP D β hg, abs_mul,
    show |(if upper then (1 : ℝ) else -1)| = 1 by cases upper <;> norm_num, one_mul]
  let Qgt : ℕ → ℕ := fun p ↦ ∏ q ∈ P.primeFactors with p < q, q
  rw [abs_of_nonneg (Finset.sum_nonneg fun p hpP ↦ mul_nonneg (mul_nonneg (hgp p hpP).1
    (Finset.prod_nonneg fun q hq ↦ (sub_pos.mpr (hgp q (Finset.mem_filter.mp hq).1).2).le))
    (Finset.sum_nonneg fun a ha ↦ nonneg_of_isOneSidedSieveDimension_of_dvd hP hdim
      ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1).trans
        (prod_primeFactors_gt_dvd hP p))))]
  let par : ℕ := if upper then 0 else 1
  have hpar_le1 : par ≤ 1 := by simp only [par]; split_ifs <;> omega
  let k₀ : ℕ := if s < (par : ℝ) + (β + 1) then 0 else ⌊(s - (β + 1) - (par : ℝ)) / 2⌋₊ + 1
  let ms : ℕ := 2 * k₀ + par
  have hms_gt : s < (ms : ℝ) + (β + 1) := by
    simp only [ms, k₀]; split_ifs with hlt <;> push_cast
    · linarith
    · linarith [Nat.lt_floor_add_one ((s - (β + 1) - (par : ℝ)) / 2)]
  have hk₀_min : ∀ k < k₀, (2 * (k : ℝ) + (par : ℝ)) + (β + 1) ≤ s := fun k hk ↦ by
    simp only [k₀] at hk; split_ifs at hk with hlt
    · omega
    · linarith [(Nat.cast_le.mpr (show k ≤ ⌊(s - (β + 1) - (par : ℝ)) / 2⌋₊ by omega)).trans
        (Nat.floor_le (div_nonneg (by linarith) (by norm_num)))]
  set θ := (ms : ℝ) + 2 + 9 * κ - s
  have hθ_pos : 0 < θ := by simp only [θ, β] at hms_gt ⊢; linarith
  have hθ_le2 : θ ≤ 2 := by
    by_cases hk0 : k₀ = 0
    · have hpar_r : (par : ℝ) ≤ 1 := by exact_mod_cast hpar_le1
      simp only [θ, ms, hk0, mul_zero, zero_add]; linarith
    · have hprev := hk₀_min (k₀ - 1) (by omega)
      have hms_eq : (ms : ℝ) = 2 * ((k₀ - 1 : ℕ) : ℝ) + (par : ℝ) + 2 := by
        simp only [ms]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one]; ring
      simp only [θ, β] at hprev ⊢; linarith
  have hno_small : ∀ p ∈ P.primeFactors, ∀ a ∈ (Qgt p).divisors,
      IsBetaSieveStoppedPair upper D β a p → ms ≤ a.primeFactors.card :=
    fun p hpP a haQ hstop ↦ by
      by_contra hlt_ms
      have hpar_a := hstop.2.2.1
      obtain ⟨k, hk_eq⟩ : ∃ k, a.primeFactors.card = 2 * k + par := by
        cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte, par] at hpar_a ⊢ <;>
          rcases hpar_a with ⟨k, hk⟩ <;> exact ⟨k, by omega⟩
      have hle_s := hk₀_min k (by simp only [ms] at hlt_ms; omega)
      have haP : a ∣ P := (Nat.dvd_of_mem_divisors haQ).trans (prod_primeFactors_gt_dvd hP p)
      have hlog0 := mul_log_le_mul_log_of_isBetaSieveStoppedPair hD_pos hz1 hβ1 hD hstop 0
        (Nat.zero_le _) fun q hq ↦ hpz q (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hq, (Nat.dvd_of_mem_primeFactors hq).trans haP,
            hP.ne_zero⟩)
      simp only [_root_.pow_zero, one_mul, mul_zero, tsub_zero] at hlog0
      have hlt_log : (β + 1) * Real.log (p : ℝ) < (β + 1) * Real.log z :=
        mul_lt_mul_of_pos_left (Real.log_lt_log (by exact_mod_cast hstop.2.1.pos) (hpz p hpP))
          (by linarith)
      have hcard_r : (a.primeFactors.card : ℝ) + (β + 1) ≤ s := by
        rw [hk_eq]; push_cast; exact hle_s
      nlinarith
  let M := P.primeFactors.card + 1
  have hcard_decomp : ∀ p ∈ P.primeFactors,
      (∑ a ∈ (Qgt p).divisors with IsBetaSieveStoppedPair upper D β a p, g a) ≤
        ∑ j ∈ Finset.range M, ∑ a ∈ (Qgt p).divisors with
          IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a :=
    fun p hpP ↦ by
      have hsub : ((Qgt p).divisors.filter fun a ↦ IsBetaSieveStoppedPair upper D β a p) ⊆
          (Finset.range M).biUnion fun j ↦ (Qgt p).divisors.filter fun a ↦
            IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j := by
        intro a ha; rcases Finset.mem_filter.mp ha with ⟨haQ, hstop⟩
        have hge := hno_small p hpP a haQ hstop; have hpar_a := hstop.2.2.1
        obtain ⟨j, hj_eq⟩ : ∃ j, a.primeFactors.card = ms + 2 * j := by
          cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte, ms, par] at hpar_a hge ⊢ <;>
            rcases hpar_a with ⟨k, hk⟩ <;> exact ⟨k - k₀, by omega⟩
        have haP : a ∣ P := (Nat.dvd_of_mem_divisors haQ).trans (prod_primeFactors_gt_dvd hP p)
        have hcard_le : a.primeFactors.card ≤ P.primeFactors.card :=
          Finset.card_le_card fun q hq ↦ Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hq, (Nat.dvd_of_mem_primeFactors hq).trans haP,
              hP.ne_zero⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by simp only [M]; omega),
          Finset.mem_filter.mpr ⟨haQ, hstop, hj_eq⟩⟩
      rw [← Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun a h1 h2 ↦ hne
        (by have e1 := (Finset.mem_filter.mp h1).2.2; have e2 := (Finset.mem_filter.mp h2).2.2
            omega)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ ↦ by
        rcases Finset.mem_biUnion.mp ha with ⟨_, _, ha'⟩
        exact nonneg_of_isOneSidedSieveDimension_of_dvd hP hdim
          ((Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha').1).trans
            (prod_primeFactors_gt_dvd hP p))
  have hswap : (∑ p ∈ P.primeFactors, g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
      ∑ a ∈ (Qgt p).divisors with IsBetaSieveStoppedPair upper D β a p, g a) ≤
      ∑ j ∈ Finset.range M, ∑ p ∈ P.primeFactors,
        g p * (∏ q ∈ P.primeFactors with q < p, (1 - g q)) *
          ∑ a ∈ (Qgt p).divisors with
            IsBetaSieveStoppedPair upper D β a p ∧ a.primeFactors.card = ms + 2 * j, g a := by
    rw [← Finset.sum_comm]; refine Finset.sum_le_sum fun p hpP ↦ ?_
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hcard_decomp p hpP)
      (mul_nonneg (hgp p hpP).1 (Finset.prod_nonneg fun q hq ↦
        (sub_pos.mpr (hgp q (Finset.mem_filter.mp hq).1).2).le))
  set VP := ∏ q ∈ P.primeFactors, (1 - g q)
  have hVP_nn : 0 ≤ VP := Finset.prod_nonneg fun q hq ↦ (sub_pos.mpr (hgp q hq).2).le
  refine hswap.trans ((Finset.sum_le_sum fun j _ ↦
    betaSieve_stoppedPair_slice_le upper hP hdim hz hpz hD ms j hθ_pos hθ_le2).trans ?_)
  rw [← Finset.mul_sum]
  have hser := beta_sieve_elementary_series_le hK hθ_pos.le hθ_le2 ms M
  rw [show θ - (ms : ℝ) - 2 = 9 * κ - s by simp only [θ]; ring] at hser
  exact (mul_le_mul_of_nonneg_left hser hVP_nn).trans_eq (by ring)

theorem abs_sum_divisors_betaSieveWeight_sieveDualDensity_sub_one_le (upper : Bool) {P : ℕ}
    (hP : Squarefree P) {g : ℕ → ℝ} {κ K z s D : ℝ}
    (hdim : IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hs : 9 * κ + 1 ≤ s) (hD : z ^ s ≤ D) :
    |(∑ b ∈ P.divisors,
        (∑ d ∈ b.divisors, betaSieveWeight upper P D (9 * κ + 1) d) * sieveDualDensity g b) - 1| ≤
      Real.exp (9 * κ - s) * K ^ 10 := by
  have hgp := hdim.2.2.2.1
  have hVP_pos : 0 < ∏ p ∈ P.primeFactors, (1 - g p) :=
    Finset.prod_pos fun p hp ↦ sub_pos.mpr (hgp p hp).2
  have hmain := abs_sum_divisors_betaSieveWeight_mul_sub_prod_le upper hP hdim hz hpz hs hD
  rw [sum_divisors_mul_eq_prod_mul_sum_sieveDualDensity hP _ hdim.2.2.1
      fun p hp ↦ (hgp p hp).2.ne, ← _root_.mul_sub_one, abs_mul, abs_of_pos hVP_pos,
    mul_comm (∏ p ∈ P.primeFactors, (1 - g p))] at hmain
  exact le_of_mul_le_mul_right hmain hVP_pos

theorem sum_divisors_betaSieveWeight_true_mul_le {P : ℕ} (hP : Squarefree P) {g : ℕ → ℝ}
    {κ K z s D : ℝ} (hdim : IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hs : 9 * κ + 1 ≤ s) (hD : z ^ s ≤ D) :
    ∑ d ∈ P.divisors, betaSieveWeight true P D (9 * κ + 1) d * g d ≤
      (1 + Real.exp (9 * κ - s) * K ^ 10) * ∏ p ∈ P.primeFactors, (1 - g p) := by
  linarith [(abs_le.mp
    (abs_sum_divisors_betaSieveWeight_mul_sub_prod_le true hP hdim hz hpz hs hD)).2]

theorem le_sum_divisors_betaSieveWeight_false_mul {P : ℕ} (hP : Squarefree P) {g : ℕ → ℝ}
    {κ K z s D : ℝ} (hdim : IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hs : 9 * κ + 1 ≤ s) (hD : z ^ s ≤ D) :
    (1 - Real.exp (9 * κ - s) * K ^ 10) * (∏ p ∈ P.primeFactors, (1 - g p)) ≤
      ∑ d ∈ P.divisors, betaSieveWeight false P D (9 * κ + 1) d * g d := by
  linarith [(abs_le.mp
    (abs_sum_divisors_betaSieveWeight_mul_sub_prod_le false hP hdim hz hpz hs hD)).1]

end Nat

namespace Finset

private lemma sum_mul_sum_divisors_gcd_eq_add {I : Finset ℕ} {P : ℕ} (hP : P ≠ 0)
    (a g w : ℕ → ℝ) (X : ℝ) :
    ∑ n ∈ I, a n * (∑ d ∈ (Nat.gcd n P).divisors, w d) =
      X * (∑ d ∈ P.divisors, w d * g d) +
        ∑ d ∈ P.divisors, w d * ((∑ n ∈ I with d ∣ n, a n) - g d * X) := by
  have heq : ∑ n ∈ I, a n * (∑ d ∈ (Nat.gcd n P).divisors, w d) =
      ∑ d ∈ P.divisors, w d * ∑ n ∈ I with d ∣ n, a n := by
    have hflt : ∀ n ∈ I, a n * (∑ d ∈ (Nat.gcd n P).divisors, w d) =
        ∑ d ∈ P.divisors, if d ∣ n then a n * w d else 0 := fun n _ ↦ by
      rw [Finset.mul_sum, ← Finset.sum_filter,
        ← Nat.divisors_filter_dvd_of_dvd hP (Nat.gcd_dvd_right n P)]
      exact Finset.sum_congr (by ext d; simp +contextual [Nat.dvd_gcd_iff]) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hflt, Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ ↦ by
      rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
  rw [heq, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ ↦ by ring

theorem siftedSum_Icc_le_betaSieve_upper {P : ℕ} (hP : Squarefree P) {a g : ℕ → ℝ} {N : ℕ}
    (ha : ∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) {X κ K z s D : ℝ} (hX : 0 ≤ X)
    (hdim : Nat.IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hs : 9 * κ + 1 ≤ s) (hD : z ^ s = D) :
    (Finset.Icc 1 N).siftedSum a (Nat.gcd · P) ≤
      X * (1 + Real.exp (9 * κ - s) * K ^ 10) * (∏ p ∈ P.primeFactors, (1 - g p)) +
        ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
          |(∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X| := by
  have hκ : 0 < κ := hdim.1
  have hD_gt1 : 1 < D := hD ▸ Real.one_lt_rpow (by linarith) (by linarith)
  let w := Nat.betaSieveWeight true P D (9 * κ + 1)
  have hsifted : (Finset.Icc 1 N).siftedSum a (Nat.gcd · P) ≤
      ∑ n ∈ Finset.Icc 1 N, a n * ∑ d ∈ (Nat.gcd n P).divisors, w d := by
    rw [Finset.siftedSum_eq_sum_mul_ite]
    refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left ?_ (ha n hn)
    simpa [Nat.Coprime] using Nat.le_sum_divisors_gcd_betaSieveWeight_true hP D (9 * κ + 1) n
  rw [sum_mul_sum_divisors_gcd_eq_add hP.ne_zero a g w X,
    Nat.sum_divisors_betaSieveWeight_true_eq_filter_lt hD_gt1 (by linarith)
      fun d ↦ (∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X] at hsifted
  have hmain := mul_le_mul_of_nonneg_left
    (Nat.sum_divisors_betaSieveWeight_true_mul_le hP hdim hz hpz hs hD.le) hX
  have hrem : ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
      w d * ((∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X) ≤
      ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
        |(∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X| := by
    refine (Finset.sum_le_sum fun d _ ↦ (le_abs_self _).trans ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun d hd ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1,
          (Finset.mem_filter.mp hd).2.le⟩) fun _ _ _ ↦ abs_nonneg _)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Nat.abs_betaSieveWeight_le_one _ _ _ _ _)
  linarith

theorem betaSieve_lower_le_siftedSum_Icc {P : ℕ} (hP : Squarefree P) {a g : ℕ → ℝ} {N : ℕ}
    (ha : ∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) {X κ K z s D : ℝ} (hX : 0 ≤ X)
    (hdim : Nat.IsOneSidedSieveDimension P g κ K) (hz : 2 ≤ z)
    (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z) (hs : 9 * κ + 1 ≤ s) (hD : z ^ s = D) :
    X * (1 - Real.exp (9 * κ - s) * K ^ 10) * (∏ p ∈ P.primeFactors, (1 - g p)) -
      ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
        |(∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X| ≤
      (Finset.Icc 1 N).siftedSum a (Nat.gcd · P) := by
  have hκ : 0 < κ := hdim.1
  have hD_gt1 : 1 < D := hD ▸ Real.one_lt_rpow (by linarith) (by linarith)
  have hpD : ∀ p ∈ P.primeFactors, (p : ℝ) < D := fun p hp ↦ (hpz p hp).trans_le (by
    rw [← hD]; conv_lhs => rw [← Real.rpow_one z]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  let w := Nat.betaSieveWeight false P D (9 * κ + 1)
  have hsifted : ∑ n ∈ Finset.Icc 1 N, a n * ∑ d ∈ (Nat.gcd n P).divisors, w d ≤
      (Finset.Icc 1 N).siftedSum a (Nat.gcd · P) := by
    rw [Finset.siftedSum_eq_sum_mul_ite]
    refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left ?_ (ha n hn)
    simpa [Nat.Coprime] using Nat.sum_divisors_gcd_betaSieveWeight_false_le hP D (9 * κ + 1) n
  rw [sum_mul_sum_divisors_gcd_eq_add hP.ne_zero a g w X,
    Nat.sum_divisors_betaSieveWeight_false_eq_filter_lt hP.ne_zero hD_gt1 (by linarith) hpD
      fun d ↦ (∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X] at hsifted
  have hmain := mul_le_mul_of_nonneg_left
    (Nat.le_sum_divisors_betaSieveWeight_false_mul hP hdim hz hpz hs hD.le) hX
  have hsub_le : ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
      |(∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X| ≤
      ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
        |(∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X| :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun d hd ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1,
        (Finset.mem_filter.mp hd).2.le⟩) fun _ _ _ ↦ abs_nonneg _
  have hneg_lt : -(∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
      |(∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X|) ≤
      ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
        w d * ((∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun d _ ↦ ?_
    have habs := (abs_mul (w d) ((∑ n ∈ Finset.Icc 1 N with d ∣ n, a n) - g d * X)).le.trans
      (mul_le_of_le_one_left (abs_nonneg _) (Nat.abs_betaSieveWeight_le_one _ _ _ _ _))
    linarith [(abs_le.mp habs).1]
  linarith

end Finset
end

/-! Distribution of von Mangoldt sums in reduced residue classes. -/
section
-- Credit: @LordMike
-- The Bombieri-Vinogradov theorem (namespaces OAI and PrimeCluster, everything before the
-- M511 declarations) is copied from the merged proof
-- proofs/Erdos968.erdos_968.variants.infinite_decreasingTriples.lean by @Kay0k1 (merged PR 92915);
-- its own source credits are kept in the comment below.
/- The Bombieri–Vinogradov analysis uses the merged proof of
Erdos5.erdos_5.variants.hildebrand_maier.R2.H1, adapted there from
OpenAI's OAI.NumberTheory.PrimeGaps, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
under Apache 2.0. The discrete sieve is from the merged proof of
Erdos6.erdos_6.variants.decreasing.R1.H2 by mucoucah. The bounded-range estimate is
from the merged reduction Erdos427.erdos_427.variants.shiu.R2.H1.R1.
The bounded-interval and zero-density lemmas are adapted from the merged
Erdos968.erdos_968.variants.infinite_decreasingTriples.R2 and its step H2. -/
noncomputable section
open Finset (mem_filter sum_congr sum_le_sum mul_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_filter sum_const prod_congr mem_sigma sum_comm sum_add_distrib mem_map prod_nonneg sum_sub_distrib sum_eq_zero sum_image mul_prod_erase prod_filter card_univ filter_subset prod_eq_zero prod_pos prod_insert sum_subset prod_const prod_mul_distrib prod_pow prod_le_prod mem_powerset prod_map sum_div abs_sum_le_sum_abs sum_range_succ card_range sum_eq_single sum_union sum_nbij' erase_eq_of_notMem sum_insert prod_one_add mem_of_mem_filter subset_univ card_le_one prod_inv_distrib)
open Finset renaming mem_univ → mem_univF, mem_range → mem_rangeF, mem_erase → mem_eraseF, mem_image → mem_imageF, card_le_card → card_le_cardF, mem_Ico → mem_IcoF, mem_insert → mem_insertF, disjoint_left → disjoint_leftF, Ico → IcoF, mem_union → mem_unionF, mem_insert_self → mem_insert_selfF, nonempty_iff_ne_empty → nonempty_iff_ne_emptyF, mem_product → mem_productF, mem_insert_of_mem → mem_insert_of_memF, mem_singleton → mem_singletonF, Icc → IccF, Ioc → IocF, range → rangeF, univ → univF, mem_Icc → memIccF, mem_Ioc → memIocF
open Real (rpow_add rpow_le_rpow_of_exponent_le rpow_nonneg rpow_one log_le_log sq_sqrt rpow_neg sqrt_nonneg one_le_rpow mul_rpow rpow_pos_of_pos rpow_natCast sqrt_eq_rpow rpow_le_rpow sqrt_le_sqrt rpow_mul_natCast log_natCast_nonneg pi_pos rpow_mul rpow_le_rpow_of_nonpos rpow_def_of_pos rpow_zero tendsto_log_atTop exp_le_exp log_rpow)
open Real renaming norm_eq_abs → norm_eq_absR, log_nonneg → log_nonnegR, log_pos → log_posR, log_pow → log_powR, log → realLog, sqrt → sqrtR
open ArithmeticFunction (vonMangoldt moebius vonMangoldt_nonneg LSeriesSummable_mul mul_apply pmul_apply LSeries_mul')
open ArithmeticFunction renaming vonMangoldt → mangoldt, zeta → arithZeta
open Complex (norm_real re_le_norm ofReal_re ofReal_im mul_im sub_re mul_re I_re I_im abs_im_le_norm ofReal_natCast add_im ofReal_one norm_cpow_eq_rpow_re_of_pos ofReal_sub add_re real_smul neg_re continuous_ofReal ofReal_ne_zero)
open DirichletCharacter (differentiable_LFunction zetaMul_nonneg LFunctionTrivChar₁ LFunctionTrivChar LFunction_modOne_eq isMultiplicative_toArithmeticFunction zetaMul LFunction_apply_one_ne_zero)
open DirichletCharacter renaming LFunction → charL
open Nat (cast_nonneg floor_le mem_divisors totient_pos cast_mul nth cast_one cast_le lt_floor_add_one floor_mono ceil modEq_zero_iff_dvd cast_ne_zero cast_prod floor_natCast cast_zero mem_divisorsAntidiagonal le_ceil ModEq prime_of_mem_primeFactors totient primeFactors_prod cast_pow le_floor mem_primeFactors pos_of_dvd_of_pos le_floor_iff)
open Nat renaming cast_pos → cast_posN, pos_of_ne_zero → pos_of_ne_zeroN, zero_le → zero_leN, le_of_dvd → le_of_dvdN, add_le_add_right → add_le_add_rightN, div_le_self → div_le_selfN, le_succ → le_succN, mul_pos → mul_posN, cast_sub → cast_subN, mod_lt → mod_ltN, div_mul_cancel → div_mul_cancelN, one_le_iff_ne_zero → one_le_iff_ne_zeroN, sub_le → sub_leN, le_div_iff_mul_le → le_div_iff_mul_leN, add_sub_cancel → add_sub_cancelN, div_add_mod → div_add_modN
open Fintype (sum_prod_type)
open Fintype renaming prod_sum → prod_sumT, sum_equiv → sum_equivT
open Function (update Injective update_of_ne)
open Metric (closedBall mem_closedBall ball closedBall_subset_closedBall)
open _root_ renaming mul_le_mul_of_nonneg_left → mulLeft_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulRight_le
open _root_ renaming div_le_div_of_nonneg_right → divRight_le
open _root_ renaming div_le_div_of_nonneg_left → divLeft_le
abbrev Ja (q:ℕ):=DirichletCharacter ℂ q
namespace OAI
namespace LargePrimeGaps
open Filter
open Set MeasureTheory
open scoped Topology ContDiff
def Ww (k n:ℕ):ℕ:= (arithZeta^k) n
lemma Ja7 (k n:ℕ) :
   Ww (k+1) n=∑ d∈n.divisors,Ww k d:= by
 simp only [Ww,pow_succ,ArithmeticFunction.mul_zeta_apply]
lemma Jbu (f:ℕ → ℝ) (hf:∀ n,0≤f n) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(∑ d∈q.divisors,f d)/(q:ℝ)) ≤
     (∑ d∈IccF 1 Q,f d/(d:ℝ))*(harmonic Q:ℝ):= by
 classical
 let s:= (IccF 1 Q).sigma fun q=>q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ)×ℕ → ℕ×ℕ:= fun x=>(x.2,x.1/x.2)
 have he_mem:∀ x∈s,e x∈t:= by
   rintro ⟨q,d⟩ hx
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq1,hqQ⟩:= memIccF.mp hq
   obtain ⟨hdq,hq0⟩:= mem_divisors.mp hd
   have hd0:0<d:= pos_of_dvd_of_pos hdq hq1
   have hdle:d≤q:= le_of_dvdN hq1 hdq
   have hdivpos:0<q/d:= Nat.div_pos hdle hd0
   exact mem_productF.mpr ⟨memIccF.mpr ⟨hd0,hdle.trans hqQ⟩,
     memIccF.mpr ⟨hdivpos,(div_le_selfN q d).trans hqQ⟩⟩
 have he_inj:Set.InjOn e s:= by
   rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq',hd'⟩:= mem_sigma.mp hy
   have hed:d=d':= congrArg Prod.fst he
   have heq:q/d=q'/d':= congrArg Prod.snd he
   have hdq:d∣q:= (mem_divisors.mp hd).1
   have hdq':d'∣q':= (mem_divisors.mp hd').1
   have hqq:q=q':= by rw [← div_mul_cancelN hdq,← div_mul_cancelN hdq',heq,hed]
   subst d'
   subst q'
   rfl
 have hsum:(∑ q∈IccF 1 Q,(∑ d∈q.divisors,f d)/(q:ℝ)) =
     ∑ x∈s,f (e x).1/(e x).1/(e x).2:= by
   dsimp only [s]
   rw [Finset.sum_sigma]
   apply sum_congr rfl
   intro q hq
   rw [sum_div]
   apply sum_congr rfl
   intro d hd
   have hdq:= (mem_divisors.mp hd).1
   dsimp only [e]
   rw [div_div,← cast_mul,Nat.mul_div_cancel' hdq]
 rw [hsum]
 calc
   _=∑ x∈s.image e,f x.1/(x.1:ℝ)/(x.2:ℝ):= by rw [sum_image he_inj]
   _≤∑ x∈t,f x.1/(x.1:ℝ)/(x.2:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
       (fun x _ _=>div_nonneg (div_nonneg (hf _) (cast_nonneg _)) (cast_nonneg _))
   _=_:= by
     simp only [t,Finset.sum_product,div_eq_mul_inv,sum_mul,mul_sum,
       harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
     rw [sum_comm]
lemma XZ (k Q:ℕ) :
   (∑ q∈IccF 1 Q,(Ww k q:ℝ)/(q:ℝ)) ≤
     (harmonic Q:ℝ)^k:= by
 induction k with
 | zero =>
   by_cases hQ:Q=0
   · subst Q; simp
   · have hQ1:1≤Q:= one_le_iff_ne_zeroN.mpr hQ
     simp only [Ww,pow_zero,ArithmeticFunction.one_apply,Nat.cast_ite,cast_one,CharP.cast_eq_zero,ite_div,one_div,zero_div,Finset.sum_ite_eq',Finset.mem_Icc,Std.le_refl,hQ1,and_self,↓reduceIte,inv_one]
 | succ k ih =>
   have h:= Jbu (fun n=>(Ww k n:ℝ))
     (fun n=>cast_nonneg _) Q
   simp only [Ja7,Nat.cast_sum] at ⊢
   apply h.trans
   rw [pow_succ]
   exact mulRight_le ih (by
     simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
     exact sum_nonneg fun _ _=>inv_nonneg.mpr (cast_nonneg _))
def JaX (f:ℕ → ℝ) (L U q c:ℕ):ℝ :=
 ∑ n∈(IocF L U).filter (fun n=>n%q=c),f n
def Zd (f:ℕ → ℝ) (Y q c:ℕ):ℝ :=
 JaX f 0 Y q c
def Jr (x:ℝ) (q:ℕ):NNReal :=
 (rangeF q).sup fun c=>if Nat.Coprime c q then
   NNReal.mk (|Zd mangoldt ⌊x⌋₊ q c-x/q.totient|)
     (abs_nonneg _) else 0
lemma Ja6 (X:ℕ) {q c:ℕ} (hc:c<q) (hcop:Nat.Coprime c q) :
   |Zd mangoldt X q c-(X:ℝ)/q.totient| ≤
     (Jr X q:ℝ):= by
 have h:= Finset.le_sup (f:= fun c=>if Nat.Coprime c q then
   NNReal.mk (|Zd mangoldt ⌊(X:ℝ)⌋₊ q c -
     (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (mem_rangeF.mpr hc)
 have hr:= NNReal.coe_le_coe.mpr h
 simpa only [if_pos hcop,NNReal.coe_mk,floor_natCast,Jr] using hr
def Wr:Prop :=
 ∀ A:ℝ,0<A → ∃ b:ℝ,0<b∧∃ M:ℝ,0<M∧∃ x₀:ℝ,1<x₀ ∧
   ∀ x:ℝ,x₀≤x →
     (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-b)⌋₊,
       (Jr x q:ℝ))≤M*x*(realLog x)^(-A)
lemma U1 {Q X:ℕ} (hQX:Q≤X) (hL:1≤realLog (X:ℝ)) :
   (harmonic Q:ℝ)≤2*realLog (X:ℝ):= by
 have hmono:(harmonic Q:ℝ)≤(harmonic X:ℝ):= by
   simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
   exact sum_le_sum_of_subset_of_nonneg (Finset.range_mono hQX) (by intros; positivity)
 have hh:= harmonic_le_one_add_log X
 linarith only [hh,hmono,hL]
open Asymptotics
open Topology
open scoped Convolution Pointwise
def Zf (x:ℝ) {q:ℕ} (χ:Ja q):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊,χ (n:ZMod q)*(mangoldt n:ℂ)
open scoped Classical in
def Jh (x:ℝ) {q:ℕ} (χ:Ja q):ℂ :=
 Zf x χ-if χ=1 then (x:ℂ) else 0
lemma Qj (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   ∑ χ:Ja q,χ (c:ZMod q)⁻¹*Zf x χ=
     (q.totient:ℂ)*(Zd mangoldt ⌊x⌋₊ q c:ℂ):= by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):= (ZMod.isUnit_iff_coprime c q).mpr hcop
 have he (n:ℕ):(c:ZMod q)=(n:ZMod q) ↔ n%q=c:= by
   rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
   exact eq_comm
 unfold Zf
 simp_rw [mul_sum,←mul_assoc]
 rw [sum_comm]
 simp_rw [←sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
 simp only [Zd,JaX,Complex.ofReal_sum,sum_filter,mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> simp
lemma QN (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   ∑ χ:Ja q,χ (c:ZMod q)⁻¹*Jh x χ=
     (q.totient:ℂ)*((Zd mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ):= by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):= (ZMod.isUnit_iff_coprime c q).mpr hcop
 have huinv:IsUnit (c:ZMod q)⁻¹:= by
   obtain ⟨u,hu⟩:= hu
   rw [←hu,ZMod.inv_coe_unit]
   exact (u⁻¹).isUnit
 have ht:(q.totient:ℂ)≠0:= by exact_mod_cast ne_of_gt (totient_pos.mpr hq)
 simp only [Jh,mul_sub,sum_sub_distrib]
 rw [Qj x hq hc hcop]
 simp only [mul_ite,mul_zero,Finset.sum_ite_eq',mem_univF,↓reduceIte,MulChar.one_apply huinv,one_mul]
 push_cast
 field_simp
lemma Ux (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   |Zd mangoldt ⌊x⌋₊ q c-x/q.totient|≤
     (∑ χ:Ja q,‖Jh x χ‖)/(q.totient:ℝ):= by
 have hphi:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr hq
 apply (le_div_iff₀ hphi).mpr
 have hh:= QN x hq hc hcop
 calc
   _=‖(q.totient:ℂ)*((Zd mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖:= by
     rw [norm_mul,Complex.norm_natCast,norm_real,norm_eq_absR,mul_comm]
   _=‖∑ χ:Ja q,χ (c:ZMod q)⁻¹*Jh x χ‖:= congrArg norm hh.symm
   _≤∑ χ:Ja q,‖χ (c:ZMod q)⁻¹*Jh x χ‖:= norm_sum_le _ _
   _≤_:= by
     apply sum_le_sum
     intro χ _
     rw [norm_mul]
     exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
def Yl (x:ℝ) (q:ℕ):ℝ :=
 (∑ χ:Ja q,‖Jh x χ‖)/(q.totient:ℝ)
lemma Jai (x:ℝ) (q:ℕ):0≤Yl x q:= by
 unfold Yl
 positivity
lemma Uw (x:ℝ) {q:ℕ} (hq:0<q) :
   (Jr x q:ℝ)≤Yl x q:= by
 change (Jr x q:ℝ)≤(⟨Yl x q,Jai x q⟩:NNReal)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · exact NNReal.coe_le_coe.mp (Ux x hq (mem_rangeF.mp hc) hcop)
 · exact bot_le
lemma UN (X:ℕ) {q:ℕ} (hq:0<q) :
   (∑ n∈(IocF 0 X).filter (fun n=>¬Nat.Coprime n q),
     mangoldt n)≤(Nat.log 2 X:ℝ)*realLog q:= by
 classical
 let S:= (IocF 0 X).filter (fun n=>¬Nat.Coprime n q∧mangoldt n≠0)
 have he:(∑ n∈(IocF 0 X).filter (fun n=>¬Nat.Coprime n q),
     mangoldt n)=∑ n∈S,mangoldt n:= by
   simp only [S,sum_filter]
   apply sum_congr rfl
   intro n _
   by_cases hcop:Nat.Coprime n q <;> by_cases hn:mangoldt n=0 <;> simp [hcop,hn]
 rw [he]
 have hsub:S⊆(q^(Nat.log 2 X)).divisors:= by
   intro n hn
   obtain ⟨hnI,hnq,hnv⟩:= mem_filter.mp hn
   obtain ⟨p,k,hp,_hk,hpkn⟩:= ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
   have hp':p.Prime:= Nat.prime_iff.mpr hp
   have hdp:p∣q:= by
     by_contra hd
     have hc:= (hp'.coprime_iff_not_dvd).mpr hd
     exact hnq (hpkn ▸ hc.pow_left k)
   have hkX:k≤Nat.log 2 X:= by
     apply Nat.le_log_of_pow_le (by norm_num:1<2)
     calc
       2^k≤p^k:= Nat.pow_le_pow_left hp'.two_le k
       _=n:= hpkn
       _≤X:= (memIocF.mp hnI).2
   apply mem_divisors.mpr
   refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
   rw [←hpkn]
   exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
 calc
   _≤∑ n∈(q^(Nat.log 2 X)).divisors,mangoldt n :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>vonMangoldt_nonneg)
   _=realLog ((q^(Nat.log 2 X):ℕ):ℝ):= ArithmeticFunction.vonMangoldt_sum
   _=_:= by rw [cast_pow,log_powR]
lemma JaA {q:ℕ} (hq:0<q) (χ:Ja q) :
   χ.primitiveCharacter=1 ↔ χ=1:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 constructor
 · intro h
   rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
 · rintro rfl
   exact DirichletCharacter.primitiveCharacter_one
lemma Ve (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:Ja q) :
   ‖Zf x χ-Zf x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have hsame (n:ℕ) (hn:Nat.Coprime n q) :
     χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q):= by
   simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
 have hzero (n:ℕ) (hn:¬Nat.Coprime n q):χ (n:ZMod q)=0 :=
   χ.map_nonunit (fun h=>hn ((ZMod.isUnit_iff_coprime n q).mp h))
 calc
   _=‖∑ n∈IocF 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:= by
     congr 1
     simp only [Zf,sub_mul,sum_sub_distrib]
   _≤∑ n∈IocF 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:= norm_sum_le _ _
   _≤∑ n∈(IocF 0 ⌊x⌋₊).filter (fun n=>¬Nat.Coprime n q),mangoldt n:= by
     rw [sum_filter]
     apply sum_le_sum
     intro n _
     by_cases hn:Nat.Coprime n q
     · simp [hn,hsame n hn]
     · simp only [if_pos hn,hzero n hn,zero_sub,norm_mul,norm_neg,norm_real,norm_eq_absR,
         abs_of_nonneg vonMangoldt_nonneg]
       exact mul_le_of_le_one_left vonMangoldt_nonneg
         (χ.primitiveCharacter.norm_le_one _)
   _≤_:= UN _ hq
open scoped Classical in
lemma Vo (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:Ja q) :
   ‖Jh x χ-Jh x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have he:Jh x χ-Jh x χ.primitiveCharacter=
     Zf x χ-Zf x χ.primitiveCharacter:= by
   simp only [Jh,JaA hq χ]
   ring
 rw [he]
 exact Ve x hq χ
lemma Xj (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:Ja q) :
   ‖Jh x χ‖≤‖Jh x χ.primitiveCharacter‖+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have hn:= norm_add_le (Jh x χ.primitiveCharacter)
   (Jh x χ-Jh x χ.primitiveCharacter)
 rw [add_sub_cancel] at hn
 exact hn.trans (add_le_add_right (Vo x hq χ) _)
lemma VM (x:ℝ) {q:ℕ} (hq:0<q) :
   Yl x q≤
     (∑ χ:Ja q,‖Jh x χ.primitiveCharacter‖)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hphi:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr hq
 have hcard:Fintype.card (Ja q)=q.totient:= by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
 unfold Yl
 calc
   _≤(∑ χ:Ja q,(‖Jh x χ.primitiveCharacter‖+
       (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q))/(q.totient:ℝ) :=
     divRight_le (sum_le_sum (fun χ _=>Xj x hq χ)) hphi.le
   _=_:= by
     rw [sum_add_distrib,sum_const,card_univ,hcard,nsmul_eq_mul,add_div]
     congr 1
     exact mul_div_cancel_left₀ _ hphi.ne'
open scoped Classical in
def Jx (x:ℝ) (d:ℕ):ℝ :=
 ∑ χ∈(univF:Finset (Ja d)).filter DirichletCharacter.IsPrimitive,
   ‖Jh x χ‖
lemma Vp (x:ℝ) (d:ℕ):0≤Jx x d:= by
 unfold Jx
 positivity
open scoped Classical in
lemma JaG (x:ℝ) {q:ℕ} (hq:0<q) :
   (∑ χ:Ja q,‖Jh x χ.primitiveCharacter‖)≤
     ∑ d∈q.divisors,Jx x d:= by
 classical
 let i:Ja q → Sigma (Ja) :=
   fun χ=>⟨χ.conductor,χ.primitiveCharacter⟩
 let lift:Sigma (Ja) → Ja q :=
   fun p=>if h:p.1∣q then DirichletCharacter.changeLevel h p.2 else 1
 have hleft (χ:Ja q):lift (i χ)=χ:= by
   dsimp [lift,i]
   rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
 have hi:Injective i:= by
   intro χ ψ h
   simpa only [hleft] using congrArg lift h
 let S:= q.divisors.sigma (fun d =>
   (univF:Finset (Ja d)).filter DirichletCharacter.IsPrimitive)
 have hsub:univF.image i⊆S:= by
   intro p hp
   obtain ⟨χ,_,rfl⟩:= mem_imageF.mp hp
   exact mem_sigma.mpr ⟨mem_divisors.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
     mem_filter.mpr ⟨mem_univF _,χ.primitiveCharacter_isPrimitive⟩⟩
 calc
   _=∑ p∈univF.image i,‖Jh x p.2‖:= by rw [sum_image (fun _ _ _ _ h=>hi h)]
   _≤∑ p∈S,‖Jh x p.2‖ :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>norm_nonneg _)
   _=_:= by rw [Finset.sum_sigma]; rfl
lemma QL (x:ℝ) {q:ℕ} (hq:0<q) :
   (Jr x q:ℝ)≤(∑ d∈q.divisors,Jx x d)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 apply (Uw x hq).trans
 apply (VM x hq).trans
 exact add_le_add_left (divRight_le (JaG x hq) (cast_nonneg _)) _
lemma QF (q:ℕ):q≤q.divisors.card*q.totient:= by
 calc
   q=∑ d∈q.divisors,d.totient:= (Nat.sum_totient q).symm
   _≤∑ _d∈q.divisors,q.totient:= by
     apply sum_le_sum
     intro d hd
     exact le_of_dvdN (totient_pos.mpr (pos_of_ne_zeroN (mem_divisors.mp hd).2))
       (Nat.totient_dvd_of_dvd (mem_divisors.mp hd).1)
   _=_:= by simp
lemma Jci (q:ℕ):Ww 2 q=q.divisors.card:= by
 rw [show 2=1+1 from rfl,Ja7]
 calc
   _=∑ _d∈q.divisors,1:= by
     apply sum_congr rfl
     intro d hd
     simp [Ww,ArithmeticFunction.zeta_apply_ne
       (pos_of_dvd_of_pos (mem_divisors.mp hd).1 (pos_of_ne_zeroN (mem_divisors.mp hd).2)).ne']
   _=_:= by simp
lemma Qr (Q:ℕ) :
   (∑ q∈IccF 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2:= by
 apply le_trans (sum_le_sum (g:=fun q=>(Ww 2 q:ℝ)/(q:ℝ)) ?_)
   (XZ 2 Q)
 intro q hq
 have hq0:(0:ℝ)<q:= by exact_mod_cast (memIccF.mp hq).1
 have hp:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr (memIccF.mp hq).1
 rw [Jci,div_le_div_iff₀ hp hq0,one_mul]
 exact_mod_cast QF q
lemma X5 (f:ℕ → ℝ) (hf:∀ n,0≤f n) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(∑ d∈q.divisors,f d)/(q.totient:ℝ)) ≤
     (∑ d∈IccF 1 Q,f d/(d.totient:ℝ))*(harmonic Q:ℝ)^2:= by
 classical
 let s:= (IccF 1 Q).sigma fun q=>q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ)×ℕ → ℕ×ℕ:= fun x=>(x.2,x.1/x.2)
 have he_mem:∀ x∈s,e x∈t:= by
   rintro ⟨q,d⟩ hx
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq1,hqQ⟩:= memIccF.mp hq
   obtain ⟨hdq,hq0⟩:= mem_divisors.mp hd
   have hd0:0<d:= pos_of_dvd_of_pos hdq hq1
   have hdle:d≤q:= le_of_dvdN hq1 hdq
   have hdivpos:0<q/d:= Nat.div_pos hdle hd0
   exact mem_productF.mpr ⟨memIccF.mpr ⟨hd0,hdle.trans hqQ⟩,
     memIccF.mpr ⟨hdivpos,(div_le_selfN q d).trans hqQ⟩⟩
 have he_inj:Set.InjOn e s:= by
   rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq',hd'⟩:= mem_sigma.mp hy
   have hed:d=d':= congrArg Prod.fst he
   have heq:q/d=q'/d':= congrArg Prod.snd he
   have hdq:d∣q:= (mem_divisors.mp hd).1
   have hdq':d'∣q':= (mem_divisors.mp hd').1
   have hqq:q=q':= by rw [← div_mul_cancelN hdq,← div_mul_cancelN hdq',heq,hed]
   subst d'
   subst q'
   rfl
 have hsum:(∑ q∈IccF 1 Q,(∑ d∈q.divisors,f d)/(q.totient:ℝ)) ≤
     ∑ x∈s,f (e x).1/(e x).1.totient/(e x).2.totient:= by
   dsimp only [s]
   rw [Finset.sum_sigma]
   apply sum_le_sum
   intro q hq
   rw [sum_div]
   apply sum_le_sum
   intro d hd
   have hdq:= (mem_divisors.mp hd).1
   have hq0:0<q:= (memIccF.mp hq).1
   have hd0:0<d:= pos_of_dvd_of_pos hdq hq0
   have hk0:0<q/d:= Nat.div_pos (le_of_dvdN hq0 hdq) hd0
   have ht:(d.totient:ℝ)*(q/d).totient≤q.totient:= by
     have hh:= Nat.totient_super_multiplicative d (q/d)
     rw [Nat.mul_div_cancel' hdq] at hh
     exact_mod_cast hh
   dsimp only [e]
   rw [div_div]
   exact divLeft_le (hf d) (mul_pos
     (by exact_mod_cast totient_pos.mpr hd0) (by exact_mod_cast totient_pos.mpr hk0)) ht
 apply hsum.trans
 calc
   _=∑ x∈s.image e,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):= by rw [sum_image he_inj]
   _≤∑ x∈t,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
       (fun x _ _=>div_nonneg (div_nonneg (hf _) (cast_nonneg _)) (cast_nonneg _))
   _=(∑ d∈IccF 1 Q,f d/(d.totient:ℝ))*(∑ k∈IccF 1 Q,(1:ℝ)/k.totient):= by
     simp only [t,Finset.sum_product,div_eq_mul_inv,one_mul,sum_mul,mul_sum]
     rw [sum_comm]
   _≤_:= mulLeft_le (Qr Q)
     (sum_nonneg (fun _ _=>div_nonneg (hf _) (cast_nonneg _)))
lemma V9 (x:ℝ) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(Jr x q:ℝ))≤
     (∑ d∈IccF 1 Q,Jx x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
     (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*realLog Q:= by
 calc
   _≤∑ q∈IccF 1 Q,((∑ d∈q.divisors,Jx x d)/(q.totient:ℝ)+
       (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q) :=
     sum_le_sum (fun q hq=>QL x (memIccF.mp hq).1)
   _=(∑ q∈IccF 1 Q,(∑ d∈q.divisors,Jx x d)/(q.totient:ℝ))+
       ∑ q∈IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= sum_add_distrib
   _≤_:= by
     apply add_le_add (X5 _ (Vp x) Q)
     calc
       _≤∑ _q∈IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*realLog Q:= by
         apply sum_le_sum
         intro q hq
         exact mulLeft_le (log_le_log
           (by exact_mod_cast (memIccF.mp hq).1) (by exact_mod_cast (memIccF.mp hq).2))
           (cast_nonneg _)
       _=_:= by simp [mul_assoc]
def Jc (T:ℕ) (f:ArithmeticFunction ℝ):ArithmeticFunction ℝ :=
 ⟨fun n=>if n≤T then f n else 0,by simp⟩
@[simp] lemma ZI (T n:ℕ) (f:ArithmeticFunction ℝ) :
   Jc T f n=if n≤T then f n else 0:= rfl
lemma Jbo (U V:ℕ) :
   mangoldt =
     Jc U mangoldt+
     Jc V (moebius:ArithmeticFunction ℝ)*ArithmeticFunction.log-
     Jc V (moebius:ArithmeticFunction ℝ)*
       Jc U mangoldt*(arithZeta:ArithmeticFunction ℝ)+
     ((moebius:ArithmeticFunction ℝ)-Jc V moebius)*
       (mangoldt-Jc U mangoldt)*
       (arithZeta:ArithmeticFunction ℝ):= by
 rw [←ArithmeticFunction.vonMangoldt_mul_zeta]
 have hmu:(moebius:ArithmeticFunction ℝ)*arithZeta=1 :=
   ArithmeticFunction.coe_moebius_mul_coe_zeta
 linear_combination
   (Jc U mangoldt-mangoldt)*hmu
def Jg (U:ℕ):ArithmeticFunction ℝ :=
 (mangoldt-Jc U mangoldt)*
   (arithZeta:ArithmeticFunction ℝ)
lemma Yz (U n:ℕ) :
   Jg U n=
     ∑ d∈n.divisors,if U<d then mangoldt d else 0:= by
 rw [Jg,ArithmeticFunction.coe_mul_zeta_apply]
 apply sum_congr rfl
 intro d _
 change mangoldt d-(if d≤U then mangoldt d else 0)=_
 by_cases hd:d≤U
 · simp [hd,not_lt_of_ge hd]
 · simp [hd,lt_of_not_ge hd]
lemma Qa (U n:ℕ) :
   0≤Jg U n:= by
 rw [Yz]
 exact sum_nonneg (fun _ _=>by split_ifs <;> positivity)
lemma Qb (U n:ℕ) :
   Jg U n≤realLog n:= by
 rw [Yz,←ArithmeticFunction.vonMangoldt_sum]
 apply sum_le_sum
 intro d _
 split_ifs
 · rfl
 · exact vonMangoldt_nonneg
lemma VC {U n:ℕ} (hn:n≤U) :
   Jg U n=0:= by
 rw [Yz]
 apply sum_eq_zero
 intro d hd
 have hdle:= le_of_dvdN (pos_of_ne_zeroN (mem_divisors.mp hd).2)
   (mem_divisors.mp hd).1
 exact if_neg (by omega)
open scoped ComplexConjugate
lemma Qp {ι:Type*} (s:Finset ι) (a:ι→ℝ)
   (w:ι→ι→ℝ) (hw:∀ i∈s,∀ j∈s,0≤w i j)
   (hs:∀ i∈s,∀ j∈s,w i j=w j i) :
   (∑ i∈s,∑ j∈s,a i*a j*w i j)≤∑ i∈s,a i^2*(∑ j∈s,w i j):= by
 have hh:(∑ i∈s,∑ j∈s,a i*a j*w i j)≤
     ∑ i∈s,∑ j∈s,(a i^2*w i j+a j^2*w i j)/2:= by
   apply sum_le_sum
   intro i hi
   apply sum_le_sum
   intro j hj
   have h:= mul_nonneg (sq_nonneg (a i-a j)) (hw i hi j hj)
   linarith only [h]
 have hswap:(∑ i∈s,∑ j∈s,a j^2*w i j)=(∑ i∈s,∑ j∈s,a i^2*w i j):= by
   rw [sum_comm]
   apply sum_congr rfl
   intro i hi
   apply sum_congr rfl
   intro j hj
   rw [hs j hj i hi]
 calc
   _≤_:= hh
   _=_:= by
     simp_rw [←sum_div,sum_add_distrib]
     rw [hswap]
     simp only [mul_sum]
     ring
lemma Wl {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) (c:ι→ℂ) :
   ‖∑ i∈s,c i•v i‖^2≤∑ i∈s,‖c i‖^2*(∑ j∈s,‖inner ℂ (v i) (v j)‖):= by
 calc
   _=∑ i∈s,∑ j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re:= by
     rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
     simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,mul_sum,map_sum]
     rw [sum_comm]
     apply sum_congr rfl
     intro i _
     apply sum_congr rfl
     intro j _
     change (c j*(conj (c i)*inner ℂ (v i) (v j))).re=_
     congr 1
     ring
   _≤∑ i∈s,∑ j∈s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖:= by
     apply sum_le_sum
     intro i _
     apply sum_le_sum
     intro j _
     simpa only [norm_mul,Complex.norm_conj,mul_assoc] using
       re_le_norm (conj (c i)*(c j*inner ℂ (v i) (v j)))
   _≤_:= Qp s (fun i=>‖c i‖)
     (fun i j=>‖inner ℂ (v i) (v j)‖) (fun _ _ _ _=>norm_nonneg _)
     (fun i _ j _=>by rw [←inner_conj_symm,Complex.norm_conj])
lemma Jbz {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) {B:ℝ} (hB:0≤B)
   (hrows:∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x:E) :
   (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2:= by
 let c:ι→ℂ:= fun i=>inner ℂ (v i) x
 let y:E:= ∑ i∈s,c i•v i
 let A:ℝ:= ∑ i∈s,‖c i‖^2
 have hA:0≤A:= sum_nonneg (fun _ _=>sq_nonneg _)
 have hy:‖y‖^2≤B*A:= by
   apply (Wl s v c).trans
   calc
     _≤∑ i∈s,‖c i‖^2*B:= sum_le_sum
       (fun i hi=>mulLeft_le (hrows i hi) (sq_nonneg _))
     _=B*A:= by rw [←sum_mul,mul_comm]
 have hxy:inner ℂ x y=(A:ℂ):= by
   simp only [y,inner_sum,inner_smul_right,A,Complex.ofReal_sum]
   apply sum_congr rfl
   intro i _
   change inner ℂ (v i) x*inner ℂ x (v i)=_
   rw [←inner_conj_symm x (v i)]
   simpa only [Complex.normSq_eq_norm_sq,c] using Complex.mul_conj (inner ℂ (v i) x)
 have hn:= norm_inner_le_norm (𝕜:=ℂ) x y
 rw [hxy,norm_real,norm_eq_absR,abs_of_nonneg hA] at hn
 have hn2:A^2≤‖x‖^2*‖y‖^2:= by nlinarith only [hA,hn,norm_nonneg x,norm_nonneg y]
 have hprod:= mulLeft_le hy (sq_nonneg ‖x‖)
 change A≤B*‖x‖^2
 by_cases hA0:A=0
 · rw [hA0]
   exact mul_nonneg hB (sq_nonneg _)
 · apply le_of_mul_le_mul_right (a:= A) ?_ (lt_of_le_of_ne hA (Ne.symm hA0))
   calc
     A*A=A^2:= by ring
     _≤_:= hn2.trans hprod
     _=(B*‖x‖^2)*A:= by ring
def JI (x:ℝ):ℂ:= Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] lemma Jcr:JI 0=1:= by simp [JI]
@[simp] lemma Jcq (x:ℝ):‖JI x‖=1:= by simp [JI,Complex.norm_exp]
lemma JbY (x y:ℝ):JI (x+y)=JI x*JI y:= by
 unfold JI
 rw [←Complex.exp_add]
 congr 1
 push_cast
 ring
lemma JbO (x:ℝ):conj (JI x)=JI (-x):= by
 unfold JI
 rw [←Complex.exp_conj]
 congr 1
 simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
 push_cast
 ring
lemma Jap (n:ℕ) (x:ℝ):JI ((n:ℝ)*x)=JI x^n:= by
 unfold JI
 rw [←Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
lemma JaK {x:ℝ} (hx:|x|≤1/2) :
   4*|x|≤‖JI x-1‖:= by
 rw [JI,Complex.norm_exp_I_mul_ofReal_sub_one]
 have hs:|Real.pi*x|≤Real.pi/2:= by
   rw [abs_mul,abs_of_pos pi_pos]
   nlinarith only [hx,pi_pos]
 have h:= Real.mul_abs_le_abs_sin hs
 rw [abs_mul,abs_of_pos pi_pos] at h
 have hpi:Real.pi≠0:= ne_of_gt pi_pos
 have he:2/Real.pi*(Real.pi*|x|)=2*|x|:= by field_simp
 rw [he] at h
 have hid:2*Real.pi*x/2=Real.pi*x:= by ring
 rw [hid,norm_eq_absR,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
 linarith only [h]
lemma XS (N:ℕ) {x:ℝ} (hx:|x|≤1/2) (hx0:x≠0) :
   ‖∑ n∈rangeF N,JI ((n:ℝ)*x)‖≤1/(2*|x|):= by
 have ha:0 < |x|:= abs_pos.mpr hx0
 have hden:= JaK hx
 have hn:0<‖JI x-1‖:= lt_of_lt_of_le (by positivity:0<4*|x|) hden
 have he:= geom_sum_mul (JI x) N
 have hnorm:= congrArg norm he
 rw [norm_mul] at hnorm
 have hu:‖JI x^N-1‖≤2:= by
   calc
     _≤‖JI x^N‖+‖(1:ℂ)‖:= norm_sub_le _ _
     _=2:= by simp [norm_pow]; norm_num
 have htimes:‖∑ n∈rangeF N,JI x^n‖*(4*|x|)≤2:= by exact (mulLeft_le hden (norm_nonneg _)).trans (hnorm.trans_le hu)
 simp_rw [Jap]
 apply (le_div_iff₀ (by positivity:(0:ℝ)<2*|x|)).mpr
 linarith only [htimes]
lemma Jbc {ι:Type*} (s:Finset ι) (t:ι→ℝ) (D:ℕ)
   (ht:∀ i∈s,1≤t i∧t i≤D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→1≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(harmonic D:ℝ):= by
 classical
 let r:ι→ℕ:= fun i=>⌊t i⌋₊
 have hr:∀ i∈s,r i∈IccF 1 D:= by
   intro i hi
   exact memIccF.mpr ⟨le_floor (by simpa using (ht i hi).1),
     Nat.floor_le_of_le (ht i hi).2⟩
 have hinj:Set.InjOn r s:= by
   intro i hi j hj he
   by_contra hij
   have h:= hsep i hi j hj hij
   have hil:= floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   have hjl:= floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht j hj).1)
   have hiu:= lt_floor_add_one (t i)
   have hju:= lt_floor_add_one (t j)
   change ⌊t i⌋₊=⌊t j⌋₊ at he
   rw [he] at hil hiu
   rcases le_abs.mp h with h|h <;> linarith only [hjl,hiu,h,hil,hju]
 calc
   _≤∑ i∈s,1/(r i:ℝ):= by
     apply sum_le_sum
     intro i hi
     apply one_div_le_one_div_of_le
     · exact_mod_cast (memIccF.mp (hr i hi)).1
     · exact floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   _=∑ k∈s.image r,1/(k:ℝ):= (sum_image (f:= fun k:ℕ=>(1:ℝ)/k) hinj).symm
   _≤∑ k∈IccF 1 D,1/(k:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hr)
       (fun _ _ _=>by positivity)
   _=_:= by simp [harmonic_eq_sum_Icc]
lemma Qw {ι:Type*} (s:Finset ι) (t:ι→ℝ)
   {D:ℕ} (hD:0<D) (ht:∀ i∈s,1/(D:ℝ)≤t i ∧ t i≤1)
   (hsep:∀ i∈s,∀ j∈s,i≠j→1/(D:ℝ)≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ):= by
 have hDr:0<(D:ℝ):= by exact_mod_cast hD
 have hh:= Jbc s (fun i => (D:ℝ)*t i) D
   (fun i hi => ⟨by have h:= mulLeft_le (ht i hi).1 hDr.le
                    field_simp at h
                    linarith only [h],
     by nlinarith only [(ht i hi).2]⟩)
   (fun i hi j hj hij => by
     rw [←mul_sub,abs_mul,abs_of_pos hDr]
     have h:= (div_le_iff₀ hDr).mp (hsep i hi j hj hij)
     linarith only [h])
 have hm:= mulLeft_le hh hDr.le
 rw [mul_sum] at hm
 calc
   _ = ∑ i∈s,(D:ℝ)*(1/((D:ℝ)*t i)):= by
     apply sum_congr rfl
     intro i _
     field_simp
   _ ≤ _:= hm
@[simp] lemma Jcp (m:ℤ):JI m=1:= by
 unfold JI
 have he:Complex.I*((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I):= by
   push_cast
   ring
 rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
lemma Jb7 (x:ℝ) (m:ℤ):JI (x-m)=JI x:= by
 rw [sub_eq_add_neg,JbY]
 have h:JI (-(m:ℝ))=1:= by simpa using Jcp (-m)
 rw [h,mul_one]
def Yr (x:ℝ):ℝ:= x-(⌊x+1/2⌋:ℤ)
lemma U6 (x:ℝ):|Yr x|≤1/2:= by
 have hl:= Int.floor_le (x+1/2)
 have hu:= Int.lt_floor_add_one (x+1/2)
 dsimp [Yr]
 exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩
lemma JbV (x:ℝ):JI (Yr x)=JI x:= Jb7 _ _
lemma QJ (N:ℕ) (x:ℝ) :
   (∑ n∈rangeF N,JI ((n:ℝ)*Yr x))=
     ∑ n∈rangeF N,JI ((n:ℝ)*x):= by
 simp_rw [Jap,JbV]
lemma VN {ι:Type*} (s:Finset ι) (θ:ι→ℝ) {D:ℕ}
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (a:ℝ) {i j:ι} (hi:i∈s) (hj:j∈s) (hij:i≠j) :
   1/(D:ℝ)≤|Yr (θ i-a)-Yr (θ j-a)|:= by
 have h:= hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
 dsimp [Yr]
 convert h using 2
 push_cast
 ring
lemma YI {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s,‖∑ n∈rangeF N,JI ((n:ℝ)*(θ j-θ i))‖)≤
     (N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
 classical
 let t:= s.erase i
 let r:= fun j=>Yr (θ j-θ i)
 have hDr:0<(D:ℝ):= by exact_mod_cast hD
 have hr:∀ j∈t,1/(D:ℝ)≤|r j|:= by
   intro j hj
   rcases mem_eraseF.mp hj with ⟨hji,hjs⟩
   exact hsep j hjs i hi hji ⌊θ j-θ i+1/2⌋
 have hn:∀ j∈t,r j≠0:= by
   intro j hj hj0
   have h:= hr j hj
   rw [hj0,abs_zero] at h
   exact (not_le_of_gt (one_div_pos.mpr hDr)) h
 have hpair:∀ j∈t,∀ k∈t,j≠k→1/(D:ℝ)≤|r j-r k|:= by
   intro j hj k hk hjk
   exact VN s θ hsep (θ i)
     (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
 have hhalf:∀ b:Bool,
     (∑ j∈t.filter (fun j=>decide (0≤r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ):= by
   intro b
   apply Qw _ _ hD
   · intro j hj
     exact ⟨hr j ((mem_filter.mp hj).1),(U6 _).trans (by norm_num)⟩
   · intro j hj k hk hjk
     have h:= hpair j ((mem_filter.mp hj).1) k ((mem_filter.mp hk).1) hjk
     have hjb:= (mem_filter.mp hj).2
     have hkb:= (mem_filter.mp hk).2
     cases b <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq,not_le] at hjb hkb
     · simpa only [abs_of_neg hjb,abs_of_neg hkb,neg_sub_neg,abs_sub_comm] using h
     · simpa only [abs_of_nonneg hjb,abs_of_nonneg hkb] using h
 have hrec:(∑ j∈t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ):= by
   have hp:= hhalf true
   have hm:= hhalf false
   simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hp hm
   have he:= Finset.sum_filter_add_sum_filter_not t (fun j=>0≤r j) (fun j=>1/|r j|)
   linarith only [hp,hm,he]
 have hoff:(∑ j∈t,‖∑ n∈rangeF N,JI ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):= by
   calc
     _≤∑ j∈t,1/(2*|r j|):= by
       apply sum_le_sum
       intro j hj
       rw [←QJ]
       exact XS N (U6 _) (hn j hj)
     _=(∑ j∈t,1/|r j|)/2:= by
       rw [sum_div]
       apply sum_congr rfl
       intro j _
       ring
     _≤_:= by linarith only [hrec]
 rw [←Finset.sum_erase_add _ _ hi]
 have hd:‖∑ n∈rangeF N,JI ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd]
 linarith only [hoff]
def Zo (N:ℕ) (θ:ℝ):EuclideanSpace ℂ (Fin N) :=
 WithLp.toLp 2 (fun n=>JI (-((n:ℕ):ℝ)*θ))
lemma Qf (N:ℕ) (θ η:ℝ) :
   inner ℂ (Zo N θ) (Zo N η)=
     ∑ n∈rangeF N,JI ((n:ℝ)*(θ-η)):= by
 simp only [PiLp.inner_apply,RCLike.inner_apply,Zo]
 simp_rw [mul_comm (JI _)]
 simp_rw [JbO,←JbY]
 have he:∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η):= by
   intro n
   ring
 simp_rw [he]
 exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>JI ((n:ℝ)*(θ-η))) N
lemma WZ (N:ℕ) (θ:ℝ) (a:Fin N→ℂ) :
   inner ℂ (Zo N θ) (WithLp.toLp 2 a)=
     ∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*θ):= by
 simp only [PiLp.inner_apply,RCLike.inner_apply,Zo]
 apply sum_congr rfl
 intro n _
 rw [JbO]
 congr 2
 ring
lemma Jal {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) (a:Fin N→ℂ) :
   (∑ i∈s,‖∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*θ i)‖^2)≤
     ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have hH:0≤(harmonic D:ℝ):= by
   rw [harmonic_eq_sum_Icc,Rat.cast_sum]
   exact sum_nonneg (fun _ _=>by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
 have hB:0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by positivity
 have hr:∀ i∈s,(∑ j∈s,‖inner ℂ (Zo N (θ i))
     (Zo N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
   intro i hi
   simp_rw [Qf]
   have hh:= YI s (fun i=>-θ i) hD
     (fun j hj k hk hjk m=>by
       have h:= hsep j hj k hk hjk (-m)
       have he:-θ j- -θ k-(m:ℝ)=-(θ j-θ k-(-m:ℤ)):= by
         push_cast
         ring
       rw [he,abs_neg]
       exact h) N hi
   convert hh using 1
   apply sum_congr rfl
   intro j _
   congr 1
   apply sum_congr rfl
   intro n _
   congr 1
   ring
 have h:= Jbz s (fun i=>Zo N (θ i)) hB hr (WithLp.toLp 2 a)
 simpa only [WZ,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
lemma Jb4 (r:ℚ) (hr:r≠0):1/(r.den:ℝ)≤|(r:ℝ)|:= by
 have hn:r.num≠0:= fun h=>hr (Rat.zero_of_num_zero h)
 have ha:(1:ℝ)≤|(r.num:ℝ)|:= by exact_mod_cast Int.one_le_abs hn
 rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos:(0:ℝ)<r.den)]
 exact divRight_le ha (cast_nonneg _)
lemma VG {r t:ℚ} {Q:ℕ}
   (hr:0≤r ∧ r<1) (ht:0≤t ∧ t<1) (hrt:r≠t)
   (hrQ:r.den≤Q) (htQ:t.den≤Q) (m:ℤ) :
   1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m|:= by
 have hu0:r-t-(m:ℚ)≠0:= by
   intro he
   have hm0:m=0:= by
     have hlo:(-1:ℚ)<(m:ℚ):= by linarith only [he,hr.1,ht.2]
     have hup:(m:ℚ)<1:= by linarith only [he,ht.1,hr.2]
     have h1:(-1:ℤ) < m:= by exact_mod_cast hlo
     have h2:m<1:= by exact_mod_cast hup
     omega
   simp only [hm0,Int.cast_zero,sub_zero,sub_eq_zero] at he
   exact hrt he
 have hd:(r-t-(m:ℚ)).den≤Q^2:= by
   rw [Rat.sub_intCast_den]
   calc
     _ ≤ r.den*t.den:= le_of_dvdN (mul_posN r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
     _ ≤ Q*Q:= Nat.mul_le_mul hrQ htQ
     _ = _:= by ring
 have hl:= Jb4 (r-t-(m:ℚ)) hu0
 push_cast at hl
 exact (one_div_le_one_div_of_le
   (by exact_mod_cast (r-t-(m:ℚ)).den_pos:(0:ℝ)<(r-t-(m:ℚ)).den)
   (by exact_mod_cast hd)).trans hl
lemma VH (s:Finset ℚ) {Q:ℕ} (hQ:0<Q)
   (hs:∀ r∈s,0≤r∧r<1∧r.den≤Q) (N:ℕ) (a:Fin N→ℂ) :
   (∑ r∈s,‖∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have h:= Jal s (fun r=>(r:ℝ)) (pow_pos hQ 2)
   (fun r hr t ht hrt m=>VG
     ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ hrt
     (hs r hr).2.2 (hs t ht).2.2 m) N a
 simpa only [cast_pow] using h
lemma JbN {q:ℕ} [NeZero q] (a:ZMod q) :
   conj (ZMod.stdAddChar a)=ZMod.stdAddChar (-a):= by
 rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
 exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm
lemma Ua {q:ℕ} [NeZero q] (χ:Ja q) :
   conj (gaussSum χ ZMod.stdAddChar)=ZMod.dft (χ⁻¹:Ja q) 1:= by
 simp only [gaussSum,map_sum,map_mul,ZMod.dft_apply,smul_eq_mul,mul_one]
 apply sum_congr rfl
 intro a _
 rw [JbN]
 have h:conj (χ a)=(χ⁻¹) a:= MulChar.star_apply' χ a
 rw [h,mul_comm]
lemma QA {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ.IsPrimitive) :
   gaussSum χ ZMod.stdAddChar*conj (gaussSum χ ZMod.stdAddChar)=(q:ℂ):= by
 have hf:ZMod.dft χ=(fun k=>χ⁻¹ (-k)*gaussSum χ ZMod.stdAddChar):= by
   funext k
   exact hχ.fourierTransform_eq_inv_mul_gaussSum k
 have hh:= congrFun (ZMod.dft_dft χ) (-1)
 rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
 change ZMod.dft (χ⁻¹:Ja q) (-(-1))*gaussSum χ ZMod.stdAddChar=_ at hh
 simp only [neg_neg,map_one,smul_eq_mul,mul_one] at hh
 rw [Ua,mul_comm]
 exact hh
lemma Up {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ.IsPrimitive):‖gaussSum χ ZMod.stdAddChar‖^2=(q:ℝ):= by
 have h:= QA hχ
 rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
 exact_mod_cast h
def Z0 {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   EuclideanSpace ℂ (Ja q):= WithLp.toLp 2 (fun χ=>χ u)
lemma JbU {q:ℕ} [NeZero q] (χ:Ja q) (u:(ZMod q)ˣ) :
   conj (χ u)=χ (u.val⁻¹):= by
 change star (χ (u:ZMod q))=_
 rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
lemma Jae {q:ℕ} [NeZero q] (u v:(ZMod q)ˣ) :
   inner ℂ (Z0 u) (Z0 v)=if u=v then (q.totient:ℂ) else 0:= by
 classical
 simp only [PiLp.inner_apply,RCLike.inner_apply,Z0]
 simp_rw [JbU]
 have he:(∑ χ:Ja q,χ v*χ (u.val⁻¹))=
     ∑ χ:Ja q,χ (u.val⁻¹)*χ v:= by
   apply sum_congr rfl
   intro χ _
   rw [mul_comm]
 rw [he,DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
 simp only [Units.val_inj]
lemma Jbj {q:ℕ} [NeZero q] (f:(ZMod q)ˣ→ℂ) :
   (∑ χ:Ja q,‖∑ u:(ZMod q)ˣ,f u*χ u‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖f u‖^2):= by
 classical
 have hv:∀ u:(ZMod q)ˣ,(∑ v:(ZMod q)ˣ,
     ‖inner ℂ (Z0 u) (Z0 v)‖)=(q.totient:ℝ):= by
   intro u
   simp only [Jae]
   simp_rw [apply_ite norm]
   simp
 have h:= Wl univF (fun u:(ZMod q)ˣ=>Z0 u) f
 simp_rw [hv] at h
 rw [←sum_mul,mul_comm] at h
 rw [EuclideanSpace.norm_sq_eq] at h
 simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,Z0,Finset.sum_apply,Pi.smul_apply,
   smul_eq_mul] using h
def JY {q N:ℕ} (a:Fin N→ℂ) (χ:Ja q):ℂ :=
 ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
def Jt {q N:ℕ} [NeZero q] (a:Fin N→ℂ) (u:ZMod q):ℂ :=
 ∑ n:Fin N,a n*ZMod.stdAddChar (((n:ℕ):ZMod q)*u)
lemma Qz {q:ℕ} {χ:Ja q} (hχ:χ.IsPrimitive) :
   (χ⁻¹).IsPrimitive:= by
 change (χ⁻¹).conductor=q
 rw [DirichletCharacter.conductor_inv]
 exact hχ
lemma Ja1 {q:ℕ} [NeZero q] (χ:Ja q) (f:ZMod q→ℂ) :
   (∑ x:ZMod q,χ x*f x)=∑ u:(ZMod q)ˣ,χ u*f u:= by
 symm
 apply Fintype.sum_of_injective Units.val Units.val_injective
 · intro x hx
   have hu:¬IsUnit x:= by
     rintro ⟨u,rfl⟩
     exact hx ⟨u,rfl⟩
   rw [MulChar.map_nonunit _ hu,zero_mul]
 · intro u
   rfl
lemma Y8 {q N:ℕ} [NeZero q]
   (a:Fin N→ℂ) {χ:Ja q} (hχ:χ.IsPrimitive) :
   gaussSum (χ⁻¹) ZMod.stdAddChar*JY a χ=
     ∑ u:(ZMod q)ˣ,Jt (q:=q) a (u:ZMod q)*(χ⁻¹) u:= by
 have hg (n:Fin N):= gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
   (Qz hχ) (((n:ℕ):ZMod q))
 simp only [inv_inv] at hg
 unfold JY
 rw [mul_sum]
 calc
   _=∑ n:Fin N,a n*gaussSum (χ⁻¹) (ZMod.stdAddChar.mulShift (((n:ℕ):ZMod q))):= by
     apply sum_congr rfl
     intro n _
     rw [hg]
     ring
   _=∑ x:ZMod q,(χ⁻¹) x*Jt a x:= by
     simp only [gaussSum,AddChar.mulShift_apply,mul_sum,Jt]
     rw [sum_comm]
     apply sum_congr rfl
     intro x _
     apply sum_congr rfl
     intro n _
     ring
   _=∑ u:(ZMod q)ˣ,(χ⁻¹) u*Jt (q:=q) a (u:ZMod q):= Ja1 _ _
   _=_:= by
     apply sum_congr rfl
     intro u _
     rw [mul_comm]
open scoped Classical in
lemma Jaz {q N:ℕ} [NeZero q] (a:Fin N→ℂ) :
   (q:ℝ)/(q.totient:ℝ)*
       (∑ χ∈(univF:Finset (Ja q)).filter (fun χ=>χ.IsPrimitive),
         ‖JY a χ‖^2)≤
     ∑ u:(ZMod q)ˣ,‖Jt (q:=q) a (u:ZMod q)‖^2:= by
 classical
 have hφ:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr (NeZero.pos q)
 have hs:(q:ℝ)*
       (∑ χ∈(univF:Finset (Ja q)).filter (fun χ=>χ.IsPrimitive),
         ‖JY a χ‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖Jt (q:=q) a (u:ZMod q)‖^2):= by
   rw [mul_sum]
   calc
     _=∑ χ∈(univF:Finset (Ja q)).filter (fun χ=>χ.IsPrimitive),
         ‖∑ u:(ZMod q)ˣ,Jt (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:= by
       apply sum_congr rfl
       intro χ hχ
       have hp:= (mem_filter.mp hχ).2
       have h:= congrArg (fun z:ℂ=>‖z‖^2) (Y8 a hp)
       rwa [norm_mul,mul_pow,Up (Qz hp)] at h
     _≤∑ χ:Ja q,‖∑ u:(ZMod q)ˣ,Jt (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 :=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>sq_nonneg _)
     _=∑ χ:Ja q,‖∑ u:(ZMod q)ˣ,Jt (q:=q) a (u:ZMod q)*χ u‖^2:= by
       exact Fintype.sum_bijective (fun χ:Ja q=>χ⁻¹)
         inv_involutive.bijective _ _ (fun _=>rfl)
     _≤_:= Jbj _
 rw [div_mul_eq_mul_div]
 exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)
def ZU {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):ℚ:= (u.val.val:ℚ)/q
lemma UX {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):(ZU u).den=q:= by
 have hc:Nat.Coprime u.val.val q:= (ZMod.isUnit_iff_coprime _ _).mp
   (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
 have he:ZU u=Rat.divInt (u.val.val:ℤ) (q:ℤ):= by
   rw [Rat.divInt_eq_div]
   simp only [ZU,Int.cast_natCast]
 rw [he,Rat.den_divInt]
 simp only [if_neg (Int.natCast_ne_zero.mpr (NeZero.ne q)),Int.natAbs_natCast,
   Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
lemma Vi {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   0≤ZU u∧ZU u<1:= by
 have hq:(0:ℚ)<q:= by exact_mod_cast NeZero.pos q
 exact ⟨div_nonneg (cast_nonneg _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩
def Wu {Q:ℕ} (x:Σ q:Fin Q,(ZMod (q.val+1))ˣ):ℚ:= ZU x.2
lemma QI (Q:ℕ) :
   Injective (Wu (Q:=Q)):= by
 rintro ⟨q,u⟩ ⟨r,v⟩ he
 have hd:= congrArg Rat.den he
 simp only [Wu,UX] at hd
 have hqr:q=r:= Fin.ext (by omega)
 subst r
 have hv:u=v:= by
   apply Units.val_injective
   apply ZMod.val_injective
   change (u.val.val:ℚ)/(q.val+1:ℕ)=(v.val.val:ℚ)/(q.val+1:ℕ) at he
   have hq:((q.val+1:ℕ):ℚ)≠0:= by positivity
   have he':= (div_left_inj' hq).mp he
   exact_mod_cast he'
 subst v
 rfl
lemma UL {q N:ℕ} [NeZero q] (a:Fin N→ℂ) (u:(ZMod q)ˣ) :
   Jt (q:=q) a (u:ZMod q)=
     ∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*(ZU u:ℝ)):= by
 unfold Jt
 apply sum_congr rfl
 intro n _
 congr 1
 have he:(((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q):= by simp
 rw [←he]
 have hh:= ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold JI ZU
 push_cast
 congr 1
 ring
open scoped Classical in
lemma Z6 (Q N:ℕ) (a:Fin N→ℂ) :
   (∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
     (∑ χ∈(univF:Finset (Ja (q.val+1))).filter (fun χ=>χ.IsPrimitive),
       ‖JY a χ‖^2))≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 classical
 by_cases hQ:Q=0
 · subst Q
   simp only [Finset.univ_eq_empty,Finset.sum_empty,cast_zero,zero_pow (by decide:2≠0),
     zero_mul,add_zero]
   positivity
 have hQpos:0<Q:= pos_of_ne_zeroN hQ
 let s:Finset ℚ:= univF.image (Wu (Q:=Q))
 have hs:∀ r∈s,0≤r∧r<1∧r.den≤Q:= by
   intro r hr
   obtain ⟨⟨q,u⟩,_,rfl⟩:= mem_imageF.mp hr
   exact ⟨(Vi u).1,(Vi u).2,by
     rw [Wu,UX]
     omega⟩
 calc
   _≤∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖Jt (q:=q.val+1) a (u:ZMod (q.val+1))‖^2 :=
     sum_le_sum (fun _ _=>Jaz a)
   _=∑ r∈s,‖∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*(r:ℝ))‖^2:= by
     dsimp only [s]
     rw [sum_image (QI Q).injOn,Fintype.sum_sigma]
     apply sum_congr rfl
     intro q _
     apply sum_congr rfl
     intro u _
     rw [UL]
     rfl
   _≤_:= VH s hQpos hs N a
lemma JaN {ι:Type*} (s:Finset ι) (w f g:ι→ℝ)
   (hw:∀ i∈s,0≤w i) :
   (∑ i∈s,w i*(f i*g i))^2≤(∑ i∈s,w i*f i^2)*(∑ i∈s,w i*g i^2):= by
 apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i _
   exact le_of_eq (by ring)
open scoped Classical in
def Jl (Q:ℕ)
   (f:(q:Fin Q)→Ja (q.val+1)→ℝ):ℝ :=
 ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
   ∑ χ∈(univF:Finset (Ja (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
open scoped Classical in
lemma Y3 {Q:ℕ}
   (f:(q:Fin Q)→Ja (q.val+1)→ℝ)
   (hf:∀ q χ,0≤f q χ):0≤Jl Q f:= by
 apply sum_nonneg
 intro q _
 exact mul_nonneg (by positivity) (sum_nonneg (fun χ _=>hf q χ))
open scoped Classical in
lemma JaB {Q:ℕ}
   (f g:(q:Fin Q)→Ja (q.val+1)→ℝ) :
   (Jl Q (fun q χ=>f q χ*g q χ))^2≤
     Jl Q (fun q χ=>f q χ^2)*
     Jl Q (fun q χ=>g q χ^2):= by
 classical
 let w:(Σ q:Fin Q,Ja (q.val+1))→ℝ:= fun x =>
   if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
 have hw (x:Σ q:Fin Q,Ja (q.val+1)):0≤w x:= by
   dsimp [w]
   split <;> positivity
 have hsum (a:(q:Fin Q)→Ja (q.val+1)→ℝ) :
     (∑ x:Σ q:Fin Q,Ja (q.val+1),w x*a x.1 x.2)=
       Jl Q a:= by
   rw [Fintype.sum_sigma]
   unfold Jl
   apply sum_congr rfl
   intro q _
   rw [mul_sum,sum_filter]
   apply sum_congr rfl
   intro χ _
   dsimp [w]
   split_ifs <;> simp
 have h:=JaN univF w (fun x=>f x.1 x.2) (fun x=>g x.1 x.2)
   (fun x _=>hw x)
 rw [←hsum (fun q χ=>f q χ*g q χ),←hsum (fun q χ=>f q χ^2),
   ←hsum (fun q χ=>g q χ^2)]
 exact h
open scoped Classical in
lemma Wz (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   (Jl Q (fun _ χ=>‖JY a χ*JY b χ‖))^2≤
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):= by
 have h:=JaB (Q:=Q)
   (fun _ χ=>‖JY a χ‖) (fun _ χ=>‖JY b χ‖)
 simp only [norm_mul]
 exact h.trans (mul_le_mul (Z6 Q M a) (Z6 Q N b)
   (Y3 _ (fun _ _=>sq_nonneg _))
   ((Y3 _ (fun _ _=>sq_nonneg _)).trans (Z6 Q M a)))
lemma Wm {ι:Type*} [DecidableEq ι] (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s.erase i,‖∑ n∈rangeF N,JI ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):= by
 have h:=YI s θ hD hsep N hi
 rw [←Finset.sum_erase_add _ _ hi] at h
 have hd:‖∑ n∈rangeF N,JI ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd] at h
 linarith only [h]
lemma V2 {q:ℕ} [NeZero q] {a b:ZMod q}
   (hab:a≠b) (m:ℤ) :
   1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m|:= by
 have hz:(a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0:= by
   intro he
   have h:=congrArg (fun t:ℤ=>(t:ZMod q)) he
   simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,mul_zero,
     sub_zero,Int.cast_zero,ZMod.natCast_zmod_val] at h
   exact hab (sub_eq_zero.mp h)
 have hnum:(1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)|:= by exact_mod_cast Int.one_le_abs hz
 have hq:(0:ℝ)<q:= by exact_mod_cast NeZero.pos q
 have he:(a.val:ℝ)/q-(b.val:ℝ)/q-m=
     ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ):= by
   push_cast
   field_simp
 rw [he,abs_div,abs_of_pos hq]
 simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
   divRight_le hnum hq.le
lemma XP {q N:ℕ} [NeZero q] (u:ZMod q) :
   Jt (q:=q) (fun _:Fin N=>1) u=
     ∑ n∈rangeF N,JI ((n:ℝ)*((u.val:ℝ)/q)):= by
 unfold Jt
 rw [←Fin.sum_univ_eq_sum_range]
 apply sum_congr rfl
 intro n _
 rw [one_mul]
 have he:(((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u:= by simp
 rw [←he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold JI
 push_cast
 congr 1
 ring
lemma W9 {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤ sqrtR q*(harmonic q:ℝ):= by
 classical
 let:NeZero q:= ⟨by omega⟩
 let:Fact (1<q):= ⟨hq⟩
 let θ:ZMod q→ℝ:= fun x=>(x.val:ℝ)/q
 let f:ZMod q→ℝ:= fun u=>‖∑ n∈rangeF N,JI ((n:ℝ)*θ u)‖
 have hr:(∑ u∈(univF:Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ):= by
   have h:=Wm univF θ (by omega:0<q)
     (fun _ _ _ _ hne m=>V2 hne m) N (mem_univF (0:ZMod q))
   simpa only [θ,ZMod.val_zero,cast_zero,zero_div,sub_zero,f] using h
 have hu:univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(univF:Finset (ZMod q)).erase 0:= by
   intro x hx
   obtain ⟨u,_,rfl⟩:=mem_imageF.mp hx
   exact mem_eraseF.mpr ⟨Units.ne_zero u,mem_univF _⟩
 have hg:=Y8 (fun _:Fin N=>1) hχ
 have hnorm:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖*
     ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ):= by
   calc
     _=‖∑ u:(ZMod q)ˣ,Jt (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:= by
       simpa only [norm_mul,JY,one_mul] using congrArg norm hg
     _≤∑ u:(ZMod q)ˣ,‖Jt (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:= norm_sum_le _ _
     _≤∑ u:(ZMod q)ˣ,f (u:ZMod q):= by
       apply sum_le_sum
       intro u _
       rw [norm_mul,XP]
       exact mul_le_of_le_one_right (norm_nonneg _) ((χ⁻¹).norm_le_one _)
     _=∑ x∈univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x:= by rw [sum_image Units.val_injective.injOn]
     _≤∑ x∈(univF:Finset (ZMod q)).erase 0,f x :=
       sum_le_sum_of_subset_of_nonneg hu (fun _ _ _=>norm_nonneg _)
     _≤_:= hr
 have hgn:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖=sqrtR q:= by
   have hs:=Up (Qz hχ)
   rw [←hs,Real.sqrt_sq (norm_nonneg _)]
 rw [hgn] at hnorm
 have hsq:(sqrtR (q:ℝ))^2=(q:ℝ):= sq_sqrt (cast_nonneg _)
 have hpos:0<sqrtR (q:ℝ):= Real.sqrt_pos.mpr (by exact_mod_cast (show 0<q by omega))
 have he:(q:ℝ)*(harmonic q:ℝ)=sqrtR q*(sqrtR q*(harmonic q:ℝ)):= by
   calc
     _=(sqrtR (q:ℝ))^2*(harmonic q:ℝ):= by rw [hsq]
     _=_:= by ring
 rw [he] at hnorm
 exact (mul_le_mul_iff_right₀ hpos).mp hnorm
lemma UK (g:ℕ→ℂ) (w:ℕ→ℝ) (hw:Monotone w)
   (hw0:0≤w 0) {B:ℝ} (hB:0≤B) (N:ℕ)
   (hg:∀ n≤N,‖∑ i∈rangeF n,g i‖≤B) :
   ‖∑ i∈rangeF N,(w i:ℂ)*g i‖≤2*w (N-1)*B:= by
 have hwpos (n:ℕ):0≤w n:= hw0.trans (hw (zero_leN n))
 have hd (n:ℕ):0≤w (n+1)-w n:= sub_nonneg.mpr (hw (by omega))
 have he:=Finset.sum_range_by_parts w g N
 simp only [real_smul] at he
 rw [he]
 calc
   _≤‖(w (N-1):ℂ)*(∑ i∈rangeF N,g i)‖+
       ‖∑ i∈rangeF (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈rangeF (i+1),g j)‖:= norm_sub_le _ _
   _≤w (N-1)*B+(∑ i∈rangeF (N-1),(w (i+1)-w i)*B):= by
     apply add_le_add
     · rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hwpos _)]
       exact mulLeft_le (hg N le_rfl) (hwpos _)
     · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
       intro i hi
       rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hd _)]
       exact mulLeft_le (hg (i+1) (by have h:=mem_rangeF.mp hi; omega)) (hd _)
   _=w (N-1)*B+(w (N-1)-w 0)*B:= by rw [←sum_mul,Finset.sum_range_sub]
   _≤_:= by nlinarith only [hw0,hB]
lemma Jq:Monotone (fun n:ℕ=>realLog n):= by
 intro n m hnm
 by_cases hn:n=0
 · subst n
   simp only [cast_zero,Real.log_zero]
   by_cases hm:m=0
   · simp [hm]
   · exact log_nonnegR (by exact_mod_cast one_le_iff_ne_zeroN.mpr hm)
 · exact log_le_log (by exact_mod_cast pos_of_ne_zeroN hn) (by exact_mod_cast hnm)
lemma Jax {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n∈rangeF N,(realLog n:ℂ)*χ (n:ZMod q)‖≤
     2*realLog N*(sqrtR q*(harmonic q:ℝ)):= by
 have hH:0≤(harmonic q:ℝ):= by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hB:0≤ sqrtR q*(harmonic q:ℝ):= mul_nonneg (sqrt_nonneg _) hH
 have h:=UK (fun n=>χ (n:ZMod q)) (fun n:ℕ=>realLog n)
   Jq (by simp) hB N (fun n _=>by
     rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) n]
     exact W9 hq hχ n)
 exact h.trans (mulRight_le
   (mulLeft_le (Jq (sub_leN N 1)) (by norm_num)) hB)
lemma Jaa {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
   ‖∑ d∈IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q))‖≤
     (∑ d∈IccF 1 D,‖a d‖)*
       (2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
 calc
   _≤∑ d∈IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q))‖:= norm_sum_le _ _
   _≤∑ d∈IccF 1 D,‖a d‖*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
     apply sum_le_sum
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
     · exact (Jax hq hχ _).trans
         (mulRight_le
           (mulLeft_le (Jq (add_le_add_rightN (div_le_selfN X d) 1)) (by norm_num))
           (mul_nonneg (sqrt_nonneg _) (by exact_mod_cast (harmonic_pos (by omega:q≠0)).le)))
     · exact norm_nonneg _
     · exact norm_nonneg _
   _=_:= by rw [sum_mul]
lemma Jbx {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
   ‖∑ d∈IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),χ (n:ZMod q))‖≤
     (∑ d∈IccF 1 D,‖a d‖)*(sqrtR q*(harmonic q:ℝ)):= by
 calc
   _≤∑ d∈IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),χ (n:ZMod q))‖:= norm_sum_le _ _
   _≤∑ d∈IccF 1 D,‖a d‖*(sqrtR q*(harmonic q:ℝ)):= by
     apply sum_le_sum
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
     · rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) (X/d+1)]
       exact W9 hq hχ (X/d+1)
     · exact norm_nonneg _
     · exact norm_nonneg _
   _=_:= by rw [sum_mul]
def Js {N:ℕ} (a:Fin N→ℂ):ℝ :=
 sqrtR (∑ n:Fin N,‖a n‖^2)
lemma J7 {N:ℕ} (a:Fin N→ℂ):0 ≤ Js a:= sqrt_nonneg _
lemma Ws {N:ℕ} (a:Fin N→ℂ) :
   Js a^2=∑ n:Fin N,‖a n‖^2:= sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))
open scoped Classical in
def Jz {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ):Fin N→ℂ :=
 fun n=>if p n then a n else 0
open scoped Classical in
lemma Yq {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ) :
   Js (Jz p a) ≤ Js a:= by
 apply sqrt_le_sqrt
 apply sum_le_sum
 intro n _
 dsimp [Jz]
 split <;> simp
open scoped Classical in
lemma WO {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ) :
   Js (Jz p a)^2+Js (Jz (fun n=>¬p n) a)^2=
     Js a^2:= by
 rw [Ws,Ws,Ws,←sum_add_distrib]
 apply sum_congr rfl
 intro n _
 by_cases h:p n <;> simp [Jz,h]
lemma JbQ {M N:ℕ} (p:Fin M→Prop) (r:Fin N→Prop)
   (a:Fin M→ℂ) (b:Fin N→ℂ) :
   Js (Jz p a)*Js (Jz r b)+
     Js (Jz (fun m=>¬p m) a)*Js (Jz (fun n=>¬r n) b) ≤
     Js a*Js b:= by
 have h:=Finset.sum_mul_sq_le_sq_mul_sq (univF:Finset Bool)
   (fun z=>if z then Js (Jz p a) else Js (Jz (fun m=>¬p m) a))
   (fun z=>if z then Js (Jz r b) else Js (Jz (fun n=>¬r n) b))
 simp at h
 rw [WO,WO,←mul_pow] at h
 exact (sq_le_sq₀ (add_nonneg (mul_nonneg (J7 _) (J7 _))
   (mul_nonneg (J7 _) (J7 _))) (mul_nonneg (J7 a) (J7 b))).mp h
def JD (Q M N:ℕ):ℝ :=
 sqrtR ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
   sqrtR ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
lemma ZP (Q M N:ℕ):0 ≤ JD Q M N:= by
 unfold JD
 positivity
lemma Vb (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   Jl Q (fun _ χ=>‖JY a χ*JY b χ‖) ≤
     JD Q M N*Js a*Js b:= by
 have h:=Wz Q M N a b
 have hH:0 ≤ (harmonic (Q^2):ℝ):= by
   by_cases hh:Q=0
   · simp [hh]
   · exact_mod_cast (harmonic_pos (pow_ne_zero 2 hh)).le
 have hM:0 ≤ (M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have hN:0 ≤ (N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have he:(JD Q M N*Js a*Js b)^2=
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):= by
   rw [mul_pow,mul_pow,Ws,Ws]
   unfold JD
   rw [mul_pow,sq_sqrt hM,sq_sqrt hN]
   ring
 rw [←he] at h
 exact (sq_le_sq₀ (Y3 _ (fun _ _=>norm_nonneg _))
   (mul_nonneg (mul_nonneg (ZP _ _ _) (J7 _))
     (J7 _))).mp h
open scoped Classical in
lemma UZ {Q:ℕ}
   {f g:(q:Fin Q)→Ja (q.val+1)→ℝ}
   (h:∀ q χ,f q χ≤g q χ):Jl Q f≤Jl Q g:= by
 apply sum_le_sum
 intro q _
 exact mulLeft_le (sum_le_sum (fun χ _=>h q χ)) (by positivity)
open scoped Classical in
lemma YU {Q:ℕ}
   (f g:(q:Fin Q)→Ja (q.val+1)→ℝ) :
   Jl Q (fun q χ=>f q χ+g q χ)=
     Jl Q f+Jl Q g:= by
 simp only [Jl,sum_add_distrib,mul_add]
def JT {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:Ja q):ℂ :=
 ∑ m:Fin M,∑ n:Fin N,if n.val<t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
open scoped Classical in
lemma Jbq {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:Ja q) (H:ℕ) :
   JT a b t χ=
     JT (Jz (fun m=>t m≤H) a) (Jz (fun n=>n.val<H) b) t χ+
     JY (Jz (fun m=>¬t m≤H) a) χ*
       JY (Jz (fun n=>n.val<H) b) χ+
     JT (Jz (fun m=>¬t m≤H) a) (Jz (fun n=>¬n.val<H) b) t χ:= by
 unfold JT JY
 rw [sum_mul]
 simp only [mul_sum,←sum_add_distrib]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hm:t m≤H <;> by_cases hn:n.val<H <;> by_cases ht:n.val<t m <;>
   simp [Jz,hm,hn,ht] <;> (try omega) ; ring
open scoped Classical in
lemma Jba {q M N L:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:Ja q) (hb:∀ n,b n≠0→n.val=L) :
   JT a b t χ=
     JY (Jz (fun m=>L<t m) a) χ*JY b χ:= by
 unfold JT JY
 rw [sum_mul]
 simp only [mul_sum]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hn:b n=0
 · simp [hn,Jz]
 · have he:=hb n hn
   by_cases ht:L<t m <;> simp [Jz,he,ht] ; ring
lemma XY (Q M N k L:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (hb:∀ n,b n≠0→L ≤ n.val ∧ n.val<L+2^k) :
   Jl Q (fun _ χ=>‖JT a b t χ‖) ≤
     ((k:ℝ)+1)*JD Q M N*Js a*Js b:= by
 induction k generalizing L a b with
 | zero =>
   have he (q:Fin Q) (χ:Ja (q.val+1)) :=
     Jba a b t χ (fun n hn=>by have h:=hb n hn; simpa using (by omega:n.val=L))
   simp only [he,cast_zero,zero_add,one_mul]
   exact (Vb Q M N _ _).trans
     (mulRight_le
       (mulLeft_le (Yq _ _) (ZP _ _ _))
       (J7 _))
 | succ k ih =>
   let H:=L+2^k
   let p:Fin M→Prop:= fun m=>t m ≤ H
   let r:Fin N→Prop:= fun n=>n.val<H
   let a₀:=Jz p a
   let a₁:=Jz (fun m=>¬p m) a
   let b₀:=Jz r b
   let b₁:=Jz (fun n=>¬r n) b
   have hb₀:∀ n,b₀ n≠0→L ≤ n.val ∧ n.val<L+2^k:= by
     intro n hn
     have hn':b n≠0 ∧ n.val<H:= by
       dsimp [b₀,Jz,r] at hn
       split_ifs at hn with h;exacts [⟨hn,h⟩,absurd rfl hn]
     exact ⟨(hb n hn'.1).1,hn'.2⟩
   have hb₁:∀ n,b₁ n≠0→H ≤ n.val ∧ n.val<H+2^k:= by
     intro n hn
     have hn':b n≠0 ∧ ¬n.val<H:= by
       dsimp [b₁,Jz,r] at hn
       split_ifs at hn with h;exacts [absurd rfl hn,⟨hn,h⟩]
     have h:=hb n hn'.1
     simp only [pow_succ] at h
     dsimp [H]
     omega
   have hsplit:= UZ (Q:=Q)
     (f:=fun _ χ=>‖JT a b t χ‖)
     (g:=fun _ χ=>‖JT a₀ b₀ t χ‖+
       ‖JY a₁ χ*JY b₀ χ‖+
       ‖JT a₁ b₁ t χ‖) (fun _ χ=>by
         rw [Jbq a b t χ H]
         exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
   rw [YU,YU] at hsplit
   have h0:=ih L a₀ b₀ hb₀
   have h1:=ih H a₁ b₁ hb₁
   have hR:=Vb Q M N a₁ b₀
   have hpair:=JbQ p r a b
   have hcross:Js a₁*Js b₀ ≤ Js a*Js b :=
     mul_le_mul (Yq _ _) (Yq _ _)
       (J7 _) (J7 _)
   have hC:=ZP Q M N
   have hk:0 ≤ (k:ℝ)+1:= by positivity
   have hp:=mulLeft_le hpair (mul_nonneg hk hC)
   have hc:=mulLeft_le hcross hC
   change Js a₀*Js b₀+Js a₁*Js b₁ ≤ _ at hpair
   change ((k:ℝ)+1)*JD Q M N*
     (Js a₀*Js b₀+Js a₁*Js b₁) ≤ _ at hp
   push_cast
   linarith only [hsplit,h0,h1,hR,hp,hc]
lemma Jbp (Q M N k:ℕ) (hk:N≤2^k)
   (a:Fin M→ℂ) (b:Fin N→ℂ) (t:Fin M→ℕ) :
   Jl Q (fun _ χ=>‖JT a b t χ‖) ≤
     ((k:ℝ)+1)*JD Q M N*Js a*Js b:= by
 apply XY Q M N k 0 a b t
 intro n _
 exact ⟨zero_leN _,by simpa only [zero_add] using n.isLt.trans_le hk⟩
lemma Vk (X:ℕ) (F:ℕ→ℕ→ℂ) :
   (∑ n∈IccF 1 X,∑ p∈n.divisorsAntidiagonal,F p.1 p.2)=
     ∑ d∈IccF 1 X,∑ m∈IccF 1 (X/d),F d m:= by
 rw [Finset.sum_sigma',Finset.sum_sigma']
 apply Finset.sum_bij (fun x _ => (⟨x.2.1,x.2.2⟩:(d:ℕ)×ℕ))
 · rintro ⟨n,d,m⟩ hx
   obtain ⟨hn,hdm⟩:=mem_sigma.mp hx
   obtain ⟨hn1,hnX⟩:=memIccF.mp hn
   obtain ⟨hdm,hn0⟩:=mem_divisorsAntidiagonal.mp hdm
   dsimp only at hn1 hnX hdm hn0
   have hd:0 < d:= by
     by_contra hh
     have he:d=0:= by omega
     simp only [he,zero_mul] at hdm
     omega
   have hm:0 < m:= by
     by_contra hh
     have he:m=0:= by omega
     simp only [he,mul_zero] at hdm
     omega
   exact mem_sigma.mpr ⟨memIccF.mpr ⟨hd,by nlinarith only [hnX,hdm,hm]⟩,
     memIccF.mpr ⟨hm,(le_div_iff_mul_leN hd).mpr (by linarith only [hnX,hdm])⟩⟩
 · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
   have hv:(d,m)=(d',m'):=by simpa using congrArg (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
   have hd:d=d':=congrArg Prod.fst hv
   have hm:m=m':=congrArg Prod.snd hv
   have hn: d*m = n:= (mem_divisorsAntidiagonal.mp (mem_sigma.mp hx).2).1
   have hn': d'*m' = n':= (mem_divisorsAntidiagonal.mp (mem_sigma.mp hy).2).1
   subst d'; subst m'
   have hnn:n=n':=hn.symm.trans hn'
   cases hnn; rfl
 · rintro ⟨d,m⟩ hy
   obtain ⟨hd,hm⟩:=mem_sigma.mp hy
   obtain ⟨hd1,hdX⟩:=memIccF.mp hd
   obtain ⟨hm1,hmX⟩:=memIccF.mp hm
   refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
   exact mem_sigma.mpr ⟨memIccF.mpr ⟨by nlinarith only [hd1,hm1],
     by have h: m*d ≤ X:=(le_div_iff_mul_leN hd1).mp hmX; linarith only [h]⟩,
     mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩⟩
 · intro x _; rfl
def Jf {q:ℕ} (X:ℕ) (f:ArithmeticFunction ℝ)
   (χ:Ja q):ℂ :=
 ∑ n∈IccF 1 X,(f n:ℂ)*χ (n:ZMod q)
lemma ZT {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f*g) χ=
     ∑ d∈IccF 1 X,(f d:ℂ)*χ (d:ZMod q)*
       (∑ m∈IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q)):= by
 unfold Jf
 calc
   _=∑ n∈IccF 1 X,∑ p∈n.divisorsAntidiagonal,
       (f p.1:ℂ)*χ (p.1:ZMod q)*((g p.2:ℂ)*χ (p.2:ZMod q)):= by
     apply sum_congr rfl
     intro n _
     rw [mul_apply]
     push_cast
     rw [sum_mul]
     apply sum_congr rfl
     intro p hp
     have he: p.1*p.2=n:= (mem_divisorsAntidiagonal.mp hp).1
     rw [←he,cast_mul,map_mul]
     ring
   _=_:= by
     rw [Vk X (fun d m=>(f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
     simp only [mul_sum,mul_assoc]
@[simp] lemma JbE {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f+g) χ=Jf X f χ+Jf X g χ:= by
 simp [Jf,ArithmeticFunction.add_apply,add_mul,sum_add_distrib]
@[simp] lemma JbD {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f-g) χ=Jf X f χ-Jf X g χ:= by
 unfold Jf
 rw [←sum_sub_distrib]
 apply sum_congr rfl
 intro n _
 change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
 push_cast
 ring
lemma Xw {q:ℕ} (X U V:ℕ) (χ:Ja q) :
   Jf X mangoldt χ=
     Jf X (Jc U mangoldt) χ+
     Jf X (Jc V moebius*ArithmeticFunction.log) χ-
     Jf X (Jc V moebius*
       Jc U mangoldt*arithZeta) χ+
     Jf X ((moebius-Jc V moebius)*
       Jg U) χ:= by
 have h:=congrArg (fun f=>Jf X f χ) (Jbo U V)
 simpa only [JbE,JbD,Jg,mul_assoc] using h
lemma W8 {N:ℕ} (a:Fin N→ℂ) {A:ℝ}
   (hA:0 ≤ A) (ha:∀ n,‖a n‖ ≤ A):Js a ≤ sqrtR N*A:= by
 have hh:Js a^2 ≤ (N:ℝ)*A^2:= by
   rw [Ws]
   calc
     _ ≤ ∑ _n:Fin N,A^2:= sum_le_sum (fun n _=>pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
     _ = _:= by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 have hs:(sqrtR (N:ℝ))^2=(N:ℝ):= sq_sqrt (cast_nonneg _)
 apply (sq_le_sq₀ (J7 _) (mul_nonneg (sqrt_nonneg _) hA)).mp
 simpa only [mul_pow,hs] using hh
def Ze (V M:ℕ):Fin M→ℂ :=
 fun m=>if V < m.val then (moebius m.val:ℂ) else 0
def Zi (U N:ℕ):Fin N→ℂ :=
 fun n=>(Jg U n.val:ℂ)
lemma QU (V M:ℕ) (m:Fin M) :
   ‖Ze V M m‖ ≤ 1:= by
 unfold Ze
 split_ifs
 · rw [Complex.norm_intCast]
   exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m.val))
 · simp
lemma QT (V M:ℕ) :
   Js (Ze V M) ≤ sqrtR M:= by
 simpa only [mul_one] using W8 (Ze V M)
   zero_le_one (QU V M)
lemma Qo (U N:ℕ) (n:Fin N) :
   ‖Zi U N n‖≤realLog N:= by
 rw [Zi,norm_real,norm_eq_absR,
   abs_of_nonneg (Qa _ _)]
 exact (Qb _ _).trans (Jq n.isLt.le)
lemma Qn (U N:ℕ) :
   Js (Zi U N) ≤ sqrtR N*realLog N:= by
 apply W8 _ _ (Qo U N)
 simpa using Jq (zero_leN N)
lemma U8 (Q X U V M N k:ℕ) (hk:N ≤ 2^k)
   (p:Fin M→Prop) (r:Fin N→Prop) :
   Jl Q (fun _ χ=>‖JT
     (Jz p (Ze V M))
     (Jz r (Zi U N)) (fun m=>X/m.val+1) χ‖) ≤
     ((k:ℝ)+1)*JD Q M N*sqrtR M*(sqrtR N*realLog N):= by
 have h:=Jbp Q M N k hk
   (Jz p (Ze V M))
   (Jz r (Zi U N)) (fun m=>X/m.val+1)
 apply h.trans
 have hC:0 ≤ ((k:ℝ)+1)*JD Q M N :=
   mul_nonneg (by positivity) (ZP _ _ _)
 apply mul_le_mul
 · exact mulLeft_le
     ((Yq _ _).trans (QT _ _)) hC
 · exact (Yq _ _).trans (Qn _ _)
 · exact J7 _
 · exact mul_nonneg hC (sqrt_nonneg _)
lemma Zq {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) (hF:F 0=0) (N:ℕ) :
   (∑ n∈IccF 1 N,F n)=∑ n∈rangeF (N+1),F n:= by
 apply sum_subset
 · intro n hn
   have h:=memIccF.mp hn
   exact mem_rangeF.mpr (by omega)
 · intro n hn hn'
   have h:=mem_rangeF.mp hn
   have hh:¬(1≤n∧n≤N):=by simpa only [not_and,not_le,Finset.mem_Icc] using hn'
   have he:n=0:=by omega
   simpa [he] using hF
lemma WB {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) {N K:ℕ} (hK:K≤N) :
   (∑ n∈rangeF (N+1),if n<K+1 then F n else 0)=
     ∑ n∈rangeF (K+1),F n:= by
 rw [←sum_filter]
 congr 1
 ext n
 simp only [mem_filter,mem_rangeF]
 omega
lemma Uc {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f*g) χ=
     JT (fun m:Fin (X+1)=>(f m.val:ℂ))
       (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ:= by
 rw [ZT]
 rw [Zq (fun d=>(f d:ℂ)*χ (d:ZMod q)*
   (∑ m∈IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,cast_zero,zero_mul,Nat.div_zero,Order.lt_one_iff,Finset.Icc_eq_empty_of_lt,Finset.sum_empty,mul_zero])]
 have he:JT (fun m:Fin (X+1)=>(f m.val:ℂ))
     (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ=
     ∑ m∈rangeF (X+1),∑ n∈rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0:= by
   unfold JT
   trans ∑ m:Fin (X+1),∑ n∈rangeF (X+1),
     if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>
       if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
   · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 apply sum_congr rfl
 intro m _
 rw [Zq (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,cast_zero,zero_mul])]
 rw [←WB (fun n=>(g n:ℂ)*χ (n:ZMod q)) (div_le_selfN X m)]
 rw [mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> ring
lemma Vh {q:ℕ} (X U V:ℕ) (χ:Ja q) :
   Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ=
     JT (Ze V (X+1))
       (Zi U (X+1)) (fun m=>X/m.val+1) χ:= by
 rw [Uc]
 congr 1
 funext m
 change (((moebius m.val:ℝ)-
   (if m.val ≤ V then (moebius m.val:ℝ) else 0):ℝ):ℂ)=_
 by_cases hm:m.val ≤ V
 · simp [Ze,hm,not_lt_of_ge hm]
 · simp [Ze,hm,lt_of_not_ge hm]
def Ym (X:ℕ) (f:ArithmeticFunction ℝ):ℝ :=
 ∑ n∈IccF 1 X,|f n|
lemma Ja8 {q:ℕ} (X:ℕ)
   (f:ArithmeticFunction ℝ) (χ:Ja q) :
   ‖Jf X f χ‖≤Ym X f:= by
 apply (norm_sum_le _ _).trans
 apply sum_le_sum
 intro n _
 rw [norm_mul,norm_real,norm_eq_absR]
 exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
lemma WK (X D:ℕ) (f:ArithmeticFunction ℝ) {A:ℝ}
   (hA:0≤A) (hf:∀ n∈IccF 1 D,|f n|≤A) :
   Ym X (Jc D f)≤(D:ℝ)*A:= by
 have he:Ym X (Jc D f)=
     ∑ n∈(IccF 1 X).filter (fun n=>n≤D),|f n|:= by
   simp only [Ym,ZI,sum_filter]
   apply sum_congr rfl
   intro n _
   split_ifs <;> simp
 rw [he]
 have hs:(IccF 1 X).filter (fun n=>n≤D)⊆IccF 1 D:= by
   intro n hn
   obtain ⟨hn,hnD⟩:=mem_filter.mp hn
   exact memIccF.mpr ⟨(memIccF.mp hn).1,hnD⟩
 calc
   _≤∑ _n∈(IccF 1 X).filter (fun n=>n≤D),A :=
     sum_le_sum (fun n hn=>hf n (hs hn))
   _=(((IccF 1 X).filter (fun n=>n≤D)).card:ℝ)*A:= by simp
   _≤(D:ℝ)*A:= by
     apply mulRight_le _ hA
     exact_mod_cast (by simpa only [Nat.card_Icc,add_tsub_cancel_right] using card_le_cardF hs)
lemma WL {q:ℕ} (hq:1<q)
   {χ:Ja q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖Jf X (f*ArithmeticFunction.log) χ‖ ≤
     Ym X f*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
 rw [ZT]
 have he (d:ℕ):(∑ n∈IccF 1 (X/d),
     (ArithmeticFunction.log n:ℂ)*χ (n:ZMod q))=
     ∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q):= by
   exact Zq _ (by simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,cast_zero,zero_mul]) _
 simp only [he]
 have h:=Jaa hq hχ X X (fun d=>(f d:ℂ))
 simpa only [Ym,norm_real,norm_eq_absR] using h
lemma WA {q:ℕ} (hq:1<q)
   {χ:Ja q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖Jf X (f*(arithZeta:ArithmeticFunction ℝ)) χ‖ ≤
     Ym X f*(sqrtR q*(harmonic q:ℝ)):= by
 rw [ZT]
 have he (d:ℕ):(∑ n∈IccF 1 (X/d),
     ((arithZeta:ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
     ∑ n∈rangeF (X/d+1),χ (n:ZMod q):= by
   trans ∑ n∈IccF 1 (X/d),χ (n:ZMod q)
   · apply sum_congr rfl
     intro n hn
     have hn0:n≠0:=by have h:=(memIccF.mp hn).1; omega
     simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn0]
   · exact Zq _ (by simpa only [cast_zero] using χ.map_zero' (by omega)) _
 simp only [he]
 have h:=Jbx hq hχ X X (fun d=>(f d:ℂ))
 simpa only [Ym,norm_real,norm_eq_absR] using h
lemma Q5 (U V n:ℕ) (f g:ArithmeticFunction ℝ)
   (hn:U*V<n):(Jc U f*Jc V g) n=0:= by
 rw [mul_apply]
 apply sum_eq_zero
 intro p hp
 have he:p.1*p.2=n:=(mem_divisorsAntidiagonal.mp hp).1
 by_cases h1:p.1≤U
 · by_cases h2:p.2≤V
   · have h:=Nat.mul_le_mul h1 h2
     omega
   · simp [ZI,h2]
 · simp [ZI,h1]
lemma Qm (U V n:ℕ) :
   |(Jc V (moebius:ArithmeticFunction ℝ)*
     Jc U mangoldt) n|≤realLog n:= by
 rw [mul_apply]
 calc
   _≤∑ p∈n.divisorsAntidiagonal,
       |Jc V (moebius:ArithmeticFunction ℝ) p.1*
         Jc U mangoldt p.2|:= abs_sum_le_sum_abs _ _
   _≤∑ p∈n.divisorsAntidiagonal,mangoldt p.2:= by
     apply sum_le_sum
     intro p _
     rw [abs_mul]
     have hm: |Jc V (moebius:ArithmeticFunction ℝ) p.1|≤1:= by
       rw [ZI]
       split_ifs
       · rw [ArithmeticFunction.intCoe_apply]
         exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))
       · simp
     have hl: |Jc U mangoldt p.2| ≤
         mangoldt p.2:= by
       rw [ZI]
       split_ifs
       · exact (abs_of_nonneg vonMangoldt_nonneg).le
       · simp
     exact (mul_le_mul hm hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
   _=_:= by
     rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>mangoldt d),
       ArithmeticFunction.vonMangoldt_sum]
lemma Qk (D:ℕ) (f:ArithmeticFunction ℝ)
   (hf:∀ n,D<n→f n=0):Jc D f=f:= by
 ext n
 by_cases hn:n≤D
 · simp [ZI,hn]
 · simp [ZI,hn,hf n (lt_of_not_ge hn)]
lemma Ja2 (X U:ℕ) :
   Ym X (Jc U mangoldt)≤(U:ℝ)*realLog U:= by
 apply WK
 · simpa using Jq (zero_leN U)
 · intro n hn
   rw [abs_of_nonneg vonMangoldt_nonneg]
   exact ArithmeticFunction.vonMangoldt_le_log.trans (Jq (memIccF.mp hn).2)
lemma Jbf (X V:ℕ) :
   Ym X (Jc V (moebius:ArithmeticFunction ℝ))≤V:= by
 have h:=WK X V (moebius:ArithmeticFunction ℝ)
   zero_le_one (fun n _=>by
     rw [ArithmeticFunction.intCoe_apply]
     exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n)))
 simpa only [mul_one] using h
lemma XX (X U V:ℕ) :
   Ym X (Jc V (moebius:ArithmeticFunction ℝ)*
     Jc U mangoldt)≤(V*U:ℕ)*realLog (V*U:ℕ):= by
 let f:=Jc V (moebius:ArithmeticFunction ℝ)*
   Jc U mangoldt
 have he:Jc (V*U) f=f :=
   Qk _ _ (fun n hn=>Q5 V U n _ _ hn)
 change Ym X f≤_
 rw [←he]
 apply WK
 · simpa only [cast_mul,CharP.cast_eq_zero,Real.log_zero] using Jq (zero_leN (V * U))
 · intro n hn
   exact (Qm U V n).trans (Jq (memIccF.mp hn).2)
lemma JaZ {q:ℕ} (hq:1 < q)
   {χ:Ja q} (hχ:χ.IsPrimitive) (X U V:ℕ) :
   ‖Jf X mangoldt χ‖ ≤
     (U:ℝ)*realLog U+
     (V:ℝ)*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)))+
     ((V*U:ℕ)*realLog (V*U:ℕ))*(sqrtR q*(harmonic q:ℝ))+
     ‖JT (Ze V (X+1))
       (Zi U (X+1)) (fun m=>X/m.val+1) χ‖:= by
 have hH:0 ≤ (harmonic q:ℝ):= by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hK:0 ≤ sqrtR q*(harmonic q:ℝ):= mul_nonneg (sqrt_nonneg _) hH
 have hL:0 ≤ (2:ℝ)*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)) :=
   mul_nonneg (mul_nonneg (by norm_num) (log_nonnegR (by exact_mod_cast (show 1 ≤ X+1 by omega)))) hK
 have h0:= (Ja8 X (Jc U mangoldt) χ).trans
   (Ja2 X U)
 have h1:= (WL hq hχ X
   (Jc V (moebius:ArithmeticFunction ℝ))).trans
     (mulRight_le (Jbf X V) hL)
 have h2:= (WA hq hχ X
   (Jc V (moebius:ArithmeticFunction ℝ)*
     Jc U mangoldt)).trans
     (mulRight_le (XX X U V) hK)
 rw [Xw,Vh]
 apply le_trans (norm_add_le _ _)
 apply add_le_add _ le_rfl
 apply le_trans (norm_sub_le _ _)
 apply add_le_add _ h2
 exact (norm_add_le _ _).trans (add_le_add h0 h1)
def JS {q:ℕ} (X D E:ℕ)
   (a b:ℕ→ℂ) (χ:Ja q):ℂ :=
 ∑ m∈IcoF D E,a m*χ (m:ZMod q)*
   (∑ n∈rangeF (X/m+1),b n*χ (n:ZMod q))
lemma UQ {q:ℕ} (X D E:ℕ) (hD:0 < D)
   (a b:ℕ→ℂ) (χ:Ja q) :
   JS X D E a b χ=
     JT (Jz (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
       (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ:= by
 classical
 have hf:(rangeF E).filter (fun m=>D ≤ m)=IcoF D E:= by
   ext m
   simp only [mem_filter,mem_rangeF,mem_IcoF]
   omega
 have he:JT
     (Jz (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
     (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ=
     ∑ m∈rangeF E,∑ n∈rangeF (X/D+1),
       if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0:= by
   unfold JT Jz
   trans ∑ m:Fin E,∑ n∈rangeF (X/D+1),
     if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     by_cases hm:D ≤ m.val <;>
       simpa only [hm,ite_true,ite_false] using
         (Fin.sum_univ_eq_sum_range (fun n:ℕ=>
           if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
   · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈rangeF (X/D+1),
       if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 unfold JS
 rw [←hf,sum_filter]
 apply sum_congr rfl
 intro m _
 by_cases hm:D ≤ m
 · simp only [hm,ite_true]
   rw [←WB (fun n=>b n*χ (n:ZMod q)) (Nat.div_le_div_left hm hD)]
   rw [mul_sum]
   apply sum_congr rfl
   intro n _
   split_ifs <;> ring
 · simp [hm]
lemma Jar {A:Type*} [AddCommMonoid A] (F:ℕ→A) (k:ℕ) :
   (∑ m∈IcoF 1 (2^k),F m)=
     ∑ j∈rangeF k,∑ m∈IcoF (2^j) (2^(j+1)),F m:= by
 induction k with
 | zero=>simp
 | succ k ih =>
   rw [sum_range_succ,←ih,Finset.sum_Ico_consecutive]
   · exact one_le_pow₀ (by omega)
   · exact pow_le_pow_right₀ (by omega) (le_succN k)
open scoped Classical in
lemma Uh (Q X U V D E k:ℕ) (hD:0 < D)
   (hk:X/D+1 ≤ 2^k) :
   Jl Q (fun _ χ=>‖JS X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Jg U n:ℂ)) χ‖) ≤
     ((k:ℝ)+1)*JD Q E (X/D+1)*sqrtR E*
       (sqrtR ((X/D+1:ℕ):ℝ)*realLog ((X/D+1:ℕ):ℝ)):= by
 have h:=U8 Q X U V E (X/D+1) k hk
   (fun m=>D ≤ m.val) (fun _=>True)
 have hr:Jz (fun _:Fin (X/D+1)=>True)
     (Zi U (X/D+1))=Zi U (X/D+1):= by
   funext n
   simp [Jz]
 rw [hr] at h
 have he:(fun (_q:Fin Q) (χ:Ja (_q.val+1))=>‖JS X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Jg U n:ℂ)) χ‖)=
     (fun (_q:Fin Q) (χ:Ja (_q.val+1))=>‖JT
       (Jz (fun m:Fin E=>D ≤ m.val) (Ze V E))
       (Zi U (X/D+1)) (fun m=>X/m.val+1) χ‖):= by
   funext q χ
   rw [UQ X D E hD]
   rfl
 rw [he]
 exact h
lemma XQ {q:ℕ} (X E:ℕ) (hE:X+1 ≤ E)
   (a b:ℕ→ℂ) (hb:b 0=0) (χ:Ja q) :
   JS X 1 (X+1) a b χ=JS X 1 E a b χ:= by
 unfold JS
 apply sum_subset
 · intro m hm
   exact mem_IcoF.mpr ⟨(mem_IcoF.mp hm).1,
     ((mem_IcoF.mp hm).2).trans_le hE⟩
 · intro m hm hm'
   have hx:X < m:= by
     have h:=mem_IcoF.mp hm
     have hh:¬(1 ≤ m ∧ m < X+1):= by simpa only [mem_IcoF] using hm'
     omega
   simp only [Nat.div_eq_of_lt hx,zero_add,Finset.range_one,Finset.sum_singleton,hb,cast_zero,zero_mul,mul_zero]
lemma Vg {q:ℕ} (X k:ℕ)
   (hk:X+1≤2^k) (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f*g) χ=
     ∑ j∈rangeF k,JS X (2^j) (2^(j+1))
       (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:= by
 rw [ZT]
 have he:(∑ m∈IccF 1 X,(f m:ℂ)*χ (m:ZMod q)*
     ∑ n∈IccF 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
     JS X 1 (X+1) (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:= by
   unfold JS
   rw [show IcoF 1 (X+1)=IccF 1 X by ext m; simp only [Finset.mem_Ico,Order.lt_add_one_iff,Finset.mem_Icc]]
   apply sum_congr rfl
   intro m _
   rw [Zq (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,cast_zero,zero_mul])]
 rw [he,XQ X (2^k) hk _ _ (by simp)]
 exact Jar _ k
lemma Xv {q:ℕ} (X U V k:ℕ) (hk:X+1 ≤ 2^k)
   (χ:Ja q) :
   Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ=
     ∑ j∈rangeF k,JS X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(Jg U n:ℂ)) χ:= by
 rw [Vg X k hk]
 have hf:(fun m=>(((moebius-
       Jc V moebius):ArithmeticFunction ℝ) m:ℂ))=
     (fun m=>if V < m then (moebius m:ℂ) else 0):= by
   funext m
   change (((moebius m:ℝ)-
     (if m ≤ V then (moebius m:ℝ) else 0):ℝ):ℂ)=_
   by_cases hm:m ≤ V
   · simp [hm,not_lt_of_ge hm]
   · simp [hm,lt_of_not_ge hm]
 rw [hf]
open scoped Classical in
lemma Jby {ι:Type*} (Q:ℕ) (s:Finset ι)
   (f:ι→(q:Fin Q)→Ja (q.val+1)→ℝ) :
   Jl Q (fun q χ=>∑ i∈s,f i q χ)=
     ∑ i∈s,Jl Q (f i):= by
 induction s using Finset.cons_induction with
 | empty=>simp [Jl]
 | cons a s ha ih =>
   simp only [Finset.sum_cons,YU,ih]
lemma WR {q:ℕ} (X U V D E:ℕ)
   (hE:E ≤ V+1) (χ:Ja q) :
   JS X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Jg U n:ℂ)) χ=0:= by
 apply sum_eq_zero
 intro m hm
 have h:=mem_IcoF.mp hm
 have hn:¬V < m:=by omega
 simp [hn]
lemma WN {q:ℕ} (X U V D E:ℕ)
   (hD:0 < D) (hU:X/D ≤ U) (χ:Ja q) :
   JS X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Jg U n:ℂ)) χ=0:= by
 apply sum_eq_zero
 intro m hm
 have hmD: D ≤ m:=(mem_IcoF.mp hm).1
 have hnU:X/m ≤ U:=(Nat.div_le_div_left hmD hD).trans hU
 have hz:(∑ n∈rangeF (X/m+1),(Jg U n:ℂ)*χ (n:ZMod q))=0:= by
   apply sum_eq_zero
   intro n hn
   have hnle:n ≤ U:=by have h:=mem_rangeF.mp hn; omega
   simp [VC hnle]
 rw [hz,mul_zero]
lemma VV {q:ℕ} (X U V k:ℕ) (hk:X+1≤2^k)
   (χ:Ja q) :
   Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ=
     ∑ j∈(rangeF k).filter (fun j=>V+1<2^(j+1)∧U<X/2^j),
       JS X (2^j) (2^(j+1))
         (fun m=>if V < m then (moebius m:ℂ) else 0)
         (fun n=>(Jg U n:ℂ)) χ:= by
 rw [Xv X U V k hk]
 symm
 apply sum_subset (filter_subset _ _)
 intro j hj hj'
 have hneg:¬(V+1<2^(j+1)∧U<X/2^j):= by simpa only [mem_filter,hj,true_and] using hj'
 by_cases hl:V+1<2^(j+1)
 · exact WN X U V (2^j) (2^(j+1))
     (pow_pos (by omega) _) (by omega) χ
 · exact WR X U V (2^j) (2^(j+1)) (by omega) χ
lemma UD (Q X U V k:ℕ) (hk:X+1 ≤ 2^k) :
   Jl Q (fun _ χ=>‖Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ‖) ≤
     ∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
       ((k:ℝ)+1)*JD Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*
           (sqrtR ((X/2^j+1:ℕ):ℝ)*realLog ((X/2^j+1:ℕ):ℝ)):= by
 have h:=UZ (Q:=Q)
   (f:=fun _ χ=>‖Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ‖)
   (g:=fun _ χ=>∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
     ‖JS X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(Jg U n:ℂ)) χ‖) (fun _ χ=>by
         rw [VV X U V k hk]
         exact norm_sum_le _ _)
 rw [Jby] at h
 apply h.trans
 apply sum_le_sum
 intro j _
 exact Uh Q X U V (2^j) (2^(j+1)) k
   (pow_pos (by omega) _) ((add_le_add_rightN (div_le_selfN _ _) 1).trans hk)
lemma Y5 {a b:ℝ} (ha:0≤a) (hb:0≤b) :
   sqrtR (a+b) ≤ sqrtR a+sqrtR b:= by
 apply (sq_le_sq₀ (sqrt_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
 rw [sq_sqrt (add_nonneg ha hb)]
 nlinarith only [sq_sqrt ha,sq_sqrt hb,sqrt_nonneg a,sqrt_nonneg b]
lemma QW {m n z:ℝ} (hm:0 ≤ m) (hn:0 ≤ n) (hz:0 ≤ z) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     m*n+sqrtR z*(m*sqrtR n+n*sqrtR m)+z*sqrtR m*sqrtR n:= by
 have h:=mul_le_mul (Y5 hm hz) (Y5 hn hz)
   (sqrt_nonneg _) (by positivity:0 ≤ sqrtR m+sqrtR z)
 calc
   _≤((sqrtR m+sqrtR z)*(sqrtR n+sqrtR z))*sqrtR m*sqrtR n :=
     mulRight_le (mulRight_le h (sqrt_nonneg _)) (sqrt_nonneg _)
   _=(sqrtR m)^2*(sqrtR n)^2+
       sqrtR z*((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)+
       (sqrtR z)^2*sqrtR m*sqrtR n:= by ring
   _=_:= by rw [sq_sqrt hm,sq_sqrt hn,sq_sqrt hz]
lemma YB {a b x:ℝ} (ha:0≤a) (hb:0≤b)
   (hx:0≤x) (hab:a*b≤4*x) :
   sqrtR a*sqrtR b≤2*sqrtR x:= by
 apply (sq_le_sq₀ (by positivity) (by positivity)).mp
 rw [mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt hx]
 norm_num
 exact hab
lemma Vl {m n x t z:ℝ}
   (hm:0 ≤ m) (hn:0 ≤ n) (hx:0 ≤ x) (ht:0 < t) (hz:0 ≤ z)
   (hmn:m*n≤4*x) (hmt:m*t≤4*x) (hnt:n*t≤4*x) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     4*x+sqrtR z*(8*x/sqrtR t)+z*(2*sqrtR x):= by
 have hmn':= YB hm hn hx hmn
 have hmt':= YB hm ht.le hx hmt
 have hnt':= YB hn ht.le hx hnt
 have hcross:(m*sqrtR n+n*sqrtR m)*sqrtR t≤8*x:= by
   calc
     _=(sqrtR m*sqrtR n)*
         (sqrtR m*sqrtR t+sqrtR n*sqrtR t):= by
       calc
         _=((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)*sqrtR t:= by rw [sq_sqrt hm,sq_sqrt hn]
         _=_:= by ring
     _≤(2*sqrtR x)*(4*sqrtR x) :=
       mul_le_mul hmn' (by linarith only [hmt',hnt']) (by positivity) (by positivity)
     _=_:= by linarith only [sq_sqrt hx]
 have hc:m*sqrtR n+n*sqrtR m≤8*x/sqrtR t :=
   (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr hcross
 apply (QW hm hn hz).trans
 simpa only [mul_assoc] using
   (add_le_add (add_le_add hmn (mulLeft_le hc (sqrt_nonneg _)))
     (mulLeft_le hmn' hz))
lemma U9 (X T j:ℕ)
   (hleft:T+1<2^(j+1)) (hright:T<X/2^j) :
   (2^(j+1))*(X/2^j+1)≤4*X ∧
   (2^(j+1))*(T+1)≤4*X∧(X/2^j+1)*(T+1)≤4*X:= by
 have hD:0<2^j:= pow_pos (by omega) _
 have hprod:(T+1)*2^j≤X:= (le_div_iff_mul_leN hD).mp (by omega)
 have hX:2^j≤X:= by nlinarith only [hprod]
 have hdiv:= Nat.div_mul_le_self X (2^j)
 have hpow:2^(j+1)=2*2^j:= by rw [pow_succ]; omega
 have harea:(2^(j+1))*(X/2^j+1)≤4*X:= by rw [hpow]; linarith only [hX,hdiv]
 refine ⟨harea,?_,?_⟩
 · rw [hpow]
   linarith only [hprod]
 · exact (Nat.mul_le_mul_left (X/2^j+1) hleft.le).trans (by simpa only [Nat.mul_comm] using harea)
def J1 (Q X T:ℕ):ℝ :=
 let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
 4*(X:ℝ)+sqrtR z*(8*(X:ℝ)/sqrtR (T+1:ℕ))+z*(2*sqrtR X)
lemma Yf (n:ℕ):0≤(harmonic n:ℝ):= by
 by_cases hn:n=0
 · simp [hn]
 · exact_mod_cast (harmonic_pos hn).le
lemma YK (Q X T:ℕ):0≤J1 Q X T:= by
 have hh:=Yf (Q^2)
 unfold J1
 positivity
lemma VB (Q X T j:ℕ)
   (hleft:T+1 < 2^(j+1)) (hright:T < X/2^j) :
   JD Q (2^(j+1)) (X/2^j+1)*
     sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ) ≤
       J1 Q X T:= by
 obtain ⟨hmn,hmt,hnt⟩:=U9 X T j hleft hright
 apply Vl (cast_nonneg _) (cast_nonneg _)
   (cast_nonneg _) (by positivity) (mul_nonneg (sq_nonneg _) (Yf _))
 · exact_mod_cast hmn
 · exact_mod_cast hmt
 · exact_mod_cast hnt
lemma WQ (Q X T k:ℕ) (hk:X+1≤2^k) :
   Jl Q (fun _ χ=>‖Jf X
     ((moebius-Jc T moebius)*
       Jg T) χ‖) ≤
     (k:ℝ)*((k:ℝ)+1)*J1 Q X T*realLog (X+1:ℕ):= by
 apply (UD Q X T T k hk).trans
 let K:=((k:ℝ)+1)*J1 Q X T*realLog (X+1:ℕ)
 have hK:0≤K:= mul_nonneg
   (mul_nonneg (by positivity) (YK _ _ _))
     (log_nonnegR (by exact_mod_cast (show 1≤X+1 by omega)))
 apply le_trans (b:=∑ _j∈(rangeF k).filter (fun j=>T+1<2^(j+1)∧T<X/2^j),K)
 · apply sum_le_sum
   intro j hj
   obtain ⟨hl,hr⟩:= (mem_filter.mp hj).2
   have hb:=VB Q X T j hl hr
   have hlog:realLog ((X/2^j+1:ℕ):ℝ)≤realLog (X+1:ℕ) :=
     Jq (add_le_add_rightN (div_le_selfN _ _) 1)
   have hlog0:0≤realLog ((X/2^j+1:ℕ):ℝ) :=
     log_nonnegR (by exact_mod_cast (show 1≤X/2^j+1 by omega))
   calc
     _=((k:ℝ)+1)*(JD Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ))*
           realLog ((X/2^j+1:ℕ):ℝ):= by ring
     _≤K:= mul_le_mul (mulLeft_le hb (by positivity)) hlog hlog0
       (mul_nonneg (by positivity) (YK _ _ _))
 · rw [sum_const,nsmul_eq_mul]
   have hc:(((rangeF k).filter (fun j=>T+1<2^(j+1)∧T<X/2^j)).card:ℝ)≤k:= by
     exact_mod_cast (Finset.card_filter_le (rangeF k) _).trans_eq (card_range k)
   exact (mulRight_le hc hK).trans_eq (by dsimp [K]; ring)
open scoped Classical in
lemma Xk {Q:ℕ}
   {f g:(q:Fin Q)→Ja (q.val+1)→ℝ}
   (h:∀ q χ,χ.IsPrimitive→f q χ≤g q χ) :
   Jl Q f≤Jl Q g:= by
 apply sum_le_sum
 intro q _
 apply mulLeft_le _ (by positivity)
 apply sum_le_sum
 intro χ hχ
 exact h q χ (mem_filter.mp hχ).2
open scoped Classical in
lemma XM (Q:ℕ) {A:ℝ} (hA:0≤A) :
   Jl Q (fun _ _=>A)≤(Q:ℝ)^2*A:= by
 classical
 calc
   _≤∑ _q:Fin Q,(Q:ℝ)*A:= by
     apply sum_le_sum
     intro q _
     let d:=q.val+1
     have hd:0<d:=by dsimp [d]; omega
     let:NeZero d:=⟨by omega⟩
     have hphi:0<(d.totient:ℝ):=by exact_mod_cast totient_pos.mpr hd
     have hcard:Fintype.card (Ja d)=d.totient:= by
       simpa only [Nat.card_eq_fintype_card] using
         DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
     have hnum:(((univF:Finset (Ja d)).filter
         DirichletCharacter.IsPrimitive).card:ℝ)≤d.totient:= by
       exact_mod_cast (Finset.card_filter_le (univF:Finset (Ja d)) _).trans_eq
         (by rw [card_univ,hcard])
     change (d:ℝ)/d.totient*(∑ _χ∈(univF:Finset (Ja d)).filter
       DirichletCharacter.IsPrimitive,A)≤_
     rw [sum_const,nsmul_eq_mul]
     calc
       _≤(d:ℝ)/d.totient*((d.totient:ℝ)*A) :=
         mulLeft_le (mulRight_le hnum hA) (by positivity)
       _=(d:ℝ)*A:= by field_simp
       _≤(Q:ℝ)*A:= mulRight_le (by exact_mod_cast (show d≤Q by dsimp [d]; omega)) hA
   _=_:= by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
def Jn (Q X T:ℕ):ℝ :=
 let K:=sqrtR Q*(1+realLog Q)
 (T:ℝ)*realLog T+(T:ℝ)*(2*realLog (X+1:ℕ)*K)+
   ((T*T:ℕ)*realLog (T*T:ℕ))*K
lemma JP (n:ℕ):0≤realLog (n:ℝ):= by simpa using Jq (zero_leN n)
lemma ZB (Q X T:ℕ):0≤Jn Q X T:= by
 have hQ:=JP Q
 have hT:=JP T
 have hX:=JP (X+1)
 have hTT:=JP (T*T)
 unfold Jn
 positivity
lemma XN {q Q:ℕ} (hqQ:q≤Q) :
   sqrtR q*(harmonic q:ℝ) ≤ sqrtR Q*(1+realLog Q):= by
 apply mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hqQ))
   ((harmonic_le_one_add_log q).trans (add_le_add le_rfl (Jq hqQ)))
   (Yf _) (sqrt_nonneg _)
lemma UI {q Q:ℕ} (hq:1 < q) (hqQ:q ≤ Q)
   {χ:Ja q} (hχ:χ.IsPrimitive) (X T:ℕ) :
   ‖Jf X mangoldt χ‖ ≤
     Jn Q X T+
     ‖Jf X
       ((moebius-Jc T moebius)*
         Jg T) χ‖:= by
 rw [Vh]
 apply (JaZ hq hχ X T T).trans
 apply add_le_add_left
 unfold Jn
 apply add_le_add
 · apply add_le_add_right
   exact mulLeft_le (mulLeft_le (XN hqQ)
     (mul_nonneg (by norm_num) (JP _))) (cast_nonneg _)
 · exact mulLeft_le (XN hqQ)
     (mul_nonneg (cast_nonneg _) (JP _))
lemma QH (Q X T k:ℕ) (hk:X+1≤2^k) :
   Jl Q (fun q χ=>if 1<q.val+1 then
     ‖Jf X mangoldt χ‖ else 0) ≤
     (Q:ℝ)^2*Jn Q X T+
       (k:ℝ)*((k:ℝ)+1)*J1 Q X T*realLog (X+1:ℕ):= by
 have h:=Xk (Q:=Q)
   (f:=fun q χ=>if 1<q.val+1 then ‖Jf X mangoldt χ‖ else 0)
   (g:=fun _ χ=>Jn Q X T+
     ‖Jf X
       ((moebius-Jc T moebius)*
         Jg T) χ‖) (fun q χ hχ=>by
     by_cases hq:1<q.val+1
     · rw [if_pos hq]
       exact UI hq (by omega) hχ X T
     · rw [if_neg hq]
       exact add_nonneg (ZB _ _ _) (norm_nonneg _))
 rw [YU] at h
 exact h.trans (add_le_add (XM _ (ZB _ _ _))
   (WQ Q X T k hk))
lemma Jch {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive):χ≠1:= by
 let:NeZero q:=⟨by omega⟩
 intro he
 have hc:=hχ
 rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hc
 omega
lemma Jaw {q:ℕ} (X:ℕ) (χ:Ja q) :
   Zf (X:ℝ) χ=Jf X mangoldt χ:= by
 have he:IocF 0 X=IccF 1 X:= by ext n; simp; omega
 simp only [Zf,Jf,floor_natCast,he,mul_comm]
open scoped Classical in
lemma VJ (X:ℕ) {q:ℕ} (hq:1<q) :
   Jx (X:ℝ) q=
     ∑ χ∈(univF:Finset (Ja q)).filter DirichletCharacter.IsPrimitive,
       ‖Jf X mangoldt χ‖:= by
 apply sum_congr rfl
 intro χ hχ
 rw [Jh,if_neg (Jch hq (mem_filter.mp hχ).2),
   sub_zero,Jaw]
lemma Xb {A:Type*} [AddCommMonoid A] (F:ℕ→A) (Q:ℕ) :
   (∑ d∈IccF 1 Q,F d)=∑ q:Fin Q,F (q.val+1):= by
 classical
 apply Finset.sum_bij (fun d hd=>(⟨d-1,by have h:=memIccF.mp hd; omega⟩:Fin Q))
 · intro d hd
   exact mem_univF _
 · intro a ha b hb he
   have hh:=congrArg Fin.val he
   have h1:=memIccF.mp ha
   have h2:=memIccF.mp hb
   dsimp at hh
   omega
 · intro q _
   refine ⟨q.val+1,memIccF.mpr ⟨by omega,by omega⟩,?_⟩
   apply Fin.ext
   simp
 · intro d hd
   have h:=memIccF.mp hd
   simp only [show d-1+1=d by omega]
open scoped Classical in
lemma Vz (Q X T k R:ℕ) (hR:1≤R)
   (hk:X+1≤2^k) :
   (R:ℝ)*(∑ d∈IocF R Q,Jx (X:ℝ) d/(d.totient:ℝ)) ≤
     (Q:ℝ)^2*Jn Q X T+
       (k:ℝ)*((k:ℝ)+1)*J1 Q X T*realLog (X+1:ℕ):= by
 have hf:(IccF 1 Q).filter (fun d=>R<d)=IocF R Q:= by
   ext d
   simp only [mem_filter,memIccF,memIocF]
   omega
 have he:(∑ d∈IocF R Q,Jx (X:ℝ) d/(d.totient:ℝ))=
     ∑ q:Fin Q,if R<q.val+1 then Jx (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0:= by
   rw [←hf,sum_filter,Xb]
 rw [he,mul_sum]
 apply le_trans (b:=Jl Q (fun q χ=>if 1<q.val+1 then
   ‖Jf X mangoldt χ‖ else 0))
 · apply sum_le_sum
   intro q _
   by_cases hq:R<q.val+1
   · have hq1:1<q.val+1:=by omega
     simp only [if_pos hq,if_pos hq1]
     rw [←VJ X hq1]
     have hrq:(R:ℝ)≤q.val+1:=by exact_mod_cast hq.le
     calc
       _≤((q.val+1:ℕ):ℝ)*(Jx (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)) :=
         mulRight_le (by exact_mod_cast hq.le)
           (div_nonneg (Vp _ _) (cast_nonneg _))
       _=_:= by ring
   · simp only [if_neg hq,mul_zero]
     apply mul_nonneg (by positivity)
     apply sum_nonneg
     intro χ _
     split_ifs <;> positivity
 · exact QH Q X T k hk
lemma Xa {Q P:ℕ} (hQP:Q ≤ P) (X T:ℕ) :
   Jn Q X T ≤ Jn P X T:= by
 have hK:sqrtR Q*(1+realLog Q) ≤ sqrtR P*(1+realLog P) :=
   mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hQP))
     (add_le_add le_rfl (Jq hQP))
     (by have h:=JP Q; positivity) (sqrt_nonneg _)
 unfold Jn
 exact add_le_add (add_le_add le_rfl
   (mulLeft_le (mulLeft_le hK
     (mul_nonneg (by norm_num) (JP _))) (cast_nonneg _)))
   (mulLeft_le hK (mul_nonneg (cast_nonneg _) (JP _)))
def JZ (Q:ℕ):ℝ:= 1+realLog (Q^2:ℕ)
lemma WI (Q:ℕ):0<JZ Q:= by
 unfold JZ
 have h:=JP (Q^2)
 linarith only [h]
lemma Jcf {q Q:ℕ} (hqQ:q≤Q) :
   (harmonic (q^2):ℝ)≤JZ Q:= by
 exact (harmonic_le_one_add_log _).trans
   (add_le_add le_rfl (Jq (Nat.pow_le_pow_left hqQ 2)))
def Jw (Q X T R k:ℕ):ℝ :=
 2*(Q:ℝ)*Jn Q X T+
   ((k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ))*
     (4*(X:ℝ)/(R:ℝ)+16*sqrtR (JZ Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*JZ Q*sqrtR X)
lemma Qg (Q X T R k:ℕ) :
   0≤Jw Q X T R k:= by
 have hs:=ZB Q X T
 have hh:=(WI Q).le
 have hl:=JP (X+1)
 unfold Jw
 positivity
lemma VD (Q X T D:ℕ) (hD:1≤D) (hQ:2*D≤Q) :
   J1 (2*D) X T≤(D:ℝ)*
     (4*(X:ℝ)/(D:ℝ)+16*sqrtR (JZ Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*JZ Q*sqrtR X):= by
 let H:=JZ Q
 have hH:0≤H:= (WI Q).le
 have hDr:0<(D:ℝ):= by exact_mod_cast (show 0<D by omega)
 have hQr:2*(D:ℝ)≤Q:= by exact_mod_cast hQ
 have hz:((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)≤((2*D:ℕ):ℝ)^2*H :=
   mulLeft_le (Jcf hQ) (sq_nonneg _)
 have hs:sqrtR (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)) ≤
     ((2*D:ℕ):ℝ)*sqrtR H:= by
   apply (sqrt_le_sqrt hz).trans_eq
   rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (cast_nonneg _)]
 have htail:(((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X) ≤
     (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):= by
   calc
     _=(2*(D:ℝ))*(4*(D:ℝ)*H*sqrtR X):= by push_cast; ring
     _≤(Q:ℝ)*(4*(D:ℝ)*H*sqrtR X) :=
       mulRight_le hQr (by positivity)
     _=_:= by ring
 unfold J1
 calc
   _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       ((((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X)) :=
     add_le_add (add_le_add le_rfl (mulRight_le hs (by positivity)))
       (mulRight_le hz (by positivity))
   _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):= add_le_add le_rfl htail
   _=_:= by
     change _=(D:ℝ)*(4*(X:ℝ)/(D:ℝ)+16*sqrtR H*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*H*sqrtR X)
     push_cast
     field_simp
     ring
lemma Xn (Q X T k D:ℕ) (hD:1≤D)
   (hQ:2*D≤Q) (hk:X+1≤2^k) :
   (∑ d∈IocF D (2*D),Jx (X:ℝ) d/(d.totient:ℝ)) ≤
     Jw Q X T D k:= by
 have hDr:0<(D:ℝ):= by exact_mod_cast (show 0<D by omega)
 have hdq:((2*D:ℕ):ℝ)≤Q:= by exact_mod_cast hQ
 have hsq:(((2*D:ℕ):ℝ)^2)≤((2*D:ℕ):ℝ)*(Q:ℝ):= by nlinarith only [hdq,show (0:ℝ)≤((2*D:ℕ):ℝ) from cast_nonneg _]
 have hshort:(((2*D:ℕ):ℝ)^2)*Jn (2*D) X T ≤
     (D:ℝ)*(2*(Q:ℝ)*Jn Q X T):= by
   calc
     _≤(((2*D:ℕ):ℝ)^2)*Jn Q X T :=
       mulLeft_le (Xa hQ X T) (sq_nonneg _)
     _≤(((2*D:ℕ):ℝ)*(Q:ℝ))*Jn Q X T :=
       mulRight_le hsq (ZB _ _ _)
     _=_:= by push_cast; ring
 have hbilin:=VD Q X T D hD hQ
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=JP (X+1)
   positivity
 have h:=(Vz (2*D) X T k D hD hk).trans
   (add_le_add hshort (by
     convert mulLeft_le hbilin hC using 1
     ring))
 apply (mul_le_mul_iff_right₀ hDr).mp
 convert h using 1
 unfold Jw
 ring
lemma WH (Q X T k:ℕ) {R D:ℕ}
   (hR:1≤R) (hRD:R≤D) :
   Jw Q X T D k≤Jw Q X T R k:= by
 have hdiv:4*(X:ℝ)/(D:ℝ)≤4*(X:ℝ)/(R:ℝ) :=
   divLeft_le (by positivity) (by exact_mod_cast (show 0<R by omega))
     (by exact_mod_cast hRD)
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=JP (X+1)
   positivity
 unfold Jw
 exact add_le_add le_rfl (mulLeft_le
   (add_le_add (add_le_add hdiv le_rfl) le_rfl) hC)
lemma JbP {A:Type*} [AddCommMonoid A] (F:ℕ→A) (r n:ℕ) :
   (∑ d∈IocF (2^r) (2^(r+n)),F d)=
     ∑ j∈rangeF n,∑ d∈IocF (2^(r+j)) (2^(r+j+1)),F d:= by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw [sum_range_succ,←ih]
   exact (Finset.sum_Ioc_consecutive F (show 2^r≤2^(r+n) from
     pow_le_pow_right₀ (by omega) (by omega))
     (show 2^(r+n)≤2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm
lemma Ja4 (X T k r n:ℕ) (hk:X+1≤2^k) :
   (∑ d∈IocF (2^r) (2^(r+n)),Jx (X:ℝ) d/(d.totient:ℝ)) ≤
     (n:ℝ)*Jw (2^(r+n)) X T (2^r) k:= by
 rw [JbP]
 calc
   _≤∑ _j∈rangeF n,Jw (2^(r+n)) X T (2^r) k:= by
     apply sum_le_sum
     intro j hj
     have hjn:=mem_rangeF.mp hj
     have hD:1≤2^(r+j):= one_le_pow₀ (by omega)
     have hpow:2^(r+j+1)=2*2^(r+j):= by rw [pow_succ]; omega
     rw [hpow]
     apply (Xn (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
     · exact WH _ _ _ _ (one_le_pow₀ (by omega))
         (pow_le_pow_right₀ (by omega) (by omega))
     · rw [←hpow]
       exact pow_le_pow_right₀ (by omega) (by omega)
   _=_:= by simp
lemma Wg (X T k r n:ℕ) (hk:X+1≤2^k) :
   (∑ q∈IccF 1 (2^(r+n)),(Jr (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),Jx (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*Jw (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*realLog (2^(r+n):ℕ):= by
 have hR:2^r≤2^(r+n):= pow_le_pow_right₀ (by omega) (by omega)
 have hRpos:1≤2^r:= one_le_pow₀ (by omega)
 have he:IccF 1 (2^(r+n))=IccF 1 (2^r)∪IocF (2^r) (2^(r+n)):= by
   ext d
   simp only [memIccF,mem_unionF,memIocF]
   omega
 have hd:Disjoint (IccF 1 (2^r)) (IocF (2^r) (2^(r+n))):= by
   apply disjoint_leftF.mpr
   intro d h1 h2
   have h1':=memIccF.mp h1
   have h2':=memIocF.mp h2
   omega
 have h:=V9 (X:ℝ) (2^(r+n))
 simp only [floor_natCast] at h
 apply h.trans
 rw [he,sum_union hd]
 exact add_le_add (mulRight_le
   (add_le_add le_rfl (Ja4 X T k r n hk)) (sq_nonneg _)) le_rfl
lemma Yy (X T k r n Q:ℕ)
   (hk:X+1≤2^k) (hQ:Q≤2^(r+n)) :
   (∑ q∈IccF 1 Q,(Jr (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),Jx (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*Jw (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*realLog (2^(r+n):ℕ):= by
 apply le_trans ?_ (Wg X T k r n hk)
 apply sum_le_sum_of_subset_of_nonneg
 · intro q hq
   have h:=memIccF.mp hq
   exact memIccF.mpr ⟨h.1,h.2.trans hQ⟩
 · intro q _ _
   exact NNReal.coe_nonneg _
lemma JaH (x:ℝ) (q:ℕ) :
   (Jr x q:ℝ)≤(Jr (⌊x⌋₊:ℝ) q:ℝ)+
     |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by
 have hb:0≤(Jr (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by positivity
 change (Jr x q:ℝ) ≤
   ((⟨(Jr (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · apply NNReal.coe_le_coe.mp
   change |Zd mangoldt ⌊x⌋₊ q c-x/q.totient|≤_
   calc
     _≤|Zd mangoldt ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
         |(⌊x⌋₊:ℝ)/q.totient-x/q.totient|:= abs_sub_le _ _ _
     _≤(Jr (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by
       apply add_le_add (Ja6 ⌊x⌋₊ (mem_rangeF.mp hc) hcop)
       rw [←sub_div,abs_div,abs_of_nonneg (show (0:ℝ)≤q.totient from cast_nonneg _),abs_sub_comm]
 · exact bot_le
lemma QV (x:ℝ) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(Jr x q:ℝ)) ≤
     (∑ q∈IccF 1 Q,(Jr (⌊x⌋₊:ℝ) q:ℝ))+
       |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2:= by
 apply (sum_le_sum (fun q _=>JaH x q)).trans
 rw [sum_add_distrib]
 apply add_le_add le_rfl
 calc
   _=|x-(⌊x⌋₊:ℝ)| *(∑ q∈IccF 1 Q,(1:ℝ)/(q.totient:ℝ)):= by
     rw [mul_sum]
     apply sum_congr rfl
     intro q _
     ring
   _≤_:= mulLeft_le (Qr Q) (abs_nonneg _)
lemma WS {x:ℝ} (hx:0≤x) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(Jr x q:ℝ)) ≤
     (∑ q∈IccF 1 Q,(Jr (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2:= by
 apply (QV x Q).trans
 apply add_le_add le_rfl
 have h1:0≤x-(⌊x⌋₊:ℝ):= sub_nonneg.mpr (floor_le hx)
 have h2:|x-(⌊x⌋₊:ℝ)|≤1:= by
   rw [abs_of_nonneg h1]
   have h:=lt_floor_add_one x
   linarith only [h]
 simpa only [one_mul] using mulRight_le h2 (sq_nonneg (harmonic Q:ℝ))
def Jaq:Prop :=
 ∀ A B:ℝ,0<A → 0<B → ∃ M:ℝ,0<M∧∃ x₀:ℝ,1<x₀ ∧
   ∀ x:ℝ,x₀≤x → ∀ d:ℕ,0<d → (d:ℝ)≤(realLog x)^B →
     ∀ χ:Ja d,χ.IsPrimitive →
       ‖Jh x χ‖≤M*x*(realLog x)^(-A)
open scoped Classical in
lemma Jab {x M:ℝ} (hM:0≤M) {d:ℕ} (hd:0<d)
   (h:∀ χ:Ja d,χ.IsPrimitive → ‖Jh x χ‖≤M) :
   Jx x d/(d.totient:ℝ)≤M:= by
 classical
 let:NeZero d:= ⟨by omega⟩
 have hphi:0<(d.totient:ℝ):= by exact_mod_cast totient_pos.mpr hd
 have hcard:Fintype.card (Ja d)=d.totient:= by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
 apply (div_le_iff₀ hphi).mpr
 calc
   _≤∑ _χ∈(univF:Finset (Ja d)).filter
       DirichletCharacter.IsPrimitive,M:= by
     exact sum_le_sum (fun χ hχ=>h χ (mem_filter.mp hχ).2)
   _≤∑ _χ:Ja d,M :=
     sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>hM)
   _=_:= by simp [hcard,mul_comm]
lemma JaS {x M:ℝ} (hM:0≤M) (R:ℕ)
   (h:∀ d:ℕ,0<d → d≤R → ∀ χ:Ja d,
     χ.IsPrimitive → ‖Jh x χ‖≤M) :
   (∑ d∈IccF 1 R,Jx x d/(d.totient:ℝ))≤(R:ℝ)*M:= by
 calc
   _≤∑ _d∈IccF 1 R,M:= by
     apply sum_le_sum
     intro d hd
     obtain ⟨hd0,hdR⟩:= memIccF.mp hd
     exact Jab hM (by omega) (h d (by omega) hdR)
   _=_:= by simp
def J8 (x:ℝ):ℕ:= Nat.log 2 ⌊x⌋₊+1
lemma VR:Monotone J8:= by
 intro x y hxy
 exact add_le_add_rightN (Nat.log_mono_right (floor_mono hxy)) 1
lemma Wn {x:ℝ} (hx:1≤x) :
   x<((2^(J8 x):ℕ):ℝ)∧((2^(J8 x):ℕ):ℝ)≤2*x:= by
 have hf:0<⌊x⌋₊:= Nat.floor_pos.mpr hx
 have hlo:= Nat.lt_pow_succ_log_self (by norm_num:1<2) ⌊x⌋₊
 have hup:= Nat.pow_log_le_self 2 (by omega:⌊x⌋₊≠0)
 constructor
 · apply (lt_floor_add_one x).trans_le
   exact_mod_cast hlo
 · unfold J8
   rw [pow_succ]
   push_cast
   have hh:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ)≤x :=
     (by exact_mod_cast hup:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ)≤⌊x⌋₊).trans
       (floor_le (by linarith only [hx]))
   push_cast at hh
   linarith only [hh]
lemma Ya {X:ℕ} (hX:2≤X) :
   realLog (X+1:ℕ)≤2*realLog (X:ℝ):= by
 have hx:(2:ℝ)≤X:= by exact_mod_cast hX
 calc
   _≤realLog ((X:ℝ)^2):= log_le_log (by positivity) (by push_cast; nlinarith only [hx])
   _=_:= by rw [log_powR]; ring
lemma YA {X:ℕ} (hX:2≤X) (hL:1≤realLog (X:ℝ)) :
   X+1≤2^(J8 (X+1:ℕ)) ∧
     (J8 (X+1:ℕ):ℝ)≤6*realLog (X:ℝ):= by
 constructor
 · exact_mod_cast (Wn (show (1:ℝ)≤(X+1:ℕ) by exact_mod_cast (by omega:1≤X+1))).1.le
 · rw [J8,floor_natCast]
   push_cast
   have hn:= Real.natLog_le_logb (X+1) 2
   have hl2:(1:ℝ)/2≤realLog 2:= by linarith only [Real.log_two_gt_d9]
   have hd:realLog (X+1:ℕ)/realLog 2≤4*realLog (X:ℝ):= by
     apply (div_le_iff₀ (log_posR (by norm_num:(1:ℝ)<2))).mpr
     have h:= Ya hX
     nlinarith only [hL,hl2,h]
   norm_num only [Real.logb,Nat.cast_ofNat] at hn
   linarith only [hL,hd,hn]
lemma UE {Q X T:ℕ} (hX:2≤X)
   (hL:1≤realLog (X:ℝ)) (hQX:Q≤X)
   (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ))
   (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ)) :
   Jn Q X T≤32*(X:ℝ)^(3/8:ℝ)*(realLog (X:ℝ))^2:= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1≤x:= by dsimp [x]; exact_mod_cast (by omega:1≤X)
 have hx:0<x:= lt_of_lt_of_le zero_lt_one hx1
 have hL0:0≤L:= by dsimp [L,x]; linarith only [hL]
 have htX:(T:ℝ)≤x:= hT.trans (by
   simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx1
     (by norm_num:(1/16:ℝ)≤1))
 have htL:realLog (T:ℝ)≤L:= Jq (by change (T:ℝ)≤(X:ℝ) at htX; exact_mod_cast htX)
 have hqL:realLog (Q:ℝ)≤L:= Jq hQX
 have hxxL:realLog (X+1:ℕ)≤2*L:= Ya hX
 have hqroot:sqrtR Q≤2*x^(1/4:ℝ):= by
   apply (sqrt_le_sqrt hQ).trans_eq
   rw [Real.sqrt_mul (by norm_num:(0:ℝ)≤4),sqrt_eq_rpow,
     sqrt_eq_rpow,←rpow_mul hx.le]
   norm_num
 have hK:sqrtR Q*(1+realLog Q)≤4*x^(1/4:ℝ)*L:= by
   calc
     _≤(2*x^(1/4:ℝ))*(2*L):= mul_le_mul hqroot (by dsimp [L,x] at *; linarith only [hL,hqL])
       (by have hh:=JP Q; linarith only [hh]) (by positivity)
     _=_:= by ring
 have ht2:((T*T:ℕ):ℝ)≤x^(1/8:ℝ):= by
   calc
     _=(T:ℝ)^2:= by push_cast; ring
     _≤(x^(1/16:ℝ))^2:= pow_le_pow_left₀ (cast_nonneg T) hT 2
     _=_:= by rw [←rpow_natCast,←rpow_mul hx.le]; norm_num
 have httL:realLog (T*T:ℕ)≤2*L:= by
   calc
     _=2*realLog (T:ℝ):= by rw [cast_mul,←pow_two,log_powR]; norm_num
     _≤_:= by linarith only [htL]
 have he1:x^(1/16:ℝ)≤x^(3/8:ℝ) :=
   rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have he2:x^(5/16:ℝ)≤x^(3/8:ℝ) :=
   rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have h1:(T:ℝ)*realLog T≤x^(3/8:ℝ)*L^2:= by
   calc
     _≤x^(3/8:ℝ)*L:= mul_le_mul (hT.trans he1) htL (JP _) (by positivity)
     _≤_:= mulLeft_le (by dsimp [L,x] at *; nlinarith only [hL]) (by positivity)
 have h2:(T:ℝ)*(2*realLog (X+1:ℕ)*(sqrtR Q*(1+realLog Q))) ≤
     16*x^(3/8:ℝ)*L^2:= by
   calc
     _≤x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)):= by gcongr
     _=16*x^(5/16:ℝ)*L^2:= by rw [show (5/16:ℝ)=1/16+1/4 by norm_num,rpow_add hx]; ring
     _≤_:= by gcongr
 have h3:(((T*T:ℕ):ℝ)*realLog (T*T:ℕ))*(sqrtR Q*(1+realLog Q)) ≤
     8*x^(3/8:ℝ)*L^2:= by
   calc
     _≤(x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L):= by gcongr
     _=_:= by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,rpow_add hx]; ring
 unfold Jn
 dsimp only
 change _≤32*x^(3/8:ℝ)*L^2
 linarith only [h1,h2,h3,mul_nonneg (rpow_nonneg hx.le (3/8:ℝ)) (sq_nonneg L)]
lemma QM {Q X:ℕ} (hQ:Q≤X)
   (hL:1≤realLog (X:ℝ)) :
   JZ Q≤3*realLog (X:ℝ):= by
 unfold JZ
 rw [cast_pow,log_powR]
 have h:= Jq hQ
 norm_num only [Nat.cast_ofNat]
 linarith only [h,hL]
lemma XA {Q X:ℕ} (hQ:Q≤X)
   (hL:1≤realLog (X:ℝ)) :
   sqrtR (JZ Q)≤2*realLog (X:ℝ):= by
 apply (sqrt_le_sqrt (QM hQ hL)).trans
 apply (Real.sqrt_le_left (by linarith only [hL])).mpr
 nlinarith only [hL]
lemma JbK {x L a b c:ℝ} (hx:0<x) (hL:0<L)
   (h:L^a≤x^b):x^(1-b)*L^c≤x*L^(c-a):= by
 calc
   _=(x^(1-b)*L^(c-a))*L^a:= by rw [mul_assoc,←rpow_add hL,sub_add_cancel]
   _≤(x^(1-b)*L^(c-a))*x^b :=
     mulLeft_le h (by positivity)
   _=_:= by rw [mul_right_comm,←rpow_add hx,sub_add_cancel,rpow_one]
lemma ZX {x L a b a' b' c:ℝ}
   (hx:1≤x) (hL:1≤L) (h:L^a≤x^b) (ha:a'≤a) (hb:b≤b') :
   x^(1-b')*L^c≤x*L^(c-a') :=
 JbK (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
   ((rpow_le_rpow_of_exponent_le hL ha).trans
     (h.trans (rpow_le_rpow_of_exponent_le hx hb)))
lemma YO (a:ℝ) {s:ℝ} (hs:0<s) :
   ∀ᶠ x:ℝ in atTop,(realLog x)^a≤x^s:= by
 filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num:(0:ℝ)<1),
   eventually_ge_atTop (1:ℝ)] with x h hx
 simpa only [norm_eq_absR,abs_of_nonneg (rpow_nonneg (log_nonnegR hx) _),
   abs_of_nonneg (rpow_nonneg (by linarith only [hx]:0≤x) _),one_mul] using h
lemma Qh {Q X T R k:ℕ} {A:ℝ}
   (hA:0<A) (hX:2≤X) (hL:1≤realLog (X:ℝ)) (hQX:Q≤X)
   (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (hR:(realLog (X:ℝ))^(A+10)≤(R:ℝ))
   (hk:(k:ℝ)≤6*realLog (X:ℝ))
   (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ))
   (hTroot:(X:ℝ)^(1/32:ℝ) ≤ sqrtR (T+1:ℕ))
   (hpower:(realLog (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)) :
   Jw Q X T R k ≤
     8000*(X:ℝ)*(realLog (X:ℝ))^(-A-3):= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1≤x:= by dsimp [x]; exact_mod_cast (by omega:1≤X)
 have hx:0<x:= lt_of_lt_of_le zero_lt_one hx1
 have hL1:1≤L:= hL
 have hL0:0<L:= lt_of_lt_of_le zero_lt_one hL1
 have hneg:L^(-A-10)≤1:= by
   simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1
     (show -A-10≤0 by linarith only [hA])
 have hQweak:(Q:ℝ)≤4*x^(1/2:ℝ):= by
   apply hQ.trans
   exact (mulLeft_le hneg (by positivity)).trans_eq (mul_one _)
 have hsnonneg:= ZB Q X T
 have hHnonneg:= (WI Q).le
 have hshort:= UE hX hL hQX hQweak hT
 have hshortAbs:x^(7/8:ℝ)*L^2≤x*L^(-A-3):= by
   convert ZX (c:=2) hx1 hL1 hpower
     (show A+5≤A+10 by linarith only []) (show (1/32:ℝ)≤1/8 by norm_num) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hshortTotal:2*(Q:ℝ)*Jn Q X T≤256*x*L^(-A-3):= by
   calc
     _≤2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2):= by gcongr
     _=256*(x^(7/8:ℝ)*L^2):= by rw [show (7/8:ℝ)=1/2+3/8 by norm_num,rpow_add hx]; ring
     _≤_:= by linarith only [hshortAbs]
 have hcoef:(k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ)≤84*L^3:= by
   calc
     _≤(6*L)*(7*L)*(2*L):= by
       gcongr
       · dsimp [L,x] at *; linarith only [hL,hk]
       · exact Ya hX
     _=_:= by ring
 have hRpos:0<(R:ℝ):= (rpow_pos_of_pos hL0 _).trans_le hR
 have hb1:4*x/(R:ℝ)≤4*x*L^(-A-6):= by
   calc
     _≤4*x/L^(A+10):= divLeft_le (by positivity)
       (rpow_pos_of_pos hL0 _) hR
     _=4*x*L^(-A-10):= by rw [show -A-10=-(A+10) by ring,rpow_neg hL0.le,div_eq_mul_inv]
     _≤_:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith only [])) (by positivity)
 have habs2:x^(31/32:ℝ)*L≤x*L^(-A-6):= by
   convert ZX (c:=1) hx1 hL1 hpower
     (show A+7≤A+10 by linarith only []) (le_refl (1/32:ℝ)) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hb2:16*sqrtR (JZ Q)*x/sqrtR (T+1:ℕ) ≤
     32*x*L^(-A-6):= by
   calc
     _≤16*(2*L)*x/x^(1/32:ℝ):= by
       apply div_le_div₀ (by positivity) ?_ (rpow_pos_of_pos hx _) hTroot
       gcongr
       exact XA hQX hL
     _=32*(x^(31/32:ℝ)*L):= by
       rw [show (31/32:ℝ)=1-1/32 by norm_num,Real.rpow_sub hx,rpow_one]
       ring
     _≤_:= by linarith only [habs2]
 have hb3:4*(Q:ℝ)*JZ Q*sqrtR X≤48*x*L^(-A-6):= by
   calc
     _≤4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ):= by
       rw [sqrt_eq_rpow]
       gcongr
       exact QM hQX hL
     _=48*x*L^(-A-9):= by
       rw [show -A-9=(-A-10)+1 by ring,rpow_add hL0,rpow_one]
       have hh:x^(1/2:ℝ)*x^(1/2:ℝ)=x:= by rw [←rpow_add hx]; norm_num
       calc
         _=48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L):= by ring
         _=_:= by rw [hh]
     _≤_:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith only [])) (by positivity)
 have hbracket:= add_le_add (add_le_add hb1 hb2) hb3
 have hlarge:((k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ))*
     (4*x/(R:ℝ)+16*sqrtR (JZ Q)*x/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*JZ Q*sqrtR X)≤7056*x*L^(-A-3):= by
   calc
     _≤(84*L^3)*(84*x*L^(-A-6)):= by
       apply mul_le_mul hcoef (by linarith only [hbracket]) (by positivity) (by positivity)
     _=_:= by
       rw [show -A-3=(-A-6)+3 by ring,rpow_add hL0]
       norm_num
       ring
 unfold Jw
 change _≤8000*x*L^(-A-3)
 linarith only [hshortTotal,hlarge,mul_pos hx (rpow_pos_of_pos hL0 (-A-3))]
lemma VK {A:ℝ} (hA:0<A) {X:ℕ}
   (hX:16≤X) (hL:2≤realLog (X:ℝ))
   (hpower:(realLog (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)) :
   ∃ T k r n:ℕ,
     X+1≤2^k ∧
     2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10)≤((2^(r+n):ℕ):ℝ) ∧
     2^(r+n)≤X ∧
     ((2^(r+n):ℕ):ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10) ∧
     (realLog (X:ℝ))^(A+10)≤((2^r:ℕ):ℝ) ∧
     ((2^r:ℕ):ℝ)≤2*(realLog (X:ℝ))^(A+10) ∧
     (n:ℝ)≤6*realLog (X:ℝ) ∧
     (k:ℝ)≤6*realLog (X:ℝ) ∧
     (T:ℝ)≤(X:ℝ)^(1/16:ℝ) ∧
     (X:ℝ)^(1/32:ℝ) ≤ sqrtR (T+1:ℕ):= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 let B:ℝ:= A+10
 let y:ℝ:= 2*x^(1/2:ℝ)*L^(-B)
 let T:ℕ:= ⌊x^(1/16:ℝ)⌋₊
 let k:ℕ:= J8 (X+1:ℕ)
 let r:ℕ:= J8 (L^B)
 let m:ℕ:= J8 y
 have hx16:(16:ℝ)≤x:= by dsimp [x]; exact_mod_cast hX
 have hx1:1≤x:= by linarith only [hx16]
 have hx:0<x:= by linarith only [hx1]
 have hL1:1≤L:= by dsimp [L,x]; linarith only [hL]
 have hL0:0<L:= by linarith only [hL1]
 have hB:0<B:= by dsimp [B]; linarith only [hA]
 have hLB:1≤L^B:= one_le_rpow hL1 hB.le
 have hneg:L^(-B)≤1:= by simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1 (neg_nonpos.mpr hB.le)
 have hLL:L^B*L^B≤x^(1/2:ℝ):= by
   calc
     _≤x^(1/32:ℝ)*x^(1/32:ℝ):= mul_le_mul hpower hpower (by positivity) (by positivity)
     _=x^(1/16:ℝ):= by rw [←rpow_add hx]; norm_num
     _≤_:= rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have heB:-B=-A-10:= by dsimp [B]; ring
 have hyeq:y=2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10):= by simp only [y,heB,L,x]
 have hLy:L^B≤y:= by
   have he:L^B*L^(-B)=1:= by rw [←rpow_add hL0]; simp
   calc
     _=(L^B*L^B)*L^(-B):= by rw [mul_assoc,he,mul_one]
     _≤x^(1/2:ℝ)*L^(-B):= mulRight_le hLL (by positivity)
     _≤y:= by dsimp [y]; linarith only [mul_nonneg (rpow_nonneg hx.le (1/2:ℝ)) (rpow_nonneg hL0.le (-B))]
 have hy1:1≤y:= hLB.trans hLy
 have hry:r ≤ m:= VR hLy
 have hrbounds:= Wn hLB
 have hmbounds:= Wn hy1
 have hsqrt:4*x^(1/2:ℝ)≤x:= by
   rw [←sqrt_eq_rpow]
   have hs:sqrtR x≤x/4:= by
     apply (Real.sqrt_le_left (by positivity)).mpr
     nlinarith only [hx16]
   linarith only [hs]
 have hymX:2*y≤x:= by
   calc
     _=4*x^(1/2:ℝ)*L^(-B):= by dsimp [y]; ring
     _≤4*x^(1/2:ℝ):= (mulLeft_le hneg (by positivity)).trans_eq (mul_one _)
     _≤_:= hsqrt
 have hmX:2^m≤X:= by
   have hh:((2^m:ℕ):ℝ)≤(X:ℝ):= hmbounds.2.trans hymX
   exact_mod_cast hh
 have hymk:y≤(X+1:ℕ):= by
   have hy0:0≤y:= by positivity
   have hyx:y≤x:= by linarith only [hymX,hy0]
   push_cast
   change y≤x+1
   linarith only [hyx]
 have hmk:m≤k:= VR hymk
 have hkbounds:= YA (show 2≤X by omega) (show 1≤realLog (X:ℝ) by linarith only [hL1])
 have hrnm:r+(m-r)=m:= Nat.add_sub_of_le hry
 refine ⟨T,k,r,m-r,hkbounds.1,?_,?_,?_,?_,?_,?_,hkbounds.2,?_,?_⟩
 · rw [hrnm,←hyeq]
   exact hmbounds.1.le
 · simpa only [hrnm] using hmX
 · rw [hrnm]
   calc
     _≤2*y:= hmbounds.2
     _=_:= by rw [hyeq]; ring
 · exact hrbounds.1.le
 · exact hrbounds.2
 · exact (by exact_mod_cast (sub_leN m r).trans hmk:((m-r:ℕ):ℝ)≤k).trans hkbounds.2
 · exact floor_le (rpow_nonneg hx.le _)
 · have ht:= (lt_floor_add_one (x^(1/16:ℝ))).le
   have hh:= sqrt_le_sqrt ht
   change sqrtR (x^(1/16:ℝ)) ≤ sqrtR ((T:ℝ)+1) at hh
   rw [sqrt_eq_rpow,←rpow_mul hx.le] at hh
   norm_num at hh
   simpa only [Nat.cast_add,cast_one] using hh
lemma UR {A M:ℝ} (hA:0 < A) (hM:0 ≤ M)
   {X Q:ℕ} (hX:16 ≤ X) (hL:2 ≤ realLog (X:ℝ))
   (hpower:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ))
   (hQ:(Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (hsmall:∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (X:ℝ))^(A+11) →
     ∀ χ:Ja d, χ.IsPrimitive →
       ‖Jh (X:ℝ) χ‖ ≤ M*(X:ℝ)*(realLog (X:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 Q,(Jr (X:ℝ) q:ℝ)) ≤
     (8*M+192024)*(X:ℝ)*(realLog (X:ℝ))^(-A):= by
 obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hn,hkL,hT,hTroot⟩ :=
   VK hA hX hL hpower
 let P:ℕ:= 2^(r+n)
 let R:ℕ:= 2^r
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx:0 < x:= lt_of_lt_of_le zero_lt_one hx1
 have hL1:1 ≤ L:= by dsimp [L,x]; linarith only [hL]
 have hL0:0 < L:= lt_of_lt_of_le zero_lt_one hL1
 have hQP:Q ≤ P:= by
   change Q ≤ 2^(r+n)
   exact_mod_cast hQ.trans hcover
 have hH:(harmonic P:ℝ) ≤ 2*L:= U1 hPX hL1
 have hH2:(harmonic P:ℝ)^2 ≤ 4*L^2:= by nlinarith only [hH,Yf P]
 have hsmallR:(∑ d∈IccF 1 R,Jx x d/(d.totient:ℝ)) ≤
     (R:ℝ)*(M*x*L^(-2*A-14)):= by
   apply JaS (by positivity)
   intro d hd hdR χ hχ
   apply hsmall d hd ?_ χ hχ
   calc
     (d:ℝ) ≤ R:= by exact_mod_cast hdR
     _ ≤ 2*L^(A+10):= hRhi
     _ ≤ L*L^(A+10):= mulRight_le hL (by positivity)
     _ = L^(A+11):= by rw [show A+11=1+(A+10) by ring,rpow_add hL0 1 (A+10),rpow_one]
 have hsmallTotal:(∑ d∈IccF 1 R,Jx x d/(d.totient:ℝ)) *
     (harmonic P:ℝ)^2 ≤ 8*M*x*L^(-A):= by
   calc
     _ ≤ (2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2):= by
       apply mul_le_mul (hsmallR.trans (mulRight_le hRhi (by positivity))) hH2
         (sq_nonneg _) (by positivity)
     _ = 8*M*x*L^(-A-2):= by
       conv_rhs => rw [show -A-2=(A+10)+(-2*A-14)+2 by ring,
         rpow_add hL0,rpow_add hL0,Real.rpow_two]
       ring
     _ ≤ _:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith only [])) (by positivity)
 have hhi:= Qh hA (show 2 ≤ X by omega) hL1 hPX
   hP hRlo hkL hT hTroot hpower
 have hhighTotal:((n:ℝ)*Jw P X T R k)*(harmonic P:ℝ)^2 ≤
     192000*x*L^(-A):= by
   calc
     _ ≤ ((6*L)*(8000*x*L^(-A-3)))*(4*L^2):= by
       apply mul_le_mul (mul_le_mul hn hhi (Qg _ _ _ _ _) (by positivity))
         hH2 (sq_nonneg _) (by positivity)
     _ = _:= by
       conv_rhs => rw [show -A=(-A-3)+1+2 by ring,rpow_add hL0,rpow_add hL0,
         rpow_one,Real.rpow_two]
       ring
 have hlog2:(Nat.log 2 X:ℝ) ≤ 6*L:= by
   have hmono:Nat.log 2 X ≤ J8 (X+1:ℕ):= by
     unfold J8
     rw [floor_natCast]
     exact (Nat.log_mono_right (le_succN X)).trans (le_succN _)
   exact (by exact_mod_cast hmono:(Nat.log 2 X:ℝ) ≤ (J8 (X+1:ℕ):ℝ)).trans
     (YA (show 2 ≤ X by omega) hL1).2
 have hlogP:realLog (P:ℝ) ≤ L:= Jq hPX
 have hcost:(P:ℝ)*(Nat.log 2 X:ℝ)*realLog P ≤ 24*x*L^(-A):= by
   calc
     _ ≤ (4*x^(1/2:ℝ)*L^(-A-10))*(6*L)*L:= by gcongr
     _ = 24*x^(1/2:ℝ)*L^(-A-8):= by
       rw [show -A-8=(-A-10)+1+1 by ring,rpow_add hL0,rpow_add hL0,rpow_one]
       ring
     _ ≤ _:= by
       have hsx:x^(1/2:ℝ) ≤ x:= by
         simpa only [rpow_one] using (rpow_le_rpow_of_exponent_le hx1
           (by norm_num:(1/2:ℝ) ≤ 1))
       apply mul_le_mul (mulLeft_le hsx (by norm_num:(0:ℝ) ≤ 24))
         (rpow_le_rpow_of_exponent_le hL1 (by linarith only [])) (by positivity) (by positivity)
 have hfinite:= Yy X T k r n Q hk hQP
 apply hfinite.trans
 change ((∑ d∈IccF 1 R,Jx x d/(d.totient:ℝ))+
   (n:ℝ)*Jw P X T R k)*(harmonic P:ℝ)^2+
     (P:ℝ)*(Nat.log 2 X:ℝ)*realLog P ≤ (8*M+192024)*x*L^(-A)
 rw [add_mul]
 linarith only [hsmallTotal,hhighTotal,hcost]
lemma Uv {A M x:ℝ} (hA:0 < A) (hM:0 ≤ M)
   (hx:0 ≤ x) (hX:16 ≤ ⌊x⌋₊) (hL:2 ≤ realLog (⌊x⌋₊:ℝ))
   (hpower:(realLog (⌊x⌋₊:ℝ))^(A+10) ≤ (⌊x⌋₊:ℝ)^(1/32:ℝ))
   (hsmall:∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (⌊x⌋₊:ℝ))^(A+11) →
     ∀ χ:Ja d, χ.IsPrimitive →
       ‖Jh (⌊x⌋₊:ℝ) χ‖ ≤ M*(⌊x⌋₊:ℝ)*(realLog (⌊x⌋₊:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊,(Jr x q:ℝ)) ≤
     ((8*M+192028)*(2:ℝ)^A)*x*(realLog x)^(-A):= by
 let X:ℕ:= ⌊x⌋₊
 let Q:ℕ:= ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊
 let L:ℝ:= realLog (X:ℝ)
 have hX16:(16:ℝ) ≤ X:= by
   change (16:ℝ) ≤ (⌊x⌋₊:ℝ)
   exact_mod_cast hX
 have hX1:(1:ℝ) ≤ X:= by linarith only [hX16]
 have hX0:(0:ℝ) < X:= by linarith only [hX1]
 have hfloor:(X:ℝ) ≤ x:= floor_le hx
 have hceil:x < (X:ℝ)+1:= lt_floor_add_one x
 have hL1:1 ≤ L:= by dsimp [L,X]; linarith only [hL]
 have hL0:0 < L:= by linarith only [hL1]
 have hloglo:L ≤ realLog x:= log_le_log hX0 hfloor
 have hlogx0:0 < realLog x:= hL0.trans_le hloglo
 have hloghi:realLog x ≤ 2*L :=
   calc
     _ ≤ realLog (X+1:ℕ):= log_le_log (hX0.trans_le hfloor) (by push_cast; linarith only [hceil])
     _ ≤ _:= Ya (by omega)
 have hroot:x^(1/2:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ):= by
   rw [←sqrt_eq_rpow,←sqrt_eq_rpow]
   calc
     _ ≤ sqrtR (4*(X:ℝ)):= sqrt_le_sqrt (by linarith only [hX1,hceil])
     _ = _:= by rw [Real.sqrt_mul (by norm_num:(0:ℝ) ≤ 4)]; norm_num
 have hQ:(Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*L^(-A-10):= by
   calc
     _ ≤ x^(1/2:ℝ)*(realLog x)^(-(A+10)):= floor_le (by positivity)
     _ ≤ (2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)):= mul_le_mul hroot
       (rpow_le_rpow_of_nonpos hL0 hloglo (by linarith only [hA])) (by positivity) (by positivity)
     _ = _:= by congr 1; congr 1; ring
 have hneg:L^(-A-10) ≤ 1:= by
   simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1
     (show -A-10 ≤ 0 by linarith only [hA])
 have hQX:Q ≤ X:= by
   have hrootsmall:2*(X:ℝ)^(1/2:ℝ) ≤ X:= by
     rw [←sqrt_eq_rpow]
     have hs:sqrtR (X:ℝ) ≤ (X:ℝ)/2:= by
       apply (Real.sqrt_le_left (by positivity)).mpr
       nlinarith only [hX16]
     linarith only [hs]
   have hh₁:2*(X:ℝ)^(1/2:ℝ)*L^(-A-10) ≤ 2*(X:ℝ)^(1/2:ℝ):= by
     simpa only [mul_one] using mulLeft_le hneg
       (by positivity:0 ≤ 2*(X:ℝ)^(1/2:ℝ))
   have hh:(Q:ℝ) ≤ X:= hQ.trans (hh₁.trans hrootsmall)
   exact_mod_cast hh
 have hnat:= UR hA hM hX hL hpower hQ hsmall
 have hH:(harmonic Q:ℝ) ≤ 2*L:= U1 hQX hL1
 have habs:L^2 ≤ (X:ℝ)*L^(-A):= by
   convert ZX (c:=2) hX1 hL1 hpower
     (show A+2 ≤ A+10 by linarith only []) (show (1/32:ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
 have htotal:(∑ q∈IccF 1 Q,(Jr x q:ℝ)) ≤
     (8*M+192028)*(X:ℝ)*L^(-A):= by
   have hh:= WS hx Q
   have hH2:(harmonic Q:ℝ)^2 ≤ 4*L^2:= by nlinarith only [hH,Yf Q]
   linarith only [hnat,hh,habs,hH2]
 have hlogscale:L^(-A) ≤ (2:ℝ)^A*(realLog x)^(-A):= by
   calc
     _ ≤ (realLog x/2)^(-A):= rpow_le_rpow_of_nonpos (by linarith only [hlogx0])
       (by linarith only [hloghi]) (by linarith only [hA])
     _ = _:= by
       rw [Real.div_rpow (by linarith only [hlogx0]:0 ≤ realLog x) (by norm_num:(0:ℝ) ≤ 2),
         rpow_neg (by norm_num:(0:ℝ) ≤ 2),div_inv_eq_mul]
       ring
 apply htotal.trans
 calc
   _ ≤ (8*M+192028)*x*((2:ℝ)^A*(realLog x)^(-A)):= by gcongr
   _ = _:= by ring
lemma Wy (hs:Jaq):Wr:= by
 intro A hA
 obtain ⟨M,hM,x₀,hx₀,hSW⟩:= hs (2*A+14) (A+11) (by linarith only [hA]) (by linarith only [hA])
 refine ⟨A+10,by linarith only [hA],(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
 have hf:Tendsto (fun x:ℝ=>(⌊x⌋₊:ℝ)) atTop atTop :=
   tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
 have he:∀ᶠ x:ℝ in atTop,
     (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊,(Jr x q:ℝ)) ≤
       ((8*M+192028)*(2:ℝ)^A)*x*(realLog x)^(-A):= by
   filter_upwards [eventually_ge_atTop (0:ℝ),
     tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
     (tendsto_log_atTop.comp hf).eventually_ge_atTop 2,
     hf.eventually_ge_atTop x₀,
     hf.eventually (YO (A+10) (by norm_num:(0:ℝ)<1/32))]
     with x hx hX hL hxsw hp
   apply Uv hA hM.le hx hX hL hp
   intro d hd hdL χ hχ
   convert hSW (⌊x⌋₊:ℝ) hxsw d hd hdL χ hχ using 1
   congr 1
   congr 1
   ring
 obtain ⟨z,hz⟩:= eventually_atTop.mp he
 refine ⟨max z 2,by linarith only [le_max_right z (2:ℝ)],?_⟩
 intro x hx
 exact hz x ((le_max_left z (2:ℝ)).trans hx)
open Complex
def Jd {q:ℕ} [NeZero q] (χ:Ja q):ℂ → ℂ :=
 if χ=1 then LFunctionTrivChar₁ q else χ.LFunction
def Zm {q:ℕ} [NeZero q]
   (χ:Ja q) (s:ℂ):ℂ :=
 -deriv (Jd χ) s/Jd χ s
lemma WG {q:ℕ} [NeZero q]
   (χ:Ja q):Differentiable ℂ (Jd χ):= by
 unfold Jd
 split_ifs with hχ
 · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
 · exact differentiable_LFunction hχ
lemma YV {q:ℕ} [NeZero q]
   (χ:Ja q) {s:ℂ} (hs:1 ≤ s.re) :
   Jd χ s≠0:= by
 unfold Jd
 split_ifs with hχ
 · rcases eq_or_ne s 1 with rfl | hs1
   · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
   · rw [LFunctionTrivChar₁,update_of_ne hs1]
     refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
     exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
 · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
lemma WF {q:ℕ} [NeZero q]
   (χ:Ja q) {s:ℂ} (hs:Jd χ s≠0) :
   AnalyticAt ℂ (Zm χ) s:= by
 have h:= (WG χ).analyticAt s
 exact h.deriv.neg.div h hs
lemma V5 {q:ℕ} [NeZero q]
   (χ:Ja q) {s:ℂ} (hs:1<s.re) :
   Zm χ s =
     LSeries (fun n:ℕ=>χ (n:ZMod q)*(mangoldt n:ℂ)) s -
       (if χ=1 then 1/(s-1) else 0):= by
 have hs1:s≠1:= by intro h; simp [h] at hs
 have hL:= DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
 change LSeries (fun n:ℕ=>χ (n:ZMod q)*(mangoldt n:ℂ)) s =
   -deriv (LSeries (fun n:ℕ=>χ (n:ZMod q))) s /
     LSeries (fun n:ℕ=>χ (n:ZMod q)) s at hL
 rw [hL,← DirichletCharacter.LFunction_eq_LSeries χ hs,
   ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
 by_cases hχ:χ=1
 · subst χ
   have hn:= DirichletCharacter.LFunction_ne_zero_of_one_le_re
     (1:Ja q) (.inr hs1) hs.le
   simp only [Zm,Jd,↓reduceIte]
   rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
     LFunctionTrivChar₁,update_of_ne hs1]
   change -((s-1)*deriv (charL (1:Ja q)) s +
     charL (1:Ja q) s) /
     ((s-1)*charL (1:Ja q) s)=_
   field_simp
   ring
 · simp [Zm,Jd,hχ]
def Zw (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ :=
 ∫ t in Ioi u,A t*(t:ℂ)^(-(s+1))
lemma YW {A:ℝ → ℂ} {u D:ℝ} (hu:0<u) (hD:0≤D)
   (hA:Measurable A) (hbound:∀ t,u<t → ‖A t‖≤D) {s:ℂ} (hs:0<s.re) :
   IntegrableOn (fun t=>A t*(t:ℂ)^(-(s+1))) (Ioi u):= by
 have hp:(-(s+1)).re < -1:= by simp only [neg_re,add_re,one_re]; linarith only [hs]
 have hi:= (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:= (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [norm_mul,norm_eq_absR,abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
 exact mulRight_le (hbound t ht) (norm_nonneg _)
lemma U2 {A:ℝ → ℂ} {u D:ℝ} (hu:0<u) (_hD:0≤D)
   (_hA:Measurable A) (hbound:∀ t,u<t → ‖A t‖≤D) {s:ℂ} (hs:0<s.re) :
   ‖Zw A u s‖≤D*u^(-s.re)/s.re:= by
 have hi:= (integrableOn_Ioi_rpow_of_lt (by linarith only [hs]:-s.re-1 < -1) hu).const_mul D
 calc
   _≤∫ t in Ioi u,D*t^(-s.re-1):= by
     apply norm_integral_le_of_norm_le hi
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     rw [norm_mul,norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
     simp only [neg_re,add_re,one_re,neg_add_rev]
     have he:-1+-s.re=-s.re-1:= by ring
     rw [he]
     exact mulRight_le (hbound t ht) (rpow_nonneg (hu.trans ht).le _)
   _=_:= by
     rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith only [hs]:-s.re-1 < -1) hu]
     ring_nf
lemma JaI {A:ℝ → ℂ} {u:ℝ} (hu:0≤u) (s:ℂ) :
   Zw A u s=mellin ((Ioi u).indicator A) (-s):= by
 rw [mellin]
 simp_rw [←Set.indicator_smul]
 rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u∩Ioi 0=Ioi u:= Set.inter_eq_left.mpr (fun t ht=>hu.trans_lt ht)
 rw [he]
 unfold Zw
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 simp only [smul_eq_mul]
 rw [mul_comm]
 congr 2
 ring
lemma JbB {A:ℝ → ℂ} {u D:ℝ} (hu:0<u) (hD:0≤D)
   (hA:Measurable A) (hbound:∀ t,u<t → ‖A t‖≤D) {s:ℂ} (hs:0<s.re) :
   DifferentiableAt ℂ (Zw A u) s:= by
 let B:= (Ioi u).indicator A
 have hm:Measurable B:= hA.indicator measurableSet_Ioi
 have hb:∀ t,‖B t‖≤D:= by
   intro t
   by_cases ht:u<t
   · simpa [B,ht] using hbound t ht
   · simpa [B,ht] using hD
 have hloc:LocallyIntegrableOn B (Ioi 0) :=
   ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
     (.of_forall (fun t=>(hb t).trans (le_abs_self D)))).locallyIntegrableOn _
 have htop:B =O[atTop] (fun t:ℝ=>t^(-(0:ℝ))):= by
   refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
   intro t
   simpa using hb t
 have hbot:B =O[𝓝[>] 0] (fun t:ℝ=>t^(-(-s.re-1))):= by
   refine isBigO_iff.mpr ⟨0,?_⟩
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
   simp [B,not_lt.mpr ht.le]
 have hd:= mellin_differentiableAt_of_isBigO_rpow hloc htop
   (by simpa using hs:(-s).re<0) hbot (by simp:-s.re-1<(-s).re)
 have he:Zw A u=fun z=>mellin B (-z):= funext (JaI hu.le)
 rw [he]
 exact hd.comp s differentiableAt_id.neg
open Finset
lemma Jac {f:ℕ → ℂ} {q:ℕ} (hq:0<q)
   (hp:∀ n,f (q+n)=f n) (hz:∑ n∈range q,f n=0)
   (hb:∀ n,‖f n‖≤1) (N:ℕ):‖∑ n∈range N,f n‖≤q:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N<q
   · calc
       _≤∑ n∈range N,‖f n‖:= norm_sum_le _ _
       _≤∑ _n∈range N,(1:ℝ):= sum_le_sum (fun n _=>hb n)
       _=N:= by simp
       _≤q:= by exact_mod_cast hN.le
   · have he:q+(N-q)=N:= Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma VS {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1):∑ n∈range q,χ (n:ZMod q)=0:= by
 rw [←Fin.sum_univ_eq_sum_range]
 have he:= (ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero=>exact (NeZero.ne 0 rfl).elim
 | succ q =>
   have hz:= he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
   change (∑ i:Fin (q+1),χ i)=0 at hz
   calc
     _=∑ i:Fin (q+1),χ (i:Fin (q+1)):= by
       apply sum_congr rfl
       intro i hi
       congr 1
       exact Fin.cast_val_eq_self i
     _=0:= hz
lemma Jah {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) (N:ℕ):‖∑ n∈Icc 1 N,χ (n:ZMod q)‖≤q+1:= by
 have hr:= Jac (NeZero.pos q)
   (f:= fun n=>χ (n:ZMod q)) (by intro n; simp)
   (VS hχ) (fun n=>χ.norm_le_one _) (N+1)
 have he:∑ n∈range (N+1),χ (n:ZMod q) =
     χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q):= by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
   simp only [zero_add,Finset.mem_Icc,nonpos_iff_eq_zero,one_ne_zero,zero_le,and_true,not_false_eq_true,sum_insert,cast_zero]
 rw [he] at hr
 calc
   _=‖(χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q))-χ 0‖:= by congr 1; ring
   _≤‖χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q)‖+‖χ 0‖:= norm_sub_le _ _
   _≤q+1:= add_le_add hr (χ.norm_le_one _)
def Je (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ :=
 (∑ n∈Icc 1 ⌊t⌋₊,f n)-c*t
lemma Zv (f:ℕ → ℂ) (c:ℂ) :
   Measurable (Je f c):= by
 exact ((measurable_of_countable (fun N:ℕ=>∑ n∈Icc 1 N,f n)).comp
   Nat.measurable_floor).sub (measurable_const.mul continuous_ofReal.measurable)
def JC (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ :=
 c+s*Zw (Je f c) 1 s
lemma YS {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0≤D)
   (hb:∀ t,1<t → ‖Je f c t‖≤D) {s:ℂ} (hs:0<s.re) :
   DifferentiableAt ℂ (JC f c) s:= by
 exact (differentiableAt_const c).add (differentiableAt_id.mul
   (JbB zero_lt_one hD (Zv f c) hb hs))
lemma ZY {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n,‖f n‖≤1) (hD:0≤D)
   (hb:∀ t,1<t → ‖Je f c t‖≤D) {s:ℂ} (hs:1<s.re) :
   JC f c s=LSeries f s-c/(s-1):= by
 have hO:(fun n=>∑ k∈Icc 1 n,‖f k‖) =O[atTop] (fun n=>(n:ℝ)^(1:ℝ)):= by
   refine isBigO_iff.mpr ⟨1,.of_forall (fun n=>?_)⟩
   simp only [rpow_one,one_mul,norm_eq_absR]
   rw [abs_of_nonneg (sum_nonneg (fun _ _=>norm_nonneg _))]
   calc
     _≤∑ _k∈Icc 1 n,(1:ℝ):= sum_le_sum (fun n _=>hf n)
     _≤|(n:ℝ)|:= by simp
 rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
 have hiA:= YW zero_lt_one hD (Zv f c) hb
   (zero_lt_one.trans hs)
 have hi:= integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
 have he (t:ℝ) (ht:1<t) :
     (∑ k∈Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)) =
     Je f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):= by
   have ht0:(t:ℂ)≠0:= by exact_mod_cast (zero_lt_one.trans ht).ne'
   have ht1:(t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):= by
     nth_rw 1 [←Complex.cpow_one (t:ℂ)]
     rw [←Complex.cpow_add _ _ ht0]
     congr 1
     ring
   dsimp [Je]
   rw [sub_mul,mul_assoc c,ht1]
   ring
 have hs0:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
 have hv:∫ t in Ioi (1:ℝ),(t:ℂ)^(-s)=1/(s-1):= by
   rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one]
   simp only [ofReal_one,one_cpow]
   have he:-s+1=-(s-1):= by ring
   rw [he,neg_div_neg_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi he,
   integral_add hiA (hi.const_mul c),integral_const_mul,hv]
 dsimp [JC,Zw]
 field_simp [hs0]
 ring
lemma Q6 {f:ℕ → ℂ} (hf:f 0=0) (N:ℕ) :
   ∑ k∈Icc 0 N,f k=∑ k∈Icc 1 N,f k:= by
 rw [←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
 simp [hf]
lemma JbZ {f:ℕ → ℂ} (hf:f 0=0) {N:ℕ} (hN:1≤N)
   {s:ℂ} (hs:0<s.re) :
   ∑ n∈Icc 1 N,f n*(n:ℂ)^(-s) =
     (∑ n∈Icc 1 N,f n)*(N:ℂ)^(-s) +
       s*∫ t in (1:ℝ)..N,(∑ n∈Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1)):= by
 have hNR:(1:ℝ)≤N:= by exact_mod_cast hN
 have hs0:s≠0:= Complex.ne_zero_of_re_pos hs
 have hd (t:ℝ) (ht:t∈Set.Icc 1 (N:ℝ)) :
     HasDerivAt (fun t:ℝ=>(t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t:= by
   rw [show -(s+1)=-s-1 by ring]
   exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
 have hcont:ContinuousOn (fun t:ℝ=>(-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)):= by
   intro t ht
   exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
     (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
 have hi:IntegrableOn (deriv (fun t:ℝ=>(t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
   hcont.integrableOn_Icc.congr_fun (fun t ht=>(hd t ht).deriv.symm) measurableSet_Icc
 have ha:= sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht=>(hd t (by simpa only [Set.mem_Icc,cast_one] using ht)).differentiableAt) (by simpa using hi)
 have he:(insert 1 (IocF 1 N):Finset ℕ)=IccF 1 N:= by
   ext k
   simp only [mem_insertF,memIocF,memIccF]
   omega
 have hint:(∫ t in Set.Ioc (1:ℝ) (N:ℝ),
     deriv (fun t:ℝ=>(t:ℂ)^(-s)) t*∑ k∈Icc 0 ⌊t⌋₊,f k) =
     (-s)*∫ t in (1:ℝ)..N,(∑ k∈Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)):= by
   rw [intervalIntegral.integral_of_le hNR,←integral_const_mul]
   apply setIntegral_congr_fun measurableSet_Ioc
   intro t ht
   dsimp only
   rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,Q6 hf]
   ring
 simp only [cast_one,ofReal_natCast,ofReal_one] at ha
 rw [hint] at ha
 simp only [one_cpow,one_mul,Q6 hf,Finset.Icc_self,sum_singleton] at ha
 conv_lhs=>rw [←he,sum_insert (by simp)]
 simp only [cast_one,one_cpow,mul_one]
 simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
 rw [ha]
 ring
lemma Uy {N:ℝ} (hN:1≤N) (s:ℂ) :
   (N:ℂ)^(1-s)-1=(1-s)*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):= by
 by_cases hs:s=1
 · subst s
   simp
 · have hn:(0:ℝ)∉Set.uIcc 1 N:= by rw [Set.uIcc_of_le hN]; simp only [Set.mem_Icc,not_and,not_le,isEmpty_Prop,zero_lt_one,IsEmpty.forall_iff]
   rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
   simp only [ofReal_one,one_cpow]
   have he:-s+1=1-s:= by ring
   rw [he]
   field_simp
lemma X4 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:f 0=0)
   (hD:0≤D) (hb:∀ t,1<t → ‖Je f c t‖≤D)
   {N:ℕ} (hN:1≤N) {s:ℂ} (hs:0<s.re) :
   JC f c s=(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)) -
     Je f c N*(N:ℂ)^(-s) +
     s*Zw (Je f c) N s -
     c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):= by
 have hNR:(1:ℝ)≤N:= by exact_mod_cast hN
 have hn0:(N:ℂ)≠0:= by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
 have hi:= YW zero_lt_one hD (Zv f c) hb hs
 have htail:= intervalIntegral.integral_Ioi_sub_Ioi hi hNR
 have hp:∀ t∈Set.Icc (1:ℝ) (N:ℝ),
     (t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):= by
   intro t ht
   have ht0:(t:ℂ)≠0:= by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
   nth_rw 1 [←Complex.cpow_one (t:ℂ)]
   rw [←Complex.cpow_add _ _ ht0]
   congr 1
   ring
 have hip:IntervalIntegrable (fun t:ℝ=>(t:ℂ)^(-s)) volume 1 N :=
   intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp only [Set.mem_Icc,cast_nonneg,and_true,not_le,zero_lt_one]))
 have hiA:IntervalIntegrable (fun t:ℝ=>Je f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
 have hint:(∫ t in (1:ℝ)..N,(∑ n∈Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1))) =
     (∫ t in (1:ℝ)..N,Je f c t*(t:ℂ)^(-(s+1))) +
       c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):= by
   rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add hiA (hip.const_mul c)]
   apply intervalIntegral.integral_congr
   intro t ht
   rw [Set.uIcc_of_le hNR] at ht
   dsimp [Je]
   rw [sub_mul,mul_assoc c,hp t ht]
   ring
 have hab:= JbZ hf hN hs
 rw [hint,←htail] at hab
 have hpow:(N:ℂ)*(N:ℂ)^(-s)=(N:ℂ)^(1-s):= by
   nth_rw 1 [←Complex.cpow_one (N:ℂ)]
   rw [←Complex.cpow_add _ _ hn0]
   congr 1
 have hc:= Uy hNR s
 simp only [ofReal_natCast] at hc
 dsimp [JC,Zw]
 rw [hab]
 simp only [Je,floor_natCast,ofReal_natCast]
 rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
 ring
lemma Jbt {f:ℕ → ℂ} (hf:∀ n,‖f n‖≤1) {ε:ℝ} (hε:0<ε)
   {s:ℂ} (hs:1-ε ≤ s.re) {N:ℕ} (_hN:1 ≤ N) :
   ‖∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)‖ ≤
     (∑' n:ℕ,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):= by
 have hsumm:Summable (fun n:ℕ=>(n:ℝ)^(-1-ε)) :=
   Real.summable_nat_rpow.mpr (by linarith only [hε])
 calc
   _≤∑ n∈Icc 1 N,‖f n*(n:ℂ)^(-s)‖:= norm_sum_le _ _
   _≤∑ n∈Icc 1 N,(n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε):= by
     apply sum_le_sum
     intro n hn
     have hn1:(1:ℝ)≤n:= by exact_mod_cast (mem_Icc.mp hn).1
     have hnN:(n:ℝ)≤N:= by exact_mod_cast (mem_Icc.mp hn).2
     have hn0:= zero_lt_one.trans_le hn1
     rw [norm_mul]
     have hn0C:(n:ℂ)=((n:ℝ):ℂ):= by simp
     rw [hn0C,norm_cpow_eq_rpow_re_of_pos hn0,neg_re]
     calc
       _≤(n:ℝ)^(-s.re):= by simpa only [one_mul] using mulRight_le (hf n) (rpow_nonneg hn0.le (-s.re))
       _ ≤ (n:ℝ)^(-1+ε):= rpow_le_rpow_of_exponent_le hn1 (by linarith only [hs])
       _=(n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε):= by rw [←rpow_add hn0]; congr 1; ring
       _≤_:= mulLeft_le (rpow_le_rpow hn0.le hnN (by positivity))
         (rpow_nonneg hn0.le _)
   _=(∑ n∈Icc 1 N,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):= by rw [sum_mul]
   _≤_:= mulRight_le (hsumm.sum_le_tsum _ (fun n _=>rpow_nonneg n.cast_nonneg _))
     (rpow_nonneg N.cast_nonneg _)
lemma QD {ε N:ℝ} (hε:0 < ε) (hN:1 ≤ N)
   {s:ℂ} (hs:1-ε ≤ s.re) :
   ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε:= by
 have hn:(0:ℝ) ∉ Set.uIcc 1 N:= by rw [Set.uIcc_of_le hN]; simp only [Set.mem_Icc,not_and,not_le,isEmpty_Prop,zero_lt_one,IsEmpty.forall_iff]
 calc
   _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε):= by
     apply intervalIntegral.norm_integral_le_of_norm_le hN
       (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
     rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),neg_re]
     exact rpow_le_rpow_of_exponent_le ht.1.le (by linarith only [hs])
   _ = (N^ε-1)/ε:= by
     rw [integral_rpow (.inl (by linarith only [hε]:-1 < -1+ε))]
     have he:-1+ε+1 = ε:= by ring
     simp [he]
   _ ≤ _:= divRight_le (by linarith only []) hε.le
lemma Qc {f:ℕ → ℂ} {c:ℂ} {D ε:ℝ}
   (hf0:f 0=0) (hf:∀ n,‖f n‖≤1) (hc:‖c‖≤1) (hD:0≤D)
   (hb:∀ t,1≤t → ‖Je f c t‖≤D)
   (hε:0<ε) (hε1:ε≤1/2) {N:ℕ} (hN:1≤N) {s:ℂ}
   (hs:1-ε ≤ s.re) (hNs:D*(1+‖s‖) ≤ N) :
   ‖JC f c s‖ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):= by
 have hNR:(1:ℝ)≤N:= by exact_mod_cast hN
 have hNP:= zero_lt_one.trans_le hNR
 have hs0:0 < s.re:= by linarith only [hε1,hs]
 have hhalf:1/2 ≤ s.re:= by linarith only [hε1,hs]
 have htail:= U2 hNP hD (Zv f c)
   (fun t ht=>hb t (hNR.trans ht.le)) hs0
 have hboundary:‖Je f c N*(N:ℂ)^(-s)‖≤D*(N:ℝ)^(-s.re):= by
   rw [norm_mul,←ofReal_natCast N,norm_cpow_eq_rpow_re_of_pos hNP,neg_re]
   exact mulRight_le (hb _ hNR) (rpow_nonneg hNP.le _)
 have hsmall:‖Je f c N*(N:ℂ)^(-s)‖ +
     ‖s*Zw (Je f c) N s‖≤2*(N:ℝ)^ε:= by
   have ht:D*(N:ℝ)^(-s.re)/s.re≤2*D*(N:ℝ)^(-s.re):= by
     apply (div_le_iff₀ hs0).mpr
     have hn:= rpow_nonneg hNP.le (-s.re)
     linarith only [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
   have he:(N:ℝ)*(N:ℝ)^(-s.re)≤(N:ℝ)^ε:= by
     nth_rw 1 [←rpow_one (N:ℝ)]
     rw [←rpow_add hNP]
     apply rpow_le_rpow_of_exponent_le hNR
     linarith only [hs]
   calc
     _≤D*(N:ℝ)^(-s.re)+‖s‖*(2*D*(N:ℝ)^(-s.re)):= by
       nth_rw 2 [norm_mul]
       exact add_le_add hboundary (mulLeft_le (htail.trans ht) (norm_nonneg s))
     _≤2*(N:ℝ)*(N:ℝ)^(-s.re):= by
       have hcoeff:D+2*‖s‖*D≤2*(N:ℝ):= by linarith only [hD,hNs]
       linarith only [mul_nonneg (sub_nonneg.mpr hcoeff) (rpow_nonneg hNP.le (-s.re))]
     _≤_:= by linarith only [he]
 have hi:‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖≤(N:ℝ)^ε/ε:= by
   rw [norm_mul]
   exact (mulRight_le hc (norm_nonneg _)).trans (by simpa only [one_mul] using QD hε hNR hs)
 have hp:(N:ℝ)^ε≤(N:ℝ)^(2*ε):= rpow_le_rpow_of_exponent_le hNR (by linarith only [hε])
 rw [X4 hf0 hD (fun t ht=>hb t ht.le) hN hs0]
 calc
   _≤‖∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)‖ +
       (‖Je f c N*(N:ℂ)^(-s)‖ +
       ‖s*Zw (Je f c) N s‖) +
       ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:= by
     calc
       _≤‖(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s))-Je f c N*(N:ℂ)^(-s) +
            s*Zw (Je f c) N s‖ +
            ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:= norm_sub_le _ _
       _≤(‖(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s))-Je f c N*(N:ℂ)^(-s)‖ +
            ‖s*Zw (Je f c) N s‖) +
            ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:= add_le_add (norm_add_le _ _) le_rfl
       _≤_:= by
         have htri:= norm_sub_le (∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)) (Je f c N*(N:ℂ)^(-s))
         linarith only [htri]
   _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^ε+(N:ℝ)^ε/ε:= add_le_add (add_le_add (Jbt hf hε hs hN) hsmall) hi
   _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:= by linarith only [hp,divRight_le hp hε.le]
   _=_:= by ring
lemma Zx {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖Je f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖JC f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
 let K₀:= (∑' n:ℕ, (n:ℝ)^(-1-ε))+2+1/ε
 have hK₀:0 < K₀:= by
   have ht:0 ≤ ∑' n:ℕ, (n:ℝ)^(-1-ε):= tsum_nonneg (fun n => rpow_nonneg n.cast_nonneg _)
   dsimp [K₀]
   positivity
 refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
 intro f c D hf0 hf hc hD hb s hs
 let B:= (D+1)*(‖s‖+2)
 have hB:1 ≤ B:= by dsimp [B]; nlinarith only [hD,norm_nonneg s]
 let N:= ⌈B⌉₊
 have hBN:B ≤ (N:ℝ):= le_ceil B
 have hN:1 ≤ N:= by exact_mod_cast (hB.trans hBN)
 have hN2:(N:ℝ) ≤ 2*B:= by
   have:= Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
   change (N:ℝ) < B+1 at this
   linarith only [hB,this]
 have hcut:= Qc hf0 hf hc hD hb hε hε1 hN hs
   (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; linarith only [hD,hBN,norm_nonneg s]))
 calc
   _ ≤ K₀*(N:ℝ)^(2*ε):= hcut
   _ ≤ K₀*(2*B)^(2*ε):= mulLeft_le
     (rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
   _ = _:= by rw [mul_rpow (by norm_num) (by linarith only [hN2]:0 ≤ B)]; ring
def JA (f:ℕ → ℂ) (n:ℕ):ℂ:= if n=0 then 0 else f n
lemma ZW (f:ℕ → ℂ):JA f 0=0:= by simp [JA]
lemma J5 {f:ℕ → ℂ} (hf:∀ n,‖f n‖≤1) (n:ℕ) :
   ‖JA f n‖≤1:= by
 by_cases hn:n=0 <;> simp [JA,hn,hf]
lemma Wj (f:ℕ → ℂ) (N:ℕ) :
   ∑ n∈Icc 1 N,JA f n=∑ n∈Icc 1 N,f n:= by
 apply sum_congr rfl
 intro n hn
 simp [JA,show n≠0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma Yv (f:ℕ → ℂ) (s:ℂ) :
   LSeries (JA f) s=LSeries f s:= by
 apply LSeries_congr
 intro n hn
 simp [JA,hn]
lemma ZZ {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) (t:ℝ) :
   ‖Je (JA (fun n=>χ (n:ZMod q))) 0 t‖≤q+1:= by
 simpa [Je,Wj] using Jah hχ ⌊t⌋₊
lemma Z8 {t:ℝ} (ht:1≤t) :
   ‖Je (JA (fun _=>1)) 1 t‖≤1:= by
 simp only [Je,Wj,sum_const,nsmul_eq_mul,
   mul_one,Nat.card_Icc,add_sub_cancelN,one_mul]
 rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR]
 have ht0:= (show (0:ℝ)≤t by linarith only [ht])
 rw [abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
 have:= lt_floor_add_one t
 linarith only [this]
lemma ZO {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) {s:ℂ} (hs:0<s.re) :
   JC (JA (fun n=>χ (n:ZMod q))) 0 s=χ.LFunction s:= by
 let f:= JA (fun n=>χ (n:ZMod q))
 have hfrac:AnalyticOnNhd ℂ (JC f 0) {s:ℂ | 0<s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro s hs
   exact (YS (by positivity:(0:ℝ)≤q+1)
     (fun t _=>ZZ hχ t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0<s.re} :=
   fun s _=>(differentiable_LFunction hχ).analyticAt s
 have he:JC f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with z hz
   rw [ZY (J5 (fun n=>χ.norm_le_one _))
     (by positivity:(0:ℝ)≤q+1) (fun t _=>ZZ hχ t) hz]
   simp only [zero_div,sub_zero]
   rw [Yv,DirichletCharacter.LFunction_eq_LSeries χ hz]
 exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ)∈{s:ℂ | 0<s.re} by norm_num) he hs
lemma UW {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q), χ ≠ 1 →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= Zx hε hε1
 refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
 have he:= h _ 0 (q+1) (ZW _) (J5 (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => ZZ hχ t) s hs
 rw [ZO hχ (by linarith only [hε1,hs])] at he
 convert he using 1
 congr 3
 ring
lemma Z3 {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖Je f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖deriv (JC f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= Zx hε hε1
 refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
 intro f c D hf0 hf hc hD hb s hs
 have hε2:0 < ε/2:= by positivity
 have hre (z:ℂ) (hz:dist z s ≤ ε/2):1-ε ≤ z.re:= by
   have hd:= re_le_norm (s-z)
   rw [sub_re,←dist_eq_norm,dist_comm] at hd
   linarith only [hs,hz,hd]
 have hd:DiffContOnCl ℂ (JC f c) (ball s (ε/2)):= by
   apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hε2.ne']
   intro z hz
   exact (YS hD (fun t ht => hb t ht.le) (by
     have:= hre z (mem_closedBall.mp hz)
     linarith only [hε1,this])).differentiableWithinAt
 have hbnd (z:ℂ) (hz:z ∈ Metric.sphere s (ε/2)) :
     ‖JC f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):= by
   have hdist:= Metric.mem_sphere.mp hz
   have hzR:= hre z hdist.le
   have hnorm:‖z‖+2 ≤ 2*(‖s‖+2):= by
     have:‖z‖ ≤ dist z s+‖s‖:= by simpa [dist_eq_norm] using norm_add_le (z-s) s
     rw [hdist] at this
     linarith only [hε1,this,norm_nonneg s]
   calc
     _ ≤ K*((D+1)*(‖z‖+2))^(2*ε):= h f c D hf0 hf hc hD hb z hzR
     _ ≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε):= mulLeft_le
       (rpow_le_rpow (by positivity) (by nlinarith only [hD,hnorm]) (by positivity)) hK.le
     _ = _:= by rw [mul_rpow (by positivity) (by positivity)]; ring
 have hder:= Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hd hbnd
 convert hder using 1
 ring
lemma QZ {a:ℕ → ℝ} {M r z:ℝ} (_hM:0≤M)
   (hr:0<r) (hz:0≤z) (hzr:z<r)
   (hb:∀ n,|a n|≤M/r^n) (N:ℕ) :
   |∑' n:ℕ,a (n+N)*z^(n+N)|≤M*(z/r)^N/(1-z/r):= by
 have hρ:0≤z/r:= div_nonneg hz hr.le
 have hρ1:z/r<1:= (div_lt_one hr).mpr hzr
 have hg:= (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
 have hbound (n:ℕ):‖a (n+N)*z^(n+N)‖≤(M*(z/r)^N)*(z/r)^n:= by
   rw [norm_eq_absR,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
   calc
     _≤(M/r^(n+N))*z^(n+N):= mulRight_le (hb _) (pow_nonneg hz _)
     _=M*(z/r)^(n+N):= by rw [div_pow]; ring
     _=_:= by rw [pow_add]; ring
 have hn:= hg.of_nonneg_of_le (fun n=>norm_nonneg _) hbound
 calc
   _=‖∑' n:ℕ,a (n+N)*z^(n+N)‖:= (norm_eq_absR _).symm
   _≤∑' n:ℕ,‖a (n+N)*z^(n+N)‖:= norm_tsum_le_tsum_norm hn
   _≤∑' n:ℕ,(M*(z/r)^N)*(z/r)^n:= hn.tsum_le_tsum hbound hg
   _=_:= by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl
lemma VE {a:ℕ → ℝ} {R M r z:ℝ} {N:ℕ}
   (hM:0≤M) (hr:0<r) (hz:1<z) (hzr:z<r)
   (hb:∀ n,|a n|≤M/r^n) (ha0:1-R≤a 0)
   (ha:∀ n,-R≤a n) (hN:1≤N)
   (hvalue:(∑' n:ℕ,a n*z^n)≤R/(z-1))
   (htail:M*(z/r)^N/(1-z/r)≤1/2) :
   (z-1)/2≤R*z^N:= by
 have heach:∀ n,(if n=0 then 1 else (0:ℝ))-R*z^n≤a n*z^n:= by
   intro n
   by_cases hn:n=0
   · simpa [hn] using ha0
   · simp only [hn,↓reduceIte,zero_sub]
     linarith only [mulRight_le (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
 have hsum:= sum_le_sum (s:= range N) (fun n _=>heach n)
 have hzero:(∑ n∈range N,if n=0 then 1 else (0:ℝ))=1:= by simp [show 0<N by omega]
 rw [sum_sub_distrib,hzero,←mul_sum] at hsum
 have htail':= QZ hM hr (zero_lt_one.trans hz).le hzr hb N
 have ht:-(1/2:ℝ)≤∑' n:ℕ,a (n+N)*z^(n+N):= by
   have:= (abs_le.mp (htail'.trans htail)).1
   linarith only [this]
 have hs:Summable (fun n:ℕ=>a n*z^n):= by
   have hρ:0≤z/r:= by positivity
   have hρ1:z/r<1:= (div_lt_one hr).mpr hzr
   apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
   intro n
   rw [norm_eq_absR,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
   calc
     _≤(M/r^n)*z^n:= mulRight_le (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
     _=M*(z/r)^n:= by rw [div_mul_eq_mul_div,div_pow]; ring
 have hdecomp:= hs.sum_add_tsum_nat_add N
 have hm:1/2≤R/(z-1)+R*(∑ n∈range N,z^n):= by linarith only [hvalue,hsum,ht,hdecomp]
 have hgeom:= geom_sum_mul z N
 have hv:= (le_div_iff₀ (sub_pos.mpr hz)).mp
   (show (1/2:ℝ)≤(R+R*(∑ n∈range N,z^n)*(z-1))/(z-1) from by
     rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
     exact hm)
 have hid:R+R*(∑ n∈range N,z^n)*(z-1)=R*z^N:= by
   rw [mul_assoc R,hgeom]
   ring
 rw [hid] at hv
 linarith only [hv]
def Jp (H:ℂ → ℂ) (n:ℕ):ℝ :=
 (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma Qt {H:ℂ → ℂ} {r z:ℝ}
   (hf:DifferentiableOn ℂ H (ball 2 r)) (hz:|z|<r) :
   HasSum (fun n=>Jp H n*z^n) (H ((2-z:ℝ):ℂ)).re:= by
 have hmem:((2-z:ℝ):ℂ)∈ball (2:ℂ) r:= by
   rw [Metric.mem_ball,dist_eq_norm]
   have he:((2-z:ℝ):ℂ)-(2:ℂ)=-(z:ℂ):= by push_cast; ring
   simpa [he,norm_real,norm_eq_absR] using hz
 have hs:= (Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM Complex.continuous_re
 change HasSum (fun n=>((n.factorial:ℂ)⁻¹ *
   ((((2-z:ℝ):ℂ)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
 convert hs using 1
 funext n
 dsimp [Jp]
 have he:((2-z:ℝ):ℂ)-(2:ℂ)=-(z:ℂ):= by push_cast; ring
 rw [he,show (-(z:ℂ))^n=(-1:ℂ)^n*(z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
 have hmul:(n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
     ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n:= by ring
 rw [hmul]
 simp only [←Complex.ofReal_pow,mul_re,ofReal_re,ofReal_im,
   mul_zero,sub_zero]
lemma VY {H:ℂ → ℂ} {r M:ℝ} (hr:0<r)
   (hf:DiffContOnCl ℂ H (ball 2 r))
   (hb:∀ s∈Metric.sphere 2 r,‖H s‖≤M) (n:ℕ) :
   |Jp H n|≤M/r^n:= by
 have hder:= Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
 have hfact:(n.factorial:ℝ)≠0:= by positivity
 calc
   _≤‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖:= Complex.abs_re_le_norm _
   _=(n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖:= by simp only [Complex.norm_mul,norm_pow,norm_neg,norm_one,one_pow,norm_inv,RCLike.norm_natCast,one_mul]
   _≤(n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n):= by gcongr
   _=_:= by field_simp
lemma Xc (R:ℝ) (n:ℕ) :
   Jp (fun s:ℂ=>(R:ℂ)/(s-1)) n=R:= by
 unfold Jp
 simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
 have hi:iteratedDeriv n (fun s:ℂ=>(s-1)⁻¹) 2=(-1:ℂ)^n*n.factorial:= by
   rw [iteratedDeriv_eq_iterate]
   simpa only [one_mul,one_pow,show (2:ℂ)-1=1 by norm_num,one_zpow,mul_one] using
     congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
 rw [hi]
 have hf:(n.factorial:ℂ)≠0:= by exact_mod_cast Nat.factorial_ne_zero n
 have hp:(-1:ℂ)^n*(-1:ℂ)^n=1:= by rw [←mul_pow]; simp
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial))=R:= by
   calc
     _=((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial):= by ring
     _=_:= by rw [hp,inv_mul_cancel₀ hf]; ring
 rw [he,ofReal_re]
lemma XB {F G:ℂ → ℂ} (hF:AnalyticAt ℂ F 2)
   (hG:AnalyticAt ℂ G 2) (n:ℕ) :
   Jp (fun s=>F s-G s) n=Jp F n-Jp G n:= by
 unfold Jp
 have hd:= iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
 change iteratedDeriv n (fun s=>F s-G s) 2=_ at hd
 rw [hd,mul_sub,sub_re]
open scoped ComplexOrder in
lemma WU {a:ℕ → ℂ} (ha:∀ n,0≤a n)
   (hc:LSeries.abscissaOfAbsConv a<(2:ℝ)) (n:ℕ) :
   0 ≤ Jp (LSeries a) n:= by
 have h:= LSeries.iteratedDeriv_alternating ha hc n
 have hf:(0:ℝ)≤(n.factorial:ℝ)⁻¹:= by positivity
 have hr:= (Complex.nonneg_iff.mp h).1
 unfold Jp
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
     (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2):= by ring
 rw [he]
 simpa using mul_nonneg hf hr
open scoped ComplexOrder in
lemma XU {a:ℕ → ℂ} (ha:∀ n,0≤a n)
   (ha1:1≤a 1) (hc:LSeries.abscissaOfAbsConv a<(2:ℝ)) :
   1≤(LSeries a 2).re:= by
 have hs:LSeriesSummable a 2:= LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
 have hl:= hs.le_tsum 1 (fun n _=>LSeries.term_nonneg (ha n) 2)
 have hterm:LSeries.term a 2 1=a 1:= by simp
 rw [hterm] at hl
 exact (Complex.le_def.mp (ha1.trans hl)).1
open scoped ComplexOrder in
lemma WT {H:ℂ → ℂ} {a:ℕ → ℂ} {R:ℝ}
   (ha:∀ n,0≤a n) (ha1:1≤a 1)
   (hc:LSeries.abscissaOfAbsConv a<(2:ℝ))
   (he:H =ᶠ[𝓝 (2:ℂ)] fun s=>LSeries a s-(R:ℂ)/(s-1)) :
   1-R ≤ (H 2).re ∧ ∀ n, -R ≤ Jp H n:= by
 have hL:AnalyticAt ℂ (LSeries a) 2:= LSeries_analyticOnNhd a 2 (by simpa using hc)
 have hP:AnalyticAt ℂ (fun s:ℂ=>(R:ℂ)/(s-1)) 2 :=
   analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
 constructor
 · rw [he.self_of_nhds]
   have h:= XU ha ha1 hc
   simp only [show (2:ℂ)-1=1 by norm_num,div_one,sub_re,ofReal_re]
   linarith only [h]
 · intro n
   unfold Jp
   rw [he.iteratedDeriv_eq]
   change -R ≤ Jp (fun s => LSeries a s-(R:ℂ)/(s-1)) n
   rw [XB hL hP,Xc]
   linarith only [WU ha hc n]
lemma JaW {a:ℕ → ℝ} {R A Q z ε:ℝ}
   (hA:0≤A) (hQ:2≤Q) (hQA:12*A≤Q)
   (hz:1<z) (hz1:z≤5/4) (hzε:60*(z-1)≤ε)
   (hb:∀ n,|a n|≤(A*Q^4)/(3/2)^n)
   (ha0:1-R≤a 0) (ha:∀ n,-R≤a n)
   (hv:(∑' n:ℕ,a n*z^n)≤R/(z-1)) :
   ((z-1)/(2*z))*Q^(-ε)≤R:= by
 have hQ0:0<Q:= by linarith only [hQ]
 have hQ1:1≤Q:= by linarith only [hQ]
 have hlogQ:0<realLog Q:= log_posR (by linarith only [hQ])
 have hz0:0<z:= by linarith only [hz]
 have hlogz:0<realLog z:= log_posR hz
 let N:ℕ:= ⌈60*realLog Q⌉₊
 have hNlo:60*realLog Q≤(N:ℝ):= le_ceil _
 have hNhi:(N:ℝ)<60*realLog Q+1:= Nat.ceil_lt_add_one (by positivity)
 have hN:1≤N:= by
   have:0<(N:ℝ):= lt_of_lt_of_le (by positivity) hNlo
   exact_mod_cast (show 1≤N from one_le_iff_ne_zeroN.mpr (by exact_mod_cast this.ne'))
 have hρ:0≤z/(3/2):= by positivity
 have hρ1:z/(3/2)≤5/6:= by linarith only [hz1]
 have hlogρ:realLog (5/6:ℝ)≤-(1/6:ℝ):= by
   have:= Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<5/6)
   linarith only [this]
 have hdecay:(z/(3/2))^N≤Q^(-10:ℝ):= by
   calc
     _≤(5/6:ℝ)^N:= pow_le_pow_left₀ hρ hρ1 N
     _=Real.exp (realLog (5/6:ℝ)*(N:ℝ)):= by rw [←rpow_natCast,rpow_def_of_pos (by norm_num:(0:ℝ)<5/6)]
     _≤Real.exp (realLog Q*(-10)):= by
       apply exp_le_exp.mpr
       have hN0:(0:ℝ)≤N:= cast_nonneg N
       linarith only [hNlo,mulRight_le hlogρ hN0]
     _=_:= (rpow_def_of_pos hQ0 _).symm
 have htail:(A*Q^4)*(z/(3/2))^N/(1-z/(3/2))≤1/2:= by
   have hden:0<1-z/(3/2):= by linarith only [hρ1]
   have hpow:Q^4*Q^(-10:ℝ)≤Q⁻¹:= by
     calc
       _=Q^(-6:ℝ):= by
         rw [←rpow_natCast,←rpow_add hQ0]
         norm_num
       _≤Q^(-1:ℝ):= rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
       _=Q⁻¹:= Real.rpow_neg_one Q
   have hp:(A*Q^4)*(z/(3/2))^N≤A/Q:= by
     calc
       _≤(A*Q^4)*Q^(-10:ℝ):= mulLeft_le hdecay (by positivity)
       _≤A*Q⁻¹:= by rw [mul_assoc]; exact mulLeft_le hpow hA
       _=_:= by rw [div_eq_mul_inv]
   have hAQ:A/Q≤1/12:= (div_le_iff₀ hQ0).mpr (by linarith only [hQA])
   apply (div_le_iff₀ hden).mpr
   linarith only [hρ1,hp,hAQ]
 have hres:= VE (by positivity:(0:ℝ)≤A*Q^4)
   (by norm_num:(0:ℝ)<3/2) hz (by linarith only [hρ1]:z<3/2) hb ha0 ha hN hv htail
 have hzpow:z^N≤z*Q^ε:= by
   have hlogz':60*realLog z≤ε:= by
     have:= Real.log_le_sub_one_of_pos hz0
     linarith only [hzε,this]
   calc
     _=Real.exp (realLog z*(N:ℝ)):= by rw [←rpow_natCast,rpow_def_of_pos hz0]
     _≤Real.exp (realLog z+(realLog Q)*ε):= by
       apply exp_le_exp.mpr
       have h1:= mulLeft_le hNhi.le hlogz.le
       have h2:= mulLeft_le hlogz' hlogQ.le
       linarith only [h1,h2]
     _=_:= by rw [Real.exp_add,Real.exp_log hz0,rpow_def_of_pos hQ0]
 have hR:0≤R:= by
   by_contra! h
   have:= mul_neg_of_neg_of_pos h (pow_pos hz0 N)
   linarith only [hz,hres,this]
 have hres':(z-1)/2≤R*(z*Q^ε):= hres.trans (mulLeft_le hzpow hR)
 rw [rpow_neg hQ0.le,←div_eq_mul_inv]
 apply (div_le_iff₀ (rpow_pos_of_pos hQ0 ε)).mpr
 apply (div_le_iff₀ (by positivity:(0:ℝ)<2*z)).mpr
 linarith only [hres']
def JB:ℂ → ℂ :=
 JC (JA (fun _=>1)) 1
lemma Yn {s:ℂ} (hs:0<s.re) :
   DifferentiableAt ℂ JB s :=
 YS zero_le_one (fun _ ht=>Z8 ht.le) hs
lemma Uf {s:ℂ} (hs:1<s.re) :
   JB s=riemannZeta s-1/(s-1):= by
 rw [JB,ZY (J5 (by simp))
   zero_le_one (fun _ ht=>Z8 ht.le) hs,Yv]
 rw [show (fun _:ℕ=>(1:ℂ))=1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma Uq {s:ℂ} (hs:0<s.re) :
   LFunctionTrivChar₁ 1 s=(s-1)*JB s+1:= by
 have hF:AnalyticOnNhd ℂ (LFunctionTrivChar₁ 1) {s:ℂ | 0<s.re} :=
   fun z _=>(DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
 have hG:AnalyticOnNhd ℂ (fun s:ℂ=>(s-1)*JB s+1) {s:ℂ | 0<s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro z hz
   exact (((differentiableAt_id.sub_const 1).mul (Yn hz)).add_const 1).differentiableWithinAt
 have he:LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
     fun s:ℂ=>(s-1)*JB s+1:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with z hz
   have hz1:z≠1:= by intro h; simp [h] at hz
   rw [LFunctionTrivChar₁,update_of_ne hz1,
     LFunctionTrivChar,LFunction_modOne_eq,
     Uf hz]
   field_simp
   ring
 exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ)∈{s:ℂ | 0<s.re} by norm_num) he hs
lemma VU {s:ℂ} (hs:0<s.re) (hs1:s≠1) :
   JB s=riemannZeta s-1/(s-1):= by
 have h:= Uq hs
 rw [LFunctionTrivChar₁,update_of_ne hs1,
   LFunctionTrivChar,LFunction_modOne_eq] at h
 have hn:s-1≠0:= sub_ne_zero.mpr hs1
 apply (mul_left_cancel₀ hn)
 rw [mul_sub,mul_div_cancel₀ _ hn]
 linear_combination -h
lemma Y7 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0≤D)
   (hb:∀ t,1<t → ‖Je f c t‖≤D) {s:ℂ} (hs:0<s.re) :
   ‖JC f c s‖≤‖c‖+‖s‖*D/s.re:= by
 have h:= U2 zero_lt_one hD (Zv f c) hb hs
 simp only [Real.one_rpow,mul_one] at h
 calc
   _≤‖c‖+‖s*Zw (Je f c) 1 s‖:= norm_add_le _ _
   _≤‖c‖+‖s‖*(D/s.re):= by rw [norm_mul]; gcongr
   _=_:= by ring
lemma Yu {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4:= by
 have hd:= mem_closedBall.mp hs
 have hr:= re_le_norm ((2:ℂ)-s)
 rw [sub_re,←dist_eq_norm,dist_comm] at hr
 have hn:‖s‖ ≤ dist s 2+‖(2:ℂ)‖:= by simpa only [dist_eq_norm,norm_ofNat,sub_add_cancel] using norm_add_le (s - 2) (2 : ℂ)
 norm_num at hr hn
 constructor <;> linarith only [hd,hr,hn]
lemma Yw {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖JB s‖ ≤ 17:= by
 obtain ⟨hre,hnorm⟩:= Yu hs
 have hp:0 < s.re:= by linarith only [hre]
 have h:= Y7 zero_le_one (fun _ ht => Z8 ht.le) hp
 change ‖JB s‖ ≤ _ at h
 norm_num at h
 have hq:‖s‖/s.re ≤ 16:= (div_le_iff₀ hp).mpr (by linarith only [hre,hnorm])
 linarith only [h,hq]
lemma Yj {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ ≠ 1) {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1):= by
 obtain ⟨hre,hnorm⟩:= Yu hs
 have hp:0 < s.re:= by linarith only [hre]
 have hb:= Y7 (by positivity:(0:ℝ) ≤ q+1)
   (fun t _ => ZZ hχ t) hp
 rw [ZO hχ hp] at hb
 simp only [norm_zero,zero_add] at hb
 apply hb.trans
 apply (div_le_iff₀ hp).mpr
 nlinarith only [hre,hnorm,cast_nonneg (α:=ℝ) q]
def J3 (P:ℂ → ℂ) (s:ℂ):ℂ :=
 JB s*P s+dslope P 1 s
lemma VF {P:ℂ → ℂ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re}) :
   DifferentiableOn ℂ (J3 P) {s:ℂ | 0<s.re}:= by
 have hs:{s:ℂ | 0<s.re}∈𝓝 (1:ℂ) :=
   (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
 have hd:= (Complex.differentiableOn_dslope hs).mpr hP
 have hz:DifferentiableOn ℂ JB {s:ℂ | 0<s.re} :=
   fun s hs=>(Yn hs).differentiableWithinAt
 exact (hz.mul hP).add hd
lemma Y6 {P:ℂ → ℂ} {s:ℂ} (hs:0<s.re) (hs1:s≠1) :
   J3 P s=riemannZeta s*P s-P 1/(s-1):= by
 rw [J3,VU hs hs1,dslope_of_ne P hs1,slope_def_field]
 ring
lemma V3 {P:ℂ → ℂ} {B:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) (_hB:0 ≤ B)
   (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ ≤ B) :
   DiffContOnCl ℂ (J3 P) (ball 2 (3/2:ℝ)) ∧
     ∀ s ∈ closedBall (2:ℂ) (3/2:ℝ), ‖J3 P s‖ ≤ 21*B:= by
 have hsRe (s:ℂ) (hs:s ∈ closedBall 2 (7/4:ℝ)):0 < s.re:= by
   have:= (Yu hs).1
   linarith only [this]
 have hder (s:ℂ) (hs:s ∈ closedBall 2 (3/2:ℝ)):‖deriv P s‖ ≤ 4*B:= by
   have hsub:closedBall s (1/4:ℝ) ⊆ closedBall (2:ℂ) (7/4:ℝ):= by
     intro z hz
     have hdist:= dist_triangle z s (2:ℂ)
     have hz':= mem_closedBall.mp hz
     have hs':= mem_closedBall.mp hs
     apply mem_closedBall.mpr
     linarith only [hdist,hz',hs']
   have hdiff:DiffContOnCl ℂ P (ball s (1/4:ℝ)):= by
     apply DifferentiableOn.diffContOnCl
     rw [closure_ball _ (by norm_num:(1/4:ℝ) ≠ 0)]
     exact hP.mono (fun z hz => hsRe z (hsub hz))
   have h:= Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num:(0:ℝ) < 1/4)
     hdiff (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
   convert h using 1; ring
 have hone:(1:ℂ) ∈ closedBall (2:ℂ) (3/2:ℝ):= by norm_num [mem_closedBall,dist_eq_norm]
 have hdslope (s:ℂ) (hs:s ∈ closedBall 2 (3/2:ℝ)):‖dslope P 1 s‖ ≤ 4*B:= by
   by_cases hs1:s = 1
   · subst s
     simpa only [dslope_same] using hder 1 hone
   · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
     have hd:= (convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
       (fun z hz => (hP z (hsRe z (closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
         ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
           (hsRe z (closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs
     exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
 constructor
 · apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ (by norm_num:(3/2:ℝ) ≠ 0)]
   exact (VF hP).mono
     (fun z hz => hsRe z (closedBall_subset_closedBall (by norm_num) hz))
 · intro s hs
   have hs':= closedBall_subset_closedBall (by norm_num:(3/2:ℝ) ≤ 7/4) hs
   calc
     _ ≤ ‖JB s*P s‖+‖dslope P 1 s‖:= norm_add_le _ _
     _ ≤ 17*B+4*B:= by rw [norm_mul]; gcongr; exact Yw hs'; exact hb s hs'; exact hdslope s hs
     _ = _:= by ring
open ArithmeticFunction
open scoped ComplexOrder
def JF (p:ℕ) (f g:ArithmeticFunction ℂ):Prop :=
 ∀ k:ℕ,f (p^k)=g (p^k)
lemma JF.refl (p:ℕ) (f:ArithmeticFunction ℂ):JF p f f:= fun _=>rfl
lemma JF.mul {p:ℕ} (hp:p.Prime) {f f' g g':ArithmeticFunction ℂ}
   (hf:JF p f f') (hg:JF p g g'):JF p (f*g) (f'*g'):= by
 intro k
 simp only [mul_apply]
 apply sum_congr rfl
 intro x hx
 obtain ⟨i,hi,hxi⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
 obtain ⟨j,hj,hxj⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
 rw [hxi,hxj,hf,hg]
lemma Q7 {p:ℕ} (hp:p.Prime) (k:ℕ) :
   (arithZeta:ArithmeticFunction ℂ) (p^k)=1:= by
 simp [hp.ne_zero]
lemma XL {p:ℕ} (hp:p.Prime) (k:ℕ) :
   (1:ArithmeticFunction ℂ) (p^k)=(0:ℂ)^k:= by
 cases k with
 | zero=>simp
 | succ k =>
   have hn:p^(k+1)≠1:= by
     have h:1<p^(k+1):= one_lt_pow₀ hp.one_lt (by omega)
     omega
   simp [hp.ne_one]
lemma Zy {q p:ℕ} (χ:Ja q) (hp:p.Prime) (k:ℕ) :
   toArithmeticFunction (χ ·) (p^k)=χ (p:ZMod q)^k:= by
 simp [toArithmeticFunction,hp.ne_zero]
lemma Yh {f g:ArithmeticFunction ℂ}
   (hf:∀ n,0≤f n) (hg:∀ n,0≤g n) (n:ℕ):0≤(f*g) n:= by
 rw [mul_apply]
 exact sum_nonneg (fun x _=>mul_nonneg (hf x.1) (hg x.2))
def JX {q r:ℕ}
   (χ:Ja q) (ψ:Ja r):ArithmeticFunction ℂ :=
 arithZeta*toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·) *
   (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma YQ {q r:ℕ}
   (χ:Ja q) (ψ:Ja r) :
   (JX χ ψ).IsMultiplicative:= by
 exact ((isMultiplicative_zeta.natCast.mul (isMultiplicative_toArithmeticFunction χ)).mul
   (isMultiplicative_toArithmeticFunction ψ)).mul
   ((isMultiplicative_toArithmeticFunction χ).pmul (isMultiplicative_toArithmeticFunction ψ))
lemma U5 {q r:ℕ}
   (χ:Ja q) (ψ:Ja r) :
   JX χ ψ=JX ψ χ:= by
 unfold JX
 rw [ArithmeticFunction.pmul_comm]
 ring
lemma U4 {q r p:ℕ}
   (χ:Ja q) (ψ:Ja r) (hp:p.Prime)
   (hχ:χ (p:ZMod q)=0) :
   JF p (JX χ ψ) ψ.zetaMul:= by
 have hf:JF p (toArithmeticFunction (χ ·)) 1:= by
   intro k
   rw [Zy χ hp,hχ,XL hp]
 have hh:JF p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1:= by
   intro k
   rw [pmul_apply,Zy χ hp,Zy ψ hp,
     hχ,←mul_pow,zero_mul,XL hp]
 have h:= ((JF.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (JF.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 simpa only [mul_one,JX,zetaMul] using h
lemma QQ {q r p:ℕ}
   (χ:Ja q) (ψ:Ja r) (hp:p.Prime)
   (hχ:χ (p:ZMod q)=1) :
   JF p (JX χ ψ) (ψ.zetaMul*ψ.zetaMul):= by
 have hf:JF p (toArithmeticFunction (χ ·)) arithZeta:= by
   intro k
   rw [Zy χ hp,hχ,one_pow,Q7 hp]
 have hh:JF p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     (toArithmeticFunction (ψ ·)):= by
   intro k
   rw [pmul_apply,Zy χ hp,hχ,one_pow,one_mul]
 have h:= ((JF.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (JF.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*arithZeta*
     toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·)=ψ.zetaMul*ψ.zetaMul:= by
   unfold zetaMul
   ring
 simpa only [he,JX] using h
lemma Jak {q r p:ℕ}
   (χ:Ja q) (ψ:Ja r) (hp:p.Prime)
   (hχ:χ (p:ZMod q)=-1) (hψ:ψ (p:ZMod r)=-1) :
   JF p (JX χ ψ) (χ.zetaMul*χ.zetaMul):= by
 have hg:JF p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)):= by
   intro k
   rw [Zy ψ hp,Zy χ hp,hχ,hψ]
 have hh:JF p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     arithZeta:= by
   intro k
   rw [pmul_apply,Zy χ hp,Zy ψ hp,
     hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,Q7 hp]
 have h:= ((JF.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp
   (JF.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
     toArithmeticFunction (χ ·)*arithZeta=χ.zetaMul*χ.zetaMul:= by
   unfold zetaMul
   ring
 simpa only [he,JX] using h
lemma JaM {q r:ℕ} {χ:Ja q}
   {ψ:Ja r} (hχ:χ^2=1) (hψ:ψ^2=1) (n:ℕ) :
   0≤JX χ ψ n:= by
 have hp (p:ℕ) (hp:p.Prime) (k:ℕ):0≤JX χ ψ (p^k):= by
   rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
   · rw [U4 χ ψ hp h0 k]
     exact zetaMul_nonneg hψ _
   · rw [QQ χ ψ hp h1 k]
     exact Yh (zetaMul_nonneg hψ)
       (zetaMul_nonneg hψ) _
   · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
     · rw [U5 χ ψ,U4 ψ χ hp h0 k]
       exact zetaMul_nonneg hχ _
     · rw [U5 χ ψ,QQ ψ χ hp h1 k]
       exact Yh (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
     · rw [Jak χ ψ hp hm hm' k]
       exact Yh (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
 rcases eq_or_ne n 0 with rfl|hn
 · simp
 · simpa only [(YQ χ ψ).multiplicative_factorization _ hn,
     Finsupp.prod,Nat.support_factorization] using
     prod_nonneg (fun p hp'=>hp p (prime_of_mem_primeFactors hp') _)
section
lemma Jcc {q:ℕ} {χ:Ja q} (hχ:χ^2=1)
   (a:ZMod q):(χ a).im=0:= by
 rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]
lemma XI {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n,(f n).im=0) (hc:c.im=0) (hD:0≤D)
   (hb:∀ t,1<t → ‖Je f c t‖≤D) {x:ℝ} (hx:0<x) :
   (JC f c x).im=0:= by
 have hi:= YW zero_lt_one hD (Zv f c) hb
   (show 0<(x:ℂ).re from hx)
 have he:(Zw (Je f c) 1 x).im=0:= by
   unfold Zw
   change RCLike.im (∫ t in Ioi (1:ℝ),Je f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
   rw [←integral_im hi]
   apply integral_eq_zero_of_ae
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   have hp:((t:ℂ)^(-((x:ℂ)+1))).im=0:= by
     rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
       ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le:0≤t)]
     rfl
   change (Je f c t*(t:ℂ)^(-((x:ℂ)+1))).im=0
   rw [mul_im,hp,mul_zero,zero_add]
   have hz:(Je f c t).im=0:= by simp [Je,mul_im,hc,hf]
   rw [hz,zero_mul]
 simp [JC,mul_im,hc,he]
lemma ZH {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) (hχ2:χ^2=1) {x:ℝ} (hx:0<x):(χ.LFunction x).im=0:= by
 rw [←ZO hχ hx]
 apply XI _ (by simp) (by positivity:(0:ℝ)≤q+1)
   (fun t _=>ZZ hχ t) hx
 intro n
 simp only [JA]
 split_ifs <;> simp [Jcc hχ2]
lemma ZJ {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (toArithmeticFunction (fun n:ℕ=>χ (n:ZMod q))) s:= by
 apply (LSeriesSummable_congr _ (fun h=>(χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
 exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma Wf {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re) :
   LSeries (toArithmeticFunction (fun n:ℕ=>χ (n:ZMod q))) s=χ.LFunction s:= by
 rw [χ.LFunction_eq_LSeries hs]
 exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma WE {s:ℂ} (hs:1<s.re) :
   LSeries (arithZeta:ArithmeticFunction ℂ) s=riemannZeta s:= by
 rw [←LSeries_one_eq_riemannZeta hs]
 apply LSeries_congr
 intro n hn
 simp [hn]
lemma UB {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re):LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s:= by
 have hz:LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
   apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
   intro n hn
   simp [hn]
 rw [zetaMul,LSeries_mul' hz
   (ZJ χ hs),Wf χ hs,WE hs]
open scoped ComplexOrder in
lemma Vc {q:ℕ} [NeZero q]
   {χ:Ja q} (hχ2:χ^2=1) {x:ℝ} (hx:1<x) :
   0<(χ.LFunction x).re:= by
 have hp:= LSeries.positive (zetaMul_nonneg hχ2)
   (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
   (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs=>χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
 rw [UB χ hx] at hp
 have hr:= (Complex.pos_iff.mp hp).1
 rw [mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
 exact (mul_pos_iff.mp hr).resolve_right (fun h=>(riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma Qd {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) (hχ2:χ^2=1):0<(χ.LFunction 1).re:= by
 have hc:Continuous (fun x:ℝ=>(χ.LFunction x).re) :=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 have hn:0≤(χ.LFunction 1).re:= by
   apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
     Tendsto (fun x:ℝ=>(χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
   filter_upwards [self_mem_nhdsWithin] with x hx
   exact (Vc hχ2 hx).le
 refine lt_of_le_of_ne hn ?_
 intro he
 apply LFunction_apply_one_ne_zero hχ
 apply Complex.ext
 · simpa using he.symm
 · simpa using ZH hχ hχ2 (x:=1) zero_lt_one
lemma WW {q:ℕ} [NeZero q]
   {χ:Ja q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β:ℝ} (hβ:0<β) (hβ1:β≤1)
   (hz:∀ x∈Set.Icc β 1,χ.LFunction x≠0):0<(χ.LFunction β).re:= by
 by_contra! hn
 have hc:Continuous (fun x:ℝ=>(χ.LFunction x).re) :=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 obtain ⟨x,hx,hxe⟩:= intermediate_value_Icc hβ1 hc.continuousOn
   (show (0:ℝ)∈Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
     ⟨hn,(Qd hχ hχ2).le⟩)
 apply hz x hx
 apply Complex.ext
 · simpa using hxe
 · simpa using ZH hχ hχ2 (hβ.trans_le hx.1)
end
section
def JO {q r:ℕ} (χ:Ja q)
   (ψ:Ja r):Ja (q*r) :=
 χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)
lemma JaJ {q m:ℕ} (χ:Ja q) (hqm:q∣m)
   {n:ℕ} (hn:n.Coprime m) :
   χ.changeLevel hqm (n:ZMod m)=χ (n:ZMod q):= by
 have h:= χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
 simp only [ZMod.coe_unitOfCoprime] at h
 rw [ZMod.cast_natCast hqm] at h
 exact h
lemma Jbd {q r n:ℕ} (χ:Ja q)
   (ψ:Ja r):JO χ ψ (n:ZMod (q*r))=
     χ (n:ZMod q)*ψ (n:ZMod r):= by
 by_cases hn:n.Coprime (q*r)
 · simp only [JO,MulChar.mul_apply,JaJ _ _ hn]
 · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
   by_cases hq:n.Coprime q
   · have hr:¬n.Coprime r:= fun hr=>hn (hq.mul_right hr)
     rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
   · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]
lemma Jbv {q r:ℕ} {χ:Ja q}
   {ψ:Ja r} (hχ:χ^2=1) (hψ:ψ^2=1) :
   (JO χ ψ)^2=1:= by
 simp [JO,mul_pow,←map_pow,hχ,hψ]
lemma Vd {q r:ℕ} [NeZero q] [NeZero r]
   {χ:Ja q} {ψ:Ja r}
   (hχ:χ.IsPrimitive) (hψ:ψ.IsPrimitive) (hψ2:ψ^2=1) (hqr:q≠r) :
   JO χ ψ≠1:= by
 intro h
 have h2:(ψ.changeLevel (dvd_mul_left r q))^2=1:= by rw [←map_pow,hψ2,map_one]
 have he:χ.changeLevel (dvd_mul_right q r)=ψ.changeLevel (dvd_mul_left r q):= by
   calc
     _=(χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
         ψ.changeLevel (dvd_mul_left r q):= by rw [mul_assoc,←pow_two,h2,mul_one]
     _=_:= by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
 have hc:= congrArg DirichletCharacter.conductor he
 rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
   hχ,hψ] at hc
 exact hqr hc
lemma YL {q r:ℕ} (χ:Ja q)
   (ψ:Ja r) :
   toArithmeticFunction (JO χ ψ ·)=
     (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):= by
 ext n
 by_cases hn:n=0
 · simp only [hn,ArithmeticFunction.map_zero]
 · rw [pmul_apply]
   simp only [toArithmeticFunction,Jbd,coe_mk,hn,↓reduceIte]
end
section
open scoped ComplexOrder in
lemma YX {P:ℂ → ℂ} {a:ℕ → ℂ} {A B Q β ε:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re})
   (hB:0≤B) (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖≤B)
   (hA:0≤A) (hQ:2≤Q) (hQA:12*A≤Q) (hBQ:21*B≤A*Q^4)
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (ha:∀ n, 0≤a n) (ha1:1≤a 1) (haC:LSeries.abscissaOfAbsConv a≤1)
   (haP:∀ s:ℂ, 1<s.re → LSeries a s=riemannZeta s*P s)
   (hvalue:(riemannZeta β*P β).re≤0) (hreal:(P 1).im=0) :
   ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re:= by
 let H:= J3 P
 have hR:P 1=((P 1).re:ℂ):= by apply Complex.ext <;> simp [hreal]
 obtain ⟨hf,hbound⟩:= V3 hP hB hb
 have he:H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1):= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with s hs
   have hs1:s≠1:= by intro h; simp [h] at hs
   rw [show H s=J3 P s from rfl,Y6 (by linarith only [hs]) hs1,
     ←haP s hs,hR]
   simp only [ofReal_re]
 have hac:LSeries.abscissaOfAbsConv a<(2:ℝ):= haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
 obtain ⟨ha0,han⟩:= WT ha ha1 hac he
 have hz:1<2-β:= by linarith only [hβ1]
 have hz0:0<2-β:= by linarith only [hz]
 have hzr:2-β<(3/2:ℝ):= by linarith only [hβ]
 have hv:(∑' n:ℕ, Jp H n*(2-β)^n)≤(P 1).re/((2-β)-1):= by
   rw [(Qt hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
   have hβ0:0<β:= by linarith only [hzr]
   have hβne:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hz,this]
   rw [show (2-(2-β):ℝ)=β by ring]
   change (J3 P β).re≤_
   rw [Y6 hβ0 hβne,sub_re,hR,
     ←ofReal_one,←ofReal_sub,←Complex.ofReal_div,ofReal_re]
   have hid:(P 1).re/(β-1) = -(P 1).re/((2-β)-1):= by rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
   simp only [ofReal_one,ofReal_re]
   rw [hid,neg_div,sub_neg_eq_add]
   exact add_le_of_nonpos_left hvalue
 have hn (n:ℕ):|Jp H n|≤(A*Q^4)/(3/2)^n:= by
   apply (VY (by norm_num:(0:ℝ)<3/2) hf
     (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
 have hr:= JaW (ε:=ε) hA hQ hQA hz (by linarith only [hβ]) (by linarith only [hβε]) hn
   (by simpa only [Jp,pow_zero,Nat.factorial_zero,cast_one,inv_one,mul_one,iteratedDeriv_zero,one_mul,tsub_le_iff_right] using ha0) han hv
 convert hr using 1
 congr 2
 ring
lemma XV {β:ℝ} (hβ:99/100≤β) (hβ1:β<1) :
   (riemannZeta β).re<0:= by
 have hβ0:0<β:= by linarith only [hβ]
 have hβne:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hβ1,this]
 have hmem:(β:ℂ)∈closedBall 2 (7/4:ℝ):= by
   rw [mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←ofReal_sub,
     norm_real,norm_eq_absR,abs_of_neg (by linarith only [hβ1]:β-2<0)]
   linarith only [hβ]
 have hb:= (re_le_norm (JB β)).trans (Yw hmem)
 rw [VU hβ0 hβne,sub_re,←ofReal_one,
   ←ofReal_sub,←Complex.ofReal_div,ofReal_re] at hb
 have hd:1/(β-1)≤-100:= (div_le_iff_of_neg (by linarith only [hβ1]:β-1<0)).mpr (by linarith only [hβ])
 linarith only [hb,hd]
end
lemma We {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
 apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
 intro n hn
 simp [hn]
lemma Jbl {q r:ℕ} [NeZero q] [NeZero r]
   (χ:Ja q) (ψ:Ja r) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (JX χ ψ) s:= by
 rw [JX,←YL]
 exact LSeriesSummable_mul
   (LSeriesSummable_mul
     (LSeriesSummable_mul (We hs) (ZJ χ hs))
     (ZJ ψ hs)) (ZJ (JO χ ψ) hs)
lemma Jbm {q r:ℕ} [NeZero q] [NeZero r]
   (χ:Ja q) (ψ:Ja r) {s:ℂ} (hs:1<s.re) :
   LSeries (JX χ ψ) s=
     riemannZeta s*(χ.LFunction s*ψ.LFunction s*(JO χ ψ).LFunction s):= by
 have hz:= We hs
 have hχ:= ZJ χ hs
 have hψ:= ZJ ψ hs
 have hp:= ZJ (JO χ ψ) hs
 rw [JX,←YL,
   LSeries_mul' (LSeriesSummable_mul (LSeriesSummable_mul hz hχ) hψ) hp,
   LSeries_mul' (LSeriesSummable_mul hz hχ) hψ,
   LSeries_mul' hz hχ,WE hs,
   Wf χ hs,Wf ψ hs,
   Wf (JO χ ψ) hs]
 ring
lemma VI {q:ℕ} [NeZero q]
   {χ:Ja q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β ε:ℝ} (hβ:99/100≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(4032:ℝ)≤q+1) (hz:∀ x∈Set.Icc β 1,χ.LFunction x≠0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 have hQ:(2:ℝ)≤q+1:= by linarith only [hq]
 have hpow:(q:ℝ)+1≤((q:ℝ)+1)^4:= le_self_pow₀ (by linarith only []) (by norm_num)
 have hv:(riemannZeta β*χ.LFunction β).re≤0:= by
   rw [mul_re,ZH hχ hχ2 (by linarith only [hβ]),mul_zero,sub_zero]
   exact mul_nonpos_of_nonpos_of_nonneg (XV hβ hβ1).le
     (WW hχ hχ2 (by linarith only [hβ]) hβ1.le hz).le
 apply le_trans _ (re_le_norm _)
 apply YX (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
   (differentiable_LFunction hχ).differentiableOn (by positivity)
   (fun s hs=>Yj hχ hs) (by norm_num) hQ
   (by norm_num; exact hq) (by linarith only [hpow]) (by linarith only [hβ]) hβ1 hβε
   (zetaMul_nonneg hχ2)
   (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs=>χ.LSeriesSummable_zetaMul hs))
   (fun s hs=>UB χ hs) hv
   (by simpa using ZH hχ hχ2 (x:=1) zero_lt_one)
lemma Jbk {q r:ℕ} [NeZero q] [NeZero r]
   {χ:Ja q} {ψ:Ja r}
   (hχ:χ≠1) (hψ:ψ≠1) (hp:JO χ ψ≠1)
   {s:ℂ} (hs:s∈closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s*ψ.LFunction s*(JO χ ψ).LFunction s‖≤
     16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2:= by
 have hq0:(0:ℝ)≤q:= cast_nonneg q
 have hr0:(0:ℝ)≤r:= cast_nonneg r
 have hp':= Yj hp hs
 simp only [cast_mul] at hp'
 calc
   _≤(16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)):= by
     simp only [norm_mul]
     gcongr
     · exact Yj hχ hs
     · exact Yj hψ hs
   _≤_:= by nlinarith only [mul_nonneg hq0 hr0]
lemma Ub {q r:ℕ} [NeZero q] [NeZero r]
   {χ:Ja q} {ψ:Ja r}
   (hχ:χ≠1) (hχ2:χ^2=1) (hψ:ψ≠1) (hψ2:ψ^2=1)
   (hp:JO ψ χ≠1) {β ε:ℝ}
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (hq1:(2:ℝ)≤q+1)
   (hz:ψ.LFunction β=0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
     ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(JO ψ χ).LFunction 1‖:= by
 let P:= fun s=>ψ.LFunction s*χ.LFunction s*(JO ψ χ).LFunction s
 have hd:Differentiable ℂ P :=
   ((differentiable_LFunction hψ).mul
     (differentiable_LFunction hχ)).mul
     (differentiable_LFunction hp)
 have hpow:((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
   pow_le_pow_right₀ (by linarith only []) (by norm_num)
 have hb:∀ s∈closedBall (2:ℂ) (7/4:ℝ),
     ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2:= fun s hs=>Jbk hψ hχ hp hs
 have hiψ:(ψ.LFunction 1).im=0:= by simpa using ZH hψ hψ2 (x:=1) zero_lt_one
 have hiχ:(χ.LFunction 1).im=0:= by simpa using ZH hχ hχ2 (x:=1) zero_lt_one
 have hip:((JO ψ χ).LFunction 1).im=0:= by
   simpa using ZH hp (Jbv hψ2 hχ2) (x:=1) zero_lt_one
 have hreal:(P 1).im=0:= by simp [P,mul_im,hiψ,hiχ,hip]
 have hR:= YX (P:=P) (a:=JX ψ χ)
   (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
   hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
   (by linarith only [mulLeft_le hpow (by positivity:(0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
   hβ hβ1 hβε (JaM hψ2 hχ2)
   (by simp only [(YQ ψ χ).map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs=>Jbl ψ χ hs))
   (fun s hs=>Jbm ψ χ hs) (by simp [P,hz]) hreal
 have:= hR.trans (re_le_norm (P 1))
 simpa only [P,norm_mul] using this
lemma X6 {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c Q₀:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 classical
 let β₀:ℝ:= 1-ε/240
 have hβ₀:99/100≤β₀:= by dsimp [β₀]; linarith only [hε1]
 have hβ₀1:β₀<1:= by dsimp [β₀]; linarith only [hε]
 by_cases hex:∃ r:ℕ, ∃ ψ:Ja (r+1),
     ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
 · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩:= hex
   have hβ1:β<1:= lt_of_le_of_ne hβI.2 (by
     intro he
     apply LFunction_apply_one_ne_zero hψ
     simpa [he] using hzero)
   have hβ:99/100≤β:= hβ₀.trans hβI.1
   have hβε:60*(1-β)≤ε/2:= by dsimp [β₀] at hβI; linarith only [hβ1,hβI.1]
   obtain ⟨K,hK,hgrowth⟩:= UW (by linarith only [hβ1,hβε]:0<ε/4)
     (by linarith only [hε1]:ε/4≤1/2)
   let D:ℝ:= 3*((r:ℝ)+3)
   let U:ℝ:= ‖ψ.LFunction 1‖*K*D^(ε/2)
   have hD:0<D:= by dsimp [D]; positivity
   have hU:0<U:= by
     exact mul_pos (mul_pos (norm_pos_iff.mpr (LFunction_apply_one_ne_zero hψ)) hK)
       (rpow_pos_of_pos hD _)
   let c:ℝ:= (1-β)/(2*(2-β))/U
   have hc:0<c:= div_pos (div_pos (by linarith only [hβ1]) (by linarith only [hβ1])) hU
   refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
   intro q _ χ hχprim hχ hχ2 hq
   have hq1:(2:ℝ)≤q+1:= by have:= (le_max_right _ _).trans hq; have:(0:ℝ)≤r:= cast_nonneg r; linarith
   have hqr:r+1≠q:= by
     have hr:= (le_max_right _ _).trans hq
     intro he
     rw [←he] at hr
     push_cast at hr
     linarith only [hr]
   have hp:JO ψ χ≠1 :=
     Vd hψprim hχprim hχ2 hqr
   have hl:= Ub hχ hχ2 hψ hψ2 hp
     (by linarith only [hβ]) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
   have hb:= hgrowth ((r+1)*q) (JO ψ χ) hp 1 (by simp only [one_re,tsub_le_iff_right,le_add_iff_nonneg_right]; linarith only [hβ1,hβε])
   have hQ0:0<(q:ℝ)+1:= by positivity
   have he:2*(ε/4)=ε/2:= by ring
   rw [he] at hb
   have hbase:(((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1):= by push_cast; linarith only [cast_nonneg (α:=ℝ) q,cast_nonneg (α:=ℝ) r]
   have hb':‖(JO ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2):= by
     apply hb.trans
     simp only [norm_one]
     calc
       K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2):= by
         apply mulLeft_le _ hK.le
         apply rpow_le_rpow (by positivity) _ (by linarith only [hβ1,hβε])
         dsimp [D]
         linarith only [hbase]
       _ = _:= by rw [mul_rpow hD.le hQ0.le]; ring
   have hupper:‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(JO ψ χ).LFunction 1‖≤
       U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖:= by
     calc
       _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)):= by gcongr
       _ = _:= by dsimp [U]; ring
   have hlow:= hl.trans hupper
   have hQp:0<((q:ℝ)+1)^(ε/2):= rpow_pos_of_pos hQ0 _
   have hexp:((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)):= by rw [←rpow_add hQ0]; congr 1; ring
   have hfinal:U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
       U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):= by
     calc
       U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
           ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)):= by
         rw [mul_assoc c,hexp]
         dsimp [c]
         field_simp
       _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):= by simpa only [mul_comm,mul_assoc] using hlow
   exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
 · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith only [hβ₀1]) (by linarith only [hβ₀1]),?_⟩
   intro q hq χ hχprim hχ hχ2 hqbig
   apply VI hχ hχ2 hβ₀ hβ₀1
     (by dsimp [β₀]; linarith only [hε]) hqbig
   intro x hx hz
   apply hex
   cases q with
   | zero => exact (NeZero.ne 0 rfl).elim
   | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩
lemma XR {ι:Type*} (S:Finset ι) (f:ι → ℝ)
   (hf:∀ i∈S,0<f i):∃ c:ℝ,0<c∧∀ i∈S,c≤f i:= by
 classical
 induction S using Finset.induction_on with
 | empty=>exact ⟨1,zero_lt_one,by simp⟩
 | @insert a S ha ih =>
   obtain ⟨c,hc,hcb⟩:= ih (fun i hi=>hf i (mem_insert_of_memF hi))
   refine ⟨min c (f a),lt_min hc (hf a (mem_insert_selfF _ _)),?_⟩
   intro i hi
   rcases mem_insertF.mp hi with rfl|hi
   · exact min_le_right _ _
   · exact (min_le_left _ _).trans (hcb i hi)
lemma UV (N:ℕ) :
   ∃ c:ℝ,0<c∧∀ (q:ℕ) [NeZero q] (χ:Ja q),
     q≤N → χ≠1 → c≤‖χ.LFunction 1‖:= by
 classical
 induction N with
 | zero=>exact ⟨1,zero_lt_one,fun q _ χ hq _=>(NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
 | succ N ih =>
   obtain ⟨c,hc,hcb⟩:= ih
   obtain ⟨d,hd,hdb⟩:= XR
     ((univF:Finset (Ja (N+1))).filter (·≠1))
     (fun χ=>‖χ.LFunction 1‖) (fun χ hχ =>
       norm_pos_iff.mpr (LFunction_apply_one_ne_zero (mem_filter.mp hχ).2))
   refine ⟨min c d,lt_min hc hd,?_⟩
   intro q _ χ hq hχ
   rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
   · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
   · exact (min_le_left _ _).trans (hcb q χ hq hχ)
lemma Jcg {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c∧∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 obtain ⟨c,Q₀,hc,hcb⟩:= X6 hε hε1
 obtain ⟨d,hd,hdb⟩:= UV ⌈Q₀⌉₊
 refine ⟨min c d,lt_min hc hd,?_⟩
 intro q _ χ hχp hχ hχ2
 by_cases hq:Q₀≤(q:ℝ)+1
 · exact (mulRight_le (min_le_left _ _) (rpow_nonneg (by positivity) _)).trans
     (hcb q χ hχp hχ hχ2 hq)
 · have hqn:q≤⌈Q₀⌉₊:= by
     have:= le_ceil Q₀
     have:(q:ℝ)≤(⌈Q₀⌉₊:ℝ):= by linarith only [hq,this]
     exact_mod_cast this
   have hp:((q:ℝ)+1)^(-ε)≤1:= Real.rpow_le_one_of_one_le_of_nonpos (by have:= cast_nonneg (α:=ℝ) q; linarith only []) (by linarith only [hε])
   exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
     ((min_le_right _ _).trans (hdb q χ hqn hχ))
section
lemma QC {f:ℕ → ℂ} {q:ℕ} {D:ℝ} (hq:0<q) (hD:0≤D)
   (hp:∀ n,f (q+n)=f n) (hz:∑ n∈range q,f n=0)
   (hb:∀ n,‖f n‖≤D) (N:ℕ):‖∑ n∈range N,f n‖≤q*D:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N<q
   · calc
       _≤∑ n∈range N,‖f n‖:= norm_sum_le _ _
       _≤∑ _n∈range N,D:= sum_le_sum (fun n _=>hb n)
       _=N*D:= by simp
       _≤q*D:= mulRight_le (by exact_mod_cast hN.le) hD
   · have he:q+(N-q)=N:= Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
def Yg {q:ℕ} (χ:Ja q):ℂ :=
 (∑ n∈range q,χ (n:ZMod q))/(q:ℂ)
lemma W3 {q:ℕ} [NeZero q] (χ:Ja q) :
   ‖Yg χ‖≤1:= by
 rw [Yg,norm_div,Complex.norm_natCast]
 apply (div_le_one (by exact_mod_cast NeZero.pos q:(0:ℝ)<q)).mpr
 calc
   _≤∑ n∈range q,‖χ (n:ZMod q)‖:= norm_sum_le _ _
   _≤∑ _n∈range q,(1:ℝ):= sum_le_sum (fun n _=>χ.norm_le_one _)
   _=q:= by simp
lemma JbC {q:ℕ} [NeZero q] {χ:Ja q} (hχ:χ≠1) :
   Yg χ=0:= by simp [Yg,VS hχ]
lemma Vy {q:ℕ} [NeZero q] (χ:Ja q)
   {t:ℝ} (ht:1≤t) :
   ‖Je (JA (fun n=>χ (n:ZMod q))) (Yg χ) t‖≤2*q+3:= by
 let c:= Yg χ
 have hc:‖c‖≤1:= W3 χ
 have hb (n:ℕ):‖χ (n:ZMod q)-c‖≤2:= (norm_sub_le _ _).trans (by linarith only [hc,χ.norm_le_one (n:ZMod q)])
 have hz:∑ n∈range q,(χ (n:ZMod q)-c)=0:= by
   rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
   dsimp [c,Yg]
   have hq:(q:ℂ)≠0:= by exact_mod_cast NeZero.ne q
   field_simp
   ring
 have hr:= QC (NeZero.pos q) (by norm_num:(0:ℝ)≤2)
   (f:=fun n=>χ (n:ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
 have he:∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c) =
     χ (0:ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n:ZMod q)-c):= by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN ⌊t⌋₊)]
   simp only [zero_add,sum_sub_distrib,Finset.mem_Icc,nonpos_iff_eq_zero,one_ne_zero,zero_le,and_true,not_false_eq_true,sum_insert,cast_zero,sum_const,card_insert_of_notMem,Nat.card_Icc,add_tsub_cancel_right,nsmul_eq_mul,Nat.cast_add,cast_one]
   ring
 have ht0:0≤t:= by linarith only [ht]
 have hfloor:‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1:= by
   rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR,
     abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
   have:= lt_floor_add_one t
   linarith only [this]
 have heq:Je (JA (fun n=>χ (n:ZMod q))) c t =
     (∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)):= by
   rw [he]
   simp only [Je,Wj,sum_sub_distrib,sum_const,Nat.card_Icc,
     add_sub_cancelN,nsmul_eq_mul]
   ring
 rw [heq]
 calc
   _≤‖∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
     (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
   _≤(q:ℝ)*2+2+1:= by
     gcongr
     · simpa only [cast_zero] using hb 0
     · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
   _=_:= by ring
lemma W4 {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re) :
   χ.LFunction s=JC (JA (fun n=>χ (n:ZMod q))) (Yg χ) s+
     Yg χ/(s-1):= by
 rw [ZY (J5 (fun n=>χ.norm_le_one _))
   (by positivity:(0:ℝ)≤2*q+3) (fun t ht=>Vy χ ht.le) hs,
   sub_add_cancel,Yv,←χ.LFunction_eq_LSeries hs]
lemma Yi {ε:ℝ} (hε:0<ε) (hε1:ε≤1/2) :
   ∃ K:ℝ,0<K ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q),χ≠1 →
     ∀ s:ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= Z3 hε hε1
 refine ⟨K,hK,?_⟩
 intro q _ χ hχ s hs
 have he:JC (JA (fun n => χ (n:ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith only [hε1,hs]:0<s.re))] with z hz
   exact ZO hχ hz
 rw [←he.deriv_eq]
 have hb:= h _ 0 (q+1) (ZW _) (J5 (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => ZZ hχ t) s hs
 convert hb using 1
 congr 3
 ring
def ZE {q:ℕ} (χ:Ja q):ℂ → ℂ :=
 JC (JA (fun n=>χ (n:ZMod q))) (Yg χ)
lemma W2 {ε:ℝ} (hε:0<ε) (hε1:ε≤1/2) :
   ∃ K:ℝ,1≤K ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q) (t:ℝ),
     (∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖ZE χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
     (χ≠1 → ∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)):= by
 obtain ⟨K₀,hK₀,h₀⟩:= Zx hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= Yi hε hε1
 let K:= 1+K₀*8^(2*ε)+K₁*4^(2*ε)
 have hp₀:0≤K₀*8^(2*ε):= by positivity
 have hp₁:0≤K₁*4^(2*ε):= by positivity
 have hK:1≤K:= by dsimp [K]; linarith only [hp₀,hp₁]
 refine ⟨K,hK,?_⟩
 intro q _ χ t
 have hq:(0:ℝ)≤q:= cast_nonneg q
 have ht:0≤|t|:= abs_nonneg t
 have hp:0≤((q:ℝ)+2)*(|t|+2):= by positivity
 have he:0≤2*ε:= by positivity
 constructor
 · intro s hs hn
   have hb:= h₀ _ (Yg χ) (2*q+3) (ZW _)
     (J5 (fun n => χ.norm_le_one _)) (W3 χ)
     (by positivity) (fun t ht => Vy χ ht) s (by linarith only [he,hs])
   change ‖ZE χ s‖≤_ at hb
   have hb':(2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)):= by
     linarith only [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
   calc
     _ ≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε):= hb
     _ ≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
       mulLeft_le (rpow_le_rpow (by positivity) hb' he) hK₀.le
     _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):= by rw [mul_rpow (by norm_num) hp]; ring
     _ ≤ _:= by gcongr; dsimp [K]; linarith only [hp₁]
 · intro hχ s hs hn
   have hb:= h₁ q χ hχ s (by linarith only [he,hs])
   have hb':(q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)):= by
     linarith only [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hn)]
   calc
     _ ≤ K₁*((q+2)*(‖s‖+2))^(2*ε):= hb
     _ ≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
       mulLeft_le (rpow_le_rpow (by positivity) hb' he) hK₁.le
     _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):= by rw [mul_rpow (by norm_num) hp]; ring
     _ ≤ _:= by gcongr; dsimp [K]; linarith only [hp₀]
lemma YH {f:ℂ → ℂ} {t D:ℝ} (hf:Differentiable ℂ f)
   (hb:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤D)
   {z w:ℂ} (hz:1 ≤ z.re) (hw:1 ≤ w.re)
   (hzn:‖z‖+2≤4*(|t|+2)) (hwn:‖w‖+2≤4*(|t|+2)) :
   ‖f z-f w‖≤D*‖z-w‖:= by
 let S:= {s:ℂ | 1 ≤ s.re} ∩ closedBall 0 (4*(|t|+2)-2)
 have hS:Convex ℝ S:= (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
     ⟨hw,by simp only [mem_closedBall,dist_zero_right]; linarith only [hwn]⟩
     ⟨hz,by simp only [mem_closedBall,dist_zero_right]; linarith only [hzn]⟩
 intro s hs
 exact hb s hs.1 (by have:= hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith only [this])
end
lemma Vj {a D E:ℝ} (ha:0≤a) (hD:1≤D) (hE:1≤E)
   (h:∀ δ:ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
   1/(256*D^6*E)≤a:= by
 have hD0:0<D:= by linarith only [hD]
 have hE0:0<E:= by linarith only [hE]
 let δ:= 1/(256*D^7*E)
 have hδ:0<δ:= by dsimp [δ]; positivity
 have hδ1:δ≤1:= by
   have hp:(1:ℝ)≤D^7:= one_le_pow₀ hD
   have hp':(1:ℝ)≤D^7*E:= one_le_mul_of_one_le_of_one_le hp hE
   dsimp [δ]
   apply (div_le_one (by positivity)).mpr
   linarith only [hp']
 have he:1/(256*D^6*E)=D*δ:= by dsimp [δ]; field_simp
 rw [he]
 by_contra! han
 have hb:a+D*δ≤2*D*δ:= by linarith only [han]
 have hh:= h δ hδ hδ1
 have hu:(2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E:= by gcongr
 have hv:(2*D/δ)^3*(2*D*δ)^4*E=1/2:= by dsimp [δ]; field_simp; norm_num
 rw [hv] at hu
 linarith only [hh,hu]
lemma JR {δ t u:ℝ} (hδ:0≤δ) (hδ1:δ≤1) (hu:|u|≤2*|t|) :
   ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2):= by
 have h:= Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
 simp only [add_re,Complex.one_re,ofReal_re,mul_re,I_re,
   I_im,ofReal_im,mul_zero,zero_mul,sub_self,add_zero,add_im,
   Complex.one_im,mul_im,one_mul,zero_add] at h
 rw [abs_of_nonneg (by linarith only [hδ]:(0:ℝ)≤1+δ)] at h
 linarith only [hδ1,hu,h,abs_nonneg t]
lemma J0 {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re) :
   ‖χ.LFunction s‖≤‖ZE χ s‖+1/‖s-1‖:= by
 rw [W4 χ hs]
 apply (norm_add_le _ _).trans
 dsimp [ZE]
 apply add_le_add le_rfl
 rw [norm_div]
 exact divRight_le (W3 χ) (norm_nonneg _)
lemma Uz {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) {s:ℂ} (hs:0<s.re):ZE χ s=χ.LFunction s:= by
 rw [ZE,JbC hχ,ZO hχ hs]
lemma Ut {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) {t c K P:ℝ} (hc:0<c) (_hc1:c≤1) (hK:1≤K) (hP:1≤P)
   (hr:∀ ψ:Ja q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖ZE ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖) :
   min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖:= by
 have hK0:0<K:= by linarith only [hK]
 have hP0:0<P:= by linarith only [hP]
 have hhc:0<K+K/c:= by positivity
 have hKP:1≤K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
   simpa only [ofReal_zero,add_zero] using JR (t := t) (u := t) (δ := 0) le_rfl zero_le_one (by linarith only [abs_nonneg t])
 have hn1:‖(1:ℂ)‖+2≤4*(|t|+2):= by norm_num; linarith only [abs_nonneg t]
 by_cases hsmall:χ^2=1 ∧ |t|≤c/(2*K*P^2)
 · have hdiff:= YH (differentiable_LFunction hχ) hd
     (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
   have hnorm:‖(1:ℂ)-(1+I*t)‖=|t|:= by
     rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,Complex.norm_I,one_mul,
       norm_real,norm_eq_absR]
   rw [hnorm] at hdiff
   have hdiff':‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤c/(2*P):= by
     calc
       _ ≤ K*P*|t|:= hdiff
       _ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le hsmall.2 (by positivity)
       _ = _:= by field_simp
   have hval:c/(2*P)≤‖χ.LFunction (1+I*t)‖:= by
     have htri:= norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
     rw [sub_add_cancel] at htri
     have he:c/P=2*(c/(2*P)):= by ring
     have hsi':= hsi hsmall.1
     rw [he] at hsi'
     linarith only [hdiff',htri,hsi']
   have hP8:P≤P^8:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
   calc
     _ ≤ (c/2)/P^8:= divRight_le (min_le_left _ _) (by positivity)
     _ ≤ (c/2)/P:= divLeft_le (by positivity) hP0 hP8
     _ = c/(2*P):= by ring
     _ ≤ _:= hval
 · have hLo:1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖:= by
     apply Vj (norm_nonneg _) hKP
       (one_le_mul_of_one_le_of_one_le (by linarith only [hK,div_pos hK0 hc]) (one_le_pow₀ hP))
     intro δ hδ hδ1
     have hrδ:((1:ℂ)+δ+I*t).re=1+δ:= by simp
     have hrδ2:((1:ℂ)+δ+2*I*t).re=1+δ:= by simp
     have hnδ:= JR hδ.le hδ1 (t:=t) (u:=t) (by linarith only [abs_nonneg t])
     have hnδ2:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         JR hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hL0:‖LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ:= by
       have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):= by simpa only [ofReal_zero,mul_zero,add_zero] using JR hδ.le hδ1 (t := t) (u := 0) (by simp)
       have hreg:= hr (1:Ja q) (1+δ) (by simp; linarith only [hδ]) hn
       have hp:= J0 (1:Ja q)
         (s:=1+δ) (by simp; linarith only [hδ])
       have hden:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
       rw [hden] at hp
       change ‖charL (1:Ja q) (1+δ)‖≤_
       apply (hp.trans (add_le_add hreg le_rfl)).trans
       apply (le_div_iff₀ hδ).mpr
       have hd:(K*P)*δ≤K*P:= mul_le_of_le_one_right (by positivity) hδ1
       field_simp
       linarith only [hKP,hd]
     have hLχ:‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ:= by
       have hl:= YH (differentiable_LFunction hχ) hd
         (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith only [hδ]) (by simp) hnδ hn0
       have hden:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:= by
         rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,abs_of_pos hδ]
       rw [hden] at hl
       have ht:= norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
       rw [sub_add_cancel] at ht
       linarith only [hl,ht]
     have hL2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2:= by
       by_cases hχ2:χ^2=1
       · have ht:c/(2*K*P^2)< |t|:= lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
         have ht0:0< |t|:= (by positivity:0<c/(2*K*P^2)).trans ht
         have hp:= J0 (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith only [hδ])
         have hn:2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖:= by
           have h:= abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
           simpa only [ge_iff_le,sub_im,add_im,one_im,ofReal_im,add_zero,mul_im,mul_re,re_ofNat,I_re,mul_zero,im_ofNat,I_im,mul_one,sub_self,ofReal_re,zero_add,sub_zero,abs_mul,Nat.abs_ofNat] using h
         have hfrac:1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c:= by
           apply (divLeft_le zero_le_one (by positivity:0<2*|t|) hn).trans
           apply (div_le_iff₀ (by positivity:0<2*|t|)).mpr
           have ht':= (div_lt_iff₀ (by positivity:0<2*K*P^2)).mp ht
           rw [div_mul_eq_mul_div]
           apply (le_div_iff₀ hc).mpr
           linarith only [ht']
         have hreg:= hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith only [hδ]) hnδ2
         have hP2:P≤P^2:= by nlinarith only [hP]
         have h:= hp.trans (add_le_add hreg hfrac)
         apply h.trans
         calc
           K*P+K*P^2/c ≤ K*P^2+K*P^2/c:= add_le_add (mulLeft_le hP2 hK0.le) le_rfl
           _ = _:= by ring
       · have hreg:= hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith only [hδ]) hnδ2
         rw [Uz hχ2 (by rw [hrδ2]; linarith only [hδ])] at hreg
         have hP2:P≤P^2:= by nlinarith only [hP]
         exact hreg.trans (by nlinarith only [mulLeft_le hP2 hK0.le,div_pos hK0 hc])
     have hprod:= χ.norm_LFunction_product_ge_one hδ t
     simp only [norm_mul,norm_pow] at hprod
     exact hprod.trans (by gcongr)
   calc
     _ ≤ (1/(256*K^6*(K+K/c)))/P^8:= divRight_le (min_le_right _ _) (by positivity)
     _ = 1/(256*(K*P)^6*((K+K/c)*P^2)):= by field_simp
     _ ≤ _:= hLo
lemma Q0 {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → ∀ t:ℝ,
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖:= by
 obtain ⟨K,hK,hgrowth⟩:= W2 (by linarith only [hε]:0<ε/16) (by linarith only [hε1]:ε/16≤1/2)
 obtain ⟨c₀,hc₀,hsiegel⟩:= Jcg (by linarith only [hε]:0<ε/8) (by linarith only [hε1]:ε/8≤1)
 let c:= min c₀ 1
 have hc:0<c:= lt_min hc₀ zero_lt_one
 have hc1:c≤1:= min_le_right _ _
 let d:= min (c/2) (1/(256*K^6*(K+K/c)))
 have hK0:0<K:= by linarith only [hK]
 have hd:0<d:= by dsimp [d]; positivity
 refine ⟨d,hd,?_⟩
 intro q _ χ hχp hχ t
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^(ε/8)
 have hX:1≤X:= by dsimp [X]; nlinarith only [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:= by linarith only [hX]
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/16)=ε/8:= by ring
 have hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖:= by
   intro hχ2
   have hq:(q:ℝ)+1≤X:= by dsimp [X]; nlinarith only [cast_nonneg (α:=ℝ) q,abs_nonneg t]
   calc
     c/P = c*X^(-(ε/8)):= by rw [rpow_neg hX0.le]; rfl
     _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)):= by
       apply mul_le_mul (min_le_left _ _) (rpow_le_rpow_of_nonpos (by positivity) hq (by linarith only [hε]))
         (rpow_nonneg hX0.le _) hc₀.le
     _ ≤ _:= hsiegel q χ hχp hχ hχ2
 have hh:= Ut hχ hc hc1 hK hP
   (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
   (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
 have hP8:P^8=X^ε:= by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le]
   congr 1
   norm_num
 change d/P^8≤_ at hh
 rw [hP8] at hh
 change d*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
lemma VT {q:ℕ} [NeZero q] (χ:Ja q)
   {t K P δ:ℝ} (hK:1≤K) (hP:1≤P) (hδ:0<δ) (hδ1:δ≤1)
   (hr:∀ ψ:Ja q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖ZE ψ s‖≤K*P) :
   δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖:= by
 have hKP:1≤K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hKP0:0<K*P:= by linarith only [hKP]
 have hb (ψ:Ja q) (u:ℝ) (hu:|u|≤2*|t|) :
     ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ:= by
   have hp:= J0 ψ (s:=1+δ+I*u) (by simp; linarith only [hδ])
   have hn:δ≤‖(1:ℂ)+δ+I*u-1‖:= by simpa only [sub_re,add_re,one_re,ofReal_re,mul_re,I_re,zero_mul,I_im,ofReal_im,mul_zero,sub_self,add_zero,add_sub_cancel_left] using re_le_norm ((1 : ℂ) + δ + I * u - 1)
   have hreg:= hr ψ (1+δ+I*u) (by simp; linarith only [hδ]) (JR hδ.le hδ1 hu)
   have hfrac:= divLeft_le zero_le_one hδ hn
   apply (hp.trans (add_le_add hreg hfrac)).trans
   apply (le_div_iff₀ hδ).mpr
   have hd:= mul_le_of_le_one_right hKP0.le hδ1
   have he:(K*P+1/δ)*δ=K*P*δ+1:= by field_simp
   rw [he]
   linarith only [hKP,hd]
 have h0:‖LFunctionTrivChar q (1+δ)‖≤2*K*P/δ:= by simpa using hb (1:Ja q) 0 (by simp)
 have h2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ:= by
   simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
 have hh:= χ.norm_LFunction_product_ge_one hδ t
 simp only [norm_mul,norm_pow] at hh
 have hu:1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ):= hh.trans (by gcongr)
 have hp:(1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4:= by convert hu using 1 <;> ring
 have hv:= le_of_pow_le_pow_left₀ (by norm_num:(4:ℕ)≠0) (by positivity) hp
 apply (div_le_iff₀ (by positivity:0<2*K*P)).mpr
 have he:(2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ:= by ring
 rw [he] at hv
 simpa only [one_mul] using (le_div_iff₀ hδ).mp hv
lemma V7 {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) {t c K P δ:ℝ} (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:Ja q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖ZE ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (hl:c/P≤‖χ.LFunction (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖:= by
 have hK0:0<K:= by linarith only [hK]
 have hP0:0<P:= by linarith only [hP]
 by_cases hnear:δ≤c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa only [ofReal_zero,add_zero] using JR (t := t) (u := t) (δ := 0) le_rfl zero_le_one (by linarith only [abs_nonneg t])
   have hnδ:= JR hδ hδ1 (t:=t) (u:=t) (by linarith only [abs_nonneg t])
   have hdif:= YH (differentiable_LFunction hχ) hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith only [hδ]) hn0 hnδ
   have hnorm:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:= by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,abs_of_nonneg hδ]
   rw [hnorm] at hdif
   have hdb:‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤c/(2*P):= by
     apply hdif.trans
     calc
       K*P*δ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le hnear (by positivity)
       _ = _:= by field_simp
   have htri:= norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
   rw [sub_add_cancel] at htri
   have hva:c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖:= by
     have he:c/P=2*(c/(2*P)):= by ring
     rw [he] at hl
     linarith only [hl,hdb,htri]
   apply le_trans ?_ hva
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have hP3:P≤P^3:= by simpa only [pow_one] using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 3 by norm_num)
   have hK2:1≤K^2:= one_le_pow₀ hK
   nlinarith only [hP0,hK2,mulLeft_le hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 · have hδ0:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
   apply le_trans ?_ (VT χ hK hP hδ0 hδ1 hr)
   calc
     (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _ ≤ δ/(2*K*P):= divRight_le (le_of_not_ge hnear) (by positivity)
lemma QE {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ, 1≤σ → σ≤2 →
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= W2 (by linarith only [hε]:0<ε/6) (by linarith only [hε1]:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= Q0 (by linarith only [hε]:0<ε/3) (by linarith only [hε1]:ε/3≤1)
 have hK0:0<K:= by linarith only [hK]
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^(ε/3)
 have hX:1≤X:= by dsimp [X]; nlinarith only [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:= by linarith only [hX]
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:= by ring
 have hl':c/P≤‖χ.LFunction (1+I*t)‖:= by
   have hh:= hl q χ hχp hχ t
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
 have hb:= V7 hχ hc hK hP (δ:=σ-1) (by linarith only [hσ]) (by linarith only [hσ2])
   (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
   (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
 have hP3:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb
lemma Ug {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖JB s‖ ≤ K*(‖s‖+2)^(2*ε) ∧
     ‖deriv JB s‖ ≤ K*(‖s‖+2)^(2*ε):= by
 obtain ⟨K₀,hK₀,h₀⟩:= Zx hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= Z3 hε hε1
 let K:= 1+(K₀+K₁)*2^(2*ε)
 have hK:1 ≤ K:= by dsimp [K]; linarith only [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro s hs
 have hb₀:= h₀ _ 1 1 (ZW _) (J5 (by simp))
   (by simp) zero_le_one (fun t ht => Z8 ht) s (by linarith only [hε,hs])
 have hb₁:= h₁ _ 1 1 (ZW _) (J5 (by simp))
   (by simp) zero_le_one (fun t ht => Z8 ht) s hs
 change ‖JB s‖ ≤ _ at hb₀
 change ‖deriv JB s‖ ≤ _ at hb₁
 norm_num only [one_add_one_eq_two] at hb₀ hb₁
 rw [mul_rpow (by norm_num) (by positivity)] at hb₀ hb₁
 constructor
 · apply hb₀.trans
   have hc:K₀*2^(2*ε) ≤ K:= by dsimp [K]; nlinarith only [hK₁,rpow_pos_of_pos (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
 · apply hb₁.trans
   have hc:K₁*2^(2*ε) ≤ K:= by dsimp [K]; nlinarith only [hK₀,rpow_pos_of_pos (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
lemma Xs {s:ℂ} (hs:0<s.re) (hs1:s≠1) :
   deriv riemannZeta s=deriv JB s-1/(s-1)^2:= by
 have he:riemannZeta =ᶠ[𝓝 s] fun z=>JB z+1/(z-1):= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
     eventually_ne_nhds hs1] with z hz hz1
   rw [VU hz hz1,sub_add_cancel]
 rw [he.deriv_eq]
 have hd:= (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
 have hh:= (Yn hs).hasDerivAt.add hd
 simpa only [Pi.add_def,Pi.div_def,id_eq,zero_mul,one_mul,zero_sub,neg_div,sub_eq_add_neg,zero_add] using hh.deriv
lemma YN {f:ℂ → ℂ} {t D:ℝ}
   (hf:∀ s:ℂ, 1 ≤ s.re → s.im=t → DifferentiableAt ℂ f s)
   (hb:∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv f s‖ ≤ D)
   {z w:ℂ} (hz:1≤z.re) (hw:1≤w.re) (hzt:z.im=t) (hwt:w.im=t)
   (hzn:‖z‖+2≤4*(|t|+2)) (hwn:‖w‖+2≤4*(|t|+2)) :
   ‖f z-f w‖ ≤ D*‖z-w‖:= by
 let S:= ({s:ℂ | 1 ≤ s.re} ∩ {s:ℂ | s.im=t}) ∩ closedBall 0 (4*(|t|+2)-2)
 have hi:Convex ℝ {s:ℂ | s.im=t}:= convex_hyperplane (.mk add_im Complex.smul_im) t
 have hS:Convex ℝ S:= ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz=>hf z hz.1.1 hz.1.2) ?_ hS
   ⟨⟨hw,hwt⟩,by simp [mem_closedBall,dist_zero_right]; linarith only [hwn]⟩
   ⟨⟨hz,hzt⟩,by simp only [mem_closedBall,dist_zero_right]; linarith only [hzn]⟩
 intro s hs
 exact hb s hs.1.1 hs.1.2 (by have:= hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith only [this])
lemma W5 {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ t:ℝ, 1 ≤ |t| →
     (∀ ψ:Ja 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖ZE ψ s‖ ≤ K*(|t|+2)^(2*ε)) ∧
     (∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖deriv riemannZeta s‖ ≤ K*(|t|+2)^(2*ε)):= by
 obtain ⟨K₀,hK₀,h₀⟩:= W2 hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= Ug hε hε1
 let K:= K₀*3^(2*ε)+K₁*4^(2*ε)+1
 have hK₀':0 < K₀:= by linarith only [hK₀]
 have hK₁':0 < K₁:= by linarith only [hK₁]
 have hK:1 ≤ K:= by dsimp [K]; linarith only [show 0 < K₀*3^(2*ε) by positivity, show 0 < K₁*4^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro t ht
 have hP:1 ≤ (|t|+2)^(2*ε):= one_le_rpow (by linarith only [abs_nonneg t]) (by positivity)
 constructor
 · intro ψ s hs hn
   have hb:= (h₀ 1 ψ t).1 s hs hn
   norm_num only [cast_one,show (1:ℝ)+2=3 by norm_num] at hb
   rw [mul_rpow (by norm_num) (by positivity)] at hb
   apply hb.trans
   have hc:K₀*3^(2*ε) ≤ K:= by dsimp [K]; linarith only [show 0 < K₁*4^(2*ε) by positivity]
   convert mulRight_le hc (by positivity:0 ≤ (|t|+2)^(2*ε)) using 1
   ring
 · intro s hs him hn
   have hs1:s≠1:= by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
   have hd:= (h₁ s (by linarith only [hε,hs])).2
   have hden:1 ≤ ‖s-1‖:= by
     have h:= abs_im_le_norm (s-1)
     simp only [Complex.sub_im,Complex.one_im,sub_zero,him] at h
     exact ht.trans h
   have hfrac:‖(1:ℂ)/(s-1)^2‖ ≤ 1:= by
     simp only [norm_div,norm_one,norm_pow]
     exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
   rw [Xs (by linarith only [hs]) hs1]
   apply (norm_sub_le _ _).trans
   have hnorm:= rpow_le_rpow (by positivity:0 ≤ ‖s‖+2) hn (by positivity:0 ≤ 2*ε)
   rw [mul_rpow (by norm_num) (by positivity)] at hnorm
   have hc:K₁*4^(2*ε)+1 ≤ K:= by dsimp [K]; linarith only [show 0 < K₀*3^(2*ε) by positivity]
   calc
     _ ≤ K₁*(‖s‖+2)^(2*ε)+1:= add_le_add hd hfrac
     _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε):= by nlinarith only [hK₁',hP,hnorm]
     _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
lemma Ql {t K P:ℝ} (ht:1 ≤ |t|) (hK:1 ≤ K) (hP:1 ≤ P)
   (hr:∀ ψ:Ja 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
     ‖ZE ψ s‖ ≤ K*P)
   (hd:∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P) :
   (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖:= by
 have hK0:0 < K:= by linarith only [hK]
 have hP0:0 < P:= by linarith only [hP]
 have hKP:1 ≤ K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hh:1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖:= by
   apply Vj (norm_nonneg _) hKP (by linarith only [hKP])
   intro δ hδ hδ1
   have hn0:‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2):= by
     simpa only [ofReal_zero,add_zero] using JR (t := t) (u := t) (δ := 0) le_rfl zero_le_one (by linarith only [abs_nonneg t])
   have hnδ:= JR hδ.le hδ1 (t:=t) (u:=t) (by linarith only [abs_nonneg t])
   have hL0:‖LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ:= by
     have hn:‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2):= by simpa using JR hδ.le hδ1 (t:=t) (u:=0) (by simp)
     have hreg:= hr 1 (1+δ) (by simp; linarith only [hδ]) hn
     have hp:= J0 (1:Ja 1)
       (s:=1+δ) (by simp; linarith only [hδ])
     have hden:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hp
     change ‖charL (1:Ja 1) (1+δ)‖ ≤ _
     apply (hp.trans (add_le_add hreg le_rfl)).trans
     apply (le_div_iff₀ hδ).mpr
     have hd:= mul_le_of_le_one_right (by positivity:0 ≤ K*P) hδ1
     field_simp
     linarith only [hKP,hd]
   have hL1:‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ:= by
     have hf (s:ℂ) (_hs:1 ≤ s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:= by
       apply differentiableAt_riemannZeta
       intro hs
       simp [hs] at him
       rw [←him] at ht
       norm_num at ht
     have hl:= YN hf hd (z:=1+δ+I*t) (w:=1+I*t)
       (by simp; linarith only [hδ]) (by simp) (by simp) (by simp) hnδ hn0
     have hden:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:= by rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hl
     have hh:= norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
     rw [sub_add_cancel] at hh
     linarith only [hl,hh]
   have hL2:‖riemannZeta (1+δ+2*I*t)‖ ≤ 2*K*P:= by
     have hn:‖(1:ℂ)+δ+2*I*t‖+2 ≤ 4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         JR hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hp:= J0 (1:Ja 1)
       (s:=1+δ+2*I*t) (by simp; linarith only [hδ])
     rw [LFunction_modOne_eq] at hp
     have hreg:= hr 1 (1+δ+2*I*t) (by simp; linarith only [hδ]) hn
     have hden:1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖:= by
       have hb:= abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
       simp [abs_mul] at hb
       linarith only [ht,hb]
     have hfrac:1/‖(1:ℂ)+δ+2*I*t-1‖ ≤ 1:= div_le_one_of_le₀ hden (norm_nonneg _)
     linarith only [hKP,hp,hreg,hfrac]
   have hprod:= (1:Ja 1).norm_LFunction_product_ge_one hδ t
   simp only [one_pow,LFunction_modOne_eq,norm_mul,norm_pow] at hprod
   have hL0':‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ:= by simpa only [LFunctionTrivChar,LFunction_modOne_eq] using hL0
   exact hprod.trans (by gcongr)
 convert hh using 1
 field_simp
 ring
lemma XW {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c∧∀ t:ℝ,1≤|t| →
     c*(|t|+2)^(-ε)≤‖riemannZeta (1+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= W5 (by linarith only [hε]:0 < ε/14) (by linarith only [hε1]:ε/14 ≤ 1/2)
 have hK0:0<K:= by linarith only [hK]
 refine ⟨1/(512*K^7),by positivity,?_⟩
 intro t ht
 let P:ℝ:= (|t|+2)^(ε/7)
 have hP:1≤P:= one_le_rpow (by linarith only [abs_nonneg t]) (by positivity)
 have he:2*(ε/14)=ε/7:= by ring
 have hh:= Ql ht hK hP
   (fun ψ s hs hn=>by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn=>by simpa only [he] using (hg t ht).2 s hs him hn)
 have hP7:P^7=(|t|+2)^ε:= by
   dsimp [P]
   rw [←rpow_mul_natCast (by positivity:0≤|t|+2)]
   congr 1
   norm_num
 rw [hP7] at hh
 simpa only [rpow_neg (by positivity:0≤|t|+2),div_eq_mul_inv] using hh
lemma U7 {t c K P δ:ℝ} (ht:1≤|t|) (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:Ja 1,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖ZE ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
   (hl:c/P≤‖riemannZeta (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖:= by
 have hK0:0<K:= by linarith only [hK]
 have hP0:0<P:= by linarith only [hP]
 by_cases hnear:δ≤c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa only [ofReal_zero,add_zero] using JR (t := t) (u := t) (δ := 0) le_rfl zero_le_one (by linarith only [abs_nonneg t])
   have hnδ:= JR hδ hδ1 (t:=t) (u:=t) (by linarith only [abs_nonneg t])
   have hf (s:ℂ) (_hs:1 ≤ s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:= by
     apply differentiableAt_riemannZeta
     intro hs
     simp [hs] at him
     rw [←him] at ht
     norm_num at ht
   have hdif:= YN hf hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith only [hδ]) (by simp) (by simp) hn0 hnδ
   have hnorm:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:= by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,abs_of_nonneg hδ]
   rw [hnorm] at hdif
   have hdb:‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P):= by
     apply hdif.trans
     calc
       K*P*δ≤K*P*(c/(2*K*P^2)):= mulLeft_le hnear (by positivity)
       _=_:= by field_simp
   have htri:= norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
   rw [sub_add_cancel] at htri
   have hva:c/(2*P)≤‖riemannZeta (1+δ+I*t)‖:= by
     have he:c/P=2*(c/(2*P)):= by ring
     rw [he] at hl
     linarith only [hl,hdb,htri]
   apply le_trans ?_ hva
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have hP3:P≤P^3:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have hK2:1≤K^2:= one_le_pow₀ hK
   nlinarith only [hP0,hK2,mulLeft_le hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 · have hδ0:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
   have hInt:= VT (1:Ja 1) hK hP hδ0 hδ1 hr
   rw [LFunction_modOne_eq] at hInt
   apply le_trans ?_ hInt
   calc
     (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _≤δ/(2*K*P):= divRight_le (le_of_not_ge hnear) (by positivity)
lemma Xr {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ σ t:ℝ, 1≤σ → σ≤2 → 1 ≤ |t| →
       c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= W5 (by linarith only [hε]:0<ε/6) (by linarith only [hε1]:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= XW (by linarith only [hε]:0<ε/3) (by linarith only [hε1]:ε/3≤1)
 have hK0:0<K:= by linarith only [hK]
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro σ t hσ hσ2 ht
 let X:ℝ:= (|t|+2)
 let P:ℝ:= X^(ε/3)
 have hX:1≤X:= by dsimp [X]; linarith only [abs_nonneg t]
 have hX0:0<X:= by linarith only [hX]
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:= by ring
 have hl':c/P≤‖riemannZeta (1+I*t)‖:= by
   have hh:= hl t ht
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
 have hb:= U7 ht hc hK hP (δ:=σ-1) (by linarith only [hσ]) (by linarith only [hσ2])
   (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
 have hP3:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb
lemma UG {s:ℂ} (hs:0<s.re) :
   deriv (Jd (1:Ja 1)) s=JB s+(s-1)*deriv JB s:= by
 have he:Jd (1:Ja 1) =ᶠ[𝓝 s] (fun z=>(z-1)*JB z+1):= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
   simpa only [Jd,ite_true] using Uq hz
 have hh:= (((hasDerivAt_id s).sub_const 1).mul (Yn hs).hasDerivAt).add_const 1
 rw [he.deriv_eq]
 simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv
lemma Xh {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ K:ℝ, 0 < K ∧ ∀ s:ℂ, 1-ε/4 ≤ s.re →
     ‖deriv (Jd (1:Ja 1)) s‖≤K*(‖s‖+2)*(‖s‖+2)^ε:= by
 obtain ⟨K,hK,hb⟩:= Ug (by linarith only [hε]:0 < ε/2) (by linarith only [hε1]:ε/2 ≤ 1/2)
 have hK0:0<K:= by linarith only [hK]
 refine ⟨K,hK0,?_⟩
 intro s hs
 obtain ⟨hl,hd⟩:= hb s (by linarith only [hs])
 rw [show 2*(ε/2)=ε by ring] at hl hd
 rw [UG (by linarith only [hε1,hs])]
 have hn:‖s-1‖≤‖s‖+1:= by simpa using norm_sub_le s 1
 calc
   _≤‖JB s‖+‖s-1‖*‖deriv JB s‖:= by
     apply (norm_add_le _ _).trans_eq
     rw [norm_mul]
   _≤K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε):= by gcongr
   _=_:= by ring
lemma XJ {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1) :
   ∃ c:ℝ, 0 < c ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
     c*(|t|+2)/((|t|+2)^ε) ≤ ‖Jd (1:Ja 1) (σ+I*t)‖:= by
 obtain ⟨c₀,hc₀,hl⟩:= Xr hε hε1
 let F:= Jd (1:Ja 1)
 let S:Set ℂ:= (fun p:ℝ×ℝ => (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
 have hS:IsCompact S:= (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
 have hmem (z:ℂ):z∈S ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1:= by
   constructor
   · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
     simpa only [add_re,ofReal_re,mul_re,I_re,zero_mul,I_im,ofReal_im,mul_zero,sub_self,add_zero,add_im,mul_im,one_mul,zero_add,abs_le,Set.mem_Icc,and_assoc] using And.intro hu hv
   · rintro ⟨h₁,h₂,h₃⟩
     refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
     simpa only [mul_comm] using Complex.re_add_im z
 have hc:ContinuousOn (fun z => (F z)⁻¹) S:= by
   intro z hz
   exact (((WG 1).continuous.continuousAt).inv₀
     (YV 1 ((hmem z).mp hz).1)).continuousWithinAt
 obtain ⟨M,hM⟩:= hS.exists_bound_of_continuousOn hc
 let D:= max M 1
 have hD:0 < D:= lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 let c:= min (c₀/3) (1/(3*D))
 have hc:0 < c:= by dsimp [c]; positivity
 refine ⟨c,hc,?_⟩
 intro σ t hσ hσ2
 let z:ℂ:= (σ:ℂ)+I*t
 have hz:1 ≤ z.re:= by simpa [z] using hσ
 have hT:1 ≤ |t|+2:= by linarith only [abs_nonneg t]
 have hP:1 ≤ (|t|+2)^ε:= one_le_rpow hT hε.le
 by_cases ht:1 ≤ |t|
 · have hz1:z≠1:= by intro hh; have hi:= congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
   have he:F z=(z-1)*riemannZeta z:= by
     simp only [F,Jd,ite_true,LFunctionTrivChar₁,update_of_ne hz1,
       LFunctionTrivChar,LFunction_modOne_eq]
   have hnorm:(|t|+2)/3 ≤ ‖z-1‖:= by
     have hi:= abs_im_le_norm (z-1)
     simp [z] at hi
     linarith only [ht,hi]
   have hlow:= hl σ t hσ hσ2 ht
   rw [rpow_neg (by positivity:0 ≤ |t|+2),←div_eq_mul_inv] at hlow
   change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
   rw [he,norm_mul]
   calc
     _ ≤ (c₀/3)*(|t|+2)/(|t|+2)^ε:= divRight_le
       (mulRight_le (min_le_left _ _) (by positivity)) (by positivity)
     _ = ((|t|+2)/3)*(c₀/(|t|+2)^ε):= by ring
     _ ≤ _:= mul_le_mul hnorm hlow (by positivity) (norm_nonneg _)
 · have ht1:|t| ≤ 1:= le_of_not_ge ht
   have hzS:z∈S:= (hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
   have hb:= (hM z hzS).trans (le_max_left M 1)
   have hn:0 < ‖F z‖:= norm_pos_iff.mpr (YV 1 hz)
   rw [norm_inv,inv_eq_one_div] at hb
   have hlow:1/D ≤ ‖F z‖:= by
     apply (div_le_iff₀ hD).mpr
     have hh:= (div_le_iff₀ hn).mp hb
     linarith only [hh]
   change c*(|t|+2)/(|t|+2)^ε ≤ ‖F z‖
   apply le_trans ?_ hlow
   calc
     _ ≤ c*(|t|+2):= div_le_self (by positivity) hP
     _ ≤ (1/(3*D))*3:= mul_le_mul (min_le_right _ _) (by linarith only [ht1]) (by positivity) (by positivity)
     _ = 1/D:= by ring
def JW (f:ℂ → ℂ) (s:ℂ):ℂ:= (-deriv f s/f s)/(s*(s+1))
lemma Va {z w:ℂ} {r:ℝ} (hz:1≤ z.re) (hr:r≤1/4)
   (hw:w∈closedBall z r) :
   w≠0∧w+1≠0∧(|z.im|+2)^2≤16*‖w‖*‖w+1‖:= by
 have hd:‖w-z‖≤r:= by simpa only [mem_closedBall,dist_eq_norm] using hw
 have hre:= re_le_norm (z-w)
 rw [sub_re,norm_sub_rev] at hre
 have hwre:3/4≤w.re:= by linarith only [hz,hr,hd,hre]
 have hw0:w≠0:= by intro h; simp [h] at hwre; norm_num at hwre
 have hw1:w+1≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp only [add_re,one_re,zero_re] at this
   linarith only [hwre,this]
 have hna:3/4≤‖w‖:= hwre.trans (re_le_norm w)
 have hnb:3/4≤‖w+1‖:= by
   have h:= re_le_norm (w+1)
   simp only [add_re,Complex.one_re] at h
   linarith only [hwre,h]
 have ha:|z.im|≤‖w‖+r:= by
   have ht:= norm_add_le (z-w) w
   rw [sub_add_cancel,norm_sub_rev] at ht
   linarith only [hd,ht,abs_im_le_norm z]
 have hb:|z.im|≤‖w+1‖+r:= by
   have ht:= norm_add_le (z-w) (w+1)
   rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
   have hi:= abs_im_le_norm (z+1)
   simp only [add_im,Complex.one_im,add_zero] at hi
   linarith only [hd,ht,hi]
 have ha':|z.im|+2≤4*‖w‖:= by linarith only [hr,hna,ha]
 have hb':|z.im|+2≤4*‖w+1‖:= by linarith only [hr,hnb,hb]
 refine ⟨hw0,hw1,?_⟩
 have hp:= mul_le_mul ha' hb' (by positivity:0≤|z.im|+2) (by positivity:0≤4*‖w‖)
 linarith only [hp]
lemma JbT {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ}
   (hr:0 < r) (hr1:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖ ≤ M)
   (hl:m ≤ ‖f z‖) (hMr:M*r ≤ m/2) :
   (∀ w∈closedBall z r,f w≠0) ∧
     DiffContOnCl ℂ (JW f) (ball z r) ∧
     ∀ w∈closedBall z r,‖JW f w‖ ≤ (32*M/m)/(|z.im|+2)^2:= by
 have hmem:z∈closedBall z r:= Metric.mem_closedBall_self hr.le
 have hlo (w:ℂ) (hw:w∈closedBall z r):m/2 ≤ ‖f w‖:= by
   have hd:= Convex.norm_image_sub_le_of_norm_deriv_le
     (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
   have hdist:‖z-w‖ ≤ r:= by simpa only [mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
   have hd':= hd.trans (mulLeft_le hdist hM)
   have ht:= norm_add_le (f z-f w) (f w)
   rw [sub_add_cancel] at ht
   linarith only [hl,hMr,hd',ht]
 have hne (w:ℂ) (hw:w∈closedBall z r):f w≠0:= by exact norm_pos_iff.mp ((by positivity:0 < m/2).trans_le (hlo w hw))
 refine ⟨hne,?_,?_⟩
 · apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hr.ne']
   intro w hw
   obtain ⟨hw0,hw1,_⟩:= Va hz hr1 hw
   exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
     (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
 · intro w hw
   obtain ⟨hw0,hw1,hden⟩:= Va hz hr1 hw
   have hnorm:0 < ‖w‖*‖w+1‖:= mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
   have hb₀:‖deriv f w‖/‖f w‖ ≤ 2*M/m:= by
     apply (div_le_div₀ hM (hb w hw) (by positivity:0 < m/2) (hlo w hw)).trans_eq
     ring
   have hb₁:1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2:= by
     apply (div_le_div_iff₀ hnorm (by positivity)).mpr
     linarith only [hden]
   simp only [JW,norm_div,norm_neg,norm_mul]
   calc
     _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)):= by ring
     _  ≤  (2*M/m)*(16/(|z.im|+2)^2):= mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
     _ = _:= by ring
lemma V8 {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ}
   (n:ℕ) (hr:0 < r) (hr1:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖≤M)
   (hl:m ≤ ‖f z‖) (hMr:M*r ≤ m/2) :
   ‖iteratedDeriv n (JW f) z‖≤(n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n:= by
 have hh:= JbT hr hr1 hm hM hz hf hb hl hMr
 exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
   (fun w hw=>hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma Vs {f:ℂ → ℂ} {z:ℂ} {P W c K d:ℝ} (n:ℕ)
   (hP:1 ≤ P) (hW:0 < W) (hc:0 < c) (hK:0 < K) (hd:0 < d)
   (hd1:d ≤ 1/4) (hKd:K*d ≤ c/2) (hz:1 ≤ z.re)
   (hf:∀ w∈closedBall z (d/P^2), AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
   (hl:c*W/P ≤ ‖f z‖) :
   ‖iteratedDeriv n (JW f) z‖ ≤
     ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:= by
 have hP0:0 < P:= by linarith only [hP]
 have hr1:d/P^2 ≤ 1/4:= by
   apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
 have hMr:(K*W*P)*(d/P^2) ≤ (c*W/P)/2:= by
   calc
     _ = (K*d)*W/P:= by field_simp
     _ ≤ (c/2)*W/P:= divRight_le (mulRight_le hKd hW.le) hP0.le
     _ = _:= by ring
 have hh:= V8 n (by positivity:0 < d/P^2) hr1
   (by positivity:0 < c*W/P) (by positivity:0 ≤ K*W*P) hz hf hb hl hMr
 apply hh.trans_eq
 rw [div_pow,pow_add,pow_mul]
 field_simp
lemma VQ {σ t d P η:ℝ} (hσ:1≤σ) (hσ2:σ≤2)
   (hP:1≤P) (hd:0≤d) (hd1:d≤1/4) (hdη:d≤η/4)
   {w:ℂ} (hw:w∈closedBall ((σ:ℂ)+I*t) (d/P^2)) :
   1-η/4≤w.re∧‖w‖+2≤3*(|t|+2):= by
 have hr:d/P^2≤d:= div_le_self hd (one_le_pow₀ hP)
 have hdist:‖w-((σ:ℂ)+I*t)‖≤d/P^2:= by simpa only [mem_closedBall,dist_eq_norm] using hw
 have hre:= re_le_norm (((σ:ℂ)+I*t)-w)
 simp only [sub_re,add_re,ofReal_re,mul_re,
   I_re,I_im,ofReal_im,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev] at hre
 have hnorm:= norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
 rw [sub_add_cancel] at hnorm
 have hnz:= Complex.norm_le_abs_re_add_abs_im ((σ:ℂ)+I*t)
 simp only [add_re,add_im,ofReal_re,ofReal_im,
   mul_re,mul_im,I_re,I_im,zero_mul,mul_zero,
   one_mul,sub_self,zero_add,add_zero,abs_of_nonneg (by linarith only [hσ]:0≤σ)] at hnz
 constructor <;> linarith only [hσ,hdη,hr,hdist,hre,hσ2,hd1,hnorm,hnz,abs_nonneg t]
lemma Us (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (JW χ.LFunction) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0<ε:= by dsimp [ε]; positivity
 have hε1:ε≤1:= by
   dsimp [ε]
   apply (div_le_one (by positivity:0<4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ)≤(n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith only [hn]
 obtain ⟨c,hc,hl⟩:= QE hε hε1
 obtain ⟨K₀,hK₀,hb⟩:= Yi (by linarith only [hε]:0 < ε/2) (by linarith only [hε1]:ε/2 ≤ 1/2)
 let K:= K₀*3^ε
 have hK:0<K:= by dsimp [K]; positivity
 let d:= min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0<d:= by dsimp [d]; positivity
 have hd1:d≤1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have hdε:d≤ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have hKd:K*d≤c/2:= by
   have h:= min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d≤c/(2*K) at h
   have hh:= mulLeft_le h hK.le
   have he:K*(c/(2*K))=c/2:= by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0<D:= by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^ε
 have hX:1≤X:= by dsimp [X]; nlinarith only [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:= by linarith only [hX]
 have hP:1≤P:= one_le_rpow hX hε.le
 have hlow:c*1/P≤‖χ.LFunction (σ+I*t)‖:= by
   have h:= hl q χ hχp hχ σ t hσ hσ2
   change c*X^(-ε)≤_ at h
   simpa only [mul_one,rpow_neg hX0.le,div_eq_mul_inv] using h
 have hbound:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2),‖deriv χ.LFunction w‖≤K*1*P:= by
   intro w hw
   obtain ⟨hre,hnorm⟩:= VQ hσ hσ2 hP hd.le hd1 hdε hw
   have h:= hb q χ hχ w (by linarith only [hre])
   rw [show 2*(ε/2)=ε by ring] at h
   have hn:((q:ℝ)+2)*(‖w‖+2)≤3*X:= by
     dsimp [X]
     linarith only [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hnorm)]
   calc
     _≤K₀*((q+2)*(‖w‖+2))^ε:= h
     _≤K₀*(3*X)^ε:= mulLeft_le (rpow_le_rpow (by positivity) hn hε.le) hK₀.le
     _=K*1*P:= by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P]; ring
 have hh:= Vs n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
   (fun w _=>(differentiable_LFunction hχ).analyticAt w) hbound hlow
 have he:ε*(2*n+2:ℕ)=1/2:= by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have hpow:P^(2*n+2)=X^(1/2:ℝ):= by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le,he]
 simp only [add_im,ofReal_im,mul_im,I_re,I_im,
   zero_mul,one_mul,zero_add] at hh
 change ‖iteratedDeriv n (JW χ.LFunction) (σ+I*t)‖≤D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [mul_rpow (by positivity) (by positivity),rpow_neg (by positivity:0≤|t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
open Real
def JE:ℝ → ℂ:= (Set.Ioc 0 1).indicator (fun t=>1-(t:ℂ))
lemma Z5 {s:ℂ} (hs:0<s.re) :
   HasMellin JE s (1/(s*(s+1))):= by
 have h₀:= hasMellin_one_Ioc hs
 have h₁:= hasMellin_cpow_Ioc 1 (by simp; linarith only [hs]:0<s.re+(1:ℂ).re)
 have hh:= hasMellin_sub h₀.1 h₁.1
 rw [h₀.2,h₁.2] at hh
 have he:(fun t:ℝ=>(Set.Ioc 0 1).indicator (fun _:ℝ=>(1:ℂ)) t-
     (Set.Ioc 0 1).indicator (fun t:ℝ=>(t:ℂ)^(1:ℂ)) t)=JE:= by
   ext t
   by_cases ht:t∈Ioc (0:ℝ) 1 <;> simp [JE,ht]
 rw [he] at hh
 have hs0:s≠0:= by intro h; simp [h] at hs
 have hs1:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
 have heval:1/s-1/(s+1)=1/(s*(s+1)):= by field_simp; ring
 rwa [heval] at hh
lemma Uo {x:ℝ} (hx:0<x):JE x=(max (1-x) 0:ℝ):= by
 by_cases hx1:x≤1
 · simp only [JE,Set.mem_Ioc,hx,hx1,and_self,indicator_of_mem,sub_nonneg,sup_of_le_left,ofReal_sub,ofReal_one]
 · simp only [JE,Set.mem_Ioc,hx,hx1,and_false,not_false_eq_true,indicator_of_notMem,max_eq_right (by linarith only [hx1] : 1 - x ≤ (0 : ℝ)),ofReal_zero]
lemma Ye {x:ℝ} (hx:0<x):ContinuousAt JE x:= by
 have he:JE =ᶠ[𝓝 x] (fun x:ℝ=>((max (1-x) 0:ℝ):ℂ)):= by
   filter_upwards [Ioi_mem_nhds hx] with y hy
   exact Uo hy
 exact ((continuous_ofReal.comp ((continuous_const.sub continuous_id).max continuous_const)).continuousAt).congr he.symm
lemma Xf {s:ℂ} (hs:1≤ s.re) :
   ‖1/(s*(s+1))‖≤2/(1+s.im^2):= by
 have ha:1≤‖s‖:= hs.trans (re_le_norm s)
 have hb:1≤‖s+1‖:= by have h:= re_le_norm (s+1); simp at h; linarith only [hs,h]
 have hai:|s.im|≤‖s‖:= abs_im_le_norm s
 have hbi:|s.im|≤‖s+1‖:= by simpa using abs_im_le_norm (s+1)
 have hp:1≤‖s‖*‖s+1‖:= one_le_mul_of_one_le_of_one_le ha hb
 have hpi:s.im^2≤‖s‖*‖s+1‖:= by simpa only [←sq,sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
 rw [norm_div,norm_one,norm_mul]
 apply (div_le_div_iff₀ (by positivity:0<‖s‖*‖s+1‖) (by positivity:0<1+s.im^2)).mpr
 linarith only [hpi,hp]
lemma ZG {σ:ℝ} (hσ:1≤σ) :
   VerticalIntegrable (fun s:ℂ=>1/(s*(s+1))) σ:= by
 have hne (t:ℝ):(σ:ℂ)+(t:ℂ)*I≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith only [hσ,this]
 have hne1 (t:ℝ):(σ:ℂ)+(t:ℂ)*I+1≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith only [hσ,this]
 have hm:Continuous (fun t:ℝ=>1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):= by
   apply Continuous.div continuous_const (by fun_prop)
   intro t
   exact mul_ne_zero (hne t) (hne1 t)
 apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
 filter_upwards [] with t
 have hb:= Xf (s:=(σ:ℂ)+t*I) (by simpa using hσ)
 simpa only [add_im,ofReal_im,mul_im,I_re,mul_zero,
   ofReal_re,I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
lemma XG {σ x:ℝ} (hσ:1≤σ) (hx:0<x) :
   mellinInv σ (fun s:ℂ=>1/(s*(s+1))) x=JE x:= by
 have hσ0:(0:ℝ)<σ:= by linarith only [hσ]
 have hm (t:ℝ):mellin JE (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
   (Z5 (by simpa using hσ0)).2
 have hF:VerticalIntegrable (mellin JE) σ:= by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact ZG hσ
 rw [←mellinInv_mellin_eq σ JE hx (Z5 (by simpa using hσ0)).1 hF
   (Ye hx)]
 simp only [mellinInv,hm]
lemma Qx (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (JW (Jd (1:Ja 1))) (σ+I*t)‖ ≤
         D*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0 < ε:= by dsimp [ε]; positivity
 have hε1:ε ≤ 1:= by
   dsimp [ε]
   apply (div_le_one (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ) ≤ (n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith only [hn]
 obtain ⟨c,hc,hl⟩:= XJ hε hε1
 obtain ⟨K₀,hK₀,hb⟩:= Xh hε hε1
 let K:= 3*K₀*3^ε
 have hK:0 < K:= by dsimp [K]; positivity
 let d:= min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:= by dsimp [d]; positivity
 have hd1:d ≤ 1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have hdε:d ≤ ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have hKd:K*d ≤ c/2:= by
   have h:= min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d ≤ c/(2*K) at h
   have hh:= mulLeft_le h hK.le
   have he:K*(c/(2*K))=c/2:= by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:= by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro σ t hσ hσ2
 let X:ℝ:= (|t|+2)
 let P:ℝ:= X^ε
 have hX:1 ≤ X:= by dsimp [X]; linarith only [abs_nonneg t]
 have hX0:0 < X:= by linarith only [hX]
 have hP:1 ≤ P:= one_le_rpow hX hε.le
 have hlow:c*(|t|+2)/P ≤ ‖Jd (1:Ja 1) (σ+I*t)‖:= hl σ t hσ hσ2
 have hbound:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2),
     ‖deriv (Jd (1:Ja 1)) w‖ ≤ K*(|t|+2)*P:= by
   intro w hw
   obtain ⟨hre,hnorm⟩:= VQ hσ hσ2 hP hd.le hd1 hdε hw
   have h:= hb w hre
   calc
     _ ≤ K₀*(‖w‖+2)*(‖w‖+2)^ε:= h
     _ ≤ K₀*(3*X)*(3*X)^ε:= by gcongr
     _ = K*(|t|+2)*P:= by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P,X]; ring
 have hh:= Vs n hP (by positivity:0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
   (fun w _ => (WG (1:Ja 1)).analyticAt w) hbound hlow
 have he:ε*(2*n+2:ℕ)=1/2:= by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have hpow:P^(2*n+2)=X^(1/2:ℝ):= by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le,he]
 simp only [add_im,ofReal_im,mul_im,I_re,I_im,
   zero_mul,one_mul,zero_add] at hh
 change ‖iteratedDeriv n (JW (Jd (1:Ja 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [rpow_neg (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
lemma Jay (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (JW (Jd χ)) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 obtain ⟨D₀,hD₀,h₀⟩:= Us n
 obtain ⟨D₁,hD₁,h₁⟩:= Qx n
 refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
 intro q _ χ hχp σ t hσ hσ2
 have hq:1≤((q:ℝ)+2)^(1/2:ℝ):= one_le_rpow (by linarith only [cast_nonneg (α:=ℝ) q]) (by norm_num)
 by_cases hχ:χ=1
 · subst χ
   have hq1:q=1:= by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
   subst q
   have hq':1≤((1:ℝ)+2)^(1/2:ℝ):= by simpa only [cast_one] using hq
   have hb:= h₁ σ t hσ hσ2
   apply hb.trans
   have hc:D₁ ≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ):= by
     calc
       D₁ ≤ max D₀ D₁:= le_max_right _ _
       _ ≤ _:= le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
   simpa only [cast_one] using mulRight_le hc (by positivity:0≤(|t|+2)^(-(3/2:ℝ)))
 · have hb:= h₀ q χ hχp hχ σ t hσ hσ2
   simp only [Jd,hχ,ite_false]
   apply hb.trans
   exact mulRight_le (mulRight_le (le_max_left _ _) (by positivity)) (by positivity)
lemma Yx {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1 ≤ s.re):AnalyticAt ℂ (JW (Jd χ)) s:= by
 have h₀:s≠0:= by intro h; simp [h] at hs; norm_num at hs
 have h₁:s+1≠0:= by
   intro h
   have hh:= congrArg Complex.re h
   simp at hh
   linarith only [hs,hh]
 exact (WF χ (YV χ hs)).div
   (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open scoped FourierTransform
lemma Ud {f:ℂ → ℂ} {z:ℂ} (h:AnalyticAt ℂ f z) (n:ℕ) :
   AnalyticAt ℂ (iteratedDeriv n f) z:= by
 induction n with
 | zero=>simpa using h
 | succ n ih=>rw [iteratedDeriv_succ]; exact ih.deriv
lemma Ja9 {f:ℂ → ℂ} {z a:ℂ}
   (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)) :
   ContDiff ℝ ⊤ (fun t:ℝ=>f (z+a*t)):= by
 rw [contDiff_iff_contDiffAt]
 intro t
 have hr:ContDiffAt ℝ ⊤ (fun t:ℝ=>(t:ℂ)) t:= Complex.ofRealCLM.contDiff.contDiffAt
 exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
   (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma Q9 {f:ℂ → ℂ} {z a:ℂ}
   (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)) (n:ℕ) :
   iteratedDeriv n (fun t:ℝ=>f (z+a*t)) =
     fun t:ℝ=>a^n*iteratedDeriv n f (z+a*t):= by
 induction n with
 | zero=>ext t; simp
 | succ n ih =>
   rw [iteratedDeriv_succ,ih]
   funext t
   have ha:HasDerivAt (fun t:ℝ=>z+a*t) a t:= by
     convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
   have hd:= ((Ud (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
   rw [iteratedDeriv_succ]
   simpa only [Function.comp_def,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv
def ZM (t:ℝ):ℝ:= (1+|t|)^(-(3/2:ℝ))
lemma Wo:Integrable ZM:= by
 change Integrable (fun t:ℝ=>(1+|t|)^(-(3/2:ℝ)))
 simpa only [norm_eq_absR] using
   (integrable_one_add_norm (E:=ℝ) (by norm_num:(Module.finrank ℝ ℝ:ℝ)<3/2))
lemma Wb {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t,‖g t‖≤M*ZM t):Integrable g:= by
 exact (Wo.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
lemma UP {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t,‖g t‖≤M*ZM t) :
   ∫ t,‖g t‖≤M*(∫ t,ZM t):= by
 rw [←integral_const_mul]
 exact integral_mono (Wb hg hb).norm
   (Wo.const_mul M) hb
lemma JbA {g:ℝ → ℂ} (hg:ContDiff ℝ ⊤ g)
   (hi:∀ n:ℕ,Integrable (iteratedDeriv n g)) (n:ℕ) {M u:ℝ}
   (hb:(∫ t,‖iteratedDeriv n g t‖)≤M) (hu:0 < |u|) :
   ‖𝓕⁻ g u‖≤M/|u|^n:= by
 have he:= congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _=>hi n) (n:=n) (by simp)) (-u)
 have hn:= VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
   (innerₗ ℝ) (iteratedDeriv n g) (-u)
 change ‖𝓕 (iteratedDeriv n g) (-u)‖≤_ at hn
 have hn':= hn.trans hb
 rw [he,norm_smul,norm_pow] at hn'
 have hc:‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u|:= by simp [norm_real,norm_eq_absR,abs_of_pos pi_pos]
 simp only [Complex.ofReal_neg] at hn'
 rw [hc] at hn'
 rw [Real.fourierInv_eq_fourier_neg]
 apply (le_div_iff₀ (pow_pos hu n)).mpr
 have hπ:(1:ℝ)≤2*Real.pi:= by linarith only [Real.pi_gt_three]
 have hpow:|u|^n≤(2*Real.pi*|u|)^n:= by
   gcongr
   exact le_mul_of_one_le_left hu.le hπ
 linarith only [hn',mulRight_le hpow (norm_nonneg (𝓕 g (-u)))]
lemma JaF (σ:ℝ) (f:ℂ → ℂ) (a:ℂ) (x:ℝ) :
   mellinInv σ (fun s=>a*f s) x=a*mellinInv σ f x:= by
 simp [mellinInv,smul_eq_mul,real_smul,mul_left_comm,integral_const_mul,mul_assoc]
lemma Jad {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (n:ℕ) :
   mellinInv σ (fun s=>LSeries.term a s n/(s*(s+1))) y=
     if n=0 then 0 else a n*JE ((n:ℝ)*y):= by
 by_cases hn:n=0
 · simp only [mellinInv,one_div,mul_inv_rev,neg_add_rev,hn,LSeries.term_zero,zero_div,smul_eq_mul,mul_zero,integral_zero,smul_zero,↓reduceIte]
 rw [if_neg hn]
 have hi:= XG hσ (mul_pos (cast_posN.mpr (pos_of_ne_zeroN hn)) hy)
 rw [←hi]
 simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,real_smul]
 rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
 congr 1
 rw [←integral_const_mul]
 apply integral_congr_ae
 filter_upwards [] with t
 rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (cast_nonneg n) hy.le]
 simp only [ofReal_natCast,Complex.cpow_neg]
 ring
lemma YD {σ y:ℝ} (hy:0<y) (a:ℕ → ℂ) (n:ℕ) (t:ℝ) :
   ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
     (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖:= by
 simp only [norm_mul,norm_div,norm_one,norm_cpow_eq_rpow_re_of_pos hy,
   neg_re,add_re,ofReal_re,mul_re,ofReal_im,
   I_re,I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
 ring
lemma V1 {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   (∀ n:ℕ,Integrable (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
   Summable (fun n:ℕ=>∫ t:ℝ,‖(y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):= by
 have hc (n:ℕ):Continuous (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))):= by
   have hz (t:ℝ):(σ:ℂ)+t*I≠0:= by
     intro hh; have:= congrArg Complex.re hh; simp at this; linarith only [hσ,this]
   have hz1 (t:ℝ):(σ:ℂ)+t*I+1≠0:= by
     intro hh; have:= congrArg Complex.re hh; simp at this; linarith only [hσ,this]
   have hd:Continuous (fun t:ℝ=>((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)):= by fun_prop
   have he:Continuous (fun t:ℝ=>-((σ:ℂ)+t*I)):= by fun_prop
   apply (he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))).mul
   apply Continuous.div _ hd (fun t=>mul_ne_zero (hz t) (hz1 t))
   by_cases hn:n=0
   · simpa [hn] using (continuous_const:Continuous (fun _t:ℝ=>(0:ℂ)))
   · simp only [LSeries.term_of_ne_zero hn]
     apply continuous_const.div
     · exact (show Continuous (fun t:ℝ=>(σ:ℂ)+t*I) by fun_prop).const_cpow
         (.inl (cast_ne_zero.mpr hn))
     · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (cast_ne_zero.mpr hn))
 have hnorm (n:ℕ):Integrable (fun t:ℝ=>‖(y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):= by
   simp_rw [YD hy]
   exact (ZG hσ).norm.const_mul _
 refine ⟨fun n=>(integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n),?_⟩
 simp_rw [YD hy,integral_const_mul]
 exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma Q1 {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (fun s=>LSeries a s/(s*(s+1))) y=
     ∑' n:ℕ,if n=0 then 0 else a n*JE ((n:ℝ)*y):= by
 obtain ⟨hi,hs⟩:= V1 hσ hy a ha
 have he:= integral_tsum_of_summable_integral_norm hi hs
 simp only [mellinInv,smul_eq_mul,real_smul]
 simp only [LSeries,←tsum_div_const,←tsum_mul_left]
 rw [←he,←tsum_mul_left]
 apply tsum_congr
 intro n
 exact Jad hσ hy a n
def YR (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊,a n*(1-(n:ℂ)/(x:ℂ))
lemma Jat {x:ℝ} (hx:0<x) (a:ℕ → ℂ) :
   (∑' n:ℕ,if n=0 then 0 else a n*JE ((n:ℝ)*(1/x)))=YR a x:= by
 classical
 rw [tsum_eq_sum (s:=IocF 0 ⌊x⌋₊)]
 · apply sum_congr rfl
   intro n hn
   obtain ⟨hn0,hnx⟩:= memIocF.mp hn
   have hn0':(0:ℝ)<n:= by exact_mod_cast hn0
   have hnx':(n:ℝ)≤x:= (le_floor_iff hx.le).mp hnx
   have hm0:0<(n:ℝ)*(1/x):= mul_pos hn0' (one_div_pos.mpr hx)
   have hm1:(n:ℝ)*(1/x)≤1:= by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
   rw [if_neg (by omega:n≠0),JE,
     Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Set.Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
   push_cast
   ring
 · intro n hn
   by_cases hn0:n=0
   · simp [hn0]
   have hnx:x<(n:ℝ):= by
     have hnot:¬n≤⌊x⌋₊:= by intro h; exact hn (memIocF.mpr ⟨pos_of_ne_zeroN hn0,h⟩)
     exact lt_of_not_ge (fun h=>hnot ((le_floor_iff hx.le).mpr h))
   have hm1:¬(n:ℝ)*(1/x)≤1:= by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
   rw [if_neg hn0,JE,
     Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h=>hm1 h.2),mul_zero]
lemma JaV {σ x:ℝ} (hσ:1≤σ) (hx:0<x)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (fun s=>LSeries a s/(s*(s+1))) (1/x)=YR a x:= by
 rw [Q1 hσ (one_div_pos.mpr hx) a ha,Jat hx]
def Zs (y:ℝ):ℂ :=
 (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*JE y-JE y)
lemma Wc {s:ℂ} (hs:1<s.re) :
   HasMellin Zs s (1/((s-1)*s*(s+1))):= by
 have h₀:= Z5 (s:=s) (by linarith only [hs])
 have h₁:= Z5 (s:=s+(-1)) (by simp; linarith only [hs])
 have hshift:MellinConvergent (fun t:ℝ=>(t:ℂ)^(-1:ℂ)•JE t) s :=
   MellinConvergent.cpow_smul.mpr h₁.1
 have hm:= mellin_cpow_smul JE s (-1)
 have hh:= hasMellin_sub hshift h₀.1
 rw [hm,h₁.2,h₀.2] at hh
 have hhalf:= hasMellin_const_smul hh.1 (1/2:ℂ)
 rw [hh.2] at hhalf
 have he:(1/2:ℂ)•(1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
     1/((s-1)*s*(s+1)):= by
   have hs0:s≠0:= by intro h; simp [h] at hs; norm_num at hs
   have hs1:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
   have hs2:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
   rw [show s+-1+1=s by ring,←sub_eq_add_neg]
   simp only [smul_eq_mul]
   field_simp [hs0,hs1,hs2]
   ring
 rw [he] at hhalf
 change HasMellin (fun t:ℝ=>(1/2:ℂ)*((t:ℂ)^(-1:ℂ)*JE t-JE t)) s _
 simpa only [smul_eq_mul] using hhalf
lemma V6 {y:ℝ} (hy:0<y) :
   ContinuousAt Zs y:= by
 apply continuousAt_const.mul
 apply ContinuousAt.sub _ (Ye hy)
 apply ContinuousAt.mul _ (Ye hy)
 simp only [Complex.cpow_neg_one]
 have hr:ContinuousAt (fun t:ℝ=>(t:ℂ)) y:= continuous_ofReal.continuousAt
 exact hr.inv₀ (ofReal_ne_zero.mpr hy.ne')
lemma YE {σ:ℝ} (hσ:1<σ) :
   VerticalIntegrable (fun s:ℂ=>1/((s-1)*s*(s+1))) σ:= by
 have hn (t:ℝ):((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0:= by
   apply mul_ne_zero
   · apply mul_ne_zero
     · intro h; have:= congrArg Complex.re h; simp at this; linarith only [hσ,this]
     · intro h; have:= congrArg Complex.re h; simp at this; linarith only [hσ,this]
   · intro h; have:= congrArg Complex.re h; simp at this; linarith only [hσ,this]
 have hc:Continuous (fun t:ℝ=>1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
   continuous_const.div (by fun_prop) hn
 apply ((ZG hσ.le).norm.const_mul (1/(σ-1))).mono'
   hc.aestronglyMeasurable
 filter_upwards [] with t
 rw [norm_div,norm_one,norm_mul,norm_mul]
 have hl:σ-1≤‖(σ:ℂ)+t*I-1‖:= by simpa only [tsub_le_iff_right,sub_re,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,add_zero,one_re] using re_le_norm ((σ : ℂ) + t * I - 1)
 have hn0:0<‖(σ:ℂ)+t*I-1‖:= lt_of_lt_of_le (by linarith only [hσ]) hl
 have hh:1/‖(σ:ℂ)+t*I-1‖≤1/(σ-1):= one_div_le_one_div_of_le (by linarith only [hσ]) hl
 simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
   using mulRight_le hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma JaC {σ y:ℝ} (hσ:1<σ) (hy:0<y) :
   mellinInv σ (fun s:ℂ=>1/((s-1)*s*(s+1))) y=Zs y:= by
 have hm (t:ℝ):mellin Zs (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)) :=
   (Wc (by simpa using hσ)).2
 have hf:VerticalIntegrable (mellin Zs) σ:= by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact YE hσ
 rw [←mellinInv_mellin_eq σ Zs hy
   (Wc (by simpa using hσ)).1 hf (V6 hy)]
 simp only [mellinInv,hm]
lemma JaD {x:ℝ} (hx:1≤x) :
   Zs (1/x)=((x/2-1+1/(2*x):ℝ):ℂ):= by
 have hx0:0<x:= by linarith only [hx]
 have hy:0<1/x:= one_div_pos.mpr hx0
 have hy1:1/x≤1:= (div_le_one hx0).mpr hx
 rw [Zs,Uo hy,max_eq_left (by linarith only [hy1]:0≤1-1/x)]
 simp only [Complex.cpow_neg_one,Complex.ofReal_div,ofReal_one,inv_div,div_one,
   ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
 have hn:(x:ℂ)≠0:= ofReal_ne_zero.mpr hx0.ne'
 field_simp
 ring
lemma Vr {σ y:ℝ} (hy:0<y) {f:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) :
   Integrable (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)):= by
 have he:Continuous (fun t:ℝ=>-((σ:ℂ)+t*I)):= by fun_prop
 have hc:= he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))
 apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
 filter_upwards [] with t
 change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖≤y^(-σ)*‖f ((σ:ℂ)+t*I)‖
 simp only [norm_mul,norm_cpow_eq_rpow_re_of_pos hy,neg_re,
   add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,
   mul_zero,zero_mul,sub_self,add_zero,le_refl]
lemma Wt {σ y:ℝ} (hy:0<y) {f g:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) (hg:VerticalIntegrable g σ) :
   mellinInv σ (fun s=>f s+g s) y=mellinInv σ f y+mellinInv σ g y:= by
 simp only [mellinInv,smul_eq_mul,real_smul,mul_add]
 rw [integral_add (Vr hy hf) (Vr hy hg),mul_add]
def Zb {q:ℕ} [NeZero q] (χ:Ja q)
   (σ t:ℝ):ℂ:= JW (Jd χ) (σ+2*π*t*I)
lemma Y9 {q:ℕ} [NeZero q] (χ:Ja q)
   {σ:ℝ} (hσ:1≤σ):ContDiff ℝ ⊤ (Zb χ σ):= by
 have h:∀ t:ℝ, AnalyticAt ℂ (JW (Jd χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):= by
   intro t
   apply Yx
   simpa using hσ
 convert Ja9 h using 1
 ext t
 dsimp [Zb]
 congr 1
 ring
lemma Vt {q:ℕ} [NeZero q] (χ:Ja q)
   {σ:ℝ} (hσ:1≤σ) (n:ℕ) (t:ℝ) :
   iteratedDeriv n (Zb χ σ) t=
     ((2:ℂ)*π*I)^n*iteratedDeriv n (JW (Jd χ)) (σ+2*π*t*I):= by
 have h:∀ t:ℝ, AnalyticAt ℂ (JW (Jd χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):= by
   intro t
   apply Yx
   simpa using hσ
 have he:Zb χ σ=(fun t:ℝ => JW (Jd χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))):= by
   ext t
   dsimp [Zb]
   congr 1
   ring
 simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (Q9 h n) t
lemma WP (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (Zb χ σ) t‖ ≤
         (D*((q:ℝ)+2)^(1/2:ℝ))*ZM t:= by
 obtain ⟨D,hD,hb⟩:= Jay n
 refine ⟨(2*π)^n*D,by positivity,?_⟩
 intro q _ χ hp σ t hσ hσ2
 have he:(σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ):= by push_cast; ring
 rw [Vt χ hσ,norm_mul,norm_pow,he]
 have hc:‖(2:ℂ)*π*I‖=2*π:= by simp [abs_of_pos pi_pos]
 rw [hc]
 have ht:(|2*π*t|+2)^(-(3/2:ℝ))≤ZM t:= by
   dsimp [ZM]
   apply rpow_le_rpow_of_nonpos (by positivity)
   · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
     norm_num
     nlinarith only [abs_nonneg t,pi_gt_three]
   · norm_num
 calc
   _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))) :=
     mulLeft_le (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
   _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*ZM t):= by gcongr
   _=_:= by ring
lemma YM {q:ℕ} [NeZero q] (χ:Ja q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) (n:ℕ) :
   Integrable (iteratedDeriv n (Zb χ σ)):= by
 obtain ⟨D,hD,hb⟩:= WP n
 exact Wb
   ((Y9 χ hσ).continuous_iteratedDeriv n (by simp))
   (hb q χ hp σ · hσ hσ2)
lemma QG (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ σ x:ℝ,1≤σ → σ≤2 → 1<x →
       ‖mellinInv σ (JW (Jd χ)) (1/x)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n:= by
 obtain ⟨D,hD,hb⟩:= WP n
 let J:ℝ:= ∫ t,ZM t
 refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have hx0:0<x:= by linarith only [hx]
 have hlog:0<realLog x:= log_posR hx
 have hi:= YM χ hp hσ hσ2
 have hg:= Y9 χ hσ
 have hb':(∫ t,‖iteratedDeriv n (Zb χ σ) t‖)≤D*((q:ℝ)+2)^(1/2:ℝ)*J :=
   UP (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
 have hf:= JbA hg hi n hb' (u:=realLog x) (by rwa [abs_of_pos hlog])
 rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
   norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
 have he:-(realLog (1/x))=realLog x:= by simp
 rw [he]
 change (1/x)^(-σ)*‖𝓕⁻ (Zb χ σ) (realLog x)‖≤_
 rw [one_div,Real.inv_rpow hx0.le,←rpow_neg hx0.le,neg_neg]
 have hJ:J≤|J|+1:= by linarith only [le_abs_self J]
 have hfac:0≤ D*((q:ℝ)+2)^(1/2:ℝ):= by positivity
 calc
   _≤x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|realLog x|^n):= mulLeft_le hf (by positivity)
   _≤x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(realLog x)^n):= by
     rw [abs_of_pos hlog]
     gcongr
   _=_:= by ring
def J4 {q:ℕ} (χ:Ja q) (n:ℕ):ℂ :=
 χ (n:ZMod q)*(mangoldt n:ℂ)
def Zk {q:ℕ} (χ:Ja q):ℂ:= by
 classical
 exact if χ=1 then 1 else 0
lemma QO {q:ℕ} (χ:Ja q):‖Zk χ‖≤1:= by
 unfold Zk
 split_ifs <;> norm_num
lemma Jbw {q:ℕ} (χ:Ja q) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (J4 χ) s:= DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma Jav {q:ℕ} [NeZero q] (χ:Ja q) (n:ℕ) :
   ‖J4 χ n‖≤realLog n:= by
 rw [J4,norm_mul,norm_real,norm_eq_absR,
   abs_of_nonneg vonMangoldt_nonneg]
 exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans
   ArithmeticFunction.vonMangoldt_le_log
lemma Jau {q:ℕ} [NeZero q] (χ:Ja q) {s:ℂ} (hs:1<s.re) :
   LSeries (J4 χ) s/(s*(s+1))=
     JW (Jd χ) s+Zk χ*(1/((s-1)*s*(s+1))):= by
 have he:= V5 χ hs
 change Zm χ s=LSeries (J4 χ) s-_ at he
 have hlog:JW (Jd χ) s=Zm χ s/(s*(s+1)):= rfl
 have hs0:s≠0:= by intro h; simp [h] at hs; norm_num at hs
 have hs1:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
 have hs2:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
 rw [hlog,he,Zk]
 split_ifs <;> field_simp <;> ring
lemma Uu {q:ℕ} [NeZero q] (χ:Ja q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) :
   VerticalIntegrable (JW (Jd χ)) σ:= by
 have hπ:(2*π:ℝ)≠0:= by positivity
 have hi:= (YM χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
 simp only [iteratedDeriv_zero] at hi
 have he:(fun t:ℝ=>Zb χ σ ((2*π)⁻¹*t))=
     (fun t:ℝ=>JW (Jd χ) (σ+t*I)):= by
   ext t
   dsimp [Zb]
   congr 1
   push_cast
   field_simp
 rwa [he] at hi
lemma X8 {q:ℕ} [NeZero q] (χ:Ja q)
   (hp:χ.IsPrimitive) {σ x:ℝ} (hσ:1<σ) (hσ2:σ≤2) (hx:0<x) :
   mellinInv σ (JW (Jd χ)) (1/x)=
     YR (J4 χ) x-Zk χ*Zs (1/x):= by
 have he:YR (J4 χ) x=
     mellinInv σ (JW (Jd χ)) (1/x)+Zk χ*Zs (1/x):= by
   rw [←JaV hσ.le hx _ (Jbw χ (by simpa using hσ))]
   calc
     _=mellinInv σ (fun s=>JW (Jd χ) s+
         Zk χ*(1/((s-1)*s*(s+1)))) (1/x):= by
       unfold mellinInv
       congr 1
       apply integral_congr_ae
       filter_upwards [] with t
       rw [Jau χ (by simpa using hσ)]
     _=mellinInv σ (JW (Jd χ)) (1/x)+
         mellinInv σ (fun s=>Zk χ*(1/((s-1)*s*(s+1)))) (1/x) :=
       Wt (one_div_pos.mpr hx)
         (Uu χ hp hσ.le hσ2) ((YE hσ).const_mul _)
     _=_:= by rw [JaF,JaC hσ (one_div_pos.mpr hx)]
 linear_combination -he
lemma Xi (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ σ x:ℝ,1<σ → σ≤2 → 1<x →
       ‖YR (J4 χ) x-Zk χ*(x:ℂ)/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n+1:= by
 obtain ⟨D,hD,hb⟩:= QG n
 refine ⟨D,hD,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have he:= X8 χ hp hσ hσ2 (by linarith only [hx]:0<x)
 rw [JaD hx.le] at he
 have he':YR (J4 χ) x-Zk χ*(x:ℂ)/2=
     mellinInv σ (JW (Jd χ)) (1/x)+Zk χ*((-1+1/(2*x):ℝ):ℂ):= by
   push_cast at he ⊢
   linear_combination -he
 rw [he']
 apply (norm_add_le _ _).trans
 apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
 rw [norm_mul,norm_real,norm_eq_absR]
 have ht:|-1+1/(2*x)|≤1:= by
   rw [abs_le]
   have hx0:0<x:= by linarith only [hx]
   have ht0:0≤1/(2*x):= by positivity
   have ht1:1/(2*x)≤1:= (div_le_one (by positivity)).mpr (by linarith only [hx])
   constructor <;> linarith only [ht0,ht1]
 exact (mul_le_mul (QO χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
def ZF (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n
lemma Xu {x h:ℝ} (hh:0≤h) (a:ℕ → ℂ) :
   ZF a (x+h)-ZF a x=
     (h:ℂ)*(∑ n∈IocF 0 ⌊x⌋₊,a n)+
     ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n:= by
 classical
 have hfloor:⌊x⌋₊≤⌊x+h⌋₊:= floor_mono (by linarith only [hh])
 have he:IocF 0 ⌊x+h⌋₊=IocF 0 ⌊x⌋₊∪IocF ⌊x⌋₊ ⌊x+h⌋₊:= by
   ext n
   simp only [memIocF,mem_unionF]
   omega
 have hd:Disjoint (IocF 0 ⌊x⌋₊) (IocF ⌊x⌋₊ ⌊x+h⌋₊):= by
   rw [disjoint_leftF]
   intro n h₁ h₂
   simp only [memIocF] at h₁ h₂
   omega
 unfold ZF
 rw [he,sum_union hd]
 have hs:(∑ n∈IocF 0 ⌊x⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n)=
     (h:ℂ)*(∑ n∈IocF 0 ⌊x⌋₊,a n)+
     ∑ n∈IocF 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n:= by
   rw [mul_sum,←sum_add_distrib]
   apply sum_congr rfl
   intro n _
   push_cast
   ring
 rw [hs]
 ring
lemma Xt {x h L:ℝ} (hx:0≤x) (hh:0≤h) (hL:0≤L)
   (a:ℕ → ℂ) (ha:∀ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤L) :
   ‖∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n‖≤(h+1)*(h*L):= by
 have hfloor:⌊x⌋₊≤⌊x+h⌋₊:= floor_mono (by linarith only [hh])
 have hn (n:ℕ) (hn:n∈IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     0≤x+h-(n:ℝ)∧x+h-(n:ℝ)≤h:= by
   obtain ⟨h₁,h₂⟩:= memIocF.mp hn
   have hlo:x<(n:ℝ):= by
     have hn':(⌊x⌋₊:ℝ)+1≤n:= by exact_mod_cast h₁
     linarith only [hn',lt_floor_add_one x]
   have hup:(n:ℝ)≤x+h:= (le_floor_iff (by linarith only [hx,hh])).mp h₂
   constructor <;> linarith only [hup,hlo]
 have hc:((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)≤h+1:= by
   rw [Nat.card_Ioc,cast_subN hfloor]
   have hlo:= lt_floor_add_one x
   have hup:= floor_le (by linarith only [hh,hx]:0≤x+h)
   linarith only [hlo,hup]
 calc
   _≤∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖:= norm_sum_le _ _
   _≤∑ _n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,h*L:= by
     apply sum_le_sum
     intro n hn'
     rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hn n hn').1]
     exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
   _=((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L):= by simp only [sum_const,Nat.card_Ioc,nsmul_eq_mul]
   _≤_:= mulRight_le hc (mul_nonneg hh hL)
lemma Ja0 {x h L:ℝ} (hx:0≤x) (hh:0<h) (hL:0≤L)
   (a:ℕ → ℂ) (δ:ℂ) (ha:∀ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤L) :
   ‖(∑ n∈IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ ≤
     (‖ZF a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
       ‖ZF a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2:= by
 let T:= ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n
 let E (y:ℝ):= ZF a y-δ*(y:ℂ)^2/2
 have he:(h:ℂ)*((∑ n∈IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ))=
     (E (x+h)-E x)-T+δ*(h:ℂ)^2/2:= by
   have hd:= Xu (x:=x) hh.le a
   change ZF a (x+h)-ZF a x=_+T at hd
   dsimp [E]
   push_cast
   linear_combination -hd
 have hn:h*‖(∑ n∈IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ ≤
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by
   calc
     _=‖(h:ℂ)*((∑ n∈IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ))‖:= by rw [norm_mul,norm_real,norm_eq_absR,abs_of_pos hh]
     _=‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖:= congrArg norm he
     _≤‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
       (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
     _≤(‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by
       have hT:‖T‖≤(h+1)*(h*L):= Xt hx hh.le hL a ha
       have hδ:‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2:= by simp [norm_pow,norm_real,norm_eq_absR,abs_of_pos hh]
       rw [hδ]
       exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
 have hd:h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by field_simp
 dsimp [E] at hn hd
 apply (mul_le_mul_iff_left₀ hh).mp
 rw [mul_comm _ h,mul_comm _ h,hd]
 exact hn
lemma UC (a:ℕ → ℂ) {x:ℝ} (hx:0<x) :
   ZF a x=(x:ℂ)*YR a x:= by
 unfold ZF YR
 rw [mul_sum]
 apply sum_congr rfl
 intro n hn
 have hx0:(x:ℂ)≠0:= by exact_mod_cast hx.ne'
 push_cast
 field_simp
lemma X3 {x:ℝ} (hx:1<x) :
   x^(1+1/realLog x)=Real.exp 1*x:= by
 have hx0:0<x:= by linarith only [hx]
 have hlog:realLog x≠0:= (log_posR hx).ne'
 rw [rpow_add hx0,rpow_one,rpow_def_of_pos hx0]
 rw [mul_one_div_cancel hlog]
 ring
lemma XK (a:ℝ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ x:ℝ,1<x → 1≤realLog x →
       ‖ZF (J4 χ) x-Zk χ*(x:ℂ)^2/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-a)+x:= by
 obtain ⟨D,hD,hb⟩:= Xi ⌈a⌉₊
 refine ⟨D*Real.exp 1,by positivity,?_⟩
 intro q _ χ hp x hx hL
 have hx0:0<x:= by linarith only [hx]
 have hlog:0<realLog x:= log_posR hx
 have hσ:1<1+1/realLog x:= by linarith only [one_div_pos.mpr hlog]
 have hσ2:1+1/realLog x≤2:= by
   have:1/realLog x≤1:= (div_le_one hlog).mpr hL
   linarith only [this]
 have he:ZF (J4 χ) x-Zk χ*(x:ℂ)^2/2=
     (x:ℂ)*(YR (J4 χ) x-Zk χ*(x:ℂ)/2):= by
   rw [UC _ hx0]
   ring
 rw [he,norm_mul,norm_real,norm_eq_absR,abs_of_pos hx0]
 calc
   _≤x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/realLog x)/(realLog x)^⌈a⌉₊+1) :=
     mulLeft_le (hb q χ hp _ x hσ hσ2 hx) hx0.le
   _=D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-(⌈a⌉₊:ℝ))+x:= by
     rw [X3 hx,rpow_neg hlog.le,rpow_natCast]
     ring
   _≤_:= by
     have hn:a≤(⌈a⌉₊:ℝ):= le_ceil a
     gcongr
open scoped Classical in
lemma Qy (A B:ℝ) (hA:0<A) (hB:0<B) :
   ∃ M:ℝ,0<M∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ x:ℝ,2≤x → 1≤realLog x → (realLog x)^(2*A+2)≤x →
       (q:ℝ)≤(realLog x)^B →
       ‖Jh x χ‖≤M*x*(realLog x)^(-A):= by
 obtain ⟨D,hD,hb⟩:= XK (B+2*A+2)
 refine ⟨15*D+8,by positivity,?_⟩
 intro q _ χ hp x hx hL hpower hq
 let L:= realLog x
 let K:= A+2
 let a:= B+2*A+2
 let Q:= ((q:ℝ)+2)^(1/2:ℝ)
 let h:= x/L^K
 have hx0:0<x:= by linarith only [hx]
 have hx1:1<x:= by linarith only [hx]
 have hL0:0<L:= lt_of_lt_of_le zero_lt_one hL
 have hK:0<K:= by dsimp [K]; linarith only [hA]
 have ha:0<a:= by dsimp [a]; linarith only [hA,hB]
 have hpK:0<L^K:= rpow_pos_of_pos hL0 _
 have hh0:0<h:= div_pos hx0 hpK
 have hK1:1≤L^K:= one_le_rpow hL hK.le
 have hhx:h≤x:= (div_le_self hx0.le hK1)
 have hKh:L^K≤x:= by
   apply (rpow_le_rpow_of_exponent_le hL (show K≤2*A+2 by dsimp [K]; linarith only [hA])).trans
   exact hpower
 have hh1:1≤h:= (le_div_iff₀ hpK).mpr (by simpa using hKh)
 have hyx:x≤x+h:= by linarith only [hh1]
 have hy:1<x+h:= by linarith only [hhx,hh1]
 have hy2:x+h≤2*x:= by linarith only [hhx]
 have hLy:L≤realLog (x+h):= log_le_log hx0 hyx
 have hLy1:1≤realLog (x+h):= hL.trans hLy
 have hLy2:realLog (x+h)≤2*L:= by
   calc
     _≤realLog (x^2):= log_le_log (by linarith only [hy]) (by nlinarith only [hx,hy2])
     _=_:= by rw [log_powR]; rfl
 have hQ0:0≤Q:= by dsimp [Q]; positivity
 have hQ:Q≤3*L^B:= by
   have hq2:1≤(q:ℝ)+2:= by have:= cast_nonneg (α:=ℝ) q; linarith only []
   have hqpow:Q≤(q:ℝ)+2:= by
     simpa only [rpow_one] using
       rpow_le_rpow_of_exponent_le hq2 (show (1/2:ℝ)≤1 by norm_num)
   have hLB:1≤L^B:= one_le_rpow hL hB.le
   linarith only [hq,hqpow,hLB]
 let E (y:ℝ):= ‖ZF (J4 χ) y-Zk χ*(y:ℂ)^2/2‖
 have hEx:E x≤D*Q*x^2*L^(-a)+x:= hb q χ hp x hx1 hL
 have hEy:E (x+h)≤4*D*Q*x^2*L^(-a)+2*x:= by
   calc
     _≤D*Q*(x+h)^2*(realLog (x+h))^(-a)+(x+h):= hb q χ hp (x+h) hy hLy1
     _≤D*Q*(2*x)^2*L^(-a)+2*x:= by
       apply add_le_add _ hy2
       apply mul_le_mul _ (rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
       gcongr
     _=_:= by ring
 have hcoeff (n:ℕ) (hn:n∈IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     ‖J4 χ n‖≤2*L:= by
   have hn0:0<(n:ℝ):= by exact_mod_cast (show 0<n by have:= (memIocF.mp hn).1; omega)
   have hnx:(n:ℝ)≤x+h:= (le_floor_iff (by linarith only [hy]:0≤x+h)).mp (memIocF.mp hn).2
   exact (Jav χ n).trans ((log_le_log hn0 hnx).trans hLy2)
 have heq:Jh x χ=
     (∑ n∈IocF 0 ⌊x⌋₊,J4 χ n)-Zk χ*(x:ℂ):= by
   classical
   simp only [Jh,Zf,J4,Zk]
   split_ifs <;> simp
 rw [heq]
 have hu:= Ja0 hx0.le hh0 (show 0≤2*L by positivity)
   (J4 χ) (Zk χ) hcoeff
 change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖Zk χ‖*h/2 at hu
 have hδ:‖Zk χ‖*h/2≤h:= by
   have:= mulRight_le (QO χ) hh0.le
   linarith only [hyx,this]
 have htail:(h+1)*(2*L)≤4*h*L:= by nlinarith only [hh1,hLy1,hLy2]
 have herr:(E (x+h)+E x)/h≤15*D*x*L^(-A)+3*x*L^(-A):= by
   calc
     _≤(5*D*Q*x^2*L^(-a)+3*x)/h:= by
       apply divRight_le _ hh0.le
       linarith only [hEx,hEy]
     _≤(5*D*(3*L^B)*x^2*L^(-a)+3*x)/h:= by gcongr
     _=(15*D*L^B*x^2*L^(-a)+3*x)/h:= by ring
     _=15*D*x*L^(-A)+3*L^K:= by
       dsimp [h]
       rw [div_eq_mul_inv,inv_div]
       have hr:L^B*L^(-a)*L^K=L^(-A):= by
         rw [←rpow_add hL0,←rpow_add hL0]
         congr 1
         dsimp [a,K]
         ring
       field_simp
       linear_combination 15*D*x*hr
     _≤_:= by
       have ht:L^K≤x*L^(-A):= by
         calc
           _=L^(2*A+2)*L^(-A):= by rw [←rpow_add hL0]; congr 1; dsimp [K]; ring
           _≤_:= mulRight_le hpower (by positivity)
       linarith only [ht]
 have hsmall:h≤x*L^(-A):= by
   dsimp [h]
   rw [div_eq_mul_inv,←rpow_neg hL0.le]
   exact mulLeft_le
     (rpow_le_rpow_of_exponent_le hL (show -K≤-A by dsimp [K]; linarith only [])) hx0.le
 have htail':4*h*L≤4*x*L^(-A):= by
   calc
     _=4*x*L^(1-K):= by
       dsimp [h]
       rw [div_eq_mul_inv,Real.rpow_sub hL0,rpow_one]
       ring
     _≤_:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL (show 1-K≤-A by dsimp [K]; linarith only [])) (by positivity)
 calc
   _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖Zk χ‖*h/2:= hu
   _≤(15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) :=
     add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
   _=_:= by ring
lemma Jb2:Jaq:= by
 intro A B hA hB
 obtain ⟨M,hM,hb⟩:= Qy A B hA hB
 have hevent:∀ᶠ x:ℝ in atTop,2≤x∧1≤realLog x∧(realLog x)^(2*A+2)≤x:= by
   filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
     YO (2*A+2) (by norm_num:(0:ℝ)<1)] with x hx hex hp
   refine ⟨hx,?_,by simpa only [rpow_one] using hp⟩
   rw [←Real.log_exp (1:ℝ)]
   exact log_le_log (Real.exp_pos _) hex
 obtain ⟨x₀,hx₀⟩:= eventually_atTop.mp hevent
 refine ⟨M,hM,max x₀ 2,by have:= le_max_right x₀ (2:ℝ); linarith only [this],?_⟩
 intro x hx d hd hdlog χ hχ
 let:NeZero d:= ⟨ne_of_gt hd⟩
 obtain ⟨hx2,hlog,hpower⟩:= hx₀ x ((le_max_left _ _).trans hx)
 exact hb d χ hχ x hx2 hlog hpower hdlog
lemma bombieriVinogradov:Wr :=
 Wy Jb2
end LargePrimeGaps
end OAI

end
end

/-! Removing the prime powers from a residue class. -/
section
open Finset Real Filter OAI.LargePrimeGaps
open ArithmeticFunction (vonMangoldt_nonneg)
open scoped ArithmeticFunction
namespace OrdowskiPrimeSieve
lemma Jcn {x:ℝ} (hx:2≤x) {q c:ℕ} (hc:c<q)
   (hcop:c.Coprime q) :
   |(∑ p∈(range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=c),Real.log p) -
       x/q.totient|≤(Jr x q:ℝ)+2*√x*Real.log x:= by
 classical
 let s:= (Ioc 0 ⌊x⌋₊).filter (fun n=>n%q=c)
 let P:= (range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=c)
 have hP:s.filter Nat.Prime=P:= by
   ext n
   simp only [s,P,mem_filter,mem_Ioc,mem_range]
   constructor
   · rintro ⟨⟨⟨_,hb⟩,hm⟩,hp⟩
     exact ⟨by omega,hp,hm⟩
   · rintro ⟨hb,hp,hm⟩
     exact ⟨⟨⟨hp.pos,by omega⟩,hm⟩,hp⟩
 have hsum:∑ n∈s.filter Nat.Prime,ArithmeticFunction.vonMangoldt n =
     ∑ p∈P,Real.log p:= by
   apply sum_congr hP
   intro p hp
   exact ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2.1
 let D:= ∑ n∈s.filter (fun n=>¬ n.Prime),ArithmeticFunction.vonMangoldt n
 have hD:D≤2*√x*Real.log x:= by
   refine le_trans ?_ (Chebyshev.psi_sub_theta_le (x:= x) (by linarith only [hx]))
   rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
   exact sum_le_sum_of_subset_of_nonneg
     (fun n hn=>mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩)
     (fun n _ _=>vonMangoldt_nonneg)
 have hD0:0≤D:= sum_nonneg fun n _=>vonMangoldt_nonneg
 have hsplit:(∑ p∈P,Real.log p)+D =
     Zd ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c:= by
   rw [← hsum]
   exact sum_filter_add_sum_filter_not s Nat.Prime _
 have hsup:|Zd ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient| ≤
     (Jr x q:ℝ):= by
   have h:= Finset.le_sup (f:= fun r=>if Nat.Coprime r q then
     NNReal.mk |Zd ArithmeticFunction.vonMangoldt ⌊x⌋₊ q r-x/q.totient|
       (abs_nonneg _) else 0) (mem_range.mpr hc)
   simpa only [if_pos hcop,NNReal.coe_mk,Jr] using NNReal.coe_le_coe.mpr h
 change |(∑ p∈P,Real.log p)-x/q.totient|≤_
 rw [abs_le] at hsup ⊢
 constructor <;> linarith only [hsup.1,hsup.2,hsplit,hD,hD0]
end OrdowskiPrimeSieve
end

/-! Local quadratic fibres on units. -/
section
namespace OrdowskiPrimeSieve

open Finset

/-- The integral product of the two quadratic families in the Ordowski reduction. -/
def family (s x : ℕ) : ℕ :=
  ∏ d ∈ s.divisors, (((2*d)^2 + ((s/d)*x)^2) * ((2*d*x)^2 + (s/d)^2))

def vanishes {R : Type*} [CommRing R] (s : ℕ) (x : R) : Prop :=
  ∃ d ∈ s.divisors,
    (2 * (d:R))^2 + ((↑(s/d):R)*x)^2 = 0 ∨
    (2 * (d:R) * x)^2 + (↑(s/d):R)^2 = 0

noncomputable def bad (s m : ℕ) [NeZero m] : Finset (ZMod m)ˣ :=
  Finset.univ.filter fun x => @decide (vanishes s (x : ZMod m)) (Classical.propDecidable _)

theorem mem_bad {s m : ℕ} [NeZero m] {x : (ZMod m)ˣ} :
    x ∈ bad s m ↔ vanishes s (x : ZMod m) := by
  simp [bad]

private theorem quadratic_card {F : Type*} [Field F] [Fintype Fˣ] [DecidableEq F]
    (a b : F) (hb : b ≠ 0) :
    ((Finset.univ : Finset Fˣ).filter (fun (x : Fˣ) => a + b * (x:F)^2 = 0)).card ≤ 2 := by
  classical
  let T := (Finset.univ : Finset Fˣ).filter (fun (x : Fˣ) => a + b * (x:F)^2 = 0)
  change T.card ≤ 2
  rcases T.eq_empty_or_nonempty with he | ⟨z,hz⟩
  · simp [he]
  have hz' := (Finset.mem_filter.mp hz).2
  have hsub : T ⊆ {z, -z} := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have h : b * (x:F)^2 = b * (z:F)^2 := by
      apply add_left_cancel (a := a)
      exact hx'.trans hz'.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hb h) with h | h
    · simp [Units.ext h]
    · have : x = -z := Units.ext h
      simp [this]
  exact (Finset.card_le_card hsub).trans (by exact Finset.card_insert_le .. |>.trans (by simp))

theorem bad_card_le {s p : ℕ} [Fact p.Prime] (hs : 0 < s) (hp : 2*s < p) :
    (bad s p).card ≤ s.divisors.card * 4 := by
  classical
  let T (a b : ZMod p) := (Finset.univ : Finset (ZMod p)ˣ).filter
    fun (x : (ZMod p)ˣ) => a + b * (x : ZMod p)^2 = 0
  let U (d : ℕ) := T ((2*(d:ZMod p))^2) ((↑(s/d):ZMod p)^2) ∪
    T ((↑(s/d):ZMod p)^2) ((2*(d:ZMod p))^2)
  have sub : bad s p ⊆ s.divisors.biUnion U := by
    intro x hx
    obtain ⟨d,hd,h⟩ := mem_bad.mp hx
    apply Finset.mem_biUnion.mpr
    refine ⟨d,hd,?_⟩
    rcases h with h | h
    · apply Finset.mem_union_left
      simpa [T,mul_pow] using h
    · apply Finset.mem_union_right
      simpa [T,mul_pow,add_comm] using h
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le_card_mul
  intro d hd
  have dd := (Nat.mem_divisors.mp hd).1
  have dpos := Nat.pos_of_dvd_of_pos dd hs
  have dle := Nat.le_of_dvd hs dd
  have epos := Nat.div_pos dle dpos
  have ele := Nat.div_le_self s d
  have en : (↑(s/d) : ZMod p) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt epos (by omega) ((ZMod.natCast_eq_zero_iff ..).mp h)
  have dn : 2*(d : ZMod p) ≠ 0 := by
    intro h
    have hh : ((2*d:ℕ):ZMod p)=0 := by simpa using h
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff ..).mp hh)
  exact (Finset.card_union_le ..).trans (Nat.add_le_add
    (quadratic_card _ _ (pow_ne_zero 2 en)) (quadratic_card _ _ (pow_ne_zero 2 dn)))

end OrdowskiPrimeSieve
end

/-! The exact multiplicative root count. -/
section
open Finset

namespace OrdowskiPrimeSieve

def value {R : Type*} [CommSemiring R] (s : ℕ) (x : R) : R :=
  ∏ d ∈ s.divisors, (((2*(d:R))^2 + ((↑(s/d):R)*x)^2) *
      ((2*(d:R)*x)^2 + (↑(s/d):R)^2))

theorem map_value {R S : Type*} [CommSemiring R] [CommSemiring S] (h : R →+* S)
    (s : ℕ) (x : R) : h (value s x) = value s (h x) := by simp [value,map_ofNat]

theorem nat_value (s x : ℕ) : value s x = family s x := by simp [value,family]

private theorem value_zero_iff {F : Type*} [Field F] (s : ℕ) (x : F) :
    value s x = 0 ↔ vanishes s x := by
  classical
  simp [value,vanishes,Finset.prod_eq_zero_iff]

noncomputable def roots (s m : ℕ) [NeZero m] : Finset (ZMod m)ˣ :=
  Finset.univ.filter (fun (x : (ZMod m)ˣ) => value s (x:ZMod m) = 0)

noncomputable def count (s m : ℕ) : ℕ :=
  if h : m = 0 then 0 else haveI : NeZero m := ⟨h⟩; (roots s m).card

theorem count_eq (s m : ℕ) [NeZero m] : count s m = (roots s m).card :=
  dif_neg (NeZero.ne m)

theorem count_le {s p : ℕ} [Fact p.Prime] (hs : 0 < s) (hp : 2*s<p) :
    count s p ≤ s.divisors.card * 4 := by
  rw [count_eq]
  have he : roots s p = bad s p := by
    ext x
    simp [roots,mem_bad,value_zero_iff]
  exact he ▸ bad_card_le hs hp

theorem count_one (s : ℕ) : count s 1 = 1 := by
  rw [count_eq]
  have h (x : (ZMod 1)ˣ) : value s (x : ZMod 1) = 0 := Subsingleton.elim _ _
  simp [roots,h]

theorem count_mul {m n : ℕ} [NeZero m] [NeZero n] (hmn : m.Coprime n) (s : ℕ) :
    count s (m*n) = count s m * count s n := by
  let e := ZMod.chineseRemainder hmn
  let U := (Units.mapEquiv e.toMulEquiv).trans (MulEquiv.prodUnits : _ ≃* (ZMod m)ˣ × (ZMod n)ˣ)
  rw [count_eq,count_eq,count_eq,← Finset.card_product]
  have mem (x : (ZMod (m*n))ˣ) : x ∈ roots s (m*n) ↔ U x ∈ roots s m ×ˢ roots s n := by
    simp only [roots,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product]
    have hf := map_value ((RingHom.fst _ _).comp e.toRingHom) s (x : ZMod (m*n))
    have hg := map_value ((RingHom.snd _ _).comp e.toRingHom) s (x : ZMod (m*n))
    change (e (value s (x : ZMod (m*n)))).1 = value s (((U x).1 : (ZMod m)ˣ) : ZMod m) at hf
    change (e (value s (x : ZMod (m*n)))).2 = value s (((U x).2 : (ZMod n)ˣ) : ZMod n) at hg
    rw [← hf,← hg]
    constructor
    · intro h; simp [h]
    · rintro ⟨h,k⟩; apply e.injective; rw [map_zero]; exact Prod.ext h k
  apply Finset.card_bij' (fun x _ => U x) (fun y _ => U.symm y)
  · intro x hx; exact (mem x).mp hx
  · intro y hy; apply (mem _).mpr; simpa using hy
  · intros; exact U.symm_apply_apply _
  · intros; exact U.apply_symm_apply _

end OrdowskiPrimeSieve
end

/-! Admissibility and local densities. -/
section
open Finset Real

namespace OrdowskiPrimeSieve

noncomputable def density (s m : ℕ) : ℝ := (count s m : ℝ) / m.totient

theorem count_lt (s : ℕ) (hs : 0<s) (ho : Odd s) (sf : Squarefree s)
    {p : ℕ} (hp : p.Prime) : count s p < p.totient := by
  let : Fact p.Prime := ⟨hp⟩
  rw [count_eq,← ZMod.card_units_eq_totient]
  obtain ⟨a,ha,H⟩ := OrdowskiDivisors.polynomial_admissibility hs ho sf p hp
  let u := ZMod.unitOfCoprime a (hp.coprime_iff_not_dvd.mpr ha).symm
  have hn : u ∉ roots s p := by
    intro h
    have hv : value s (u : ZMod p) = 0 := (mem_filter.mp h).2
    have hnat : p ∣ family s a := by
      apply (ZMod.natCast_eq_zero_iff ..).mp
      rw [← nat_value]
      change (Nat.castRingHom (ZMod p)) (value s a) = 0
      rw [map_value]
      exact hv
    obtain ⟨d,hd,hprod⟩ := (hp.prime.dvd_finsetProd_iff _).mp hnat
    have hdvd := (Nat.mem_divisors.mp hd).1
    have both := H d (s/d) (Nat.mul_div_cancel' hdvd)
    exact (hp.dvd_mul.mp hprod).elim both.1 both.2
  rw [← Finset.card_univ]
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr ⟨u,Finset.mem_univ _,hn⟩)

theorem density_mult (s P : ℕ) (hP : P ≠ 0) :
    Nat.IsMultiplicativeOnDivisors P (density s) := by
  refine ⟨by simp [density,count_one],?_⟩
  intro a b ha hb hab
  let : NeZero a := ⟨fun h => hP (zero_dvd_iff.mp (h ▸ ha))⟩
  let : NeZero b := ⟨fun h => hP (zero_dvd_iff.mp (h ▸ hb))⟩
  simp [density,count_mul hab,Nat.totient_mul hab,mul_div_mul_comm]

theorem density_bounds {s p : ℕ} (hs : 0<s) (ho : Odd s) (sf : Squarefree s) (hp : p.Prime) :
    0 ≤ density s p ∧ density s p < 1 := by
  constructor
  · unfold density; positivity
  · unfold density
    have pos : (0:ℝ) < p.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
    rw [div_lt_one pos]; exact_mod_cast count_lt s hs ho sf hp

theorem large_density {s p : ℕ} (hs : 0<s) (hp : p.Prime) (hsp : 2*s < p) :
    density s p ≤ (2*(s.divisors.card*4:ℕ):ℝ)/p := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 := hp.two_le
  have hc : (count s p : ℝ) ≤ (s.divisors.card*4:ℕ) := by exact_mod_cast count_le hs hsp
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast h2
  unfold density
  rw [Nat.totient_prime hp,Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  calc
    (count s p : ℝ)*p ≤ (s.divisors.card*4:ℕ)*p := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (s.divisors.card*4): (0:ℝ) ≤ _) (sub_nonneg.mpr p2)]

end OrdowskiPrimeSieve
end

/-! Prime reciprocal sums on real intervals. -/
section
open Finset Filter Real MeasureTheory
open scoped BigOperators Topology

namespace OrdowskiPrimeSieve

private theorem pi_uniform : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
    (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ C*t/log t := by
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.1 (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  let C := max (log 4 + 1) (Nat.primeCounting ⌊T⌋₊ : ℝ)
  have hc : 0 < C := lt_of_lt_of_le (by positivity : 0 < log 4 + 1) (le_max_left _ _)
  refine ⟨C,hc,fun t ht => ?_⟩
  have hlog := log_pos (by linarith : 1 < t)
  by_cases H : T ≤ t
  · exact (hT t H).trans (by dsimp [C]; gcongr; exact le_max_left _ _)
  · have a : (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ C := by
      apply le_trans _ (le_max_right _ _)
      exact_mod_cast Nat.monotone_primeCounting (Nat.floor_mono (le_of_not_ge H))
    apply a.trans
    apply (le_div_iff₀ hlog).mpr
    gcongr
    exact (log_le_sub_one_of_pos (by linarith : 0<t)).trans (by linarith)

private def coeff (n : ℕ) : ℝ := if n.Prime then 1 else 0

private theorem primePrefix (t : ℝ) :
    ∑ n ∈ Icc 0 ⌊t⌋₊, coeff n = (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
  simp [coeff,Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range,Nat.range_succ_eq_Icc_zero]

private theorem interval_sum {C : ℝ} (hc : 0 < C)
    (hpi : ∀ t : ℝ, 2 ≤ t → (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ C*t/log t)
    {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z) :
    ∑ p ∈ (Ioc ⌊w⌋₊ ⌊z⌋₊).filter Nat.Prime, (p:ℝ)⁻¹ ≤
      C / log 2 + C * (log (log z) - log (log w)) := by
  have hw0 : 0<w := by linarith
  have hz0 : 0<z := by linarith
  have hzi : 1<z := by linarith
  have hwi : 1<w := by linarith
  have hcInv : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc w z) :=
    (continuousOn_id.pow 2).inv₀ fun x hx => pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le hw0 hx.1))
  have hder : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc w z) := by
    rw [deriv_inv']
    exact hcInv.neg.integrableOn_Icc
  have H := sum_mul_eq_sub_sub_integral_mul coeff (f:=fun t : ℝ => t⁻¹) hw0.le hwz
    (fun t ht => by fun_prop (disch := grind)) hder
  simp only [primePrefix,deriv_inv] at H
  rw [← intervalIntegral.integral_of_le hwz] at H
  have hint : IntervalIntegrable (fun t : ℝ => (t^2)⁻¹ * (Nat.primeCounting ⌊t⌋₊ : ℝ))
      volume w z := by
    have der := integrableOn_mul_sum_Icc coeff (m:=0) hw0.le hcInv.integrableOn_Icc
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hwz]
    simpa only [primePrefix] using der.mono_set Set.Ioc_subset_Icc_self
  have hmajor : IntervalIntegrable (fun t : ℝ => C*(t⁻¹/log t)) volume w z := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hwz]
    fun_prop (disch := grind [log_pos])
  have bound := intervalIntegral.integral_mono_on hwz hint hmajor (fun t ht => by
    have ht2 : 2≤t := le_trans hw ht.1
    have ht0 : 0<t := by linarith
    calc
      (t^2)⁻¹ * (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ (t^2)⁻¹ * (C*t/log t) := by gcongr; exact hpi t ht2
      _ = C*(t⁻¹/log t) := by field_simp)
  rw [intervalIntegral.integral_const_mul,integral_inv_div_log hwi hzi] at bound
  have hzterm : z⁻¹*(Nat.primeCounting ⌊z⌋₊ : ℝ) ≤ C/log 2 := by
    calc
      _ ≤ z⁻¹*(C*z/log z) := by gcongr; exact hpi z (le_trans hw hwz)
      _ = C/log z := by field_simp
      _ ≤ C/log 2 := by gcongr; linarith
  have hwterm : 0 ≤ w⁻¹*(Nat.primeCounting ⌊w⌋₊ : ℝ) := by positivity
  have eq : ∑ p ∈ (Ioc ⌊w⌋₊ ⌊z⌋₊).filter Nat.Prime, (p:ℝ)⁻¹ =
      ∑ p ∈ Ioc ⌊w⌋₊ ⌊z⌋₊, (p:ℝ)⁻¹ * coeff p := by
    simp [coeff,Finset.sum_filter,mul_ite]
  rw [eq,H]
  simp_rw [neg_mul]
  rw [intervalIntegral.integral_neg]
  linarith

theorem prime_reciprocals :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (w z : ℝ), 2 ≤ w → w ≤ z →
      (∀ p ∈ S, p.Prime ∧ w ≤ p ∧ (p:ℝ) < z) →
      ∑ p ∈ S, (p:ℝ)⁻¹ ≤ (1+C/log 2) + C*(log (log z) - log (log w)) := by
  obtain ⟨C,hC,H⟩ := pi_uniform
  refine ⟨C,hC,?_⟩
  intro S w z hw hwz hS
  let T := (Ioc ⌊w⌋₊ ⌊z⌋₊).filter Nat.Prime
  have sub : S ⊆ insert ⌊w⌋₊ T := by
    intro p hp
    obtain ⟨P,hlo,hhi⟩ := hS p hp
    have lo : ⌊w⌋₊ ≤ p := by simpa using Nat.floor_mono hlo
    by_cases he : p = ⌊w⌋₊
    · simp [he]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨by omega,(Nat.le_floor_iff (by linarith : 0 ≤ z)).mpr hhi.le⟩,P⟩)
  have notin : ⌊w⌋₊ ∉ T := by simp [T]
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p:ℝ)⁻¹) sub
    (by intros; positivity)
  rw [Finset.sum_insert notin] at bound
  have floorpos : 1 ≤ ⌊w⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by push_cast; linarith)
  have invbd : (↑⌊w⌋₊ : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ (by exact_mod_cast (by omega : 0 < ⌊w⌋₊))).mpr
    (by exact_mod_cast floorpos)
  have ht : ∑ p ∈ T, (p:ℝ)⁻¹ ≤ _ := interval_sum hC H hw hwz
  linarith

end OrdowskiPrimeSieve
end

/-! Logarithmic cost of local sifting. -/
section
open Finset Real

namespace OrdowskiPrimeSieve

theorem log_cost {s : ℕ} (hs : 0<s) (ho : Odd s) (sf : Squarefree s) :
    ∃ L : ℝ, 0 < L ∧ ∀ p : ℕ, p.Prime → -log (1-density s p) ≤ L/p := by
  let K := s.divisors.card*4
  let N := 2*s+4*K+2
  let E := ∑ p ∈ range (N+1), |(p:ℝ) * log (1-density s p)|
  let L := 1+E+4*(K:ℝ)
  have Epos : 0 ≤ E := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have Kpos : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have LL : 0<L := by dsimp [L]; linarith
  refine ⟨L,LL,fun p hp => ?_⟩
  have pp : (0:ℝ)<p := by exact_mod_cast hp.pos
  by_cases big : N < p
  · have hsp : 2*s<p := by dsimp [N] at big; omega
    have hbig : 4*K < p := by dsimp [N] at big; omega
    have DK := large_density hs hp hsp
    change density s p ≤ (2*(K:ℝ))/p at DK
    have prodle := (le_div_iff₀ pp).mp DK
    have h4 : 4*(K:ℝ)<p := by exact_mod_cast hbig
    have hhalf : density s p ≤ 1/2 := by
      apply DK.trans
      apply (div_le_iff₀ pp).mpr
      linarith
    obtain ⟨d0,d1⟩ := density_bounds hs ho sf hp
    have cp : 0<1-density s p := by linarith
    have hlog := log_le_sub_one_of_pos (inv_pos.mpr cp)
    rw [log_inv] at hlog
    have hinv : (1-density s p)⁻¹ ≤ 1+2*density s p := by
      rw [inv_le_iff_one_le_mul₀ cp]
      nlinarith [mul_nonneg d0 (sub_nonneg.mpr hhalf)]
    apply (le_div_iff₀ pp).mpr
    calc
      -log (1-density s p)*p ≤ (2*density s p)*p := by gcongr; linarith
      _ ≤ 4*(K:ℝ) := by linarith
      _ ≤ L := by dsimp [L]; linarith
  · have hb := Finset.single_le_sum (f := fun j : ℕ => |(j:ℝ)*log (1-density s j)|)
      (fun j _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : p < N+1))
    change |(p:ℝ)*log (1-density s p)| ≤ E at hb
    apply (le_div_iff₀ pp).mpr
    have h := neg_le_abs ((p:ℝ)*log (1-density s p))
    dsimp [L]
    linarith

end OrdowskiPrimeSieve
end

/-! One-sided sieve dimension. -/
section
open Finset Real

namespace OrdowskiPrimeSieve

theorem dimension_uniform {s : ℕ} (hs : 0<s) (ho : Odd s) (sf : Squarefree s) :
    ∃ κ K : ℝ, 0 < κ ∧ 1 ≤ K ∧ ∀ P : ℕ, P ≠ 0 →
        Nat.IsOneSidedSieveDimension P (density s) κ K := by
  obtain ⟨L,hL,hl⟩ := log_cost hs ho sf
  obtain ⟨C,hC,hc⟩ := prime_reciprocals
  let K := exp (L*(1+C/log 2))
  have hK : 1≤K := by dsimp [K]; apply Real.one_le_exp; positivity
  refine ⟨L*C,K,mul_pos hL hC,hK,fun P hP => ⟨mul_pos hL hC,hK,density_mult s P hP,?_,?_⟩⟩
  · intro p hp; exact density_bounds hs ho sf (Nat.prime_of_mem_primeFactors hp)
  · intro w z hw hwz
    let S := P.primeFactors.filter fun p : ℕ => w ≤ (p:ℝ) ∧ (p:ℝ)<z
    have good (p : ℕ) (hp : p ∈ S) : p.Prime ∧ w ≤ (p:ℝ) ∧ (p:ℝ)<z :=
      ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩
    have sumle : ∑ p ∈ S, -log (1-density s p) ≤ L*(1+C/log 2)+L*C*(log (log z)-log (log w)) := by
      calc
        _ ≤ ∑ p ∈ S, L*(p:ℝ)⁻¹ := Finset.sum_le_sum fun p hp => by
          simpa only [div_eq_mul_inv] using hl p (good p hp).1
        _ = L*∑ p ∈ S, (p:ℝ)⁻¹ := (Finset.mul_sum ..).symm
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left (hc S w z hw hwz good) hL.le
          linarith
    have lw : 0<log w := log_pos (by linarith)
    have lz : 0<log z := log_pos (by linarith)
    change (∏ p ∈ S, (1-density s p)⁻¹) ≤ K*_
    calc
      _ = ∏ p ∈ S, exp (-log (1-density s p)) := by
        apply Finset.prod_congr rfl
        intro p hp
        have h := (density_bounds hs ho sf (good p hp).1).2
        rw [exp_neg,exp_log (sub_pos.mpr h)]
      _ = exp (∑ p ∈ S, -log (1-density s p)) := (Real.exp_sum ..).symm
      _ ≤ _ := le_trans (Real.exp_le_exp.mpr sumle) (le_of_eq (by
        rw [Real.exp_add,Real.rpow_def_of_pos (div_pos lz lw),Real.log_div lz.ne' lw.ne']
        dsimp [K]
        ring_nf))

end OrdowskiPrimeSieve
end

/-! Euler product for the weighted second moment. -/
section
open Finset Real
namespace OrdowskiPrimeSieve

noncomputable def weight (s m : ℕ) : ℝ := (count s m : ℝ)^2 / m.totient

private noncomputable def arithWeight (s : ℕ) : ArithmeticFunction ℝ :=
  ⟨weight s,by simp [weight,count]⟩

private theorem arithWeight_mult (s : ℕ) : (arithWeight s).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · change weight s 1 = 1
    simp [weight,count_one]
  · intro a b ha hb h
    let : NeZero a := ⟨ha⟩
    let : NeZero b := ⟨hb⟩
    change weight s (a*b) = weight s a * weight s b
    simp [weight,count_mul h,Nat.totient_mul h,mul_pow,mul_div_mul_comm]

theorem weight_product {P : ℕ} (hP : Squarefree P) (s : ℕ) :
    ∑ d ∈ P.divisors, weight s d = ∏ p ∈ P.primeFactors, (1+weight s p) := by
  open scoped ArithmeticFunction in
  have H := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_add_of_squarefree
    (arithWeight_mult s) (g := (ArithmeticFunction.zeta : ArithmeticFunction ℝ))
    (by arith_mult) hP
  rw [ArithmeticFunction.prodPrimeFactors_apply hP.ne_zero,ArithmeticFunction.coe_mul_zeta_apply] at H
  refine H.symm.trans (Finset.prod_congr rfl fun p hp => ?_)
  have hp0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  change weight s p + (ArithmeticFunction.zeta p : ℕ) = _
  simp [ArithmeticFunction.zeta_apply,hp0,add_comm]

theorem prime_count_uniform (s : ℕ) (hs : 0<s) (ho : Odd s) (sf : Squarefree s) :
    ∃ B : ℕ, 0 < B ∧ ∀ p : ℕ, p.Prime → count s p ≤ B := by
  refine ⟨2*s+s.divisors.card*4,by omega,fun p hp => ?_⟩
  by_cases big : 2*s < p
  · let : Fact p.Prime := ⟨hp⟩
    have := count_le hs big
    omega
  · have := count_lt s hs ho sf hp
    have := Nat.totient_le p
    omega

theorem weight_product_bound {s : ℕ} (hs : 0<s) (ho : Odd s) (sf : Squarefree s) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (P : ℕ) (z : ℝ), Squarefree P → 2 ≤ z →
       (∀ p ∈ P.primeFactors, (p:ℝ)<z) →
       ∑ d ∈ P.divisors, weight s d ≤ A*(log z)^B := by
  obtain ⟨K,hK,bnd⟩ := prime_count_uniform s hs ho sf
  obtain ⟨C,hC,harm⟩ := prime_reciprocals
  let L := 2*(K:ℝ)^2
  let B := L*C
  let A := exp (L*(1+C/log 2)-B*log (log 2))
  have hL : 0<L := by dsimp [L]; positivity
  have hB : 0<B := mul_pos hL hC
  refine ⟨A,B,exp_pos _,hB,?_⟩
  intro P z hP hz hpz
  have bound (p : ℕ) (hp : p ∈ P.primeFactors) : weight s p ≤ L*(p:ℝ)⁻¹ := by
    have Pp := Nat.prime_of_mem_primeFactors hp
    have p2 : (2:ℝ) ≤ p := by exact_mod_cast Pp.two_le
    have kbd : (count s p : ℝ) ≤ K := by exact_mod_cast bnd p Pp
    rw [weight,Nat.totient_prime Pp,Nat.cast_sub Pp.one_le,Nat.cast_one,← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    calc
      _ ≤ (K:ℝ)^2*p := by gcongr
      _ ≤ _ := by dsimp [L]; nlinarith [mul_nonneg (sq_nonneg (K:ℝ)) (sub_nonneg.mpr p2)]
  have sumle : ∑ p ∈ P.primeFactors, weight s p ≤
      L*(1+C/log 2)+B*(log (log z)-log (log 2)) := by
    calc
      _ ≤ ∑ p ∈ P.primeFactors,L*(p:ℝ)⁻¹ := Finset.sum_le_sum bound
      _ = _ := Finset.mul_sum .. |>.symm
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_left (harm P.primeFactors 2 z le_rfl hz
          (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le,hpz p hp⟩)) hL.le
        dsimp [B]; linarith
  rw [weight_product hP]
  calc
    _ ≤ ∏ p ∈ P.primeFactors, exp (weight s p) := by
      apply Finset.prod_le_prod
      · intro p hp; unfold weight; positivity
      · intro p hp; linarith [Real.add_one_le_exp (weight s p)]
    _ = _ := (Real.exp_sum ..).symm
    _ ≤ _ := (Real.exp_le_exp.mpr sumle).trans_eq (by
      dsimp [A]; rw [Real.rpow_def_of_pos (Real.log_pos (by linarith : 1<z)),← Real.exp_add]; ring_nf)

end OrdowskiPrimeSieve
end

/-! Prime inputs partitioned into residue classes. -/
section
open Finset Real
namespace OrdowskiPrimeSieve

noncomputable def residues (s m : ℕ) [NeZero m] : Finset ℕ :=
  (roots s m).image fun (x : (ZMod m)ˣ) => (x : ZMod m).val

theorem residues_card (s m : ℕ) [NeZero m] : (residues s m).card = count s m := by
  rw [count_eq]
  exact Finset.card_image_of_injective _ (ZMod.val_injective m |>.comp Units.val_injective)

theorem residue_spec {s m a : ℕ} [NeZero m] (ha : a ∈ residues s m) : a < m ∧ a.Coprime m := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
  exact ⟨ZMod.val_lt _,ZMod.val_coe_unit_coprime x⟩

theorem residue_iff {s m q : ℕ} [NeZero m] (hc : q.Coprime m) :
    q%m ∈ residues s m ↔ m ∣ family s q := by
  let u := ZMod.unitOfCoprime q hc
  have hu : (u:ZMod m).val = q%m := ZMod.val_natCast ..
  have root : u ∈ roots s m ↔ m ∣ family s q := by
    simp only [roots,mem_filter,mem_univ,true_and,← nat_value]
    change value s ((Nat.castRingHom (ZMod m)) q) = 0 ↔ _
    rw [← map_value]
    exact ZMod.natCast_eq_zero_iff ..
  rw [← root,← hu]
  constructor
  · intro h
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp h
    have vu : v = u := Units.ext (ZMod.val_injective m he)
    simpa [vu] using hv
  · exact fun h => Finset.mem_image_of_mem _ h

def inputs (t X : ℕ) : Finset ℕ := (Ioc t X).filter Nat.Prime

noncomputable def classes (t X m a : ℕ) : ℝ :=
  ∑ q ∈ (inputs t X).filter (fun q => q%m=a), log q

noncomputable def mass (s t X m : ℕ) : ℝ :=
  ∑ q ∈ (inputs t X).filter (fun q => m ∣ family s q), log q

theorem mass_eq {t X m : ℕ} [NeZero m] (hm : m ≤ t) (s : ℕ) :
    mass s t X m = ∑ a ∈ residues s m, classes t X m a := by
  unfold classes mass
  rw [Finset.sum_fiberwise_eq_sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro q hq
  obtain ⟨hr,P⟩ := Finset.mem_filter.mp hq
  have hqm : m<q := lt_of_le_of_lt hm (Finset.mem_Ioc.mp hr).1
  exact (residue_iff (s:=s) (P.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (NeZero.pos m) hqm))).symm

end OrdowskiPrimeSieve
end

/-! Distribution of the quadratic product. -/
section
open Finset Real OAI.LargePrimeGaps
namespace OrdowskiPrimeSieve

theorem class_error {X t m a : ℕ} (hX : 2≤X) (ha : a < m) (hc : a.Coprime m) :
    |classes t X m a - (X:ℝ)/m.totient| ≤
    (Jr X m:ℝ) + 2*sqrt X*log X + (t+1:ℕ)*log X := by
  let F := (range (X+1)).filter (fun q : ℕ => q.Prime ∧ q%m=a)
  let L := F.filter fun q => q≤t
  have hAP : |(∑ q ∈ F, log q) - (X:ℝ)/m.totient| ≤
      (Jr X m:ℝ)+2*sqrt X*log X := by
    simpa [F] using Jcn (x:=(X:ℝ)) (by exact_mod_cast hX) ha hc
  have split : classes t X m a + (∑ q ∈ L, log q) = ∑ q ∈ F, log q := by
    have he : (inputs t X).filter (fun q : ℕ => q%m=a) = F.filter (fun q => ¬ q≤t) := by
      ext q
      simp only [inputs,F,mem_filter,mem_range,mem_Ioc]
      grind
    rw [classes,he,add_comm]
    exact Finset.sum_filter_add_sum_filter_not F _ _
  have pos : 0≤∑ q ∈ L, log q := Finset.sum_nonneg fun q hq => by
    have hp := (mem_filter.mp (mem_filter.mp hq).1).2.1
    exact log_nonneg (by exact_mod_cast hp.one_le)
  have small : ∑ q ∈ L, log q ≤ (t+1:ℕ)*log X := by
    have hsub : L ⊆ range (t+1) := fun q hq => mem_range.mpr (by have := (mem_filter.mp hq).2; omega)
    calc
      _ ≤ ∑ _q ∈ L, log X := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hb,Q,_⟩ := mem_filter.mp (mem_filter.mp hq).1
        apply log_le_log (by exact_mod_cast Q.pos)
        exact_mod_cast (show q ≤ X by have := mem_range.mp hb; omega)
      _ = (L.card:ℝ)*log X := by simp
      _ ≤ _ := by
        gcongr
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  rw [abs_le] at hAP ⊢
  constructor <;> linarith

theorem mass_error {s X t m : ℕ} [NeZero m] (hX : 2≤X) (ht : m ≤ t) :
    |mass s t X m - density s m*X| ≤ (count s m:ℝ) *
      ((Jr X m:ℝ) + 2*sqrt X*log X + (t+1:ℕ)*log X) := by
  have h : density s m * X = ∑ _a ∈ residues s m, (X:ℝ)/m.totient := by
    simp [density,residues_card]; ring
  rw [mass_eq ht,h,← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ residues s m, ((Jr X m:ℝ)+2*sqrt X*log X+(t+1:ℕ)*log X) := by
      apply Finset.sum_le_sum
      intro a ha
      exact class_error hX (residue_spec ha).1 (residue_spec ha).2
    _ = _ := by simp [residues_card]; ring

end OrdowskiPrimeSieve
end

/-! Elementary pointwise progression bound. -/
section
open Finset Real OAI.LargePrimeGaps
open ArithmeticFunction (vonMangoldt)
namespace OrdowskiPrimeSieve

theorem crude_progression {X m a : ℕ} (hm : 0 < m) (hle : m≤X) :
    Zd vonMangoldt X m a ≤ (2*(X:ℝ)*log X)/(m:ℝ) := by
  let T := (Ioc 0 X).filter (fun n : ℕ => n%m=a)
  have hc : T.card ≤ X/m+1 := by
    calc
      _ = (T.image fun n => n/m).card := by
        symm; apply Finset.card_image_of_injOn
        intro x hx y hy he
        obtain ⟨_,ex⟩ := Finset.mem_filter.mp hx
        obtain ⟨_,ey⟩ := Finset.mem_filter.mp hy
        have hx := Nat.mod_add_div x m
        have hy := Nat.mod_add_div y m
        dsimp at he
        change x%m=a at ex
        change y%m=a at ey
        rw [ex,he] at hx
        rw [ey] at hy
        exact hx.symm.trans hy
      _ ≤ (range (X/m+1)).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ((Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).2)))
      _ = _ := Finset.card_range _
  have cx : (T.card:ℝ) ≤ 2*(X:ℝ)/m := by
    have hmd : X/m*m ≤ X := Nat.div_mul_le_self .. 
    have hcard : T.card*m ≤ 2*X := by
      calc
        _ ≤ (X/m+1)*m := Nat.mul_le_mul_right m hc
        _ ≤ _ := by rw [Nat.add_mul]; omega
    apply (le_div_iff₀ (by exact_mod_cast hm)).mpr
    exact_mod_cast hcard
  have log0 : 0 ≤ log (X:ℝ) := log_nonneg (by exact_mod_cast (show 1≤X by omega))
  change ∑ n ∈ T, vonMangoldt n ≤ _
  calc
    _ ≤ ∑ _n ∈ T, log X := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hn1,hn2⟩ := mem_Ioc.mp (mem_filter.mp hn).1
      exact (ArithmeticFunction.vonMangoldt_le_log).trans
        (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hn2))
    _ = (T.card:ℝ)*log X := by simp
    _ ≤ (2*(X:ℝ)/m)*log X := mul_le_mul_of_nonneg_right cx log0
    _ = _ := by ring

theorem jr_crude {X m : ℕ} (hm : 0 < m) (hle : m ≤ X) (hlog : 1 ≤ log (X:ℝ)) :
    (Jr X m:ℝ) ≤ (3*(X:ℝ)*log X)/m.totient := by
  have ph : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have xm : (0:ℝ)≤X := Nat.cast_nonneg _
  have bound0 : 0 ≤ (3*(X:ℝ)*log X)/m.totient := by positivity
  change ((range m).sup _ : NNReal) ≤ (⟨_,bound0⟩ : NNReal)
  apply Finset.sup_le
  intro a ha
  by_cases hcop : a.Coprime m
  · simp only [if_pos hcop,Nat.floor_natCast]
    apply NNReal.coe_le_coe.mp
    change |Zd vonMangoldt X m a - (X:ℝ)/m.totient| ≤ 3*(X:ℝ)*log X/m.totient
    rw [abs_le]
    have zn : 0 ≤ Zd vonMangoldt X m a := by unfold Zd JaX; exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have zb := crude_progression (a:=a) hm hle
    have phim : (m.totient:ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
    have zbound : Zd vonMangoldt X m a ≤ 2*(X:ℝ)*log X/m.totient :=
      zb.trans (div_le_div_of_nonneg_left (by positivity) ph phim)
    constructor
    · have h : (X:ℝ)/m.totient ≤ 3*(X:ℝ)*log X/m.totient := by
        gcongr
        nlinarith [mul_nonneg xm (sub_nonneg.mpr hlog)]
      linarith
    · have h : 2*(X:ℝ)*log X/m.totient ≤ 3*(X:ℝ)*log X/m.totient := by gcongr <;> norm_num
      have xpos : 0 ≤ (X:ℝ)/m.totient := by positivity
      linarith
  · rw [if_neg hcop]
    apply NNReal.coe_le_coe.mp
    exact bound0

end OrdowskiPrimeSieve
end

/-! Sum of the weighted progression errors. -/
section
open Finset Real OAI.LargePrimeGaps
namespace OrdowskiPrimeSieve

def moduli (P D : ℕ) := P.divisors.filter fun d => d ≤ D

theorem aggregate {s P D X : ℕ} (hP : P ≠ 0) (hXD : D ≤ X) (hX : 2 ≤ X)
    (hlog : 1 ≤ log (X:ℝ)) {H : ℝ} (hH : 0<H) :
    ∑ d ∈ moduli P D, |mass s D X d-density s d*X| ≤
      H*(∑ d ∈ Icc 1 D, (Jr X d:ℝ)) +
      (3*(X:ℝ)*log X/H)*(∑ d ∈ P.divisors,weight s d) +
      (D:ℝ)^2*(2*sqrt X*log X+(D+1:ℕ)*log X) := by
  let E := 2*sqrt X*log X+(D+1:ℕ)*log X
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let M := moduli P D
  have hmd (d : ℕ) (hd : d ∈ M) : 0 < d ∧ d ≤ D :=
    ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
      (Nat.pos_of_ne_zero hP), (Finset.mem_filter.mp hd).2⟩
  have sub : M ⊆ Icc 1 D := fun d hd => Finset.mem_Icc.mpr (hmd d hd)
  have casebound (d : ℕ) (hd : d ∈ M) :
      |mass s D X d-density s d*X| ≤
      H*(Jr X d:ℝ) + (3*(X:ℝ)*log X/H)*weight s d + (D:ℝ)*E := by
    obtain ⟨hdp,hdD⟩ := hmd d hd
    let : NeZero d := ⟨hdp.ne'⟩
    let r : ℝ := count s d
    let j : ℝ := Jr X d
    have r0 : 0≤r := Nat.cast_nonneg _
    have j0 : 0≤j := NNReal.coe_nonneg _
    have rd : r ≤ D := by
      have h : count s d ≤ d := by
        rw [count_eq]
        refine (Finset.card_le_univ _).trans ?_
        rw [ZMod.card_units_eq_totient]
        exact Nat.totient_le _
      dsimp [r]
      exact_mod_cast h.trans hdD
    have J := jr_crude hdp (hdD.trans hXD) hlog
    change j ≤ _ at J
    have phi : (0:ℝ)<d.totient := by exact_mod_cast Nat.totient_pos.mpr hdp
    have jpart : r*j ≤ H*j + (3*(X:ℝ)*log X/H)*weight s d := by
      have w0 : 0≤weight s d := by unfold weight; positivity
      by_cases hr : r ≤ H
      · exact (mul_le_mul_of_nonneg_right hr j0).trans (le_add_of_nonneg_right (by positivity))
      · have hmul : r*j ≤ (r^2/H)*j := by
          apply mul_le_mul_of_nonneg_right _ j0
          rw [le_div_iff₀ hH]
          nlinarith [mul_nonneg r0 (sub_nonneg.mpr (le_of_not_ge hr))]
        calc
          _ ≤ _ := hmul
          _ ≤ (r^2/H)*(3*(X:ℝ)*log X/d.totient) := mul_le_mul_of_nonneg_left J (by positivity)
          _ = (3*(X:ℝ)*log X/H)*weight s d := by dsimp [r,weight]; ring
          _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hH.le j0)
    calc
      _ ≤ r*(j+E) := by simpa [r,j,E,add_assoc] using mass_error (s:=s) hX hdD
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right rd hE]
  have jmono := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (Jr X d:ℝ)) sub
    (fun _ _ _ => NNReal.coe_nonneg _)
  have wmono := Finset.sum_le_sum_of_subset_of_nonneg (f:=weight s) (Finset.filter_subset (fun d => d≤D) P.divisors)
    (fun d _ _ => by unfold weight; positivity)
  have mcard : (M.card:ℝ) ≤ D := by
    exact_mod_cast (Finset.card_le_card sub).trans_eq (by simp)
  change ∑ d ∈ M, _ ≤ _+_+(D:ℝ)^2*E
  calc
    _ ≤ _ := Finset.sum_le_sum casebound
    _ = H*(∑ d ∈ M, (Jr X d:ℝ)) + (3*(X:ℝ)*log X/H)*(∑ d ∈ M, weight s d) +
        (M.card:ℝ)*(D*E) := by simp [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := by
      have hs1 := mul_le_mul_of_nonneg_left jmono hH.le
      have hs2 := mul_le_mul_of_nonneg_left wmono (by positivity : 0≤3*(X:ℝ)*log X/H)
      have hs3 := mul_le_mul_of_nonneg_right mcard (by positivity : 0≤(D:ℝ)*E)
      change _*(∑ d ∈ M, _) ≤ _ at hs2
      nlinarith

end OrdowskiPrimeSieve
end

/-! Applying the finite lower sieve to polynomial values. -/
section
open Finset Real
namespace OrdowskiPrimeSieve

theorem family_pos {s : ℕ} (hs : 0<s) (q : ℕ) : 0 < family s q := by
  unfold family
  apply Finset.prod_pos
  intro d hd
  have div := Nat.dvd_of_mem_divisors hd
  have dp := Nat.pos_of_dvd_of_pos div hs
  have ep := Nat.div_pos (Nat.le_of_dvd hs div) dp
  positivity

theorem sieve_transfer {s X D P : ℕ} (hs : 0<s) (hP : Squarefree P)
    {κ K z v : ℝ} (dim : Nat.IsOneSidedSieveDimension P (density s) κ K) (hz : 2≤z)
    (hpz : ∀ p ∈ P.primeFactors, (p:ℝ)<z) (hv : 9*κ+1≤v) (hD : z^v=(D:ℝ)) :
    (X:ℝ)*(1-exp (9*κ-v)*K^10)*(∏ p ∈ P.primeFactors, (1 - density s p)) -
        ∑ d ∈ P.divisors.filter (fun d : ℕ => d ≤ D), |mass s D X d-density s d*X| ≤
    ∑ q ∈ (inputs D X).filter (fun q => Nat.Coprime (family s q) P), log q := by
  classical
  let I := inputs D X
  let N := I.sup (family s)
  let a := fun n : ℕ => ∑ q ∈ I with family s q = n, log q
  have bounds (q : ℕ) (hq : q ∈ I) : family s q ∈ Icc 1 N :=
    Finset.mem_Icc.mpr ⟨family_pos hs q,Finset.le_sup hq⟩
  have transfer (h : ℕ → Prop) [DecidablePred h] :
      ∑ n ∈ (Icc 1 N).filter h, a n = ∑ q ∈ I.filter (fun q => h (family s q)), log q := by
    unfold a
    rw [Finset.sum_fiberwise_eq_sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    exact Finset.filter_congr fun q hq => by simp [bounds q hq]
  have H := Finset.betaSieve_lower_le_siftedSum_Icc (a:=a) (N:=N) hP
    (fun n _ => Finset.sum_nonneg fun q hq => Real.log_nonneg (by
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      exact_mod_cast h.one_le))
    (X:=(X:ℝ)) (Nat.cast_nonneg X) dim hz hpz hv hD
  have he : P.divisors.filter (fun d : ℕ => (d:ℝ) ≤ (D:ℝ)) =
      P.divisors.filter (fun d => d ≤ D) := Finset.filter_congr fun d _ => by exact_mod_cast Iff.rfl
  rw [he,Finset.siftedSum_def,transfer] at H
  simp_rw [transfer] at H
  simpa [mass,I,Nat.Coprime] using H

end OrdowskiPrimeSieve
end

/-! A power-saving level with logarithmic remainders. -/
section
open Filter Real Finset OAI.LargePrimeGaps
namespace OrdowskiPrimeSieve

private theorem log_saving (a : ℝ) : ∀ᶠ x : ℝ in atTop, (log x)^a ≤ x^(1/4:ℝ) := by
  have H := (isLittleO_log_rpow_rpow_atTop a (by norm_num : (0:ℝ)<1/4)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with x hx hx1
  simp only [Real.norm_eq_abs,one_mul] at hx
  rw [abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) a),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0≤x) (1/4:ℝ))] at hx
  exact hx

theorem aggregate_decay {s : ℕ} (hs : 0<s) (ho : Odd s) (sf : Squarefree s)
    {T : ℝ} (hT : 0<T) :
    ∃ M : ℝ, 0<M ∧ ∀ᶠ t : ℕ in atTop, ∀ (P : ℕ) (z : ℝ), Squarefree P →
      2≤z → z≤(t^16:ℕ) → (∀ p ∈ P.primeFactors, (p:ℝ)<z) →
      (∑ d ∈ moduli P t, |mass s t (t^16) d-density s d*(t^16:ℕ)|) *
        (log (t^16:ℕ))^T ≤ M*(t^16:ℕ) := by
  obtain ⟨A,B,hA,hB,weightBound⟩ := weight_product_bound hs ho sf
  let e := B+T+1
  have he : 0 < e+T := by dsimp [e]; linarith
  obtain ⟨b,hb,M,hM,x₀,hx₀,BV⟩ := OAI.LargePrimeGaps.bombieriVinogradov (e+T) he
  have tends : Tendsto (fun t : ℕ => ((t^16:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : 16 ≠ 0))
  refine ⟨M+3*A+4,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop 2,tends.eventually_ge_atTop x₀,
    tends.eventually_ge_atTop (exp 1),tends.eventually (log_saving b),
    tends.eventually (log_saving (T+1))] with t ht htx htx' cut tail
  intro P z hP hz hzx hpz
  let X := t^16
  let L := log (X:ℝ)
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1≤t by omega)
  have tx : t ≤ X := Nat.le_self_pow (by decide) _
  have X2 : 2 ≤ X := ht.trans tx
  have xp : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have l1 : 1≤L := (Real.le_log_iff_exp_le xp).mpr htx'
  have lp : 0<L := by linarith
  have lelt : 0<L^e := rpow_pos_of_pos lp _
  have ltpos : 0<L^T := rpow_pos_of_pos lp _
  have xx : (X:ℝ) = (t:ℝ)^16 := by simp [X]
  have r4 : (X:ℝ)^(1/4:ℝ)=(t:ℝ)^4 := by
    rw [xx,← Real.rpow_natCast (t:ℝ) 16,← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have r8 : (X:ℝ)^(1/2:ℝ)=(t:ℝ)^8 := by
    rw [xx,← Real.rpow_natCast (t:ℝ) 16,← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  change L^b ≤ (X:ℝ)^(1/4:ℝ) at cut
  change L^(T+1) ≤ (X:ℝ)^(1/4:ℝ) at tail
  rw [r4] at cut tail
  have mono (i j : ℕ) (h : i≤j) : (t:ℝ)^i ≤ (t:ℝ)^j := pow_le_pow_right₀ t1 h
  have hcut : t ≤ ⌊(X:ℝ)^(1/2:ℝ)*L^(-b)⌋₊ := by
    apply Nat.le_floor
    rw [r8,Real.rpow_neg lp.le,← div_eq_mul_inv]
    apply (le_div_iff₀ (rpow_pos_of_pos lp b)).mpr
    calc
      _ ≤ (t:ℝ)*t^4 := by gcongr
      _ = (t:ℝ)^5 := by ring
      _ ≤ _ := mono 5 8 (by decide)
  have bsum : ∑ d ∈ Icc 1 t, (Jr X d:ℝ) ≤ M*X*L^(-(e+T)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hcut)
      (fun d _ _ => NNReal.coe_nonneg _)) (BV _ htx)
  have wsum : ∑ d ∈ P.divisors, weight s d ≤ A*L^B := by
    refine (weightBound P z hP hz hpz).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (log_le_log (by linarith) hzx) hB.le) hA.le
  have H := aggregate (s:=s) hP.ne_zero tx X2 l1 lelt
  let E := ∑ d ∈ moduli P t, |mass s t X d-density s d*X|
  have b1 : (L^e*(∑ d ∈ Icc 1 t,(Jr X d:ℝ)))*L^T ≤ M*X := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bsum lelt.le) ltpos.le).trans_eq
    calc
      _ = (M*X)*(L^e*L^(-(e+T))*L^T) := by ring
      _ = _ := by rw [← rpow_add lp,← rpow_add lp]; ring_nf; simp
  have b2 : ((3*(X:ℝ)*L/L^e)*(∑ d ∈ P.divisors,weight s d))*L^T ≤ 3*A*X := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wsum (by positivity : 0≤3*(X:ℝ)*L/L^e)) ltpos.le).trans_eq
    have prod : L^e = L^B*L^T*L := by simp [e,rpow_add lp]
    rw [prod]; field_simp
  have b3 : ((t:ℝ)^2*(2*sqrt X*L+((t+1:ℕ):ℝ)*L))*L^T ≤ 4*X := by
    have rt : sqrt (X:ℝ) = (t:ℝ)^8 := by simpa only [Real.sqrt_eq_rpow] using r8
    have tsmall : (t:ℝ) + 1 ≤ 2*(t:ℝ)^8 := by have := mono 1 8 (by decide); simp only [pow_one] at this; linarith
    rw [rt,Nat.cast_add,Nat.cast_one]
    calc
      _ = (t:ℝ)^2*(2*t^8+(t+1))*(L^T*L) := by ring
      _ = (t:ℝ)^2*(2*t^8+(t+1))*L^(T+1) := by rw [rpow_add_one lp.ne']
      _ ≤ (t:ℝ)^2*(4*t^8)*t^4 := by gcongr <;> linarith
      _ = 4*(t:ℝ)^14 := by ring
      _ ≤ _ := by rw [xx]; exact mul_le_mul_of_nonneg_left (mono 14 16 (by decide)) (by norm_num)
  have total := mul_le_mul_of_nonneg_right H ltpos.le
  change E*L^T ≤ (M+3*A+4)*X
  change E ≤ _ at H
  change E*L^T ≤ _ at total
  dsimp only [L] at b1 b2 b3 total ⊢
  linarith

end OrdowskiPrimeSieve
end

/-! Lower bound for the main term. -/
section
open Finset Real
namespace OrdowskiPrimeSieve

theorem product_lower {s P : ℕ} {κ K X : ℝ}
    (dim : Nat.IsOneSidedSieveDimension P (density s) κ K) (hX : 2≤X)
    (hpX : ∀ p ∈ P.primeFactors, (p:ℝ)<X) :
    (log 2)^κ / K ≤ (∏ p ∈ P.primeFactors, (1-density s p)) * (log X)^κ := by
  obtain ⟨_,hK,_,localbd,prodBd⟩ := dim
  have h := prodBd (w:=2) (z:=X) le_rfl hX
  have he : (P.primeFactors.filter (fun p : ℕ => 2 ≤ (p:ℝ) ∧ (p:ℝ)<X)) = P.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    exact ⟨by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le,hpX p hp⟩
  rw [he,Finset.prod_inv_distrib] at h
  let V := ∏ p ∈ P.primeFactors, (1-density s p)
  have vp : 0 < V := Finset.prod_pos fun p hp => sub_pos.mpr (localbd p hp).2
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have lx : 0 < log X := log_pos (by linarith)
  have kp : 0 < K := by linarith
  change V⁻¹ ≤ _ at h
  rw [inv_le_iff_one_le_mul₀ vp,Real.div_rpow lx.le l2.le] at h
  rw [div_le_iff₀ kp]
  change (log 2)^κ ≤ V*(log X)^κ * K
  have h' := (le_div_iff₀ (rpow_pos_of_pos l2 κ)).mp (show 1 ≤ V*(log X)^κ*K/(log 2)^κ by
    calc
      1 ≤ K*((log X)^κ/(log 2)^κ)*V := h
      _ = _ := by ring)
  linarith

theorem choose_level {κ K : ℝ} (hk : 0<κ) (hK : 1≤K) :
    ∃ v : ℕ, 1≤v ∧ 9*κ+1≤v ∧ 1/2 ≤ 1-exp (9*κ-v)*K^10 := by
  let Y : ℝ := max (9*κ+1) (9*κ+log (2*K^10))
  obtain ⟨v,hv⟩ := exists_nat_ge Y
  have h1 : 9*κ+1≤v := (le_max_left _ _).trans hv
  have h2 : 9*κ+log (2*K^10)≤v := (le_max_right _ _).trans hv
  have kp : 0<K := by linarith
  have h3 : exp (9*κ-v) ≤ (2*K^10)⁻¹ := by
    rw [← Real.exp_log (inv_pos.mpr (by positivity : 0 < 2*K^10)),Real.exp_le_exp,Real.log_inv]
    linarith
  refine ⟨v,by exact_mod_cast (show (1:ℝ)≤v by linarith),h1,?_⟩
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0≤K^10)
  have h5 : (2*K^10)⁻¹*K^10 = 1/2 := by field_simp
  linarith

def modulus (z : ℕ) := primorial (z-1)

theorem modulus_spec {z : ℕ} (hz : 2≤z) :
    Squarefree (modulus z) ∧ ∀ p : ℕ, p ∈ (modulus z).primeFactors ↔ p.Prime ∧ p<z := by
  refine ⟨squarefree_primorial _,fun p => ?_⟩
  unfold modulus
  rw [primeFactors_primorial]
  rw [Nat.mem_primesLE]
  constructor
  · rintro ⟨h,hp⟩; exact ⟨hp,by omega⟩
  · rintro ⟨hp,h⟩; exact ⟨by omega,hp⟩

end OrdowskiPrimeSieve
end

/-! Transfer to the public reduction. -/
section
open Finset Real Filter

namespace OrdowskiPrimeSieve

private theorem chosen_prime {s : ℕ} (hs : 0<s) (ho : Odd s) (sf : Squarefree s) :
    ∃ v : ℕ, ∀ B : ℕ, ∃ q z : ℕ, q.Prime ∧ max 2 (5*s^2)<q ∧ B<z ∧ 1<z ∧ q≤z^v ∧
      ∀ d e : ℕ, d*e=s → ∀ p : ℕ, p.Prime → p<z →
        ¬p∣(2*d)^2+(e*q)^2 ∧ ¬p∣(2*d*q)^2+e^2 := by
  obtain ⟨κ,K,hκ,hK,hDim⟩ := dimension_uniform hs ho sf
  obtain ⟨v,hv,hvκ,hfac⟩ := choose_level hκ hK
  obtain ⟨M,hM,hdec⟩ := aggregate_decay hs ho sf (T:=κ+1) (by linarith)
  let c := (log 2)^κ/K
  have lc : 0 < log 2 := Real.log_pos (by norm_num)
  have cp : 0 < c := div_pos (rpow_pos_of_pos lc _) (by linarith)
  obtain ⟨t₀,decay⟩ := Filter.eventually_atTop.mp hdec
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp (2*M/c))
  refine ⟨v*16,fun B => ?_⟩
  let z := max (max (max (B+1) t₀) n) (max 2 (5*s^2))
  let t := z^v
  let X := t^16
  let P := modulus z
  have hv0 : v≠0 := by omega
  have zt : z≤t := Nat.le_self_pow hv0 _
  have tx : t≤X := Nat.le_self_pow (by decide) _
  have zx : z≤X := zt.trans tx
  have hz : 2≤z := by dsimp [z]; omega
  have ht0 : t₀ ≤ t := le_trans (by dsimp [z]; omega : t₀ ≤ z) zt
  obtain ⟨sq,pr⟩ := modulus_spec hz
  have primes (p : ℕ) (h : p ∈ P.primeFactors) : (p:ℝ)<z := by exact_mod_cast ((pr p).mp h).2
  have dim := hDim P sq.ne_zero
  let V := ∏ p ∈ P.primeFactors, (1-density s p)
  let L := log (X:ℝ)
  have lx : 0<L := log_pos (by exact_mod_cast (by omega : 1<X))
  have ltlog : 2*M/c < L := by
    apply (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0<X))).mpr
    exact hn.trans_le (by exact_mod_cast (show n≤X by dsimp [z] at zx; omega))
  have Mlt : M < (1/2)*c*L := by
    have h := (div_lt_iff₀ cp).mp ltlog
    linarith
  have hlow : c ≤ V*L^κ := product_lower dim (by exact_mod_cast (by omega : 2≤X))
    (fun p hp => (primes p hp).trans_le (by exact_mod_cast zx))
  have sifter := sieve_transfer (X:=X) hs sq dim (z:=(z:ℝ)) (by exact_mod_cast hz) primes hvκ
    (D:=t) (by simp [t])
  have err := decay t ht0 P z sq (by exact_mod_cast hz) (by exact_mod_cast zx) primes
  let E := ∑ d ∈ moduli P t, |mass s t X d-density s d*X|
  let W := 1-exp (9*κ-(v:ℝ))*K^10
  let G := (inputs t X).filter (fun q => Nat.Coprime (family s q) P)
  change E*L^(κ+1) ≤ M*X at err
  change (X:ℝ)*W*V-E ≤ ∑ q ∈ G,log q at sifter
  have spos : 0 < ∑ q ∈ G,log q := by
    by_contra! h
    have small : (X:ℝ)*W*V ≤ E := by linarith
    have hmine : (M*(X:ℝ)) < ((X:ℝ)*W*V)*L^(κ+1) := by
      have xp : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
      calc
        _ < ((1/2)*c*L)*X := mul_lt_mul_of_pos_right Mlt xp
        _ ≤ (W*(V*L^κ)*L)*X := by gcongr
        _ = _ := by rw [rpow_add_one lx.ne'];ring
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right small (rpow_pos_of_pos lx _).le).trans err)) hmine
  have Gne : G.Nonempty := by
    by_contra! h
    simp [h] at spos
  obtain ⟨q,hq⟩ := Gne
  obtain ⟨hinput,cop⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqRange,Q⟩ := Finset.mem_filter.mp hinput
  have ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hqRange
  refine ⟨q,z,Q,lt_of_le_of_lt (le_trans (by dsimp [z]; omega : max 2 (5*s^2) ≤ z) zt) hlo,
    by dsimp [z]; omega,by omega,by simpa [X,t,pow_mul] using hhi,?_⟩
  intro d e de p pp hp
  have dp : 0 < d := Nat.pos_of_dvd_of_pos (de ▸ dvd_mul_right d e) hs
  have ds : d ∣ s := ⟨e,de.symm⟩
  have ed : s/d=e := by rw [← de,Nat.mul_div_cancel_left _ dp]
  have factor : (((2*d)^2+(e*q)^2)*((2*d*q)^2+e^2)) ∣ family s q := by
    unfold family
    have h := Finset.dvd_prod_of_mem (fun b : ℕ => ((2*b)^2+((s/b)*q)^2)*((2*b*q)^2+(s/b)^2))
      (Nat.mem_divisors.mpr ⟨ds,hs.ne'⟩)
    simpa [ed] using h
  have pP : p ∣ P := Nat.dvd_of_mem_primeFactors ((pr p).mpr ⟨pp,hp⟩)
  have notp : ¬p ∣ family s q := fun hf => pp.not_dvd_one (cop ▸ Nat.dvd_gcd hf pP)
  exact ⟨fun h => notp ((h.trans (dvd_mul_right _ _)).trans factor),
    fun h => notp ((h.trans (dvd_mul_left _ _)).trans factor)⟩

end OrdowskiPrimeSieve

theorem OMA.solution : OMA.R_oeis_a295169_R1.H1 :=
  OMA.R_oeis_a295169_R1.h1_of_prime_argument_sieve fun _ => OrdowskiPrimeSieve.chosen_prime
end
