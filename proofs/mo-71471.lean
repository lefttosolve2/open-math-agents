import OMAStatements.S_mo_71471
import Mathlib

/-!
# Proof for mo-71471 (MathOverflow 71471)

AI-assisted (Claude). Credit: @timlantin.

Expand `(∑ xᵢ²)^k` and `(∑ xᵢ)^m` with the multinomial theorem, integrate termwise, and
factor the integral of each monomial over the box into one-dimensional moments
`∫_{(b,a]} x^j = (a^{j+1} - b^{j+1})/(j+1)`. Reversing the interval negates each moment,
which cancels the sign `(-1)^n`. The recurrence follows from the closed form by splitting
off one coordinate of the multinomial sums (`Finset.piAntidiag_cons`).
-/

namespace OMA.P71471

open OMA.S_mo_71471 MeasureTheory Finset

/-- The closed form, over an arbitrary finite index set. -/
noncomputable def cf (b a : ℝ) {ι : Type*} [DecidableEq ι] (s : Finset ι) (k m : ℕ) : ℝ :=
  ∑ p ∈ piAntidiag s k, ∑ q ∈ piAntidiag s m,
    (Nat.multinomial s p : ℝ) * (Nat.multinomial s q : ℝ) * ∏ i ∈ s, moment b a (2 * p i + q i)

lemma sum_piAntidiag_cons {ι : Type*} [DecidableEq ι] {i : ι} {s : Finset ι} (hi : i ∉ s)
    (n : ℕ) (g : (ι → ℕ) → ℝ) :
    ∑ f ∈ piAntidiag (cons i s hi) n, g f =
      ∑ ab ∈ antidiagonal n, ∑ f ∈ piAntidiag s ab.2,
        g (f + fun t => if t = i then ab.1 else 0) := by
  rw [piAntidiag_cons hi, sum_disjiUnion]
  refine sum_congr rfl fun ab _ => ?_
  rw [sum_map]
  rfl

lemma shift_facts {ι : Type*} [DecidableEq ι] {i : ι} {s : Finset ι} (hi : i ∉ s) (a : ℕ)
    {b : ℕ} {f : ι → ℕ} (hf : f ∈ piAntidiag s b) :
    (f + fun t => if t = i then a else 0) i = a ∧
      ∀ j ∈ s, (f + fun t => if t = i then a else 0) j = f j := by
  rw [mem_piAntidiag] at hf
  constructor
  · have : f i = 0 := by
      by_contra h
      exact hi (hf.2 i h)
    simp [this]
  · intro j hj
    have : j ≠ i := fun h => hi (h ▸ hj)
    simp [this]

lemma multinomial_shift {ι : Type*} [DecidableEq ι] {i : ι} {s : Finset ι} (hi : i ∉ s)
    {k a b : ℕ} (hab : a + b = k) {f : ι → ℕ} (hf : f ∈ piAntidiag s b) :
    Nat.multinomial (cons i s hi) (f + fun t => if t = i then a else 0) =
      k.choose a * Nat.multinomial s f := by
  obtain ⟨h1, h2⟩ := shift_facts hi a hf
  rw [Nat.multinomial_cons, h1, sum_congr rfl h2, (mem_piAntidiag.1 hf).1, hab,
    Nat.multinomial_congr h2]

lemma cf_cons (b a : ℝ) {ι : Type*} [DecidableEq ι] {i : ι} {s : Finset ι} (hi : i ∉ s)
    (k m : ℕ) :
    cf b a (cons i s hi) k m =
      ∑ ab ∈ antidiagonal k, ∑ cd ∈ antidiagonal m,
        (k.choose ab.1 : ℝ) * (m.choose cd.1 : ℝ) * moment b a (2 * ab.1 + cd.1) *
          cf b a s ab.2 cd.2 := by
  unfold cf
  rw [sum_piAntidiag_cons]
  refine sum_congr rfl fun ab hab => ?_
  simp_rw [sum_piAntidiag_cons]
  rw [sum_comm]
  refine sum_congr rfl fun cd hcd => ?_
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hab hcd
  obtain ⟨hp1, hp2⟩ := shift_facts hi ab.1 hp
  obtain ⟨hq1, hq2⟩ := shift_facts hi cd.1 hq
  rw [multinomial_shift hi hab hp, multinomial_shift hi hcd hq, prod_cons, hp1, hq1,
    prod_congr rfl (fun j hj => by rw [hp2 j hj, hq2 j hj])]
  push_cast
  ring

lemma cf_eq_table (b a : ℝ) {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    ∀ k m, cf b a s k m = boxTable b a s.card k m := by
  induction s using Finset.cons_induction with
  | empty =>
    intro k m
    unfold cf
    rw [card_empty, boxTable, piAntidiag_empty, piAntidiag_empty]
    by_cases hk : k = 0 <;> by_cases hm : m = 0 <;> simp [hk, hm]
  | cons i s hi ih =>
    intro k m
    rw [cf_cons, card_cons, boxTable, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun p _ => ?_
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun q _ => ?_
    rw [ih]

lemma moment_swap (b a : ℝ) (j : ℕ) : moment a b j = -moment b a j := by
  unfold moment
  ring

lemma cf_swap (b a : ℝ) {ι : Type*} [DecidableEq ι] (s : Finset ι) (k m : ℕ) :
    cf a b s k m = (-1) ^ s.card * cf b a s k m := by
  unfold cf
  simp_rw [moment_swap b a, prod_neg, mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  ring

lemma integral_pow_Ioc {b a : ℝ} (h : b ≤ a) (j : ℕ) :
    ∫ x in Set.Ioc b a, x ^ j = moment b a j := by
  rw [← intervalIntegral.integral_of_le h, integral_pow]
  rfl

lemma boxMoment_eq {b a : ℝ} (h : b ≤ a) (n k m : ℕ) :
    boxMoment b a n k m = cf b a (univ : Finset (Fin n)) k m := by
  unfold boxMoment cf
  have hint : ∀ e : Fin n → ℕ, Integrable (fun x : Fin n → ℝ => ∏ i, x i ^ e i)
      (Measure.pi fun _ : Fin n => volume.restrict (Set.Ioc b a)) := fun e =>
    Integrable.fintype_prod (f := fun i (x : ℝ) => x ^ e i) (fun i =>
      (continuous_pow (e i)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hexp : ∀ x : Fin n → ℝ, (∑ i, x i ^ 2) ^ k * (∑ i, x i) ^ m =
      ∑ p ∈ piAntidiag univ k, ∑ q ∈ piAntidiag univ m,
        ((Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ)) *
          ∏ i, x i ^ (2 * p i + q i) := by
    intro x
    rw [sum_pow_eq_sum_piAntidiag, sum_pow_eq_sum_piAntidiag, sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    have : ∏ i, x i ^ (2 * p i + q i) = (∏ i, (x i ^ 2) ^ p i) * ∏ i, x i ^ q i := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [pow_add, pow_mul]
    rw [this]
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => (hint _).const_mul _)]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ (fun q _ => (hint _).const_mul _)]
  refine sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun i (x : ℝ) => x ^ (2 * p i + q i))]
  congr 1
  exact prod_congr rfl fun i _ => integral_pow_Ioc h _

end OMA.P71471

open OMA.P71471 OMA.S_mo_71471 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_71471.main := by
  intro b a n k m
  have key : orientedBoxMoment b a n k m = cf b a (univ : Finset (Fin n)) k m := by
    unfold orientedBoxMoment
    split_ifs with h
    · exact boxMoment_eq h n k m
    · rw [boxMoment_eq (le_of_not_ge h), cf_swap, card_univ, Fintype.card_fin, ← mul_assoc,
        ← mul_pow]
      simp
  refine ⟨?_, key⟩
  rw [key, cf_eq_table]
  simp
