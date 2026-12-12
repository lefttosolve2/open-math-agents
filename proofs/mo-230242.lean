import OMAStatements.S_mo_230242
import Mathlib

-- Problem: mo-230242
-- Upstream: https://mathoverflow.net/questions/230242
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_230242
open PowerSeries
variable {R : Type} [CommRing R] {a b : ℕ → R}

def conv (a b : ℕ → R) (k : ℕ) :=
  ∑ i ∈ Finset.range (k + 1), a i * b (k - i)

lemma product (a b : ℕ → R) (k : ℕ) :
    coeff k (mk a * mk b) = conv a b k := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk, conv]

lemma dual (ha : a 0 = 1) :
    (b 0 = 1 ∧ ∀ k, 1 ≤ k → conv a b k = 0) ↔ mk a * mk b = 1 := by
  constructor
  · intro ⟨hb,h⟩
    apply PowerSeries.ext
    intro k
    rw [product, coeff_one]
    by_cases hk : k = 0
    · simp [hk, conv, ha, hb]
    · rw [if_neg hk, h k (by omega)]
  · intro h
    have e (k : ℕ) := congrArg (coeff k) h
    simp only [product, coeff_one] at e
    exact ⟨by simpa [conv, ha] using e 0, fun k hk => by
      simpa [show k ≠ 0 by omega] using e k⟩

lemma recEq (ha : a 0 = 1) (h : ∀ k, 1 ≤ k → conv a b k = 0)
    (k : ℕ) (hk : 1 ≤ k) :
    b k = -(∑ i ∈ Finset.range k, a (i+1) * b (k-(i+1))) := by
  have e := h k hk
  unfold conv at e
  rw [Finset.sum_range_succ', ha, one_mul, Nat.sub_zero, add_comm] at e
  exact eq_neg_of_add_eq_zero_left e

lemma generated (ha : a 0 = 1) (hb : b 0 = 1)
    (h : ∀ k, 1 ≤ k → conv a b k = 0) (S : Subring R)
    (k : ℕ) (hs : ∀ i, 1 ≤ i → i ≤ k → a i ∈ S) : b k ∈ S := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · rw [hk, hb]
      exact S.one_mem
    rw [recEq ha h k (by omega)]
    apply S.neg_mem
    apply S.sum_mem
    intro i hi
    simp only [Finset.mem_range] at hi
    exact S.mul_mem (hs _ (by omega) (by omega))
      (ih _ (by omega) fun j hj hj' => hs j hj (by omega))

def gens (a : ℕ → R) (n : ℕ) := {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = a i}

lemma incl (ha : a 0 = 1) (hb : b 0 = 1)
    (h : ∀ k, 1 ≤ k → conv a b k = 0) (n m : ℕ) (hn : ∀ i, n < i → a i = 0) :
    Subring.closure (gens b m) ≤ Subring.closure (gens a n) := by
  apply Subring.closure_le.mpr
  rintro _ ⟨k, _, _, rfl⟩
  apply generated ha hb h
  intro i hi _
  by_cases e : i ≤ n
  · exact Subring.subset_closure (s := gens a n) ⟨i, hi, e, rfl⟩
  rw [hn i (by omega)]
  exact zero_mem _

end OMA.Aux_mo_230242

open OMA.Aux_mo_230242 PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_230242.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ a ha
    have hu : IsUnit (mk a) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff, coeff_mk, ha]
      exact isUnit_one
    obtain ⟨u, hu⟩ := hu
    let b := fun k => coeff k (↑u⁻¹ : PowerSeries R)
    have eb : mk b = (↑u⁻¹ : PowerSeries R) := by
      ext k
      rw [coeff_mk]
    refine ⟨b, (dual ha).mpr (by rw [eb, ← hu, Units.mul_inv]), ?_⟩
    intro c hc
    have e := (dual ha).mp hc
    rw [← hu] at e
    have ec : mk c = (↑u⁻¹ : PowerSeries R) := by
      rw [← one_mul (mk c), ← Units.inv_mul u, mul_assoc, e, mul_one]
    funext k
    exact (coeff_mk k c).symm.trans (congrArg (coeff k) ec)
  · intro R _ a b ha hb h
    have e := (dual (b := b) ha).mp ⟨hb,h⟩
    rw [mul_comm] at e
    have g := ((dual hb).mpr e).2
    refine ⟨fun k => generated ha hb h _ k (fun i hi hi' =>
      Subring.subset_closure (s := gens a k) ⟨i,hi,hi',rfl⟩),
      fun k => generated hb ha g _ k (fun i hi hi' =>
      Subring.subset_closure (s := gens b k) ⟨i,hi,hi',rfl⟩), ?_⟩
    intro n m hn hm
    have eq := le_antisymm (incl hb ha g m n hm) (incl ha hb h n m hn)
    refine ⟨eq, ?_⟩
    change Subring.closure (gens a n) = Subring.closure (gens a n ∪ gens b m)
    rw [Subring.closure_union, ← eq, sup_idem]
  · intro R _ n m a b ha _ hn h
    refine ⟨fun f j hj _ => f j hj, ?_⟩
    intro f j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      by_cases e : j ≤ m+n
      · exact f j hj e
      rw [recEq ha h j (by omega), Finset.sum_eq_zero, neg_zero]
      intro i hi
      simp only [Finset.mem_range] at hi
      by_cases p : n < i+1
      · rw [hn _ p, zero_mul]
      rw [ih _ (by omega) (by omega), mul_zero]
  · intro R _ a b c d ha hb hc hd h g
    have e : mk (conv a c) * mk (conv b d) = 1 := by
      have t (x y : ℕ → R) : mk (conv x y) = mk x * mk y := by
        ext k
        rw [coeff_mk, product]
      rw [t, t, mul_mul_mul_comm, (dual (b := b) ha).mp ⟨hb,h⟩,
        (dual (b := d) hc).mp ⟨hd,g⟩, one_mul]
    have z : conv a c 0 = 1 := by simp [conv, ha, hc]
    exact ⟨z, (dual z).mpr e⟩
  · intro R _ x k hk
    obtain _ | k := k
    · omega
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp [pow_succ]
    ring
