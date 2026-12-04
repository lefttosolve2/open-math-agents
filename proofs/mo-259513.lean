import Mathlib
import OMAStatements.S_mo_259513



/-!
# Lattice paths in polytopes

Source: https://mathoverflow.net/questions/259513
Credit: @Venkat-RJ

A bounded system of rational weak inequalities specifies a closed polytope.
A site is an integer point satisfying every inequality, and one step changes
exactly one coordinate by one. The source explicitly allows the standard
integer lattice. Bounds on rational points express boundedness for this
rational facet input. The universal condition includes empty and one-point sets.

This proposes a concrete algorithmic criterion. A finite cutoff trial tests
whether any rational point reaches the next integral coordinate beyond the box.
If so, the algorithm may try a larger box. Otherwise it returns whether the
finite lattice graph is pairwise connected. Correctness requires that some
cutoff succeeds and that every returned answer agrees with unrestricted paths.
-/
open Finset

namespace OMA.S_mo_259513

instance {n} (r : Row n) (p : Fin n → ℚ) : Decidable (accepts r p) := inferInstanceAs (Decidable (_ ≤ _))

instance {n} (S : Finset (Row n)) (p : Fin n → ℚ) : Decidable (feasible S p) :=
  inferInstanceAs (Decidable (∀ r ∈ S, accepts r p))

instance {n} (S : Finset (Row n)) (p : Fin n → ℤ) : Decidable (isSite S p) :=
  inferInstanceAs (Decidable (feasible S _))

instance {n} (S : Finset (Row n)) : DecidableRel (graph S).Adj := fun p q =>
  inferInstanceAs (Decidable (∃ i, (p.val i+1=q.val i ∨ q.val i+1=p.val i) ∧
    ∀ j, j ≠ i → p.val j = q.val j))

instance {n} (S : Finset (Row n)) (R : ℕ) : DecidableRel (smallGraph S R).Adj :=
  fun p q => inferInstanceAs (Decidable ((graph S).Adj (includeSmall S R p) (includeSmall S R q)))

private lemma accepts_cons_zero {n : ℕ} (r : Row (n+1)) (t : ℚ)
    (x : Fin n → ℚ) (h : r.coeff 0 = 0) :
    accepts r (Fin.cons t x) ↔ accepts (tailRow r) x := by
  simp [accepts, Fin.sum_univ_succ, h, tailRow]

private lemma accepts_cons_pos {n : ℕ} (r : Row (n+1)) (t : ℚ)
    (x : Fin n → ℚ) (h : 0 < r.coeff 0) :
    accepts r (Fin.cons t x) ↔ t ≤ bound r x := by
  simp only [accepts, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, bound,
    le_div_iff₀ h, leftSide]
  rw [mul_comm t]
  constructor <;> intro h' <;> linarith

private lemma accepts_cons_neg {n : ℕ} (r : Row (n+1)) (t : ℚ)
    (x : Fin n → ℚ) (h : r.coeff 0 < 0) :
    accepts r (Fin.cons t x) ↔ bound r x ≤ t := by
  simp only [accepts, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, bound,
    div_le_iff_of_neg h, leftSide]
  rw [mul_comm t]
  constructor <;> intro h' <;> linarith

private lemma accepts_paired {n : ℕ} (l u : Row (n+1)) (x : Fin n → ℚ) :
    accepts (paired l u) x ↔ bound l x ≤ bound u x := by
  simp only [accepts, paired, sub_mul, sum_sub_distrib, div_mul_eq_mul_div₀, ← sum_div,
    bound, leftSide, sub_div]
  constructor <;> intro h <;> linarith

private lemma projection_iff {n : ℕ} (S : Finset (Row (n+1))) (x : Fin n → ℚ) :
    feasible (projection S) x ↔ ∃ t, feasible S (Fin.cons t x) := by
  constructor
  · intro h
    have hz (r : Row (n+1)) (hr : r ∈ S) (h0 : r.coeff 0 = 0) :
        accepts (tailRow r) x := h _ (mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hr,h0⟩)))
    have hp (l u : Row (n+1)) (hl : l ∈ lowers S) (hu : u ∈ uppers S) :
        bound l x ≤ bound u x := (accepts_paired l u x).mp
      (h _ (mem_union_right _ (mem_image_of_mem (fun q : Row (n+1) × Row (n+1) => paired q.1 q.2)
        (mem_product.mpr ⟨hl,hu⟩ : (l,u) ∈ (lowers S) ×ˢ (uppers S)))))
    have build (t : ℚ) (htl : ∀ l ∈ lowers S, bound l x ≤ t)
        (htu : ∀ u ∈ uppers S, t ≤ bound u x) :
        feasible S (Fin.cons t x) := by
      intro r hr
      rcases lt_trichotomy (r.coeff 0) 0 with hneg | heq | hpos
      · exact (accepts_cons_neg r t x hneg).mpr (htl r (mem_filter.mpr ⟨hr,hneg⟩))
      · exact (accepts_cons_zero r t x heq).mpr (hz r hr heq)
      · exact (accepts_cons_pos r t x hpos).mpr (htu r (mem_filter.mpr ⟨hr,hpos⟩))
    by_cases hl : (lowers S).Nonempty
    · let L := (lowers S).image (fun r => bound r x)
      have hn : L.Nonempty := hl.image _
      refine ⟨L.max' hn, build _ (fun l hmem => L.le_max' _ (mem_image_of_mem _ hmem)) ?_⟩
      intro u hu
      obtain ⟨l, hl', heq⟩ := mem_image.mp (L.max'_mem hn)
      rw [← heq]
      exact hp l u hl' hu
    · have noLower (l : Row (n+1)) (hmem : l ∈ lowers S) : False := hl ⟨l,hmem⟩
      by_cases hu : (uppers S).Nonempty
      · let U := (uppers S).image (fun r => bound r x)
        have hn : U.Nonempty := hu.image _
        exact ⟨U.min' hn, build _ (fun l hmem => (noLower l hmem).elim)
          (fun u hmem => U.min'_le _ (mem_image_of_mem _ hmem))⟩
      · exact ⟨0, build _ (fun l hmem => (noLower l hmem).elim)
          (fun u hmem => (hu ⟨u,hmem⟩).elim)⟩
  · rintro ⟨t,ht⟩ r hr
    unfold projection at hr
    rcases mem_union.mp hr with hz | hp
    · obtain ⟨z,hzm,heq⟩ := mem_image.mp hz
      obtain ⟨hzS,h0⟩ := mem_filter.mp hzm
      rw [← heq]
      exact (accepts_cons_zero z t x h0).mp (ht z hzS)
    · obtain ⟨⟨l,u⟩, hm,heq⟩ := mem_image.mp hp
      obtain ⟨hl,hu⟩ := mem_product.mp hm
      obtain ⟨hlS,hneg⟩ := mem_filter.mp hl
      obtain ⟨huS,hpos⟩ := mem_filter.mp hu
      rw [← heq]
      exact (accepts_paired l u x).mpr
        (((accepts_cons_neg l t x hneg).mp (ht l hlS)).trans
          ((accepts_cons_pos u t x hpos).mp (ht u huS)))

private lemma hasRational_correct (n : ℕ) (S : Finset (Row n)) :
    hasRational n S = true ↔ ∃ p, feasible S p := by
  induction n with
  | zero =>
    change decide (feasible S (fun _ => 0)) = true ↔ _
    rw [decide_eq_true_eq]
    constructor
    · exact fun h => ⟨_,h⟩
    · rintro ⟨p,hp⟩
      convert hp using 1
  | succ n ih =>
    simp only [hasRational, ih, projection_iff]
    constructor
    · rintro ⟨x,t,h⟩
      exact ⟨Fin.cons t x,h⟩
    · rintro ⟨p,h⟩
      exact ⟨Fin.tail p, p 0, by simpa only [Fin.cons_self_tail] using h⟩

private lemma hasRational_false (n : ℕ) (S : Finset (Row n)) :
    hasRational n S = false ↔ ¬ ∃ p, feasible S p := by
  rw [← hasRational_correct, Bool.not_eq_true]

private lemma accepts_outside {n : ℕ} (i : Fin n) (R : ℕ) (s : ℚ)
    (p : Fin n → ℚ) :
    accepts (outside i R s) p ↔ s * p i ≤ -((R : ℚ)+1) := by
  simp [accepts, outside, Pi.single_apply, ite_mul]

private lemma feasible_insert {n : ℕ} (S : Finset (Row n)) (r : Row n) (p : Fin n → ℚ) :
    feasible (insert r S) p ↔ accepts r p ∧ feasible S p := by
  simp [feasible]

private lemma bounded_fits {n : ℕ} (S : Finset (Row n)) (R : ℕ)
    (h : ∀ p, feasible S p → ∀ i, -(R : ℚ) ≤ p i ∧ p i ≤ R) :
    fits S R = true := by
  simp only [fits, decide_eq_true_eq, hasRational_false, feasible_insert, accepts_outside]
  intro i
  constructor <;> rintro ⟨p,hout,hp⟩
  · have H := (h p hp i).1
    linarith
  · have H := (h p hp i).2
    linarith

private lemma mem_intRange {R : ℕ} {a : ℤ} :
    a ∈ intRange R ↔ -(R : ℤ) ≤ a ∧ a ≤ R := by
  simp only [intRange, mem_image, mem_range]
  constructor
  · rintro ⟨k,hk,rfl⟩
    omega
  · rintro ⟨h₁,h₂⟩
    refine ⟨(a + (R : ℤ)).toNat, ?_, ?_⟩ <;> omega

private lemma fits_all_sites {n : ℕ} (S : Finset (Row n)) (R : ℕ)
    (h : fits S R = true) (p : Fin n → ℤ) (hp : isSite S p) :
    p ∈ box R := by
  simp only [fits, decide_eq_true_eq, hasRational_false, feasible_insert, accepts_outside] at h
  rw [box, Fintype.mem_piFinset]
  intro i
  rw [mem_intRange]
  have hp' : feasible S (fun j => (p j : ℚ)) := hp
  constructor
  · by_contra hi
    have hz : p i ≤ -((R : ℤ)+1) := by omega
    have hq : (p i : ℚ) ≤ -((R : ℚ)+1) := by exact_mod_cast hz
    apply (h i).1
    exact ⟨_, by simpa using hq, hp'⟩
  · by_contra hi
    have hz : (R : ℤ)+1 ≤ p i := by omega
    have hq : (R : ℚ)+1 ≤ (p i : ℚ) := by exact_mod_cast hz
    apply (h i).2
    exact ⟨_, by simpa using neg_le_neg hq, hp'⟩

private def smallIso {n : ℕ} (S : Finset (Row n)) (R : ℕ) (h : fits S R = true) :
    smallGraph S R ≃g graph S where
  toEquiv :=
    { toFun := includeSmall S R
      invFun := fun p => ⟨p.val, fits_all_sites S R h p.val p.prop, p.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

theorem solution_proof : ∀ (n : ℕ) (S : Finset (Row n)), rationallyBounded S →
    (∃ R b, trial S R = some b) ∧ ∀ R b, trial S R = some b →
      (b = true ↔ ∀ p q, (graph S).Reachable p q) := by
  intro n S hb
  constructor
  · obtain ⟨R,hR⟩ := hb
    exact ⟨R, decide (smallGraph S R).Preconnected, by simp [trial, bounded_fits S R hR]⟩
  · intro R b hb
    by_cases hf : fits S R = true
    · simp [trial, hf] at hb
      rw [← hb, decide_eq_true_eq]
      exact (smallIso S R hf).preconnected_iff
    · simp [trial, hf] at hb

end OMA.S_mo_259513

open OMA.S_mo_259513 in
theorem OMA.solution : type_of% @OMA.S_mo_259513.main := by
  exact solution_proof
