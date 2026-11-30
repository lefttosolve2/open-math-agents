import OMAStatements.S_mo_426999
import Mathlib

namespace OMA.P_mo_426999

open Finset Polynomial OMA.S_mo_426999

lemma rowPrefix_length (bound : ℕ) (vs : List (Polynomial ℕ)) :
    ∀ (k : ℕ) (mono acc : Polynomial ℕ), (rowPrefix bound k mono acc vs).length = vs.length := by
  induction vs with
  | nil => intro k mono acc; simp [rowPrefix]
  | cons v vs ih => intro k mono acc; simp [rowPrefix, ih]

lemma rowPrefix_getD (bound : ℕ) (vs : List (Polynomial ℕ)) :
    ∀ (k : ℕ) (acc : Polynomial ℕ) (j : ℕ), j < vs.length →
      (rowPrefix bound k (X ^ k) acc vs).getD j 0 =
        acc + ∑ i ∈ range (j + 1), if k + i ≤ bound then X ^ (k + i) * vs.getD i 0 else 0 := by
  induction vs with
  | nil => intro k acc j hj; simp at hj
  | cons v vs ih =>
    intro k acc j hj
    cases j with
    | zero => simp [rowPrefix]
    | succ j =>
      have hj' : j < vs.length := by simpa using hj
      simp only [rowPrefix, List.getD_cons_succ]
      rw [← pow_succ, ih (k + 1) _ j hj', Finset.sum_range_succ' _ (j + 1)]
      simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
      have : ∀ i, k + 1 + i = k + (i + 1) := fun i => by omega
      simp only [this]
      ring

lemma areaTable_length (bs : List ℕ) (width : ℕ) : (areaTable bs width).length = width + 1 := by
  induction bs with
  | nil => simp [areaTable]
  | cons b bs ih => simp [areaTable, rowPrefix_length, ih]

lemma areaTable_getD (bs : List ℕ) (width : ℕ) :
    ∀ c, c ≤ width → (areaTable bs width).getD c 0 = rowPolynomial bs c := by
  induction bs with
  | nil =>
    intro c hc
    simp only [areaTable, rowPolynomial]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  | cons b bs ih =>
    intro c hc
    simp only [areaTable, rowPolynomial]
    have h1 : (1 : Polynomial ℕ) = X ^ 0 := by simp
    rw [h1, rowPrefix_getD b _ 0 0 c (by rw [areaTable_length]; omega)]
    simp only [zero_add]
    rw [← Finset.sum_filter]
    have hf : (range (c + 1)).filter (fun i => i ≤ b) = range (min b c + 1) := by
      ext i; simp; omega
    rw [hf]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ih i (by simp at hi; omega)]

/-- The finite set of fitting row lists. -/
def shapes : List ℕ → ℕ → Finset (List ℕ)
  | [], _ => {[]}
  | b :: bs, h => (range (min b h + 1)).biUnion fun t => (shapes bs t).image (fun w => t :: w)

lemma mem_shapes (bs : List ℕ) : ∀ (h : ℕ) (w : List ℕ), w ∈ shapes bs h ↔ Fits bs h w := by
  induction bs with
  | nil =>
    intro h w
    simp only [shapes, Fits, Finset.mem_singleton, List.forall₂_nil_right_iff]
    constructor
    · rintro rfl; simp
    · exact fun h => h.1
  | cons b bs ih =>
    intro h w
    cases w with
    | nil => simp [shapes, Fits]
    | cons a w =>
      simp only [shapes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, List.cons.injEq,
        Fits, List.forall₂_cons]
      constructor
      · rintro ⟨t, ht, w', hw', rfl, rfl⟩
        have := (ih t w').1 hw'
        refine ⟨⟨by omega, this.1⟩, ?_⟩
        rw [List.pairwise_cons]
        refine ⟨?_, this.2⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · show x ≤ h; omega
        · have h2 := (List.pairwise_cons.1 this.2).1 x hx
          show x ≤ h
          have h3 : x ≤ t := h2
          omega
      · rintro ⟨⟨hab, hw⟩, hp⟩
        rw [List.pairwise_cons] at hp
        have hah : a ≤ h := hp.1 a (List.mem_cons_self)
        exact ⟨a, by omega, w, (ih a w).2 ⟨hw, hp.2⟩, rfl, rfl⟩

lemma shapeCount_eq (bs : List ℕ) (h x : ℕ) :
    shapeCount bs h x = ((shapes bs h).filter (fun w => w.sum = x)).card := by
  unfold shapeCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [mem_shapes]

lemma card_shapes_cons (b : ℕ) (bs : List ℕ) (h x : ℕ) :
    ((shapes (b :: bs) h).filter (fun w => w.sum = x)).card =
      ∑ t ∈ range (min b h + 1),
        if t ≤ x then ((shapes bs t).filter (fun w => w.sum = x - t)).card else 0 := by
  simp only [shapes]
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro t _
    rw [Finset.filter_image, Finset.card_image_of_injective _ (List.cons_injective)]
    split_ifs with htx
    · congr 1
      apply Finset.filter_congr
      intro w _
      simp only [Function.comp_apply, List.sum_cons]
      omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _
      simp only [List.sum_cons]
      omega
  · intro s _ t _ hst
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_filter, Finset.mem_image] at hw1 hw2
    obtain ⟨⟨w1, _, rfl⟩, _⟩ := hw1
    obtain ⟨⟨w2, _, h2⟩, _⟩ := hw2
    simp only [List.cons.injEq] at h2
    exact hst h2.1.symm

lemma rowPolynomial_coeff (bs : List ℕ) :
    ∀ h x : ℕ, (rowPolynomial bs h).coeff x = shapeCount bs h x := by
  induction bs with
  | nil =>
    intro h x
    rw [shapeCount_eq]
    simp only [rowPolynomial, shapes, Polynomial.coeff_one]
    by_cases hx : x = 0
    · subst hx; simp [Finset.filter_singleton]
    · rw [if_neg hx, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw
      simp only [Finset.mem_singleton] at hw
      subst hw
      simpa using Ne.symm hx
  | cons b bs ih =>
    intro h x
    rw [shapeCount_eq, card_shapes_cons]
    simp only [rowPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow_mul']
    apply Finset.sum_congr rfl
    intro t _
    split_ifs with htx
    · rw [ih, shapeCount_eq]
    · rfl

end OMA.P_mo_426999

theorem OMA.solution : type_of% @OMA.S_mo_426999.main := by
  intro m n _ _ _ x
  unfold OMA.S_mo_426999.areaPolynomial
  rw [OMA.P_mo_426999.areaTable_getD _ _ n le_rfl, OMA.P_mo_426999.rowPolynomial_coeff]
