import OMAStatements.S_mo_481106
import Mathlib

-- Problem: mo-481106
-- Upstream: https://mathoverflow.net/questions/481106
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_481106

open OMA.S_mo_481106 Finset Polynomial
open scoped BigOperators

section

variable {K : Type} [Field K] (V : NonArchVal K)

private lemma vOne : V.val (1 : K) = 0 := by
  have h := V.val_mul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

private lemma vNeg (x : K) : V.val (-x) = V.val x := by
  by_cases hx : x = 0
  · simp [hx]
  have hm := V.val_mul (-1 : K) (-1) (neg_ne_zero.mpr one_ne_zero)
    (neg_ne_zero.mpr one_ne_zero)
  rw [neg_mul_neg, one_mul, vOne] at hm
  have h := V.val_mul (-1) x (neg_ne_zero.mpr one_ne_zero) hx
  rw [neg_one_mul] at h
  omega

private lemma vPow {x : K} (hx : x ≠ 0) (n : ℕ) :
    V.val (x ^ n) = (n : ℤ) * V.val x := by
  induction n with
  | zero => simp [vOne]
  | succ n ih =>
    rw [pow_succ, V.val_mul _ _ (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

private lemma vProd {ι : Type*} (s : Finset ι) (f : ι → K) (hn : ∀ i ∈ s, f i ≠ 0) :
    V.val (∏ i ∈ s, f i) = ∑ i ∈ s, V.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vOne]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ≠ 0 := fun j hj => hn j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi, V.val_mul _ _ (hn i (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr hs), ih hs]

private lemma vSum {ι : Type*} (s : Finset ι) (f : ι → K) (m : ℤ)
    (h : ∀ i ∈ s, f i ≠ 0 → m ≤ V.val (f i))
    (hn : (∑ i ∈ s, f i) ≠ 0) : m ≤ V.val (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hn
  | @insert i s hi ih =>
    rw [sum_insert hi] at hn ⊢
    have hs : ∀ j ∈ s, f j ≠ 0 → m ≤ V.val (f j) :=
      fun j hj => h j (mem_insert_of_mem hj)
    by_cases hfi : f i = 0
    · rw [hfi, zero_add] at hn ⊢
      exact ih hs hn
    by_cases hsum : (∑ j ∈ s, f j) = 0
    · rw [hsum, add_zero]
      exact h i (mem_insert_self _ _) hfi
    exact (le_min (h i (mem_insert_self _ _) hfi) (ih hs hsum)).trans
      (V.val_add _ _ hfi hsum hn)

private lemma vDominates {x y : K} (hx : x ≠ 0) (hy : y ≠ 0 → V.val x < V.val y) :
    x + y ≠ 0 ∧ V.val (x + y) = V.val x := by
  by_cases hy0 : y = 0
  · simp [hy0, hx]
  have hxy := hy hy0
  have hn : x + y ≠ 0 := by
    intro hz
    have he : x = -y := eq_neg_of_add_eq_zero_left hz
    rw [he, vNeg] at hxy
    exact (lt_irrefl _) hxy
  have hl := V.val_add _ _ hx hy0 hn
  rw [min_eq_left hxy.le] at hl
  have he : x + y + -y = x := by abel
  have hu := V.val_add (x + y) (-y) hn (neg_ne_zero.mpr hy0) (by rwa [he])
  rw [he, vNeg] at hu
  exact ⟨hn, le_antisymm (by omega) hl⟩

private lemma vSumUnique {ι : Type*} (s : Finset ι) (f : ι → K) {i : ι}
    (hi : i ∈ s) (hfi : f i ≠ 0)
    (h : ∀ j ∈ s, j ≠ i → f j ≠ 0 → V.val (f i) < V.val (f j)) :
    (∑ j ∈ s, f j) ≠ 0 ∧ V.val (∑ j ∈ s, f j) = V.val (f i) := by
  classical
  rw [← sum_erase_add _ _ hi, add_comm]
  apply vDominates V hfi
  intro hn
  have hm := vSum V (s.erase i) f (V.val (f i) + 1)
    (fun j hj hfj => by
      have hh := h j (mem_of_mem_erase hj) (ne_of_mem_erase hj) hfj
      omega) hn
  omega

private lemma evalZero (a : ℕ → K) (d : ℕ) : polyEval a d 0 = a 0 := by
  unfold polyEval
  rw [Fin.sum_univ_succ]
  simp

private lemma rootSlope (a : ℕ → K) (d : ℕ) (r : K)
    (ha : a 0 = 1) (hr : polyEval a d r = 0) :
    r ≠ 0 ∧
      ∃ j₁ j₂ : Fin (d + 1), j₁ ≠ j₂ ∧ a j₁.1 ≠ 0 ∧ a j₂.1 ≠ 0 ∧
        V.val (a j₁.1) + (j₁.1 : ℤ) * V.val r = V.val (a j₂.1) + (j₂.1 : ℤ) * V.val r ∧
        (∀ j : Fin (d + 1), a j.1 ≠ 0 →
          V.val (a j₁.1) + (j₁.1 : ℤ) * V.val r ≤ V.val (a j.1) + (j.1 : ℤ) * V.val r) := by
  classical
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, evalZero, ha] at hr
    exact one_ne_zero hr
  let f (j : Fin (d + 1)) := a j.1 * r ^ j.1
  let s : Finset (Fin (d + 1)) := univ.filter (fun j => a j.1 ≠ 0)
  have he : ∀ j, a j.1 ≠ 0 →
      V.val (f j) = V.val (a j.1) + (j.1 : ℤ) * V.val r := by
    intro j hj
    exact (V.val_mul _ _ hj (pow_ne_zero _ hr0)).trans
      (congrArg (V.val (a j.1) + ·) (vPow V hr0 j.1))
  have hs : s.Nonempty := ⟨0, by simp [s, ha]⟩
  have hsum : (∑ j ∈ s, f j) = 0 := by
    rw [sum_filter]
    convert hr using 1
    unfold polyEval
    apply sum_congr rfl
    intro j _
    by_cases hj : a j.1 = 0 <;> simp [f, hj]
  obtain ⟨i, hi, hmin⟩ := exists_min_image s (fun j => V.val (f j)) hs
  have hai : a i.1 ≠ 0 := (mem_filter.mp hi).2
  have hfi : f i ≠ 0 := mul_ne_zero hai (pow_ne_zero _ hr0)
  have hex : ∃ j ∈ s, j ≠ i ∧ V.val (f i) = V.val (f j) := by
    by_contra hn
    have hh := vSumUnique V s f hi hfi (fun j hj hji _ =>
      lt_of_le_of_ne (hmin j hj) (fun heq => hn ⟨j, hj, hji, heq⟩))
    exact hh.1 hsum
  obtain ⟨j, hj, hji, heq⟩ := hex
  have haj : a j.1 ≠ 0 := (mem_filter.mp hj).2
  refine ⟨hr0, i, j, Ne.symm hji, hai, haj, ?_, ?_⟩
  · rwa [← he i hai, ← he j haj]
  · intro k hk
    rw [← he i hai, ← he k hk]
    exact hmin k (mem_filter.mpr ⟨mem_univ _, hk⟩)

private lemma unitEval (u : ℕ → K) (m : ℤ) (hu : u 0 = 1)
    (hv : ∀ j : ℕ, 1 ≤ j → u j ≠ 0 → (j : ℤ) * m < V.val (u j))
    (N : ℕ) (x : K) (hx : x = 0 ∨ -m ≤ V.val x) :
    polyEval u N x ≠ 0 ∧ V.val (polyEval u N x) = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0, evalZero, hu, vOne]
  have hxm := hx.resolve_left hx0
  let f (j : Fin (N + 1)) := u j.1 * x ^ j.1
  have h0 : f 0 = 1 := by simp [f, hu]
  have he := vSumUnique V univ f (mem_univ 0) (by simp [h0])
    (fun j _ hj hn => by
      have huj : u j.1 ≠ 0 := left_ne_zero_of_mul hn
      have hj' : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr (fun h => hj (Fin.ext h))
      have hh := hv j.1 hj' huj
      rw [h0, vOne]
      dsimp [f]
      rw [V.val_mul _ _ huj (pow_ne_zero _ hx0), vPow V hx0]
      have hmul := mul_le_mul_of_nonneg_left hxm (show (0 : ℤ) ≤ j.1 by positivity)
      rw [mul_neg] at hmul
      linarith)
  simpa only [h0, vOne, polyEval, f] using he

end

section

variable {K : Type} [Field K]

private lemma coeffZero {d : ℕ} (a : Fin d → K) : polyCoeff a 0 = 1 := by
  cases d <;> simp [polyCoeff]

private noncomputable def splitPoly {d : ℕ} (a : Fin d → K) : K[X] :=
  ∏ i : Fin d, (1 - C (a i) * X)

private lemma splitSucc {d : ℕ} (a : Fin (d + 1) → K) :
    splitPoly a = splitPoly (Fin.init a) * (1 - C (a (Fin.last d)) * X) := by
  unfold splitPoly
  rw [Fin.prod_univ_castSucc]
  rfl

private lemma splitCoeff {d : ℕ} (a : Fin d → K) (j : ℕ) :
    (splitPoly a).coeff j = polyCoeff a j := by
  induction d generalizing j with
  | zero =>
    simp [splitPoly, polyCoeff, coeff_one]
  | succ d ih =>
    rw [splitSucc, mul_sub, mul_one, coeff_sub, ← mul_assoc, mul_comm _ (C _)]
    cases j with
    | zero =>
      rw [coeff_mul_X_zero, sub_zero, ih, coeffZero, coeffZero]
    | succ j =>
      rw [coeff_mul_X, coeff_C_mul, ih, ih]
      simp [polyCoeff]

private lemma subsetCoeff {d : ℕ} (a : Fin d → K) (j : ℕ) :
    polyCoeff a j = ∑ s ∈ (univ : Finset (Fin d)).powersetCard j, ∏ i ∈ s, -a i := by
  classical
  rw [← splitCoeff, splitPoly]
  simp only [sub_eq_add_neg, ← neg_mul, ← map_neg]
  rw [Finset.prod_one_add, finsetSum_coeff]
  have h : ∀ s : Finset (Fin d),
      (∏ i ∈ s, C (-a i) * X : K[X]) = C (∏ i ∈ s, -a i) * X ^ s.card := by
    intro s
    rw [prod_mul_distrib, prod_const, map_prod]
  simp_rw [h, coeff_C_mul_X_pow, ← sum_filter]
  congr 1
  ext s
  simp [eq_comm]

private lemma splitEval {d : ℕ} (a : Fin d → K) (x : K) :
    polyEval (polyCoeff a) d x = ∏ i : Fin d, (1 - a i * x) := by
  have hd : (splitPoly a).natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [splitCoeff, subsetCoeff, powersetCard_eq_empty.mpr]
    · simp
    · simpa using hj
  have he : (splitPoly a).eval x = ∏ i : Fin d, (1 - a i * x) := by
    simp [splitPoly, eval_prod]
  rw [← he]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (splitPoly a) (n := d + 1) (by omega)]
  simp [polyEval, eval_finsetSum, splitCoeff]
  exact Fin.sum_univ_eq_sum_range (fun j => polyCoeff a j * x ^ j) (d + 1)

end

section

private def initialIndices (d j : ℕ) : Finset (Fin d) :=
  univ.filter (fun i => i.1 < j)

private lemma memPrefix {d j : ℕ} {i : Fin d} : i ∈ initialIndices d j ↔ i.1 < j := by
  simp [initialIndices]

private lemma cardPrefix {d j : ℕ} (hj : j ≤ d) : (initialIndices d j).card = j := by
  rcases hj.eq_or_lt with rfl | h
  · have he : initialIndices j j = univ := by
      ext i
      simp [memPrefix, i.isLt]
    simp [he]
  · have he : initialIndices d j = Iio (⟨j, h⟩ : Fin d) := by
      ext i
      simp [memPrefix, Fin.lt_def]
    rw [he, Fin.card_Iio]

private lemma centered {ι : Type*} (w : ι → ℤ) (s : Finset ι) (μ : ℤ) :
    ∑ i ∈ s, (w i - μ) = (∑ i ∈ s, w i) - (s.card : ℤ) * μ := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]

private lemma cutoffPointwise {ι : Type*} [DecidableEq ι] (w : ι → ℤ)
    (s t : Finset ι) (μ : ℤ)
    (hpos : ∀ i ∉ s, μ ≤ w i) (hneg : ∀ i ∈ s, w i ≤ μ) (i : ι) :
    (if i ∈ s then w i - μ else 0) ≤ if i ∈ t then w i - μ else 0 := by
  by_cases his : i ∈ s <;> by_cases hit : i ∈ t
  · simp [his, hit]
  · simpa [his, hit] using hneg i his
  · simpa [his, hit] using hpos i his
  · simp [his, hit]

private lemma cutoffCompare {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℤ)
    (s t : Finset ι) (μ : ℤ) (hpos : ∀ i ∉ s, μ ≤ w i) (hneg : ∀ i ∈ s, w i ≤ μ) :
    (∑ i ∈ s, (w i - μ)) ≤ ∑ i ∈ t, (w i - μ) := by
  have hs : (univ.filter fun i => i ∈ s) = s := by ext i; simp
  have ht : (univ.filter fun i => i ∈ t) = t := by ext i; simp
  rw [← hs, ← ht, sum_filter, sum_filter]
  exact sum_le_sum (fun i _ => cutoffPointwise w s t μ hpos hneg i)

private lemma cutoffStrict {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℤ)
    (s t : Finset ι) (μ : ℤ) (hpos : ∀ i ∉ s, μ ≤ w i) (hneg : ∀ i ∈ s, w i ≤ μ)
    (hstrict : ∃ i, (i ∈ s ∧ i ∉ t ∧ w i < μ) ∨ (i ∉ s ∧ i ∈ t ∧ μ < w i)) :
    (∑ i ∈ s, (w i - μ)) < ∑ i ∈ t, (w i - μ) := by
  have hs : (univ.filter fun i => i ∈ s) = s := by ext i; simp
  have ht : (univ.filter fun i => i ∈ t) = t := by ext i; simp
  rw [← hs, ← ht, sum_filter, sum_filter]
  apply sum_lt_sum (fun i _ => cutoffPointwise w s t μ hpos hneg i)
  obtain ⟨i, ⟨his, hit, hi⟩ | ⟨his, hit, hi⟩⟩ := hstrict
  · exact ⟨i, mem_univ _, by simpa [his, hit] using hi⟩
  · exact ⟨i, mem_univ _, by simpa [his, hit] using hi⟩

private lemma strictWitness {ι : Type*} {w : ι → ℤ} {s t : Finset ι} {μ : ℤ}
    (hc : s.card = t.card) (hne : s ≠ t)
    (h : (∀ i ∈ s, w i < μ) ∨ (∀ i ∉ s, μ < w i)) :
    ∃ i, (i ∈ s ∧ i ∉ t ∧ w i < μ) ∨ (i ∉ s ∧ i ∈ t ∧ μ < w i) := by
  rcases h with h | h
  · have hn : ¬s ⊆ t := fun hs => hne (eq_of_subset_of_card_le hs hc.ge)
    obtain ⟨i, his, hit⟩ := Finset.not_subset.mp hn
    exact ⟨i, Or.inl ⟨his, hit, h i his⟩⟩
  · have hn : ¬t ⊆ s := fun hs => hne (eq_of_subset_of_card_le hs hc.le).symm
    obtain ⟨i, hit, his⟩ := Finset.not_subset.mp hn
    exact ⟨i, Or.inr ⟨his, hit, h i his⟩⟩

private lemma prefixCut {d j : ℕ} (w : Fin d → ℤ) (hw : Monotone w) (hj : j ≤ d) :
    ∃ μ : ℤ,
      (∀ i ∉ initialIndices d j, μ ≤ w i) ∧ (∀ i ∈ initialIndices d j, w i ≤ μ) ∧
      ((j = 0 ∨ j = d ∨ ∃ (h₁ : j - 1 < d) (h₂ : j < d),
          w ⟨j - 1, h₁⟩ < w ⟨j, h₂⟩) → ∀ i ∈ initialIndices d j, w i < μ) := by
  by_cases h : j < d
  · refine ⟨w ⟨j, h⟩, ?_, ?_, ?_⟩
    · intro i hi
      apply hw
      exact Nat.le_of_not_gt (fun hl => hi (memPrefix.mpr hl))
    · intro i hi
      exact hw (Nat.le_of_lt (memPrefix.mp hi))
    · intro hb i hi
      have hi' := memPrefix.mp hi
      rcases hb with h0 | hd | ⟨h₁, h₂, hs⟩
      · omega
      · omega
      · exact lt_of_le_of_lt (hw (show i ≤ (⟨j - 1, h₁⟩ : Fin d) from by
          change i.val ≤ j - 1
          omega)) hs
  have he : j = d := by omega
  by_cases hd : d = 0
  · have hj0 : j = 0 := by omega
    subst j
    subst d
    exact ⟨0, fun i => i.elim0, fun i => i.elim0, fun _ i => i.elim0⟩
  let k : Fin d := ⟨d - 1, by omega⟩
  have hk : ∀ i : Fin d, w i < w k + 1 := by
    intro i
    have hh := hw (show i ≤ k from by
      change i.val ≤ d - 1
      have := i.isLt
      omega)
    omega
  refine ⟨w k + 1, ?_, fun i _ => (hk i).le, fun _ i _ => hk i⟩
  intro i hi
  exact False.elim (hi (memPrefix.mpr (he.symm ▸ i.isLt)))

end

section

variable {K : Type} [Field K] (V : NonArchVal K)
variable {d : ℕ} (a : Fin d → K) (ha : ∀ i, a i ≠ 0)

include ha

private lemma signedProdNe (s : Finset (Fin d)) : (∏ i ∈ s, -a i) ≠ 0 :=
  prod_ne_zero_iff.mpr (fun i _ => neg_ne_zero.mpr (ha i))

private lemma signedProdVal (s : Finset (Fin d)) :
    V.val (∏ i ∈ s, -a i) = ∑ i ∈ s, V.val (a i) := by
  rw [vProd V s (fun i => -a i) (fun i _ => neg_ne_zero.mpr (ha i))]
  simp only [vNeg]

private lemma coeffBound (s : Finset (Fin d)) (j : ℕ) (μ : ℤ)
    (hpos : ∀ i ∉ s, μ ≤ V.val (a i)) (hneg : ∀ i ∈ s, V.val (a i) ≤ μ)
    (hn : polyCoeff a j ≠ 0) :
    (∑ i ∈ s, V.val (a i)) + ((j : ℤ) - s.card) * μ ≤ V.val (polyCoeff a j) := by
  simp only [subsetCoeff] at hn ⊢
  apply vSum V _ _ _ _ hn
  intro t ht _
  rw [signedProdVal V a ha]
  have hc := (mem_powersetCard.mp ht).2
  have hh := cutoffCompare (fun i => V.val (a i)) s t μ hpos hneg
  simp only [centered, hc] at hh
  rw [sub_mul]
  linarith

private lemma coeffExact (s : Finset (Fin d)) (μ : ℤ)
    (hpos : ∀ i ∉ s, μ ≤ V.val (a i)) (hneg : ∀ i ∈ s, V.val (a i) ≤ μ)
    (hstrict : (∀ i ∈ s, V.val (a i) < μ) ∨ (∀ i ∉ s, μ < V.val (a i))) :
    polyCoeff a s.card ≠ 0 ∧ V.val (polyCoeff a s.card) = ∑ i ∈ s, V.val (a i) := by
  rw [subsetCoeff, ← signedProdVal V a ha]
  apply vSumUnique V _ _ (i := s) (mem_powersetCard.mpr ⟨subset_univ _, rfl⟩)
    (signedProdNe a ha s)
  intro t ht hts _
  simp only [signedProdVal V a ha]
  have hc := (mem_powersetCard.mp ht).2
  have hh := cutoffStrict (fun i => V.val (a i)) s t μ hpos hneg
    (strictWitness hc.symm hts.symm hstrict)
  simpa only [centered, hc, sub_lt_sub_iff_right] using hh

omit ha in
private lemma prefixSum (j : ℕ) :
    (∑ i ∈ initialIndices d j, V.val (a i)) =
      ∑ i : Fin d, if i.1 < j then V.val (a i) else 0 := by
  exact sum_filter _ _

private lemma lowerBound (hw : Monotone (fun i => V.val (a i))) (j : ℕ) (hj : j ≤ d)
    (hn : polyCoeff a j ≠ 0) :
    (∑ i : Fin d, if i.1 < j then V.val (a i) else 0) ≤ V.val (polyCoeff a j) := by
  obtain ⟨μ, hpos, hneg, _⟩ := prefixCut (fun i => V.val (a i)) hw hj
  simpa only [cardPrefix hj, sub_self, zero_mul, add_zero, prefixSum] using
    coeffBound V a ha (initialIndices d j) j μ hpos hneg hn

private lemma vertex (hw : Monotone (fun i => V.val (a i))) (j : ℕ) (hj : j ≤ d)
    (hb : j = 0 ∨ j = d ∨ ∃ (h₁ : j - 1 < d) (h₂ : j < d),
      V.val (a ⟨j - 1, h₁⟩) < V.val (a ⟨j, h₂⟩)) :
    polyCoeff a j ≠ 0 ∧
      V.val (polyCoeff a j) = ∑ i : Fin d, if i.1 < j then V.val (a i) else 0 := by
  obtain ⟨μ, hpos, hneg, hstrict⟩ := prefixCut (fun i => V.val (a i)) hw hj
  simpa only [cardPrefix hj, prefixSum] using
    coeffExact V a ha (initialIndices d j) μ hpos hneg (Or.inl (hstrict hb))

private lemma slopeSegment (μ : ℤ) :
    let j₁ : ℕ := (univ.filter (fun t : Fin d => V.val (a t) < μ)).card
    let j₂ : ℕ := (univ.filter (fun t : Fin d => V.val (a t) ≤ μ)).card
    j₁ ≤ j₂ ∧ j₂ ≤ d ∧
    j₂ - j₁ = (univ.filter (fun t : Fin d => V.val (a t) = μ)).card ∧
    polyCoeff a j₁ ≠ 0 ∧ polyCoeff a j₂ ≠ 0 ∧
    V.val (polyCoeff a j₂) - V.val (polyCoeff a j₁) = ((j₂ - j₁ : ℕ) : ℤ) * μ ∧
    (∀ j : ℕ, j ≤ d → polyCoeff a j ≠ 0 →
      V.val (polyCoeff a j₁) + ((j : ℤ) - (j₁ : ℤ)) * μ ≤ V.val (polyCoeff a j)) := by
  let w (i : Fin d) := V.val (a i)
  let s : Finset (Fin d) := univ.filter (fun i => w i < μ)
  let t : Finset (Fin d) := univ.filter (fun i => w i ≤ μ)
  have hs : ∀ i : Fin d, i ∈ s ↔ w i < μ := by intro i; simp [s]
  have ht : ∀ i : Fin d, i ∈ t ↔ w i ≤ μ := by intro i; simp [t]
  have hsub : s ⊆ t := fun i hi => (ht i).mpr ((hs i).mp hi).le
  have hsd : t \ s = univ.filter (fun i => w i = μ) := by
    ext i
    simp only [mem_sdiff, hs, ht, mem_filter, mem_univ, true_and, not_lt]
    omega
  have hc : (t \ s).card = t.card - s.card := card_sdiff_of_subset hsub
  have hspos : ∀ i ∉ s, μ ≤ w i := fun i hi => le_of_not_gt (fun hm => hi ((hs i).mpr hm))
  have hsneg : ∀ i ∈ s, w i < μ := fun i => (hs i).mp
  have htpos : ∀ i ∉ t, μ < w i := fun i hi => lt_of_not_ge (fun hm => hi ((ht i).mpr hm))
  have htneg : ∀ i ∈ t, w i ≤ μ := fun i => (ht i).mp
  obtain ⟨hsn, hsv⟩ := coeffExact V a ha s μ hspos (fun i hi => (hsneg i hi).le) (.inl hsneg)
  obtain ⟨htn, htv⟩ := coeffExact V a ha t μ (fun i hi => (htpos i hi).le) htneg (.inr htpos)
  change s.card ≤ t.card ∧ t.card ≤ d ∧
    t.card - s.card = (univ.filter (fun i => w i = μ)).card ∧
    polyCoeff a s.card ≠ 0 ∧ polyCoeff a t.card ≠ 0 ∧ _
  refine ⟨card_le_card hsub, by simpa using card_le_univ t, ?_, hsn, htn, ?_, ?_⟩
  · rw [← hc, hsd]
  · have hh : (∑ i ∈ t \ s, w i) = ((t.card - s.card : ℕ) : ℤ) * μ := by
      calc
        (∑ i ∈ t \ s, w i) = ∑ _i ∈ t \ s, μ := by
          apply sum_congr rfl
          intro i hi
          rw [hsd] at hi
          exact (mem_filter.mp hi).2
        _ = _ := by rw [sum_const, nsmul_eq_mul, hc]
    rw [htv, hsv]
    change (∑ i ∈ t, w i) - (∑ i ∈ s, w i) = _
    rw [← sum_sdiff hsub (f := w), add_sub_cancel_right, hh]
  · intro j _ hj
    rw [hsv]
    exact coeffBound V a ha s j μ hspos (fun i hi => (hsneg i hi).le) hj

omit ha in
private lemma repeatedTop (p : ℕ) (x : K) (hx : x ≠ 0) :
    polyCoeff (fun _ : Fin p => x) 0 = 1 ∧
    polyCoeff (fun _ : Fin p => x) p ≠ 0 ∧
    V.val (polyCoeff (fun _ : Fin p => x) p) = (p : ℤ) * V.val x := by
  refine ⟨coeffZero _, ?_⟩
  have he : (univ : Finset (Fin p)).powersetCard p = {univ} := by
    simpa using (powersetCard_self (univ : Finset (Fin p)))
  rw [subsetCoeff, he, sum_singleton, prod_const, card_univ, Fintype.card_fin,
    vPow V (neg_ne_zero.mpr hx), vNeg]
  exact ⟨pow_ne_zero _ (neg_ne_zero.mpr hx), rfl⟩

end

end OMA.Aux_mo_481106

open OMA.S_mo_481106 OMA.Aux_mo_481106 in
theorem OMA.solution : type_of% @OMA.S_mo_481106.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ V a d r
    exact rootSlope V a d r
  · intro K _ V d a ha hw
    exact ⟨splitEval a, coeffZero a, lowerBound V a ha hw, vertex V a ha hw, slopeSegment V a ha⟩
  · intro K _ V u m
    exact unitEval V u m
  · intro K _ V p a _ _ ha
    exact repeatedTop V p a ha
