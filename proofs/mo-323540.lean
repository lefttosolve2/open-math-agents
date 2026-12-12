import OMAStatements.S_mo_323540
import Mathlib

-- Problem: mo-323540
-- Upstream: https://mathoverflow.net/questions/323540
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)




namespace OMA.Aux_mo_323540

open S_mo_323540
open scoped BigOperators

private def altSum {K : Type} [CommRing K] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → K) : K :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
    (leviCivita4 i j k l : K) * f i j k l

private theorem altSum_neg {K : Type} [CommRing K] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → K) :
    altSum (fun i j k l => -f i j k l) = -altSum f := by
  simp only [altSum, mul_neg, Finset.sum_neg_distrib]

private theorem altSum_expand {K : Type} [CommRing K]
    (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → K)
    (hL : ∀ i j k l, f j i k l = -f i j k l)
    (hR : ∀ i j k l, f i j l k = -f i j k l) :
    altSum f = 4 * (f 0 1 2 3 - f 0 2 1 3 + f 0 3 1 2 +
                     f 1 2 0 3 - f 1 3 0 2 + f 2 3 0 1) := by
  simp (disch := decide) [altSum, Fin.sum_univ_four, leviCivita4]
  simp only [hL 0 1, hL 0 2, hL 0 3, hL 1 2, hL 1 3, hL 2 3,
    fun i j => hR i j 0 1, fun i j => hR i j 0 2, fun i j => hR i j 0 3,
    fun i j => hR i j 1 2, fun i j => hR i j 1 3, fun i j => hR i j 2 3]
  ring

private theorem eulerExpansion {K : Type} [CommRing K] (T : AlgCurv4 K) :
    eulerForm4 T =
      altSum (fun i j k l => altSum (fun a b c d => T.R i j a b * T.R k l c d)) := by
  simp only [eulerForm4, altSum, Finset.mul_sum, mul_assoc]

private theorem eulerOuter {K : Type} [CommRing K] (T : AlgCurv4 K) :
    let f := fun i j k l => altSum (fun a b c d => T.R i j a b * T.R k l c d)
    eulerForm4 T = 4 * (f 0 1 2 3 - f 0 2 1 3 + f 0 3 1 2 +
                         f 1 2 0 3 - f 1 3 0 2 + f 2 3 0 1) := by
  dsimp only
  rw [eulerExpansion]
  apply altSum_expand
  · intro i j k l
    simp only [T.skew_left i j, neg_mul]
    exact altSum_neg _
  · intro i j k l
    simp only [T.skew_left k l, mul_neg]
    exact altSum_neg _

private theorem eulerInner {K : Type} [CommRing K] (T : AlgCurv4 K) (i j k l : Fin 4) :
    altSum (fun a b c d => T.R i j a b * T.R k l c d) =
      4 * (T.R i j 0 1 * T.R k l 2 3 - T.R i j 0 2 * T.R k l 1 3 +
           T.R i j 0 3 * T.R k l 1 2 + T.R i j 1 2 * T.R k l 0 3 -
           T.R i j 1 3 * T.R k l 0 2 + T.R i j 2 3 * T.R k l 0 1) := by
  apply altSum_expand
  · intro a b c d
    rw [T.skew_right i j a b, neg_mul]
  · intro a b c d
    rw [T.skew_right k l c d, mul_neg]


private def pairEntries {K : Type} [CommRing K] (f : Fin 4 → Fin 4 → K) : K :=
  f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3

private theorem pairSum {K : Type} [CommRing K] (f : Fin 4 → Fin 4 → K)
    (diag : ∀ i, f i i = 0) (symm : ∀ i j, f j i = f i j) :
    (∑ i : Fin 4, ∑ j : Fin 4, f i j) = 2 * pairEntries f := by
  simp only [Fin.sum_univ_four, pairEntries, diag,
    symm 0 1, symm 0 2, symm 0 3, symm 1 2, symm 1 3, symm 2 3]
  ring

private theorem leftDiag {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (T : AlgCurv4 K)
    (i k l : Fin 4) : T.R i i k l = 0 := by
  have h : 2 * T.R i i k l = 0 := by linear_combination T.skew_left i i k l
  exact (mul_eq_zero.mp h).resolve_left h2

private theorem rightDiag {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (T : AlgCurv4 K)
    (i j k : Fin 4) : T.R i j k k = 0 := by
  rw [T.pair_symm k k i j]
  exact leftDiag h2 T k i j

private theorem curvInner {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (T : AlgCurv4 K)
    (i j : Fin 4) :
    (∑ k : Fin 4, ∑ l : Fin 4, T.R i j k l * T.R i j k l) =
      2 * pairEntries (fun k l => T.R i j k l * T.R i j k l) := by
  apply pairSum
  · intro k
    simp only [rightDiag h2 T, mul_zero]
  · intro k l
    simp only [T.skew_right i j k l, neg_mul_neg]

private theorem curvExpansion {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (T : AlgCurv4 K) :
    normCurvSq4 T =
      2 * pairEntries (fun i j => 2 * pairEntries (fun k l => T.R i j k l * T.R i j k l)) := by
  unfold normCurvSq4
  rw [pairSum]
  · simp only [pairEntries, curvInner h2 T]
  · intro i
    simp only [leftDiag h2 T, mul_zero, Finset.sum_const_zero]
  · intro i j
    simp only [T.skew_left i j, neg_mul_neg]

private theorem pfaffian {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (T : AlgCurv4 K) :
    eulerForm4 T = 4 * (normCurvSq4 T - 4 * normRicciSq4 T + scalar4 T ^ 2) := by
  have hb : T.R 0 1 2 3 = T.R 0 2 1 3 - T.R 0 3 1 2 := by
    have h := T.bianchi 0 1 2 3
    rw [T.skew_right 0 2 1 3] at h
    linear_combination h
  simp only [eulerOuter, eulerInner, curvExpansion h2, pairEntries, normRicciSq4, scalar4, ricci4,
    Fin.sum_univ_four, leftDiag h2 T, rightDiag h2 T,
    T.skew_left 0 1, T.skew_left 0 2, T.skew_left 0 3,
    T.skew_left 1 2, T.skew_left 1 3, T.skew_left 2 3,
    fun i j => T.skew_right i j 0 1, fun i j => T.skew_right i j 0 2,
    fun i j => T.skew_right i j 0 3, fun i j => T.skew_right i j 1 2,
    fun i j => T.skew_right i j 1 3, fun i j => T.skew_right i j 2 3,
    T.pair_symm 0 1 0 2, T.pair_symm 0 1 0 3, T.pair_symm 0 1 1 2,
    T.pair_symm 0 1 1 3, T.pair_symm 0 1 2 3, T.pair_symm 0 2 0 3,
    T.pair_symm 0 2 1 2, T.pair_symm 0 2 1 3, T.pair_symm 0 2 2 3,
    T.pair_symm 0 3 1 2, T.pair_symm 0 3 1 3, T.pair_symm 0 3 2 3,
    T.pair_symm 1 2 1 3, T.pair_symm 1 2 2 3, T.pair_symm 1 3 2 3, hb,
    zero_add, add_zero, neg_zero]
  ring


private def sign {K : Type} [CommRing K] (i : Fin 4) : K := (reflectSign i : K)

private theorem signSq {K : Type} [CommRing K] (i : Fin 4) :
    (sign i : K) * sign i = 1 := by
  unfold sign reflectSign
  split <;> norm_num

private def pairSign {K : Type} [CommRing K] (i j : Fin 4) : K := sign i * sign j

private theorem pairSignSq {K : Type} [CommRing K] (i j : Fin 4) :
    (pairSign i j : K) * pairSign i j = 1 := by
  rw [pairSign, mul_mul_mul_comm, signSq, signSq, mul_one]

private theorem weightedSignsInt : ∀ i j k l : Fin 4,
    leviCivita4 i j k l * ((reflectSign i * reflectSign j) * (reflectSign k * reflectSign l)) =
      -leviCivita4 i j k l := by
  decide

private theorem weightedSigns {K : Type} [CommRing K] (i j k l : Fin 4) :
    (leviCivita4 i j k l : K) * (pairSign i j * pairSign k l) =
      -(leviCivita4 i j k l : K) := by
  unfold pairSign sign
  simpa only [Int.cast_mul, Int.cast_neg] using
    congrArg (fun z : ℤ => (z : K)) (weightedSignsInt i j k l)

private def reflected {K : Type} [CommRing K] (T : AlgCurv4 K) : AlgCurv4 K where
  R i j k l := pairSign i j * pairSign k l * T.R i j k l
  skew_left i j k l := by rw [T.skew_left]; unfold pairSign; ring
  skew_right i j k l := by rw [T.skew_right]; unfold pairSign; ring
  pair_symm i j k l := by rw [T.pair_symm, mul_comm (pairSign k l : K)]
  bianchi i j k l := by
    calc
      _ = ((sign i : K) * sign j * sign k * sign l) *
          (T.R i j k l + T.R i k l j + T.R i l j k) := by unfold pairSign; ring
      _ = 0 := by rw [T.bianchi, mul_zero]

private theorem reflectedRicci {K : Type} [CommRing K] (T : AlgCurv4 K) (i j : Fin 4) :
    ricci4 (reflected T) i j = pairSign i j * ricci4 T i j := by
  simp only [ricci4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (pairSign k i * pairSign k j) * T.R k i k j = _
  rw [pairSign, pairSign, mul_mul_mul_comm, signSq, one_mul]
  rfl

private theorem scaleSquare {K : Type} [CommRing K] (a r : K) (h : a * a = 1) :
    (a * r) * (a * r) = r * r := by
  rw [mul_mul_mul_comm, h, one_mul]

private theorem reflectedCurv {K : Type} [CommRing K] (T : AlgCurv4 K) :
    normCurvSq4 (reflected T) = normCurvSq4 T := by
  have h (i j k l : Fin 4) (x : K) :
      ((pairSign i j * pairSign k l) * x) * ((pairSign i j * pairSign k l) * x) = x * x := by
    apply scaleSquare
    rw [mul_mul_mul_comm, pairSignSq, pairSignSq, mul_one]
  simp only [normCurvSq4, reflected, h]

private theorem reflectedRicciSq {K : Type} [CommRing K] (T : AlgCurv4 K) :
    normRicciSq4 (reflected T) = normRicciSq4 T := by
  have h (i j : Fin 4) (x : K) : (pairSign i j * x) * (pairSign i j * x) = x * x :=
    scaleSquare _ _ (pairSignSq i j)
  simp only [normRicciSq4, reflectedRicci, h]

private theorem reflectedScalar {K : Type} [CommRing K] (T : AlgCurv4 K) :
    scalar4 (reflected T) = scalar4 T := by
  simp only [scalar4, reflectedRicci, pairSign, signSq, one_mul]

private theorem reflectedEuler {K : Type} [CommRing K] (T : AlgCurv4 K) :
    eulerForm4 (reflected T) = eulerForm4 T := by
  unfold eulerForm4
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  calc
    _ = ((leviCivita4 i j k l : K) * (pairSign i j * pairSign k l)) *
        ((leviCivita4 a b c d : K) * (pairSign a b * pairSign c d)) *
        T.R i j a b * T.R k l c d := by simp only [reflected]; ring
    _ = _ := by rw [weightedSigns, weightedSigns, neg_mul_neg]

private theorem reflectedPont {K : Type} [CommRing K] (T : AlgCurv4 K) :
    pontForm4 (reflected T) = -pontForm4 T := by
  simp only [pontForm4, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc
    _ = ((leviCivita4 k l a b : K) * (pairSign k l * pairSign a b)) *
        ((pairSign i j : K) * pairSign i j) * T.R i j k l * T.R i j a b := by
          simp only [reflected]
          ring
    _ = _ := by rw [weightedSigns, pairSignSq, mul_one, neg_mul, neg_mul]


private def coord {K : Type} [CommRing K] (a i : Fin 4) : K :=
  if i = a then 1 else 0

private def area {K : Type} [CommRing K] (a b i j : Fin 4) : K :=
  coord a i * coord b j - coord b i * coord a j

-- Curvature supported on the coordinate planes indexed by the pairs 01 and 02.
private def sample {K : Type} [CommRing K] (q : K) : AlgCurv4 K where
  R i j k l := area 0 1 i j * area 0 1 k l + q * (area 0 2 i j * area 0 2 k l)
  skew_left i j k l := by unfold area; ring
  skew_right i j k l := by unfold area; ring
  pair_symm i j k l := by ring
  bianchi i j k l := by unfold area; ring

private theorem sampleCurv {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (q : K) :
    normCurvSq4 (sample q) = 4 * (1 + q ^ 2) := by
  rw [curvExpansion h2]
  simp (disch := decide) [pairEntries, sample, area, coord]
  ring

private theorem sampleRicciSq {K : Type} [CommRing K] (q : K) :
    normRicciSq4 (sample q) = (1 + q) ^ 2 + 1 + q ^ 2 := by
  simp (disch := decide) [normRicciSq4, ricci4, Fin.sum_univ_four, sample, area, coord]
  ring

private theorem sampleScalar {K : Type} [CommRing K] (q : K) :
    scalar4 (sample q) = 2 * (1 + q) := by
  simp (disch := decide) [scalar4, ricci4, Fin.sum_univ_four, sample, area, coord]
  ring

private theorem sampleEuler {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (q : K) :
    eulerForm4 (sample q) = 0 := by
  rw [pfaffian h2, sampleCurv h2, sampleRicciSq, sampleScalar]
  ring

private theorem sampleLastThree {K : Type} [CommRing K] (q : K) (i j k : Fin 4) :
    (sample q).R i j k 3 = 0 := by
  simp (disch := decide) [sample, area, coord]

private theorem samplePont {K : Type} [CommRing K] (q : K) : pontForm4 (sample q) = 0 := by
  have h (i j : Fin 4) :
      altSum (fun k l a b => (sample q).R i j k l * (sample q).R i j a b) = 0 := by
    rw [altSum_expand]
    · simp only [sampleLastThree, mul_zero, zero_mul, sub_zero, add_zero]
    · intro k l a b
      rw [(sample q).skew_right i j k l, neg_mul]
    · intro k l a b
      rw [(sample q).skew_right i j a b, mul_neg]
  simp only [pontForm4, mul_assoc]
  change (∑ i : Fin 4, ∑ j : Fin 4,
    altSum (fun k l a b => (sample q).R i j k l * (sample q).R i j a b)) = 0
  simp only [h, Finset.sum_const_zero]

private theorem fourNe {K : Type} [Field K] (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have h : (4 : K) = 2 * 2 := by norm_num
  rw [h]
  exact mul_ne_zero h2 h2

private theorem characterize {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (a b c d : K) :
    (∃ c₁ c₂ : K, ∀ T : AlgCurv4 K,
      a * normCurvSq4 T + b * normRicciSq4 T + c * scalar4 T ^ 2 + d * pontForm4 T =
        c₁ * eulerForm4 T + c₂ * pontForm4 T) ↔
      (b = -4 * a ∧ c = a) := by
  constructor
  · rintro ⟨c₁, c₂, h⟩
    have h0 := h (sample 0)
    have h1 := h (sample 1)
    simp only [sampleCurv h2, sampleRicciSq, sampleScalar, sampleEuler h2, samplePont,
      mul_zero, add_zero] at h0 h1
    have hbc : (2 : K) * (b + 4 * c) = 0 := by linear_combination h1 - 2 * h0
    have hbc' := (mul_eq_zero.mp hbc).resolve_left h2
    have hca : (4 : K) * (c - a) = 0 := by linear_combination -h0 + 2 * hbc'
    have hc := sub_eq_zero.mp ((mul_eq_zero.mp hca).resolve_left (fourNe h2))
    exact ⟨by linear_combination hbc' - 4 * hc, hc⟩
  · rintro ⟨hb, hc⟩
    rw [hb, hc]
    refine ⟨a / 4, d, fun T => ?_⟩
    rw [pfaffian h2, ← mul_assoc, div_mul_cancel₀ _ (fourNe h2)]
    ring

private theorem strictContainment {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    (¬ ∃ c₁ c₂ : K, ∀ T : AlgCurv4 K, normCurvSq4 T = c₁ * eulerForm4 T + c₂ * pontForm4 T) ∧
    (¬ ∃ c₁ c₂ : K, ∀ T : AlgCurv4 K, normRicciSq4 T = c₁ * eulerForm4 T + c₂ * pontForm4 T) ∧
    (¬ ∃ c₁ c₂ : K, ∀ T : AlgCurv4 K, scalar4 T ^ 2 = c₁ * eulerForm4 T + c₂ * pontForm4 T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hc := ((characterize h2 1 0 0 0).mp (by simpa using h)).2
    exact zero_ne_one hc
  · intro h
    have hb := ((characterize h2 0 1 0 0).mp (by simpa using h)).1
    simp at hb
  · intro h
    have hc := ((characterize h2 0 0 1 0).mp (by simpa using h)).2
    exact one_ne_zero hc

end OMA.Aux_mo_323540

open OMA.Aux_mo_323540 in
theorem OMA.solution : type_of% @OMA.S_mo_323540.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ h2 T
    exact pfaffian h2 T
  · intro K _ T
    refine ⟨reflected T, ?_, reflectedCurv T, reflectedRicciSq T, reflectedScalar T,
      reflectedEuler T, reflectedPont T⟩
    intro i j k l
    simp only [reflected, pairSign, sign, mul_assoc]
  · intro K _ h2 _ a b c d
    exact characterize h2 a b c d
  · intro K _ h2 _
    exact strictContainment h2
