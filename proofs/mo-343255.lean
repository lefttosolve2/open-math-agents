import OMAStatements.S_mo_343255
import Mathlib

namespace OMA.S_mo_343255

private def med3 (x : Fin 3 → ℝ) : ℝ :=
  max (min (x 0) (x 1)) (max (min (x 1) (x 2)) (min (x 2) (x 0)))

private def exc (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  max (x i - med3 x) 0

private noncomputable def gFun (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  exc x i + (1 - (exc x 0 + exc x 1 + exc x 2)) / 3

private lemma med3_nonneg {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ med3 x := by
  unfold med3
  exact le_trans (le_min (hx 0) (hx 1)) (le_max_left _ _)

private lemma exc_le {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) (i : Fin 3) : exc x i ≤ x i := by
  unfold exc
  exact max_le (sub_le_self _ (med3_nonneg hx)) (hx i)

private lemma exc_nonneg (x : Fin 3 → ℝ) (i : Fin 3) : 0 ≤ exc x i :=
  le_max_right _ _

private lemma gFun_mem (x : stdSimplex ℝ (Fin 3)) : gFun x.1 ∈ stdSimplex ℝ (Fin 3) := by
  have hx0 : ∀ i, 0 ≤ x.1 i := x.2.1
  have hxsum : x.1 0 + x.1 1 + x.1 2 = 1 := by
    have h := x.2.2
    simpa [Fin.sum_univ_three] using h
  have hsum_le : exc x.1 0 + exc x.1 1 + exc x.1 2 ≤ 1 := by
    have h0 := exc_le hx0 0
    have h1 := exc_le hx0 1
    have h2 := exc_le hx0 2
    linarith
  refine ⟨fun i => ?_, ?_⟩
  · unfold gFun
    have hi := exc_nonneg x.1 i
    linarith
  · rw [Fin.sum_univ_three]
    unfold gFun
    ring

private noncomputable def gMap (x : stdSimplex ℝ (Fin 3)) : stdSimplex ℝ (Fin 3) :=
  ⟨gFun x.1, gFun_mem x⟩

private lemma med3_swap (x : Fin 3 → ℝ) (i j : Fin 3) :
    med3 (x ∘ Equiv.swap i j) = med3 x := by
  have h01 : ∀ a b c : ℝ,
      max (min b a) (max (min a c) (min c b)) = max (min a b) (max (min b c) (min c a)) := by
    intro a b c
    rw [min_comm b a, min_comm a c, min_comm c b, max_comm (min c a) (min b c)]
  have h12 : ∀ a b c : ℝ,
      max (min a c) (max (min c b) (min b a)) = max (min a b) (max (min b c) (min c a)) := by
    intro a b c
    rw [min_comm a c, min_comm c b, min_comm b a,
      max_comm (min b c) (min a b), max_left_comm (min c a) (min a b),
      max_comm (min c a) (min b c)]
  have h02 : ∀ a b c : ℝ,
      max (min c b) (max (min b a) (min a c)) = max (min a b) (max (min b c) (min c a)) := by
    intro a b c
    rw [min_comm c b, min_comm b a, min_comm a c, max_left_comm (min b c) (min a b)]
  fin_cases i <;> fin_cases j <;>
    simp only [med3, Function.comp_apply, Equiv.swap_apply_def, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ite_true, ite_false]
  · exact h01 (x 0) (x 1) (x 2)
  · exact h02 (x 0) (x 1) (x 2)
  · exact h01 (x 0) (x 1) (x 2)
  · exact h12 (x 0) (x 1) (x 2)
  · exact h02 (x 0) (x 1) (x 2)
  · exact h12 (x 0) (x 1) (x 2)

private lemma gMap_continuous : Continuous gMap := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => ?_
  have hcoord : ∀ k : Fin 3, Continuous (fun x : stdSimplex ℝ (Fin 3) => x.1 k) := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  have hmed : Continuous (fun x : stdSimplex ℝ (Fin 3) => med3 x.1) := by
    unfold med3
    exact ((hcoord 0).min (hcoord 1)).max (((hcoord 1).min (hcoord 2)).max ((hcoord 2).min (hcoord 0)))
  have hexc : ∀ k : Fin 3, Continuous (fun x : stdSimplex ℝ (Fin 3) => exc x.1 k) := fun k =>
    ((hcoord k).sub hmed).max continuous_const
  unfold gFun
  exact (hexc i).add ((continuous_const.sub (((hexc 0).add (hexc 1)).add (hexc 2))).div_const 3)

private lemma gMap_fixes_vertex (i : Fin 3) (x : stdSimplex ℝ (Fin 3))
    (hx : x.1 = Pi.single i 1) : gMap x = x := by
  apply Subtype.ext
  ext k
  change gFun x.1 k = x.1 k
  rw [hx]
  fin_cases i <;> fin_cases k <;> simp [gFun, exc, med3]

private lemma gMap_swap (i j : Fin 3) (x y : stdSimplex ℝ (Fin 3))
    (hy : y.1 = x.1 ∘ Equiv.swap i j) :
    (gMap y).1 = (gMap x).1 ∘ Equiv.swap i j := by
  have hexc_eq : ∀ k : Fin 3, exc y.1 k = exc x.1 (Equiv.swap i j k) := by
    intro k
    rw [hy]
    unfold exc
    rw [med3_swap]
    rfl
  have hsum_eq : exc y.1 0 + exc y.1 1 + exc y.1 2 = exc x.1 0 + exc x.1 1 + exc x.1 2 := by
    have h1 : (∑ k : Fin 3, exc y.1 k) = ∑ k : Fin 3, exc x.1 (Equiv.swap i j k) :=
      Finset.sum_congr rfl fun k _ => hexc_eq k
    have h2 : (∑ k : Fin 3, exc x.1 (Equiv.swap i j k)) = ∑ k : Fin 3, exc x.1 k :=
      Equiv.sum_comp (Equiv.swap i j) (exc x.1)
    have h3 := h1.trans h2
    simpa [Fin.sum_univ_three] using h3
  ext k
  change gFun y.1 k = gFun x.1 (Equiv.swap i j k)
  unfold gFun
  rw [hexc_eq k, hsum_eq]

private lemma gMap_not_surjective : ¬ Function.Surjective gMap := by
  intro hsurj
  let pFun : Fin 3 → ℝ := fun i => if i = 2 then 0 else 1 / 2
  have hp : pFun ∈ stdSimplex ℝ (Fin 3) := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [pFun]
    · rw [Fin.sum_univ_three]; simp [pFun]; norm_num
  obtain ⟨x, hx⟩ := hsurj ⟨pFun, hp⟩
  have hx0 : gFun x.1 0 = 1 / 2 := by
    have := congrArg (fun z : stdSimplex ℝ (Fin 3) => z.1 0) hx
    simpa [gMap, pFun] using this
  have hx1 : gFun x.1 1 = 1 / 2 := by
    have := congrArg (fun z : stdSimplex ℝ (Fin 3) => z.1 1) hx
    simpa [gMap, pFun] using this
  have hx2 : gFun x.1 2 = 0 := by
    have := congrArg (fun z : stdSimplex ℝ (Fin 3) => z.1 2) hx
    simpa [gMap, pFun] using this
  have hsum_le : exc x.1 0 + exc x.1 1 + exc x.1 2 ≤ 1 := by
    have h0 := exc_le x.2.1 0
    have h1 := exc_le x.2.1 1
    have h2 := exc_le x.2.1 2
    have hsum : x.1 0 + x.1 1 + x.1 2 = 1 := by simpa [Fin.sum_univ_three] using x.2.2
    linarith
  have hc_nonneg : 0 ≤ (1 - (exc x.1 0 + exc x.1 1 + exc x.1 2)) / 3 := by linarith
  have hc_zero : (1 - (exc x.1 0 + exc x.1 1 + exc x.1 2)) / 3 = 0 := by
    have he2 := exc_nonneg x.1 2
    unfold gFun at hx2
    linarith
  have he0_pos : 0 < exc x.1 0 := by
    unfold gFun at hx0
    linarith
  have he1_pos : 0 < exc x.1 1 := by
    unfold gFun at hx1
    linarith
  have hlt0 : med3 x.1 < x.1 0 := by
    unfold exc at he0_pos
    rcases lt_max_iff.mp he0_pos with h | h
    · linarith
    · exact absurd h (lt_irrefl 0)
  have hlt1 : med3 x.1 < x.1 1 := by
    unfold exc at he1_pos
    rcases lt_max_iff.mp he1_pos with h | h
    · linarith
    · exact absurd h (lt_irrefl 0)
  have hmin : min (x.1 0) (x.1 1) ≤ med3 x.1 := le_max_left _ _
  have hlt_min : med3 x.1 < min (x.1 0) (x.1 1) := lt_min hlt0 hlt1
  exact lt_irrefl _ (lt_of_lt_of_le hlt_min hmin)

end OMA.S_mo_343255

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343255.main) := by
  intro h
  exact h 3 ⟨OMA.S_mo_343255.gMap, OMA.S_mo_343255.gMap_continuous,
    OMA.S_mo_343255.gMap_fixes_vertex, OMA.S_mo_343255.gMap_not_surjective,
    fun i j x y _ hy => OMA.S_mo_343255.gMap_swap i j x y hy⟩
