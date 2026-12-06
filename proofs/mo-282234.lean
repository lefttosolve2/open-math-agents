import OMAStatements.S_mo_282234
import Mathlib
open OMA.S_mo_282234
open scoped RealInnerProductSpace
private theorem geom {v : Fin 3 → Pt} (i : Fin 3) {p : Pt} (hp : p ∈ Floor v) : ∃ w : Fin 3 → ℝ, (∀ j, 0 ≤ w j) ∧ p - v i = ∑ j, w j • (v j - v i) := by
  obtain ⟨w, hw, hs, rfl⟩ := hp
  exact ⟨w,hw,by simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul]⟩
private theorem stuck {v : Fin 3 → Pt} (h : Acute v) (i : Fin 3) {d q : Pt} (hd : d ∈ Floor v) (hq : q ∈ Floor v) : ⟪v i - d, q - v i⟫ ≤ 0 := by
  obtain ⟨w, hw, ew⟩ := geom i hd
  obtain ⟨u, hu, eu⟩ := geom i hq
  rw [← neg_sub d (v i), inner_neg_left, neg_nonpos, ew, eu, sum_inner]
  apply Finset.sum_nonneg
  intro j _
  rw [real_inner_smul_left, inner_sum]
  apply mul_nonneg (hw j)
  apply Finset.sum_nonneg
  intro k _
  rw [real_inner_smul_right]
  apply mul_nonneg (hu k)
  by_cases ij : i = j
  · simp [ij]
  by_cases ik : i = k
  · simp [ik]
  by_cases jk : j = k
  · simp [jk, real_inner_self_nonneg]
  exact (h.2 i j k ij ik jk).le
private theorem frozen {v : Fin 3 → Pt} (h : Acute v) {i : Fin 3} {d q : Pt} (hd : d ∈ Floor v) (hb : Bark v d (v i) q) : q = v i := by
  induction hb with
  | refl => rfl
  | tail _ hh ih =>
    subst_vars
    exact False.elim ((not_lt_of_ge (stuck h i hd hh.1)) hh.2)
theorem OMA.solution : type_of% @OMA.S_mo_282234.main := by
  intro v h g x ds
  have pick : ∃ i : Fin 3, i ≠ x ∧ i ≠ g := by fin_cases x <;> fin_cases g <;> decide
  obtain ⟨i, ix, ig⟩ := pick
  refine ⟨v i, ⟨fun j => if j = i then 1 else 0, by intro; positivity, by simp, by simp⟩, fun e => ix (h.1.injective e), ?_⟩
  have noexit (ls : List Pt) : ¬ CanExit v g ls (v i) := by
    induction ls with
    | nil => exact fun e => ig (h.1.injective e)
    | cons d ls ih =>
      rintro (eg | ⟨hd,_,q,hb,he⟩)
      · exact ig (h.1.injective eg)
      · have eq := frozen h hd hb
        exact ih (eq ▸ he)
  exact noexit _
