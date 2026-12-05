import OMAStatements.S_mo_86876
import Mathlib

open MeasureTheory

namespace OMA.Aux86876

-- Twice the signed area of the triangle a b c.
def det3 (a b c : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

lemma mem_hull_of_bary (a b c p : EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (hD : det3 a b c ≠ 0)
    (h1 : |det3 p b c| ≤ |det3 a b c|) (h2 : |det3 a p c| ≤ |det3 a b c|)
    (h3 : |det3 a b p| ≤ |det3 a b c|)
    (ha : b + c - a ∈ S) (hb : a + c - b ∈ S) (hc : a + b - c ∈ S) :
    p ∈ convexHull ℝ S := by
  have key : ∀ x : ℝ, |x| ≤ |det3 a b c| → 0 ≤ (1 - x / det3 a b c) / 2 := by
    intro x hx
    have h : |x / det3 a b c| ≤ 1 := by
      rw [abs_div]; exact div_le_one_of_le₀ hx (abs_nonneg _)
    have := (abs_le.mp h).2
    linarith
  have hmem := (convex_convexHull ℝ S).sum_mem (t := Finset.univ)
    (w := ![(1 - det3 p b c / det3 a b c) / 2, (1 - det3 a p c / det3 a b c) / 2,
      (1 - det3 a b p / det3 a b c) / 2])
    (z := ![b + c - a, a + c - b, a + b - c])
    (by
      intro i _
      fin_cases i
      · exact key _ h1
      · exact key _ h2
      · exact key _ h3)
    (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      unfold det3 at hD ⊢
      field_simp
      ring)
    (by
      intro i _
      fin_cases i
      · exact subset_convexHull ℝ S ha
      · exact subset_convexHull ℝ S hb
      · exact subset_convexHull ℝ S hc)
  convert hmem using 1
  ext i
  fin_cases i
  · simp [Fin.sum_univ_three]
    unfold det3 at hD ⊢
    field_simp
    ring
  · simp [Fin.sum_univ_three]
    unfold det3 at hD ⊢
    field_simp
    ring

lemma det_ne_zero {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 2))
    (hv : OMA.S_mo_86876.IsConvexPolygon v) (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    det3 (v i) (v j) (v k) ≠ 0 := by
  intro h0
  have hne : v j ≠ v i := fun h => hij (hv.1 h).symm
  have hN : (v j 0 - v i 0) ^ 2 + (v j 1 - v i 1) ^ 2 ≠ 0 := by
    intro h
    apply hne
    have h1 : (v j 0 - v i 0) ^ 2 = 0 := by
      linarith [sq_nonneg (v j 0 - v i 0), sq_nonneg (v j 1 - v i 1)]
    have h2 : (v j 1 - v i 1) ^ 2 = 0 := by
      linarith [sq_nonneg (v j 0 - v i 0), sq_nonneg (v j 1 - v i 1)]
    ext m
    fin_cases m
    · exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1)
    · exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h2)
  have hcol : Collinear ℝ ({v i, v j, v k} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [collinear_iff_of_mem (p₀ := v i) (by simp)]
    refine ⟨v j - v i, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨((v k 0 - v i 0) * (v j 0 - v i 0) + (v k 1 - v i 1) * (v j 1 - v i 1)) /
        ((v j 0 - v i 0) ^ 2 + (v j 1 - v i 1) ^ 2), ?_⟩
      unfold det3 at h0
      ext m
      fin_cases m
      · simp
        field_simp
        linear_combination (-(v j 1 - v i 1)) * h0
      · simp
        field_simp
        linear_combination (v j 0 - v i 0) * h0
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · apply hv.2 j
    have hs : v j ∈ segment ℝ (v i) (v k) := by
      rw [← affineSegment_eq_segment]; exact h
    exact segment_subset_convexHull (Set.mem_image_of_mem v (show i ∈ {m | m ≠ j} from hij))
      (Set.mem_image_of_mem v (show k ∈ {m | m ≠ j} from Ne.symm hjk)) hs
  · apply hv.2 k
    have hs : v k ∈ segment ℝ (v j) (v i) := by
      rw [← affineSegment_eq_segment]; exact h
    exact segment_subset_convexHull (Set.mem_image_of_mem v (show j ∈ {m | m ≠ k} from hjk))
      (Set.mem_image_of_mem v (show i ∈ {m | m ≠ k} from hik)) hs
  · apply hv.2 i
    have hs : v i ∈ segment ℝ (v k) (v j) := by
      rw [← affineSegment_eq_segment]; exact h
    exact segment_subset_convexHull (Set.mem_image_of_mem v (show k ∈ {m | m ≠ i} from Ne.symm hik))
      (Set.mem_image_of_mem v (show j ∈ {m | m ≠ i} from Ne.symm hij)) hs

lemma homothety_eq (a b c x : EuclideanSpace ℝ (Fin 2)) :
    AffineMap.homothety ((1 / 3 : ℝ) • (a + b + c)) (-2 : ℝ) x = a + b + c - (2 : ℝ) • x := by
  simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  module

end OMA.Aux86876

open OMA.Aux86876

theorem OMA.solution : type_of% @OMA.S_mo_86876.main := by
  intro n hn v hv
  obtain ⟨⟨i, j, k⟩, -, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin n × Fin n × Fin n))
    (fun t => |det3 (v t.1) (v t.2.1) (v t.2.2)|)
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  simp only at hmax
  have hD : det3 (v i) (v j) (v k) ≠ 0 := by
    intro h0
    have h := hmax (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩) (Finset.mem_univ _)
    simp only [h0, abs_zero] at h
    exact det_ne_zero v hv ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (abs_nonpos_iff.mp h)
  let w : Fin (n - 1) → EuclideanSpace ℝ (Fin 2) :=
    fun m => if m.val = 0 then v i else if m.val = 1 then v j else v k
  refine ⟨fun m => v i + v j + v k - (2 : ℝ) • w m, w, ?_, ?_, ?_⟩
  · apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨m, rfl⟩
    apply mem_hull_of_bary (v i) (v j) (v k) (v m) _ hD (hmax (m, j, k) (Finset.mem_univ _))
      (hmax (i, m, k) (Finset.mem_univ _)) (hmax (i, j, m) (Finset.mem_univ _))
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [w]
      simp
      module
    · refine ⟨⟨1, by omega⟩, ?_⟩
      simp only [w]
      simp
      module
    · refine ⟨⟨2, by omega⟩, ?_⟩
      simp only [w]
      simp
      module
  · rintro _ ⟨m, rfl⟩
    apply subset_convexHull
    simp only [w]
    split_ifs <;> exact Set.mem_range_self _
  · have hr : Set.range (fun m => v i + v j + v k - (2 : ℝ) • w m) =
        (AffineMap.homothety ((1 / 3 : ℝ) • (v i + v j + v k)) (-2 : ℝ)) '' Set.range w := by
      rw [← Set.range_comp]
      congr 1
      funext m
      exact (homothety_eq _ _ _ _).symm
    rw [hr, ← AffineMap.image_convexHull]
    unfold OMA.S_mo_86876.area
    rw [Measure.addHaar_image_homothety, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    simp
    norm_num
