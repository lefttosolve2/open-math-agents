import OMAStatements.S_mo_461362
import Mathlib

/-!
Proof of mo-461362: the cubic is homogeneous of degree 3, so `cubic (h u) (h v) (h w) = h³ · h`;
the chart identities follow by clearing denominators, using `cubic (x/z) (y/z) 1 = w² / z³`.
-/

open OMA.S_mo_461362 in
theorem OMA.solution : type_of% @OMA.S_mo_461362.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ c u v w
    simp only [cubic]
    ring
  · intro K _ c u v t
    simp only [chart, cubic]
    ring
  · intro K _ c x y z w hz hw hcub
    have hh : cubic c (x / z) (y / z) 1 = w ^ 2 / z ^ 3 := by
      rw [hcub]
      unfold cubic
      field_simp
    simp only [chart, hh]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> field_simp
  · intro K _ c u v t ht hh
    simp only [chart]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> field_simp
