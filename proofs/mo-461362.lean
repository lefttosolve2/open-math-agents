import OMAStatements.S_mo_461362

namespace OMA.X_mo_461362
open OMA.S_mo_461362

theorem hom {K : Type*} [CommRing K] (c : Fin 10 → K) (s x y z : K) :
    cubic c (s * x) (s * y) (s * z) = s ^ 3 * cubic c x y z := by
  unfold cubic; ring

end OMA.X_mo_461362

open OMA.X_mo_461362 OMA.S_mo_461362 in
theorem OMA.solution : type_of% @OMA.S_mo_461362.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ c u v w
    simp only
    rw [hom]; ring
  · intro K _ c u v t
    simp only [chart]
    have := hom c (t ^ 2 * cubic c u v 1) u v 1
    rw [mul_one] at this
    rw [this]; ring
  · intro K _ c x y z w hz hw he
    have hh : cubic c (x / z) (y / z) 1 = w ^ 2 / z ^ 3 := by
      have := hom c (1 / z) x y z
      rw [show 1 / z * x = x / z by ring, show 1 / z * y = y / z by ring,
        show 1 / z * z = 1 by field_simp] at this
      rw [this, ← he]; field_simp
    simp only [chart, hh, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  · intro K _ c u v t ht hh
    simp only [chart, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
