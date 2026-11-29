import OMAStatements.S_mo_344229
import Mathlib

-- Problem mo-344229: d is not even a metric on the vectors (1, 0), (1, 1), (1, 2):
-- d((1,0),(1,1)) = 2/3, d((1,1),(1,2)) = 8/35 and d((1,0),(1,2)) = 14/15 > 2/3 + 8/35, while
-- Euclidean distances satisfy the triangle inequality.
-- Upstream: statements/mo-344229.lean (declaration OMA.S_mo_344229.main)

namespace OMA.P_mo_344229

open OMA.S_mo_344229

/-- The vectors `(1, 0), (1, 1), (1, 2)`. -/
def V : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![1, 1], ![1, 2]]

theorem d01 : d (V 0) (V 1) = 2 / 3 := by
  simp [d, ip, V, Fin.sum_univ_two]; norm_num

theorem d12 : d (V 1) (V 2) = 8 / 35 := by
  simp [d, ip, V, Fin.sum_univ_two]; norm_num

theorem d02 : d (V 0) (V 2) = 14 / 15 := by
  simp [d, ip, V, Fin.sum_univ_two]; norm_num

theorem V_ne (i : Fin 3) : V i ≠ 0 := by
  intro h
  have := congrFun h 0
  fin_cases i <;> simp [V] at this

theorem V_nonneg (i : Fin 3) (k : Fin 2) : 0 ≤ V i k := by
  fin_cases i <;> fin_cases k <;> simp [V]

theorem V_li (i j : Fin 3) (hij : i ≠ j) : LinearIndependent ℝ ![V i, V j] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrFun hst 0
  have h1 := congrFun hst 1
  fin_cases i <;> fin_cases j <;> simp_all [V] <;> constructor <;> linarith

end OMA.P_mo_344229

open OMA.S_mo_344229 OMA.P_mo_344229 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344229.main) := by
  intro h
  obtain ⟨N, φ, hφ⟩ := h 2 3 V V_ne V_nonneg V_li
  have htri := norm_sub_le_norm_sub_add_norm_sub (φ 0) (φ 1) (φ 2)
  rw [hφ, hφ, hφ, d01, d12, d02] at htri
  norm_num at htri
