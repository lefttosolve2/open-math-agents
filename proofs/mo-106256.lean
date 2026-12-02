import OMAStatements.S_mo_106256
import Mathlib

open Matrix Set OMA.S_mo_106256

theorem OMA.solution : type_of% @OMA.S_mo_106256.main := by
  let x : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
  let h : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  have hdet {A B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B ∈ orbit A) : B.det = A.det := by
    obtain ⟨g, rfl⟩ := hB
    rw [det_mul, det_mul, g.det_coe, (g⁻¹).det_coe, one_mul, mul_one]
  have hx : x.det = 0 := by simp [x, det_fin_two_of]
  have hh : h.det = -1 := by norm_num [h, det_fin_two_of]
  change closure (orbit x) ≠ sl2 ∧ orbit h ≠ {N | ∃ c : ℂ, N = c • h}
  constructor
  · intro he
    have hc : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M.det) := by
      simp only [det_fin_two]
      fun_prop
    have hsub : closure (orbit x) ⊆ {A | A.det = 0} :=
      closure_minimal (fun _ hB ↦ (hdet hB).trans hx) (isClosed_eq hc continuous_const)
    have ht : h ∈ sl2 := by simp [sl2, h, trace_fin_two_of]
    have hzero : h.det = 0 := hsub (he.symm ▸ ht)
    norm_num [hh] at hzero
  · intro he
    have hline : (0 : Matrix (Fin 2) (Fin 2) ℂ) ∈ {N | ∃ c : ℂ, N = c • h} :=
      ⟨0, by simp⟩
    have hz := hdet (he.symm ▸ hline)
    norm_num [hh] at hz
