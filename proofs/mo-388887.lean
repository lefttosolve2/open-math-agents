import OMAStatements.S_mo_388887
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_388887.main := by
  have key : ∀ f : OMA.S_mo_388887.F →+ OMA.S_mo_388887.F, OMA.S_mo_388887.Realized f → f = 0 := by
    rintro f ⟨B, _, i, q, hi, hq, hker, h⟩
    ext x
    obtain ⟨b, rfl⟩ := hq x
    have two : ∀ c : OMA.S_mo_388887.F, 2 • c = 0 := by decide
    have h2 : (2 • b) ∈ q.ker := by
      rw [AddMonoidHom.mem_ker, map_nsmul, two]
    rw [hker] at h2
    obtain ⟨c, hc⟩ := h2
    have h4 : 4 • b = 0 := by
      have e : (4:ℕ) • b = 2 • (2 • b) := by rw [← mul_nsmul]
      rw [e, ← hc, ← map_nsmul, two, map_zero]
    have hb := h b
    rw [h4, ← map_zero i] at hb
    simpa using hi hb
  refine ⟨key, fun h => ?_⟩
  have := DFunLike.congr_fun (key _ h) 1
  simp at this
