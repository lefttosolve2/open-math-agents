import OMAStatements.S_mo_269021

open OMA.S_mo_269021

namespace OMA.P_mo_269021

end OMA.P_mo_269021

theorem OMA.solution : type_of% @OMA.S_mo_269021.main := by
  refine ⟨fun x y => ?_, fun k hk => ?_⟩
  · simp only [rot]
    ring
  · have hk' : (0:ℝ) < k := by exact_mod_cast hk
    refine ⟨?_, by ring, ?_⟩
    · simp only [rot]
      ext <;> simp <;> ring
    · intro h
      have := (Prod.mk.inj h).2
      linarith
