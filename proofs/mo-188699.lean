import OMAStatements.S_mo_188699
namespace OMA.W_mo_188699

theorem perm_noncomm : (Equiv.swap (0 : Fin 3) 1) * (Equiv.swap 1 2) ≠
    (Equiv.swap (1 : Fin 3) 2) * (Equiv.swap 0 1) := by decide

end OMA.W_mo_188699

theorem OMA.solution : type_of% @OMA.S_mo_188699.main := by
  intro G _ f hf
  obtain ⟨a, ha⟩ := hf (Equiv.swap (0 : Fin 3) 1)
  obtain ⟨b, hb⟩ := hf (Equiv.swap (1 : Fin 3) 2)
  apply OMA.W_mo_188699.perm_noncomm
  rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm]

