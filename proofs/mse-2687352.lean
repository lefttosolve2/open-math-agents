import OMAStatements.S_mse_2687352
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2687352.main := by
  intro G _ H hH
  constructor
  intro n hn g
  have hinj : Function.Injective (MulAut.conj g).toMonoidHom := (MulAut.conj g).injective
  have hK := hH (H.map (MulAut.conj g).toMonoidHom) (Subgroup.card_map_of_injective hinj)
  have hm : (MulAut.conj g).toMonoidHom n ∈ H.map (MulAut.conj g).toMonoidHom := Subgroup.mem_map_of_mem _ hn
  rw [hK] at hm
  simpa using hm
