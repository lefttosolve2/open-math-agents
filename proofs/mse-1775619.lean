import OMAStatements.S_mse_1775619
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1775619.main := by
  intro A _ R hR
  let s : Setoid A := ⟨R, hR⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient s)
  refine ⟨fun a => (e (Quotient.mk s a) : ℕ), fun a b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hq : Quotient.mk s a = Quotient.mk s b := Quotient.sound h
    show (e (Quotient.mk s a) : ℕ) = (e (Quotient.mk s b) : ℕ)
    rw [hq]
  · have h1 : e (Quotient.mk s a) = e (Quotient.mk s b) := Fin.ext h
    exact Quotient.exact (e.injective h1)
