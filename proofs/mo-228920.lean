import OMAStatements.S_mo_228920
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228920.main := by
  intro n hn hs
  let t : Matrix.GeneralLinearGroup (Fin n) ℂ :=
    Units.map (Matrix.scalar (Fin n) : ℂ →+* Matrix (Fin n) (Fin n) ℂ).toMonoidHom (Units.mk0 (2:ℂ) two_ne_zero)
  obtain ⟨g, hg⟩ := hs t
  have mm : Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) g) = g := by
    ext i j; simp
  have key : Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (OMA.S_mo_228920.langMap n g) * OMA.S_mo_228920.langMap n g = 1 := by
    unfold OMA.S_mo_228920.langMap
    rw [map_mul, map_inv, mm]; group
  rw [hg] at key
  have := congrArg (fun u : Matrix.GeneralLinearGroup (Fin n) ℂ => (u : Matrix (Fin n) (Fin n) ℂ) ⟨0, hn⟩ ⟨0, hn⟩) key
  simp [t] at this
  rw [map_ofNat] at this
  norm_num at this
