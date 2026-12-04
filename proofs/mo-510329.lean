import OMAStatements.S_mo_510329
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_510329.main := by
  intro A _ C _ _ F K
  rw [← colimit.isColimit_desc, ← IsColimit.nonempty_isColimit_iff_isIso_desc,
    ← preservesColimit_iff_isColimit_mapCocone (Presheaf.isColimitTautologicalCocone K)]
