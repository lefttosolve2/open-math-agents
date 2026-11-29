import OMAStatements.S_mo_338758
import Mathlib.LinearAlgebra.RootSystem.Chain
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.Tactic.Module
import Mathlib.Data.Real.Basic

/-!
# Reflection of the top of a root string (MathOverflow 338758)

For a reduced crystallographic root system over the reals and two roots that are neither equal
nor opposite, the reflection along the first root maps the top of the root string through the
second root to the bottom of that string.
-/

theorem OMA.solution : type_of% @OMA.S_mo_338758.main := by
  intro ι V W _ _ _ _ _ P _ _ _ i j hij hneg
  have hli : LinearIndependent ℝ ![P.root i, P.root j] :=
    RootPairing.IsReduced.linearIndependent P hij hneg
  have hcoeff : (P.chainBotCoeff i j : ℤ) - (P.chainTopCoeff i j : ℤ) = P.pairingIn ℤ j i :=
    P.chainBotCoeff_sub_chainTopCoeff hli
  have hpair : P.pairing j i = (P.chainBotCoeff i j : ℝ) - (P.chainTopCoeff i j : ℝ) := by
    rw [← P.algebraMap_pairingIn ℤ, ← hcoeff]
    simp
  rw [map_add, map_nsmul, P.reflection_apply_root, P.reflection_apply_self, hpair]
  module
