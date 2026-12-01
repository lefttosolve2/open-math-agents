import OMAStatements.S_mo_45578
import Mathlib

/-!
Yes. A monomorphism is universally injective, hence (being proper, so of finite type) locally
quasi-finite; proper and locally quasi-finite is finite (Zariski's main theorem), and a finite
monomorphism is a closed immersion. Mathlib packages this as
`AlgebraicGeometry.IsClosedImmersion.iff_isProper_and_mono`.
-/

open OMA.S_mo_45578
open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_45578.main := by
  intro X Y f _ _
  exact (IsClosedImmersion.iff_isProper_and_mono f).2 ⟨inferInstance, inferInstance⟩
