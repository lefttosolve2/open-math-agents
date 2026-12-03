import OMAStatements.S_mo_254397
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

namespace D8HomologyTransport
open CategoryTheory
universe u

/-- Any chain map preserves equality of homology classes, including integral multiplicities. -/
theorem homology_congr {K L : ChainComplex (ModuleCat.{u} ℤ) ℕ}
    (q : K ⟶ L) (n : ℕ) (x y : K.cycles n)
    (h : K.homologyπ n x = K.homologyπ n y) :
    L.homologyπ n (HomologicalComplex.cyclesMap q n x) =
      L.homologyπ n (HomologicalComplex.cyclesMap q n y) := by
  have hn := HomologicalComplex.homologyπ_naturality q n
  have hx := congrArg (fun f : K.cycles n ⟶ L.homology n => f x) hn
  have hy := congrArg (fun f : K.cycles n ⟶ L.homology n => f y) hn
  calc
    _ = HomologicalComplex.homologyMap q n (K.homologyπ n x) := hx.symm
    _ = HomologicalComplex.homologyMap q n (K.homologyπ n y) := congrArg _ h
    _ = _ := hy

end D8HomologyTransport

/-- Homologous integral cycles remain homologous under the orbit projection. -/
theorem OMA.solution : type_of% @OMA.S_mo_254397.main := by
  intro d G M _ _ _ _ _ _ _ _ _ n c₁ c₂ h
  exact D8HomologyTransport.homology_congr
    (OMA.S_mo_254397.integerChains.map (OMA.S_mo_254397.orbitProjection G M)) n c₁ c₂ h
