import OMAStatements.S_mo_458265

open CategoryTheory ProfiniteGrp ProfiniteGrp.ProfiniteCompletion
open OMA.S_mo_458265

theorem OMA.solution : type_of% @OMA.S_mo_458265.main := by
  intro G q g hg
  let j : InfiniteCyclic ⟶ GrpCat.of G := GrpCat.ofHom (zpowersHom G g)
  let s : CompletedCyclic ⟶ G := lift j
  have hs (x : InfiniteCyclic) : s (etaFn InfiniteCyclic x) = j x :=
    ConcreteCategory.congr_hom (lift_eta j) x
  have hgenerating (n : ℤ) :
      (Multiplicative.ofAdd (1 : ℤ)) ^ n = Multiplicative.ofAdd n := by
    change Multiplicative.ofAdd (n • (1 : ℤ)) = Multiplicative.ofAdd n
    simp
  have hsection (n : ℤ) :
      q (s (etaFn InfiniteCyclic (Multiplicative.ofAdd n))) =
        etaFn InfiniteCyclic (Multiplicative.ofAdd n) := by
    calc
      _ = q.hom (g ^ n) := congrArg q.hom (hs (Multiplicative.ofAdd n))
      _ = q.hom g ^ n := map_zpow q.hom g n
      _ = generator ^ n := congrArg (fun a : CompletedCyclic => a ^ n) hg
      _ = (eta InfiniteCyclic).hom (Multiplicative.ofAdd (1 : ℤ) ^ n) :=
        (map_zpow (eta InfiniteCyclic).hom (Multiplicative.ofAdd (1 : ℤ)) n).symm
      _ = _ := congrArg (eta InfiniteCyclic).hom (hgenerating n)
  refine ⟨s, ?_, ?_⟩
  · have heq : (fun x : CompletedCyclic => q (s x)) = id :=
      (denseRange (G := InfiniteCyclic)).equalizer
        (q.hom.continuous_toFun.comp s.hom.continuous_toFun) continuous_id (by
          funext x
          exact hsection (Multiplicative.toAdd (show Multiplicative ℤ from x)))
    ext x
    exact congrFun heq x
  · exact (hs (Multiplicative.ofAdd (1 : ℤ))).trans (zpow_one g)
