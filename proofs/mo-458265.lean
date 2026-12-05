import OMAStatements.S_mo_458265

open OMA.S_mo_458265 CategoryTheory ProfiniteGrp

theorem OMA.solution : type_of% @OMA.S_mo_458265.main := by
  intro G q g hg
  let f : InfiniteCyclic ⟶ GrpCat.of G := GrpCat.ofHom
    { toFun := fun z => g ^ z.toAdd
      map_one' := zpow_zero _
      map_mul' := fun x y => zpow_add _ _ _ }
  let s := ProfiniteCompletion.lift f
  have hs (x : Multiplicative ℤ) : s (ProfiniteCompletion.etaFn InfiniteCyclic x) = g ^ x.toAdd :=
    ConcreteCategory.congr_hom (ProfiniteCompletion.lift_eta f) x
  refine ⟨s, ?_, ?_⟩
  · apply ProfiniteCompletion.lift_unique
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    change q (s (ProfiniteCompletion.etaFn InfiniteCyclic x)) = ProfiniteCompletion.etaFn InfiniteCyclic x
    rw [hs]
    let n : ℤ := Multiplicative.toAdd (show Multiplicative ℤ from x)
    have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ n = x := by
      rw [← Int.ofAdd_mul, one_mul]
      rfl
    calc
      q (g ^ n) = (q g) ^ n := map_zpow q.hom _ _
      _ = generator ^ n := by rw [hg]
      _ = ProfiniteCompletion.etaFn InfiniteCyclic ((Multiplicative.ofAdd (1 : ℤ)) ^ n) :=
        (map_zpow (ProfiniteCompletion.eta InfiniteCyclic).hom _ _).symm
      _ = _ := congrArg (ProfiniteCompletion.etaFn InfiniteCyclic) hpow
  · have hh := hs (Multiplicative.ofAdd (1 : ℤ))
    change s generator = g ^ (1 : ℤ) at hh
    exact hh.trans (zpow_one g)
