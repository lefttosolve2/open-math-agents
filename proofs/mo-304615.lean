import OMAStatements.S_mo_304615

open OMA.S_mo_304615

namespace OMA.P_mo_304615

lemma lift_adj {MY MX : FlatModelCat} (a : RingedFlatAdjunction MY MX)
    {A B : MY.Obj} {E F : MX.Obj} (i : MY.Hom A B) (p : MX.Hom E F) :
    HasLLP MY i (a.pushMap p) ↔ HasLLP MX (a.pullMap i) p := by
  constructor
  · intro hl u v hs
    have hsq : MY.comp (a.pushMap p) ((a.adj A E) u) =
        MY.comp ((a.adj B F) v) i := by
      rw [← a.adj_nat_right, ← a.adj_nat_left, hs]
    obtain ⟨h, h1, h2⟩ := hl ((a.adj A E) u) ((a.adj B F) v) hsq
    let h' := (a.adj B E).symm h
    have hh : (a.adj B E) h' = h := (a.adj B E).apply_symm_apply h
    refine ⟨h', (a.adj A E).injective ?_, (a.adj B F).injective ?_⟩
    · rw [a.adj_nat_left, hh, h1]
    · rw [a.adj_nat_right, hh, h2]
  · intro hl u v hs
    let u' := (a.adj A E).symm u
    let v' := (a.adj B F).symm v
    have hu : (a.adj A E) u' = u := (a.adj A E).apply_symm_apply u
    have hv : (a.adj B F) v' = v := (a.adj B F).apply_symm_apply v
    have hsq : MX.comp p u' = MX.comp v' (a.pullMap i) := by
      apply (a.adj A F).injective
      rw [a.adj_nat_right, a.adj_nat_left, hu, hv, hs]
    obtain ⟨h, h1, h2⟩ := hl u' v' hsq
    refine ⟨(a.adj B E) h, ?_, ?_⟩
    · rw [← a.adj_nat_left, h1, hu]
    · rw [← a.adj_nat_right, h2, hv]

lemma fib_pres {MY MX : FlatModelCat} (a : RingedFlatAdjunction MY MX)
    {E F : MX.Obj} (p : MX.Hom E F) (hp : MX.IsFib p) :
    MY.IsFib (a.pushMap p) := by
  apply (MY.fib_iff_rlp_trivCofib _).2
  intro A B i hi
  apply (lift_adj a i p).2
  exact (MX.fib_iff_rlp_trivCofib p).1 hp (a.pullMap i) (a.pull_preserves_trivCofib i hi)

lemma cofib_iff {MY MX : FlatModelCat} (a : RingedFlatAdjunction MY MX) :
    (∀ {A B} (i : MY.Hom A B), MY.IsCofib i → MX.IsCofib (a.pullMap i)) ↔
    (∀ {E F} (p : MX.Hom E F), MX.IsTrivFib p → MY.IsTrivFib (a.pushMap p)) := by
  constructor
  · intro h E F p hp
    apply (MY.trivFib_iff_rlp_cofib _).2
    intro A B i hi
    exact (lift_adj a i p).2 ((MX.trivFib_iff_rlp_cofib p).1 hp _ (h i hi))
  · intro h A B i hi
    apply (MX.cofib_iff_llp_trivFib _).2
    intro E F p hp
    exact (lift_adj a i p).1 ((MY.cofib_iff_llp_trivFib i).1 hi _ (h p hp))

lemma zero_one_cofib : F2ModelStruct.IsCofib (F2Hom.zero f2Zero f2One) := by
  change F2IsCofib _
  intro E F p hp u v _
  obtain ⟨x, hx⟩ := hp (v.toFun true)
  refine ⟨f2FromOne x, ?_, ?_⟩
  · cases u with
    | mk uf u0 _ =>
      simp only [F2Hom.comp, F2Hom.zero, f2FromOne, F2Hom.mk.injEq]
      funext a
      cases a
      exact u0.symm
  · cases v with
    | mk vf v0 _ =>
      simp only [F2Hom.comp, f2FromOne, F2Hom.mk.injEq]
      funext b
      cases b with
      | false => exact p.map_zero.trans v0.symm
      | true => exact hx

lemma epi_good : SpanSheafModel.IsTrivFib epiP1ToI1 := by
  change SpanIsEpi _
  refine ⟨?_, ?_, ?_⟩
  · intro y
    exact ⟨y, rfl⟩
  · intro y
    cases y
    exact ⟨false, rfl⟩
  · intro y
    exact ⟨y, rfl⟩

def badSection : (globalSections injSheaf1).Carrier := ⟨(true, ()), rfl⟩

lemma epi_bad : ¬ F2ModelStruct.IsTrivFib (spanSheafAdj.pushMap epiP1ToI1) := by
  change ¬ F2IsEpi (globalSectionsMap epiP1ToI1)
  intro h
  obtain ⟨x, hx⟩ := h badSection
  have he := congrArg (fun z : (globalSections injSheaf1).Carrier => z.val.1) hx
  change x.val.1 = true at he
  have hzero := x.property
  change x.val.1 = false at hzero
  rw [hzero] at he
  cases he

lemma pull_bad : ¬ SpanSheafModel.IsCofib (spanSheafAdj.pullMap (F2Hom.zero f2Zero f2One)) := by
  intro h
  have hl := (lift_adj spanSheafAdj (F2Hom.zero f2Zero f2One) epiP1ToI1).2
    ((SpanSheafModel.cofib_iff_llp_trivFib _).1 h _ epi_good)
  let p := globalSectionsMap epiP1ToI1
  let u := F2Hom.zero f2Zero (globalSections projSheaf1)
  let v := f2FromOne badSection
  have hs : F2Hom.comp p u = F2Hom.comp v (F2Hom.zero f2Zero f2One) := by
    simp only [p, u, v, F2Hom.comp, F2Hom.zero, f2FromOne, F2Hom.mk.injEq]
    funext a
    exact (globalSectionsMap epiP1ToI1).map_zero
  obtain ⟨l, _, hr⟩ := hl u v hs
  have he := congrArg (fun z : F2Hom f2One (globalSections injSheaf1) => (z.toFun true).val.1) hr
  change (l.toFun true).val.1 = true at he
  have hz := (l.toFun true).property
  change (l.toFun true).val.1 = false at hz
  rw [hz] at he
  cases he

end OMA.P_mo_304615

open OMA.P_mo_304615

theorem OMA.solution : type_of% @OMA.S_mo_304615.main := by
  refine ⟨?_, ?_, ?_, epi_good, epi_bad, zero_one_cofib, pull_bad, ?_⟩
  · intro MY MX a
    exact ⟨a.pull_preserves_trivCofib, fun _ hp => fib_pres a _ hp⟩
  · intro MY MX a
    have h : IsQuillenAdjunction a ↔
        ∀ {A B} (i : MY.Hom A B), MY.IsCofib i → MX.IsCofib (a.pullMap i) :=
      ⟨fun h => h.1, fun h => ⟨h, a.pull_preserves_trivCofib⟩⟩
    exact ⟨h, h.trans (cofib_iff a)⟩
  · exact ⟨fun _ h => h, fun _ h => h⟩
  · intro h
    exact pull_bad (h.1 _ zero_one_cofib)
