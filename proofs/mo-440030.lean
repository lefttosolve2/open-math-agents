import OMAStatements.S_mo_440030
open OMA.S_mo_440030
theorem OMA.solution : type_of% @OMA.S_mo_440030.main := by
  intro L
  let q := (QuotientAddGroup.mk' (P L)).prodMap (QuotientAddGroup.mk' (Q L))
  have eq (x : ℂ × ℂ) : addition L (q x) = QuotientAddGroup.mk' L x := by
    rcases x with ⟨a,b⟩
    change QuotientAddGroup.mk' L (a,0) + QuotientAddGroup.mk' L (0,b) = _
    rw [← map_add]
    simp
  have onto : Function.Surjective q := by
    rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (P L) x
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (Q L) y
    exact ⟨(a,b),rfl⟩
  constructor
  · intro x
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective L x
    exact ⟨q a,eq a⟩
  let f : L →+ (addition L).ker := (q.comp L.subtype).codRestrict _ fun x => by
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, eq]
    exact (QuotientAddGroup.eq_zero_iff (N := L) x.val).2 x.property
  have surj : Function.Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := onto x
    rw [AddMonoidHom.mem_ker,eq] at hx
    exact ⟨⟨a,(QuotientAddGroup.eq_zero_iff (N := L) a).1 hx⟩,rfl⟩
  have ker : f.ker = splitPeriods L := by
    ext x
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
    change ((QuotientAddGroup.mk' (P L) x.val.1, QuotientAddGroup.mk' (Q L) x.val.2) = (0,0)) ↔
      x.val.1 ∈ P L ∧ x.val.2 ∈ Q L
    simp [QuotientAddGroup.eq_zero_iff]
  have e : Nonempty ((addition L).ker ≃+ (L ⧸ splitPeriods L)) := by
    rw [← ker]
    exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective f surj).symm⟩
  refine ⟨e, fun d => ?_⟩
  rw [Nat.card_congr e.some.toEquiv]
  rfl
