import OMAStatements.S_mo_440030

/-
Crux:
  ∀ (L : AddSubgroup (ℂ × ℂ)) (x y : ℂ),
    addition L (QuotientAddGroup.mk' (P L) x, QuotientAddGroup.mk' (Q L) y) =
      QuotientAddGroup.mk' L (x, y).
-/

open OMA.S_mo_440030

noncomputable section

variable (L : AddSubgroup (ℂ × ℂ))

private def coordinates : (ℂ × ℂ) →+ (ℂ ⧸ P L) × (ℂ ⧸ Q L) :=
  (QuotientAddGroup.mk' (P L)).prodMap (QuotientAddGroup.mk' (Q L))

private theorem addition_coordinates (z : ℂ × ℂ) :
    addition L (coordinates L z) = QuotientAddGroup.mk' L z := by
  rcases z with ⟨x, y⟩
  change QuotientAddGroup.mk' L (x, 0) + QuotientAddGroup.mk' L (0, y) = _
  have h : (x, (0 : ℂ)) + ((0 : ℂ), y) = (x, y) :=
    Prod.ext (add_zero x) (zero_add y)
  rw [← map_add, h]

private theorem coordinates_surjective : Function.Surjective (coordinates L) := by
  rintro ⟨u, v⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (P L) u
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (Q L) v
  exact ⟨(x, y), rfl⟩

private def periodToKernel : L →+ (addition L).ker where
  toFun l := ⟨coordinates L l.1, AddMonoidHom.mem_ker.mpr
    ((addition_coordinates L l.1).trans ((QuotientAddGroup.eq_zero_iff (N := L) l.1).mpr l.2))⟩
  map_zero' := Subtype.ext (map_zero (coordinates L))
  map_add' a b := Subtype.ext (map_add (coordinates L) a.1 b.1)

private theorem periodToKernel_surjective : Function.Surjective (periodToKernel L) := by
  rintro ⟨k, hk⟩
  obtain ⟨z, rfl⟩ := coordinates_surjective L k
  have hz : z ∈ L := (QuotientAddGroup.eq_zero_iff (N := L) z).mp
    ((addition_coordinates L z).symm.trans (AddMonoidHom.mem_ker.mp hk))
  exact ⟨⟨z, hz⟩, Subtype.ext rfl⟩

private theorem periodToKernel_ker : (periodToKernel L).ker = splitPeriods L := by
  ext l
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h
    have h' : coordinates L l.1 = 0 := congrArg Subtype.val h
    exact ⟨(QuotientAddGroup.eq_zero_iff (N := P L) l.1.1).mp (congrArg Prod.fst h'),
      (QuotientAddGroup.eq_zero_iff (N := Q L) l.1.2).mp (congrArg Prod.snd h')⟩
  · rintro ⟨hx, hy⟩
    apply Subtype.ext
    exact Prod.ext ((QuotientAddGroup.eq_zero_iff (N := P L) l.1.1).mpr hx)
      ((QuotientAddGroup.eq_zero_iff (N := Q L) l.1.2).mpr hy)

theorem OMA.solution : type_of% @OMA.S_mo_440030.main := by
  intro L
  let e : (addition L).ker ≃+ (L ⧸ splitPeriods L) := by
    rw [← periodToKernel_ker L]
    exact (QuotientAddGroup.quotientKerEquivOfSurjective (periodToKernel L)
      (periodToKernel_surjective L)).symm
  refine ⟨?_, ⟨e⟩, ?_⟩
  · intro q
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective L q
    exact ⟨coordinates L z, addition_coordinates L z⟩
  · intro d
    rw [AddSubgroup.index_eq_card, Nat.card_congr e.toEquiv]
