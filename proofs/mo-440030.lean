import OMAStatements.S_mo_440030

open OMA.S_mo_440030
noncomputable section
variable (L : AddSubgroup (ℂ × ℂ))

/-- Taking the two classes separately before adding gives precisely
the class of the original period coordinates on the surface. -/
private theorem add_classes (x y : ℂ) :
    addition L (QuotientAddGroup.mk' (P L) x, QuotientAddGroup.mk' (Q L) y) =
      QuotientAddGroup.mk' L (x,y) := by
  change QuotientAddGroup.mk' L (x,0) + QuotientAddGroup.mk' L (0,y) = _
  rw [← map_add]
  simp

/-- Send a surface period to its two classes on the elliptic curves. -/
private def residues : L →+ (ℂ ⧸ P L) × (ℂ ⧸ Q L) :=
  ((QuotientAddGroup.mk' (P L)).prodMap (QuotientAddGroup.mk' (Q L))).comp L.subtype

private theorem residue_kernel : (residues L).ker = splitPeriods L := by
  ext z
  change ((↑z.val.1 : ℂ ⧸ P L), (↑z.val.2 : ℂ ⧸ Q L)) = (0,0) ↔
    z.val ∈ (P L).prod (Q L)
  rw [Prod.mk.injEq, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_prod]

private theorem residue_range : (residues L).range = (addition L).ker := by
  ext z
  constructor
  · rintro ⟨⟨⟨x,y⟩,h⟩,rfl⟩
    change addition L (QuotientAddGroup.mk' (P L) x, QuotientAddGroup.mk' (Q L) y) = 0
    rw [add_classes]
    exact (QuotientAddGroup.eq_zero_iff _).2 h
  · obtain ⟨a,b⟩ := z
    induction a using QuotientAddGroup.induction_on with
    | _ x =>
      induction b using QuotientAddGroup.induction_on with
      | _ y =>
        intro h
        change addition L (QuotientAddGroup.mk' (P L) x, QuotientAddGroup.mk' (Q L) y) = 0 at h
        rw [add_classes] at h
        exact ⟨⟨(x,y), (QuotientAddGroup.eq_zero_iff _).1 h⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_440030.main := by
  intro M
  have e : (M ⧸ splitPeriods M) ≃+ (addition M).ker :=
    (QuotientAddGroup.quotientAddEquivOfEq (residue_kernel M).symm).trans
      ((QuotientAddGroup.quotientKerEquivRange (residues M)).trans
        (AddEquiv.addSubgroupCongr (residue_range M)))
  refine ⟨?_, ⟨e.symm⟩, ?_⟩
  · intro a
    induction a using QuotientAddGroup.induction_on with
    | _ z => exact ⟨_, add_classes M z.1 z.2⟩
  · intro d
    rw [AddSubgroup.index_eq_card, Nat.card_congr e.toEquiv]

end
