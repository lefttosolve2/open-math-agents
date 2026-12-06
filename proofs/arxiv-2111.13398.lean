import OMAStatements.S_arxiv_2111_13398

open OMA.S_arxiv_2111_13398

private lemma hom_2_0 : periodicHomologyIs 2 0 2 := by
  let φ : periodicHomology 2 0 →+ ZMod 2 :=
    QuotientAddGroup.lift _
      ((Int.castAddHom (ZMod 2)).comp (AddMonoidHom.ker (AddMonoidHom.mulLeft (0 : ℤ))).subtype)
      (by
        rintro ⟨x, hx⟩ hxmem
        rw [AddSubgroup.mem_comap] at hxmem
        rcases hxmem with ⟨k, hk⟩
        change (2 : ℤ) * k = x at hk
        change ((x : ℤ) : ZMod 2) = 0
        rw [← hk, Int.cast_mul]
        simp
        left
        decide)
  have hker0 : AddMonoidHom.ker (AddMonoidHom.mulLeft (0 : ℤ)) = ⊤ := by
    ext x
    simp [AddMonoidHom.mem_ker]
  refine ⟨AddEquiv.ofBijective φ ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using QuotientAddGroup.induction_on with | H x =>
    rcases x with ⟨x, hx⟩
    change ((x : ℤ) : ZMod 2) = 0 at hq
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hq
    rcases hq with ⟨k, rfl⟩
    change (QuotientAddGroup.mk ⟨(2 : ℤ) * k, hx⟩ :
      ↥(AddMonoidHom.mulLeft (0 : ℤ)).ker ⧸
        (AddMonoidHom.mulLeft (2 : ℤ)).range.comap
          (AddMonoidHom.mulLeft (0 : ℤ)).ker.subtype) = 0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap]
    exact ⟨k, rfl⟩
  · intro y
    refine ⟨QuotientAddGroup.mk ⟨y.val, by simp [AddMonoidHom.mem_ker]⟩, ?_⟩
    change ((y.val : ℤ) : ZMod 2) = y
    simp

private lemma hom_0_2 : periodicHomologyIs 0 2 1 := by
  have hsub : Subsingleton (periodicHomology 0 2) := by
    refine ⟨fun a b => ?_⟩
    induction a using QuotientAddGroup.induction_on with | H x =>
    induction b using QuotientAddGroup.induction_on with | H y =>
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    rw [AddMonoidHom.mem_ker] at hx hy
    change (2 : ℤ) * x = 0 at hx
    change (2 : ℤ) * y = 0 at hy
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0 hy0
    rfl
  refine ⟨{
    toFun := fun _ => 0
    invFun := fun _ => 0
    left_inv := fun x => Subsingleton.elim _ _
    right_inv := fun y => Subsingleton.elim _ _
    map_add' := fun _ _ => (add_zero 0).symm }⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_13398.main := by
  intro n
  by_cases hn : Even n
  · rw [if_pos hn, if_pos hn]
    refine ⟨?_, ?_⟩
    · have hev : Even (0 : ℤ) := by decide
      simp only [tateRealPlaceIs, conjugationSign, if_pos hn, if_pos hev]
      norm_num
      exact hom_2_0
    · have hodd : ¬ Even (-1 : ℤ) := by decide
      simp only [tateRealPlaceIs, conjugationSign, if_pos hn, if_neg hodd]
      norm_num
      exact hom_0_2
  · rw [if_neg hn, if_neg hn]
    refine ⟨?_, ?_⟩
    · have hev : Even (0 : ℤ) := by decide
      simp only [tateRealPlaceIs, conjugationSign, if_neg hn, if_pos hev]
      norm_num
      exact hom_0_2
    · have hodd : ¬ Even (-1 : ℤ) := by decide
      simp only [tateRealPlaceIs, conjugationSign, if_neg hn, if_neg hodd]
      norm_num
      exact hom_2_0
