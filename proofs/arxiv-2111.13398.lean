import OMAStatements.S_arxiv_2111_13398

private lemma h20 : OMA.S_arxiv_2111_13398.periodicHomologyIs 2 0 2 := by
  let K := (AddMonoidHom.mulLeft (0 : ℤ)).ker
  let φ : K →+ ZMod 2 :=
    { toFun := fun x => (x.1 : ZMod 2)
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have hsurj : Function.Surjective φ := by
    intro y
    refine ⟨⟨y.val, by simp [K]⟩, ?_⟩
    change ((y.val : ℤ) : ZMod 2) = y
    simp
  have hker : (AddMonoidHom.mulLeft (2 : ℤ)).range.comap K.subtype = φ.ker := by
    ext ⟨x, hx⟩
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
      AddMonoidHom.mem_range, AddMonoidHom.coe_mulLeft, φ, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, hk.symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, rfl⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)⟩

private lemma h02 : OMA.S_arxiv_2111_13398.periodicHomologyIs 0 2 1 := by
  have hsub : Subsingleton (OMA.S_arxiv_2111_13398.periodicHomology 0 2) := by
    rw [subsingleton_iff]
    intro a b
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      induction b using QuotientAddGroup.induction_on with
      | H y =>
        have hx : x = 0 := by
          ext
          have h := x.2
          simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_mulLeft] at h
          change 2 * x.1 = 0 at h
          simp only [ZeroMemClass.coe_zero]
          omega
        have hy : y = 0 := by
          ext
          have h := y.2
          simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_mulLeft] at h
          change 2 * y.1 = 0 at h
          simp only [ZeroMemClass.coe_zero]
          omega
        rw [hx, hy]
  exact ⟨⟨⟨fun _ => 0, fun _ => 0, fun _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _⟩, fun _ _ => by simp⟩⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_13398.main := by
  intro n
  have h0 : Even (0 : ℤ) := by decide
  have hm1 : ¬ Even (-1 : ℤ) := by decide
  by_cases hn : Even n
  · simp only [OMA.S_arxiv_2111_13398.tateRealPlaceIs,
      OMA.S_arxiv_2111_13398.conjugationSign, hn, h0, hm1, ↓reduceIte]
    norm_num
    exact ⟨h20, h02⟩
  · simp only [OMA.S_arxiv_2111_13398.tateRealPlaceIs,
      OMA.S_arxiv_2111_13398.conjugationSign, hn, h0, hm1, ↓reduceIte]
    norm_num
    exact ⟨h02, h20⟩
