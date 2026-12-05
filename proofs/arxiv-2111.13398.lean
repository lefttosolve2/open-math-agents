import OMAStatements.S_arxiv_2111_13398

namespace OMA.S_arxiv_2111_13398

lemma ph02 : periodicHomologyIs 0 2 1 := by
  unfold periodicHomologyIs periodicHomology
  have hk : ∀ k : (AddMonoidHom.mulLeft (2:ℤ)).ker, k = 0 := by
    intro k
    obtain ⟨k, hk⟩ := k
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_mulLeft] at hk
    ext; simp; omega
  have hq : ∀ x : (AddMonoidHom.mulLeft (2:ℤ)).ker ⧸
      (AddMonoidHom.mulLeft (0:ℤ)).range.comap (AddMonoidHom.mulLeft (2:ℤ)).ker.subtype,
      x = 0 := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H k => rw [hk k]; rfl
  haveI : Unique ((AddMonoidHom.mulLeft (2:ℤ)).ker ⧸
      (AddMonoidHom.mulLeft (0:ℤ)).range.comap (AddMonoidHom.mulLeft (2:ℤ)).ker.subtype) :=
    ⟨⟨0⟩, hq⟩
  exact ⟨AddEquiv.ofUnique⟩

lemma ph20 : periodicHomologyIs 2 0 2 := by
  unfold periodicHomologyIs periodicHomology
  let φ : (AddMonoidHom.mulLeft (0:ℤ)).ker →+ ZMod 2 :=
    (Int.castAddHom (ZMod 2)).comp (AddMonoidHom.mulLeft (0:ℤ)).ker.subtype
  have hs : Function.Surjective φ := by
    intro z
    refine ⟨⟨(z.val : ℤ), by simp⟩, ?_⟩
    simp [φ]
  have he : φ.ker = (AddMonoidHom.mulLeft (2:ℤ)).range.comap
      (AddMonoidHom.mulLeft (0:ℤ)).ker.subtype := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_comap, AddMonoidHom.mem_range,
      AddMonoidHom.coe_mulLeft, φ, AddMonoidHom.coe_comp, Function.comp_apply,
      Int.coe_castAddHom, AddSubgroup.coe_subtype]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, by omega⟩
    · rintro ⟨c, hc⟩; exact ⟨c, by push_cast at hc ⊢; omega⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq he.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hs)⟩

end OMA.S_arxiv_2111_13398

open OMA.S_arxiv_2111_13398 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_13398.main := by
  intro n
  unfold tateRealPlaceIs conjugationSign
  rcases Int.even_or_odd n with h | h
  · have : ¬ Even (-1 : ℤ) := by decide
    simp only [h, if_true, (Even.zero : Even (0:ℤ)), this, if_false]
    norm_num
    exact ⟨ph20, ph02⟩
  · have h' : ¬ Even n := Int.not_even_iff_odd.mpr h
    have : ¬ Even (-1 : ℤ) := by decide
    simp only [h', if_false, (Even.zero : Even (0:ℤ)), this, if_true]
    norm_num
    exact ⟨ph02, ph20⟩
