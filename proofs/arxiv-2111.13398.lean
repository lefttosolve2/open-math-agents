import OMAStatements.S_arxiv_2111_13398
import Mathlib

open OMA.S_arxiv_2111_13398 in
theorem OMA.helperA : periodicHomologyIs 2 0 2 := by
  let φ : (AddMonoidHom.mulLeft (0:ℤ)).ker →+ ZMod 2 :=
    (Int.castAddHom (ZMod 2)).comp (AddSubgroup.subtype _)
  have hφ : Function.Surjective φ := by
    intro z
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨⟨k, by simp [AddMonoidHom.mem_ker]⟩, rfl⟩
  have hker : (AddMonoidHom.mulLeft (2:ℤ)).range.comap
      (AddMonoidHom.mulLeft (0:ℤ)).ker.subtype = φ.ker := by
    ext x
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    have h2 : φ x = ((x : ℤ) : ZMod 2) := rfl
    rw [h2, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, by simpa using hy.symm⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, by simpa using hy.symm⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ)⟩

open OMA.S_arxiv_2111_13398 in
theorem OMA.helperB : periodicHomologyIs 0 2 1 := by
  have hsub : Subsingleton (AddMonoidHom.mulLeft (2:ℤ)).ker := by
    constructor
    intro a b
    have ha : (2:ℤ) * (a : ℤ) = 0 := a.2
    have hb : (2:ℤ) * (b : ℤ) = 0 := b.2
    apply Subtype.ext
    omega
  have hq : Subsingleton ((AddMonoidHom.mulLeft (2:ℤ)).ker ⧸
      (AddMonoidHom.mulLeft (0:ℤ)).range.comap (AddMonoidHom.mulLeft (2:ℤ)).ker.subtype) := by
    constructor
    intro a b
    induction a using QuotientAddGroup.induction_on with
    | H a =>
      induction b using QuotientAddGroup.induction_on with
      | H b => rw [Subsingleton.elim a b]
  have hz : Subsingleton (ZMod 1) := by
    change Subsingleton (Fin 1)
    infer_instance
  exact ⟨({ toFun := fun _ => 0
            invFun := fun _ => 0
            left_inv := fun _ => Subsingleton.elim _ _
            right_inv := fun _ => Subsingleton.elim _ _
            map_add' := fun _ _ => Subsingleton.elim _ _ } :
    ((AddMonoidHom.mulLeft (2:ℤ)).ker ⧸
      (AddMonoidHom.mulLeft (0:ℤ)).range.comap (AddMonoidHom.mulLeft (2:ℤ)).ker.subtype) ≃+ ZMod 1)⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_13398.main := by
  intro n
  have hneg : ¬ Even (-1 : ℤ) := by decide
  have h0 : Even (0 : ℤ) := ⟨0, by norm_num⟩
  by_cases hn : Even n
  · have hc : OMA.S_arxiv_2111_13398.conjugationSign n = 1 := by
      simp [OMA.S_arxiv_2111_13398.conjugationSign, hn]
    simp only [OMA.S_arxiv_2111_13398.tateRealPlaceIs, hc, hn, if_true, if_false, hneg, h0]
    norm_num
    exact ⟨OMA.helperA, OMA.helperB⟩
  · have hc : OMA.S_arxiv_2111_13398.conjugationSign n = -1 := by
      simp [OMA.S_arxiv_2111_13398.conjugationSign, hn]
    simp only [OMA.S_arxiv_2111_13398.tateRealPlaceIs, hc, hn, if_true, if_false, hneg, h0]
    norm_num
    exact ⟨OMA.helperB, OMA.helperA⟩
