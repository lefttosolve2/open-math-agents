import OMAStatements.S_arxiv_2111_13398
import Mathlib

open OMA.S_arxiv_2111_13398

namespace P2111

lemma case02 : periodicHomologyIs 0 2 1 := by
  have hsub : Subsingleton ((AddMonoidHom.mulLeft (2 : ℤ)).ker) := by
    constructor
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_mulLeft] at ha hb
    have : a = 0 := by omega
    have : b = 0 := by omega
    subst_vars; rfl
  have hq : Subsingleton (periodicHomology 0 2) := by
    constructor
    intro a b
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      induction b using QuotientAddGroup.induction_on with
      | H y => rw [Subsingleton.elim x y]
  exact ⟨AddEquiv.ofBijective (0 : periodicHomology 0 2 →+ ZMod 1)
    ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ _⟩⟩⟩

lemma case20 : periodicHomologyIs 2 0 2 := by
  let φ : (AddMonoidHom.mulLeft (0 : ℤ)).ker →+ ZMod 2 :=
    (Int.castAddHom (ZMod 2)).comp (AddMonoidHom.mulLeft (0 : ℤ)).ker.subtype
  have hsurj : Function.Surjective φ := by
    intro z
    refine ⟨⟨(z.val : ℤ), by simp⟩, ?_⟩
    simp [φ]
  have hker : φ.ker = (AddMonoidHom.mulLeft (2 : ℤ)).range.comap
      (AddMonoidHom.mulLeft (0 : ℤ)).ker.subtype := by
    ext ⟨x, hx⟩
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_comap, AddMonoidHom.mem_range,
      AddMonoidHom.coe_mulLeft, φ, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
      Int.coe_castAddHom]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩
    · rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)⟩

end P2111

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_13398.main := by
  intro n
  have hodd : ¬ Even (-1 : ℤ) := by decide
  have h0 : Even (0 : ℤ) := ⟨0, rfl⟩
  unfold tateRealPlaceIs conjugationSign
  by_cases hn : Even n
  · simp only [hn, if_true, h0, hodd, if_false]
    norm_num
    exact ⟨P2111.case20, P2111.case02⟩
  · simp only [hn, if_false, h0, hodd, if_true]
    norm_num
    exact ⟨P2111.case02, P2111.case20⟩

