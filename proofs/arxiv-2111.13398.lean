import OMAStatements.S_arxiv_2111_13398

open OMA.S_arxiv_2111_13398
namespace OMA.X_arxiv_2111_13398
theorem evenCase : periodicHomologyIs 2 0 2 := by
  let K := (AddMonoidHom.mulLeft (0:ℤ)).ker
  let φ : K →+ ZMod 2 := (Int.castAddHom (ZMod 2)).comp K.subtype
  have ker : (AddMonoidHom.mulLeft (2:ℤ)).range.comap K.subtype=φ.ker := by
    ext z
    change (∃ a : ℤ,2*a=z.val) ↔ (z.val:ZMod 2)=0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨a,h⟩ => ⟨a,h.symm⟩,fun ⟨a,h⟩ => ⟨a,h.symm⟩⟩
  have onto : Function.Surjective φ := by
    intro y
    refine ⟨⟨↑y.val,by change (0:ℤ)*_ = 0; simp⟩,?_⟩
    change ((y.val:ℤ):ZMod 2)=y
    simp
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq ker).trans (QuotientAddGroup.quotientKerEquivOfSurjective φ onto)⟩
theorem oddCase : periodicHomologyIs 0 2 1 := by
  let K := (AddMonoidHom.mulLeft (2:ℤ)).ker
  have zero (x : K) : x.val=0 := by have h := x.property; change (2:ℤ)*x.val=0 at h; omega
  letI : Subsingleton K := ⟨fun x y => Subtype.ext ((zero x).trans (zero y).symm)⟩
  haveI : Subsingleton (periodicHomology 0 2) := by
    constructor
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    exact congrArg _ (show x=y from @Subsingleton.elim K _ x y)
  exact ⟨AddEquiv.ofBijective (0 : periodicHomology 0 2 →+ ZMod 1)
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0,Subsingleton.elim _ _⟩⟩⟩
end OMA.X_arxiv_2111_13398
open OMA.S_arxiv_2111_13398 OMA.X_arxiv_2111_13398 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_13398.main := by
  intro n
  by_cases h : Even n <;> simp [tateRealPlaceIs,conjugationSign,h,evenCase,oddCase,show ¬Even (-1:ℤ) by decide]
