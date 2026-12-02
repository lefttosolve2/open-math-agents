import OMAStatements.S_mo_287746
import Mathlib

namespace OMA.S_mo_287746

lemma fwd_aux {S : Type*} [Semigroup S] (b x y : S) (h1 : b = b*b*x) (h2 : b = y*(b*b)) :
    ∃ e c : S, e * e = e ∧ e * b = b ∧ b * e = b ∧ e * c = c ∧ c * e = c ∧
    b * c = e ∧ c * b = e := by
  have hE : y*b = b*x := by
    calc y*b = y*(b*b*x) := by rw [← h1]
      _ = (y*(b*b))*x := (mul_assoc y (b*b) x).symm
      _ = b*x := by rw [← h2]
  obtain ⟨e, he⟩ : ∃ e, e = b*x := ⟨_, rfl⟩
  have he2 : e = y*b := by rw [he, hE]
  have eb : e*b = b := by
    calc e*b = y*(b*b) := by rw [he2]; simp only [mul_assoc]
      _ = b := h2.symm
  have be : b*e = b := by
    calc b*e = b*b*x := by rw [he]; simp only [mul_assoc]
      _ = b := h1.symm
  have ee : e*e = e := by
    calc e*e = (y*b)*(b*x) := by rw [← he2, ← he]
      _ = (y*(b*b))*x := by simp only [mul_assoc]
      _ = b*x := by rw [← h2]
      _ = e := he.symm
  have ee' : ∀ z, e*(e*z) = e*z := fun z => by rw [← mul_assoc, ee]
  obtain ⟨c, hc⟩ : ∃ c, c = e*(b*x*x)*e := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = e*(y*y*b)*e := ⟨_, rfl⟩
  have bc : b*c = e := by
    rw [hc]
    calc b*(e*(b*x*x)*e) = (b*e)*(b*x*x)*e := by simp only [mul_assoc]
      _ = b*(b*x*x)*e := by rw [be]
      _ = (b*b*x)*x*e := by simp only [mul_assoc]
      _ = b*x*e := by rw [← h1]
      _ = e*e := by rw [← he]
      _ = e := ee
  have db : d*b = e := by
    rw [hd]
    calc e*(y*y*b)*e*b = e*(y*y*b)*(e*b) := by simp only [mul_assoc]
      _ = e*(y*y*b)*b := by rw [eb]
      _ = e*(y*(y*(b*b))) := by simp only [mul_assoc]
      _ = e*(y*b) := by rw [← h2]
      _ = e*e := by rw [← he2]
      _ = e := ee
  have de : d*e = d := by rw [hd]; simp only [mul_assoc, ee]
  have ec : e*c = c := by rw [hc]; simp only [mul_assoc, ee, ee']
  have ce : c*e = c := by rw [hc]; simp only [mul_assoc, ee]
  have cd : c = d := by
    calc c = e*c := ec.symm
      _ = (d*b)*c := by rw [db]
      _ = d*(b*c) := mul_assoc _ _ _
      _ = d*e := by rw [bc]
      _ = d := de
  refine ⟨e, c, ee, eb, be, ec, ce, bc, ?_⟩
  rw [cd]; exact db

theorem main_proof :
    (∀ (S : Type*) [Semigroup S] (a : S),
      ((∃ b, MutualInverses a b ∧ StronglyRegular b) ↔
        ∃ b, MutualInverses a b ∧ LocalUnit b) ∧
      ((∃ b, MutualInverses a b ∧ b * b = b) →
        ∃ b, MutualInverses a b ∧ StronglyRegular b)) ∧
    (∃ (S : Type) (_ : Semigroup S) (a : S),
      (∃ b, MutualInverses a b ∧ StronglyRegular b) ∧
      ¬ ∃ b, MutualInverses a b ∧ b * b = b) := by
  refine ⟨fun S _ a => ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨b, hm, x, y, h1, h2⟩
    exact ⟨b, hm, fwd_aux b x y h1 h2⟩
  · rintro ⟨b, hm, e, c, hee, heb, hbe, hec, hce, hbc, hcb⟩
    refine ⟨b, hm, c, c, ?_, ?_⟩
    · rw [mul_assoc, hbc, hbe]
    · rw [← mul_assoc, hcb, heb]
  · rintro ⟨b, hm, hb⟩
    exact ⟨b, hm, b, b, by rw [hb, hb], by rw [hb, hb]⟩
  · refine ⟨Multiplicative (ZMod 2), inferInstance, Multiplicative.ofAdd 1, ?_, ?_⟩
    · refine ⟨Multiplicative.ofAdd 1, ?_, Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, ?_, ?_⟩
      · unfold MutualInverses; decide
      · decide
      · decide
    · unfold MutualInverses
      decide

end OMA.S_mo_287746

theorem OMA.solution : type_of% @OMA.S_mo_287746.main := OMA.S_mo_287746.main_proof
