import OMAStatements.S_mo_40600

open OMA.S_mo_40600

namespace OMA.P_mo_40600

def rel (x y : Vertex) : Bool :=
  match x.val, y.val with
  | 0, _ => true
  | _, 1 => true
  | 2, 2 | 2, 4 | 2, 5 | 2, 7 | 2, 8 | 2, 9 => true
  | 3, 3 | 3, 4 | 3, 6 | 3, 7 | 3, 8 | 3, 9 => true
  | 4, 4 | 4, 7 | 4, 8 => true
  | 5, 5 | 5, 7 | 5, 9 => true
  | 6, 6 | 6, 8 | 6, 9 => true
  | 7, 7 | 8, 8 | 9, 9 => true
  | _, _ => false

def rk (x : Vertex) : ℕ :=
  match x.val with
  | 0 => 0
  | 1 => 4
  | 2 | 3 => 1
  | 4 | 5 | 6 => 2
  | _ => 3

def cov (x y : Vertex) : Bool :=
  match x.val, y.val with
  | 0, 2 | 0, 3 => true
  | 2, 4 | 2, 5 => true
  | 3, 4 | 3, 6 => true
  | 4, 7 | 4, 8 => true
  | 5, 7 | 5, 9 => true
  | 6, 8 | 6, 9 => true
  | 7, 1 | 8, 1 | 9, 1 => true
  | _, _ => false

lemma covers_iff_cov (a b : Vertex) : Covers rel a b ↔ cov a b = true := by
  revert a b
  decide

lemma h_refl : ∀ a, rel a a = true := by decide

lemma h_antisymm : ∀ a b, rel a b = true → rel b a = true → a = b := by decide

lemma h_trans : ∀ a b c, rel a b = true → rel b c = true → rel a c = true := by decide

lemma h_bounds : ∀ a, rel 0 a = true ∧ rel a 1 = true := by decide

lemma h_graded : ∀ a b, cov a b = true → rk b = rk a + 1 := by decide

lemma h_diamond : ∀ z x y, cov z x = true → cov z y = true → x ≠ y →
    ∃ w, cov x w = true ∧ cov y w = true := by decide

lemma h_nocrown : ∀ a c, cov a c = true → ∀ d, cov a d = true → c ≠ d →
    ∀ b, cov b c = true → a ≠ b → cov b d ≠ true := by decide

lemma h_nojoin : ∀ j, rel 2 j = true → rel 3 j = true →
    ∃ k, rel 2 k = true ∧ rel 3 k = true ∧ rel j k = false := by decide

end OMA.P_mo_40600

theorem OMA.solution : type_of% @OMA.S_mo_40600.main := by
  refine ⟨OMA.P_mo_40600.rel, OMA.P_mo_40600.rk,
    OMA.P_mo_40600.h_refl, OMA.P_mo_40600.h_antisymm, OMA.P_mo_40600.h_trans,
    OMA.P_mo_40600.h_bounds, ?_, ?_, ?_, ⟨2, 3, OMA.P_mo_40600.h_nojoin⟩⟩
  · intro a b hab
    exact OMA.P_mo_40600.h_graded a b ((OMA.P_mo_40600.covers_iff_cov a b).mp hab)
  · intro z x y hxy hzx hzy
    obtain ⟨w, hxw, hyw⟩ := OMA.P_mo_40600.h_diamond z x y
      ((OMA.P_mo_40600.covers_iff_cov z x).mp hzx)
      ((OMA.P_mo_40600.covers_iff_cov z y).mp hzy) hxy
    exact ⟨w, (OMA.P_mo_40600.covers_iff_cov x w).mpr hxw,
      (OMA.P_mo_40600.covers_iff_cov y w).mpr hyw⟩
  · intro a b c d hab hcd hac had hbc hbd
    exact OMA.P_mo_40600.h_nocrown a c
      ((OMA.P_mo_40600.covers_iff_cov a c).mp hac) d
      ((OMA.P_mo_40600.covers_iff_cov a d).mp had) hcd b
      ((OMA.P_mo_40600.covers_iff_cov b c).mp hbc) hab
      ((OMA.P_mo_40600.covers_iff_cov b d).mp hbd)
