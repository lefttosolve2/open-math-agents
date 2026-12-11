import OMAStatements.S_mo_447448

open OMA.S_mo_447448

private theorem calc_two : ∀ x y z : ZMod 2, x - y + z = 0 →
    (((((x.val : ZMod 4) - (y.val : ZMod 4) + (z.val : ZMod 4)).val / 2 : ℕ) :
      ZMod 2)) = z * x := by
  decide

private theorem face_front_two {M : Type*} [TopologicalSpace M] (s : Simplex M 2) :
    front 1 1 s = face s 2 := by
  unfold front face
  congr 1
  funext i
  fin_cases i <;> decide

private theorem face_back_two {M : Type*} [TopologicalSpace M] (s : Simplex M 2) :
    back 1 1 s = face s 0 := by
  unfold back face
  congr 1
  funext i
  fin_cases i <;> decide

private theorem bockstein_square {M : Type*} [TopologicalSpace M]
    (a : Cochain M (ZMod 2) 1) (h : coboundary a = 0) :
    bockstein a = cup a a := by
  funext s
  have hs := congrFun h s
  have hs' : a (face s 0) - a (face s 1) + a (face s 2) = 0 := by
    simpa [coboundary, Fin.sum_univ_three, sub_eq_add_neg] using hs
  simpa [bockstein, coboundary, cup, Fin.sum_univ_three, face_front_two,
    face_back_two, sub_eq_add_neg] using calc_two _ _ _ hs'

theorem OMA.solution : type_of% @OMA.S_mo_447448.main := by
  intro M ht ht2 hcpt hchart c hc surface a ha
  rw [bockstein_square a ha.1]
