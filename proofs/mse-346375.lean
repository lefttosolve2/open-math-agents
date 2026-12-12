import OMAStatements.S_mse_346375
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_346375.main := by
  intro R add mul z o neg hassoc h0l h0r hnl hnr h1l h1r hdl hdr
  have lc : ∀ x y w, add x y = add x w → y = w := by
    intro x y w h
    calc y = add z y := (h0l y).symm
      _ = add (add (neg x) x) y := by rw [hnl]
      _ = add (neg x) (add x y) := hassoc _ _ _
      _ = add (neg x) (add x w) := by rw [h]
      _ = add (add (neg x) x) w := (hassoc _ _ _).symm
      _ = w := by rw [hnl, h0l]
  have rc : ∀ x y w, add y x = add w x → y = w := by
    intro x y w h
    calc y = add y z := (h0r y).symm
      _ = add y (add x (neg x)) := by rw [hnr]
      _ = add (add y x) (neg x) := (hassoc _ _ _).symm
      _ = add (add w x) (neg x) := by rw [h]
      _ = add w (add x (neg x)) := hassoc _ _ _
      _ = w := by rw [hnr, h0r]
  intro a b
  have e1 : mul (add o o) (add a b) = add (add a a) (add b b) := by
    rw [hdl, hdr, hdr, h1l, h1l]
  have e2 : mul (add o o) (add a b) = add (add a b) (add a b) := by
    rw [hdr, h1l]
  have e3 : add (add a a) (add b b) = add (add a b) (add a b) := e1.symm.trans e2
  rw [hassoc, hassoc] at e3
  have e4 := lc _ _ _ e3
  rw [← hassoc, ← hassoc] at e4
  exact rc _ _ _ e4
