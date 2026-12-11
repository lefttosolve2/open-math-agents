import OMAStatements.S_mo_437433
import Mathlib.Tactic

namespace OMA.P_mo_437433

open OMA.S_mo_437433

private def monadS : M where
  F X := Bool × X
  pure x := (false, x)
  bind x f := (xor x.1 (f x.2).1, (f x.2).2)
  left x f := by simp
  right x := by cases x; simp
  assoc x f g := by
    cases x with
    | mk b a =>
      simp

private def monadT : M where
  F X := Fin 3 × X
  pure x := (0, x)
  bind x f := (x.1 + (f x.2).1, (f x.2).2)
  left x f := by simp
  right x := by cases x; simp
  assoc x f g := by
    cases x with
    | mk h a =>
      simp [add_assoc]

private def lawTriv : Law monadS monadT where
  d x := (x.2.1, (x.1, x.2.2))
  natural f x := by
    rcases x with ⟨g, h, a⟩
    rfl
  unitS x := by
    rcases x with ⟨h, a⟩
    simp [monadS, monadT, M.map]
  unitT x := by
    rcases x with ⟨g, a⟩
    simp [monadS, monadT, M.map]
  mulS x := by
    rcases x with ⟨g1, g2, h, a⟩
    simp [monadS, monadT, M.map, M.join]
  mulT x := by
    rcases x with ⟨g, h1, h2, a⟩
    simp [monadS, monadT, M.map, M.join]

private def act (g : Bool) (h : Fin 3) : Fin 3 :=
  if g then -h else h

private lemma act_false (h : Fin 3) : act false h = h := rfl

private lemma act_zero (g : Bool) : act g 0 = 0 := by
  cases g <;> decide

private lemma act_add (g : Bool) (h1 h2 : Fin 3) :
    act g (h1 + h2) = act g h1 + act g h2 := by
  cases g <;> fin_cases h1 <;> fin_cases h2 <;> decide

private lemma act_xor (g1 g2 : Bool) (h : Fin 3) :
    act (xor g1 g2) h = act g1 (act g2 h) := by
  cases g1 <;> cases g2 <;> fin_cases h <;> decide

private def lawInv : Law monadS monadT where
  d x := (act x.1 x.2.1, (x.1, x.2.2))
  natural f x := by
    rcases x with ⟨g, h, a⟩
    simp [monadS, monadT, M.map]
  unitS x := by
    rcases x with ⟨h, a⟩
    simp [monadS, monadT, M.map, act_false]
  unitT x := by
    rcases x with ⟨g, a⟩
    simp [monadS, monadT, M.map, act_zero]
  mulS x := by
    rcases x with ⟨g1, g2, h, a⟩
    simp [monadS, monadT, M.map, M.join, act_xor]
  mulT x := by
    rcases x with ⟨g, h1, h2, a⟩
    simp [monadS, monadT, M.map, M.join, act_add]

lemma main_disproof : ¬ (type_of% @OMA.S_mo_437433.main) := by
  rintro ⟨tensor, htensor⟩
  obtain ⟨P1, hP1, ⟨r1⟩⟩ := htensor monadS monadT lawTriv
  obtain ⟨P2, hP2, ⟨r2⟩⟩ := htensor monadS monadT lawInv
  have hP : P1 = P2 := Option.some.inj (hP1.symm.trans hP2)
  subst hP
  have hcomm : ∀ a b : P1.F Unit, P1.bind a (fun _ => b) = P1.bind b (fun _ => a) := by
    intro a b
    let x := (r1.e Unit).symm a
    let y := (r1.e Unit).symm b
    have hx : r1.e Unit x = a := (r1.e Unit).apply_symm_apply a
    have hy : r1.e Unit y = b := (r1.e Unit).apply_symm_apply b
    rw [← hx, ← hy]
    rw [← r1.bind x (fun _ => y), ← r1.bind y (fun _ => x)]
    congr 1
    rcases x with ⟨hx1, gx1, ⟨⟩⟩
    rcases y with ⟨hy1, gy1, ⟨⟩⟩
    simp only [Law.seq, lawTriv, monadS, monadT, M.map, M.join, id]
    simp [add_comm, Bool.xor_comm]
  let u : monadT.F (monadS.F Unit) := ((1 : Fin 3), (false, ()))
  let v : monadT.F (monadS.F Unit) := ((0 : Fin 3), (true, ()))
  have heq := hcomm (r2.e Unit u) (r2.e Unit v)
  rw [← r2.bind u (fun _ => v), ← r2.bind v (fun _ => u)] at heq
  have huv : lawInv.seq u (fun _ => v) = lawInv.seq v (fun _ => u) :=
    (r2.e Unit).injective heq
  have hne : lawInv.seq u (fun _ => v) ≠ lawInv.seq v (fun _ => u) := by
    simp [Law.seq, lawInv, monadS, monadT, M.map, M.join, u, v, act]
    decide
  exact hne huv

end OMA.P_mo_437433

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437433.main) :=
  OMA.P_mo_437433.main_disproof
