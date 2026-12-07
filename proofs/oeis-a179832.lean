import OMAStatements.S_oeis_a179832
import Mathlib

namespace OMA.Aux179832

open OMA.S_oeis_a179832 SExp

abbrev plant (a : SExp) := cons a nil
abbrev bud := plant nil
abbrev step (a : SExp) := a082358 (plant (a082358 a))

private theorem tr_size (s : SExp) : (a082358 s).size = s.size := by
  induction s using a082358.induct <;> simp_all only [a082358,SExp.size] <;> omega

private theorem tr_cons (a b : SExp) : ∃ c d, a082358 (cons a b) = cons c d := by
  cases a with
  | nil => simp only [a082358]; exact ⟨_,_,rfl⟩
  | cons x y => cases x <;> simp only [a082358] <;> exact ⟨_,_,rfl⟩

def pat (x y z : SExp) : SExp :=
  cons bud (plant (cons (cons x (cons y z)) (plant (cons nil bud))))

def tag : SExp → Bool
  | cons (cons nil nil) (cons (cons (cons _ (cons _ _)) (cons (cons nil (cons nil nil)) nil)) nil) => true
  | _ => false

private theorem tag_pat (a : SExp) (h : tag a = true) : ∃ x y z, a=pat x y z := by
  fun_cases tag a <;> simp_all [tag,pat,plant,bud]

private theorem sprout (p : SExp) : ∃ x y z,
    a082358 (plant (a082358 (plant p))) = cons x (cons y z) := by
  obtain ⟨a,b,h⟩ := tr_cons p nil
  change ∃ x y z, a082358 (cons (a082358 (cons p nil)) nil) = cons x (cons y z)
  rw [h]
  cases a with
  | nil =>
    obtain ⟨u,v,hu⟩ := tr_cons b nil
    simp only [a082358,hu]
    exact ⟨_,_,_,rfl⟩
  | cons c d =>
    obtain ⟨u,v,hu⟩ := tr_cons c d
    simp only [a082358,hu]
    exact ⟨_,_,_,rfl⟩

private theorem stable (x y z : SExp) : ∃ u v w, step (step (pat x y z)) = pat u v w := by
  obtain ⟨u,v,w,h⟩ := sprout (a082358 (a082358 (cons x (cons y z))))
  simp only [plant] at h
  simp only [pat,plant,bud,step,a082358,h]
  exact ⟨_,_,_,rfl⟩

def reg : ℕ → SExp
  | 0 => bud
  | n+1 => step (reg n)

private theorem reg_size (n : ℕ) : (reg n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [reg,step,tr_size,plant,SExp.size,ih]

def fold : SExp → SExp × (SExp → SExp)
  | nil => (nil,fun r => cons r nil)
  | cons a b =>
    let fa := fold a
    let fb := fold b
    (fa.2 fb.1,match a with
      | nil => fun r => cons nil (fb.2 r)
      | cons _ _ => fun r => cons (fb.2 r) fa.1)

private theorem fold_correct (s : SExp) :
    (fold s).1 = a082358 s ∧ ∀ t, (fold s).2 (a082358 t)=a082358 (cons s t) := by
  induction s with
  | nil => simp [fold,a082358]
  | cons a b ha hb =>
    constructor
    · change (fold a).2 (fold b).1=_
      rw [hb.1,ha.2]
    · intro t
      cases a with
      | nil => simp only [fold,a082358,hb.2]
      | cons x y =>
        change cons ((fold b).2 (a082358 t)) (fold (cons x y)).1=_
        rw [hb.2,ha.1,a082358]

def walk : ℕ → SExp → SExp
  | 0,s => s
  | n+1,s => (fold (plant (fold (walk n s)).1)).1

private theorem walk_correct (n j : ℕ) : walk n (reg j)=reg (j+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fold (plant (fold (walk n (reg j))).1)).1=step (reg (j+n))
    rw [ih,(fold_correct _).1,(fold_correct _).1]

def same : SExp → SExp → Bool
  | nil,nil => true
  | cons x y,cons u v => same x u && same y v
  | _,_ => false

private theorem same_eq {x y : SExp} (h : same x y=true) : x=y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [same]
  | cons a b ha hb =>
    cases y with
    | nil => simp [same] at h
    | cons c d =>
      simp only [same,Bool.and_eq_true] at h
      rw [ha h.1,hb h.2]

private def checkpoint15 : SExp := (cons nil (cons bud (plant (cons nil (cons (cons nil (cons nil (plant (cons nil (cons (plant bud) (cons nil bud)))))) bud)))))

set_option maxRecDepth 8192 in
private theorem reached15 : reg 15=checkpoint15 := by
  rw [←walk_correct 15 0]; change walk 15 bud=checkpoint15
  apply same_eq
  decide +kernel

private def checkpoint30 : SExp := (cons bud (plant (cons nil (cons (cons (cons nil bud) (plant bud)) (plant (cons (plant (plant (cons (cons bud (cons (cons nil (cons nil (cons nil (plant (cons bud (cons nil (plant bud))))))) (plant bud))) bud))) bud))))))

set_option maxRecDepth 8192 in
private theorem reached30 : reg 30=checkpoint30 := by
  rw [←walk_correct 15 15]; rw [reached15]
  apply same_eq
  decide +kernel

private def checkpoint45 : SExp := (cons nil (cons bud (cons nil (cons nil (cons (cons (cons (cons nil (cons (cons nil (plant (plant (plant (cons nil (cons nil bud)))))) (cons (cons nil (plant (plant (cons bud bud)))) (plant (plant (cons (cons nil (plant (cons bud bud))) (cons bud (plant (cons nil (cons nil (plant bud))))))))))) bud) (cons nil (plant (plant bud)))) (plant bud))))))

set_option maxRecDepth 8192 in
private theorem reached45 : reg 45=checkpoint45 := by
  rw [←walk_correct 15 30]; rw [reached30]
  apply same_eq
  decide +kernel

private def checkpoint60 : SExp := (cons bud (plant (cons (cons nil (cons nil bud)) (plant (cons (plant bud) (plant (cons (plant (cons (plant (cons (cons (cons nil bud) (cons nil (plant (plant bud)))) (plant bud))) (plant (cons bud (plant (cons bud (cons nil (cons nil (cons bud (cons bud (cons nil (cons bud (cons bud (cons nil (cons nil bud))))))))))))))) (plant (cons nil (plant (cons (cons (plant (cons (plant bud) (cons nil (plant (plant bud))))) bud) bud)))))))))))

set_option maxRecDepth 8192 in
private theorem reached60 : reg 60=checkpoint60 := by
  rw [←walk_correct 15 45]; rw [reached45]
  apply same_eq
  decide +kernel

private def checkpoint75 : SExp := (cons nil (cons bud (cons (cons (plant bud) bud) (cons nil (cons nil (plant (cons (plant (cons nil (cons bud (plant (cons nil (cons (plant bud) (cons nil (plant (cons nil (cons bud (plant (cons (plant (cons nil (cons (cons nil (plant (cons (cons nil (cons bud bud)) (cons bud (cons (cons nil bud) bud))))) (cons (cons nil (cons (plant (plant (cons nil (plant (plant (cons bud (cons nil (cons (cons nil (cons nil bud)) bud)))))))) (plant bud))) bud)))) (plant (plant (cons nil (plant (cons (plant (plant (cons nil (cons nil bud)))) (cons nil bud)))))))))))))))))) bud)))))))

set_option maxRecDepth 8192 in
private theorem reached75 : reg 75=checkpoint75 := by
  rw [←walk_correct 15 60]; rw [reached60]
  apply same_eq
  decide +kernel

private def checkpoint90 : SExp := (cons bud (plant (cons bud (cons (cons nil bud) (cons (cons (plant (cons nil (cons bud (plant (plant (cons (plant (plant (plant (cons nil (cons nil bud))))) (cons nil (cons (cons nil bud) (cons nil (plant (cons nil (cons (cons bud (plant (plant (plant (cons bud (plant (cons nil (cons (cons (plant (cons (plant (cons nil bud)) bud)) bud) (cons (cons (plant (cons nil bud)) (cons (cons nil (cons nil (cons (cons nil bud) (cons (cons nil bud) (cons bud (cons (cons nil (cons nil (cons bud bud))) (cons nil (cons nil (cons nil (plant bud)))))))))) bud)) bud))))))))) (cons (cons (cons nil (cons nil (cons nil (plant (cons bud bud))))) bud) bud))))))))))))) bud) bud)))))

set_option maxRecDepth 8192 in
private theorem reached90 : reg 90=checkpoint90 := by
  rw [←walk_correct 15 75]; rw [reached75]
  apply same_eq
  decide +kernel

private def checkpoint105 : SExp := (cons nil (cons bud (cons nil (cons nil (plant (cons bud (cons (cons nil (cons nil (cons bud (cons (cons (plant (cons (cons bud (cons nil (cons nil bud))) (cons (cons bud bud) (cons (plant (cons nil (cons bud (cons nil (cons (plant (cons nil (plant (plant bud)))) (cons nil (cons (plant (plant (plant (plant (plant (plant (cons nil (cons nil (plant (cons (plant (plant (cons (plant (plant bud)) (cons nil (plant (cons nil (cons nil bud))))))) (cons (cons nil (plant (cons (cons nil bud) (plant (plant (plant (cons nil bud))))))) (cons (plant bud) (cons (cons (cons nil bud) (plant bud)) (plant (plant bud))))))))))))))) (plant (cons (cons nil (plant (cons bud (plant (cons nil bud))))) bud))))))))) (cons nil (plant (cons nil (cons bud (cons nil bud))))))))) bud) bud)))) (plant (cons nil bud)))))))))

set_option maxRecDepth 8192 in
private theorem reached105 : reg 105=checkpoint105 := by
  rw [←walk_correct 15 90]; rw [reached90]
  apply same_eq
  decide +kernel

private def checkpoint120 : SExp := (cons bud (plant (cons bud (cons (cons nil bud) (plant (cons nil (cons nil (plant (cons nil (plant (cons nil (cons (plant (cons nil (cons nil bud))) (plant (cons bud (cons (plant (plant (plant (cons (cons nil (plant (plant (cons bud (plant (cons nil bud)))))) (plant (plant (cons nil (cons bud (cons (plant (cons (cons bud (plant (plant (cons (plant (cons nil (cons (cons (plant (cons (cons nil (cons bud (plant (plant bud)))) (cons (plant (plant (cons bud bud))) (cons nil bud)))) (plant bud)) (cons nil bud)))) (cons nil (cons nil (plant (cons nil (cons nil (cons nil bud)))))))))) (plant (cons nil (cons (plant (cons nil bud)) bud))))) (cons nil (plant (plant (cons nil (cons nil bud)))))))))))))) (plant (cons nil (cons nil (cons (cons (cons nil (cons (cons nil (cons nil (cons bud (plant (plant (cons nil bud)))))) bud)) (cons nil (cons nil bud))) (cons (cons (cons bud (plant (plant bud))) bud) bud))))))))))))))))))))

set_option maxRecDepth 8192 in
private theorem reached120 : reg 120=checkpoint120 := by
  rw [←walk_correct 15 105]; rw [reached105]
  apply same_eq
  decide +kernel

private def checkpoint135 : SExp := (cons nil (cons bud (cons nil (cons nil (plant (plant (cons nil (cons bud (cons nil (cons (plant (plant (plant (cons (cons (plant (cons nil bud)) (cons nil (cons (cons (cons (cons (cons nil bud) (cons bud bud)) (cons bud bud)) (cons (cons nil (cons (cons nil bud) (cons bud (cons nil (plant (cons bud bud)))))) (cons nil (plant (plant bud))))) (cons nil (cons (cons (cons nil (plant (cons (cons (plant (cons (cons nil (cons (cons nil (cons bud (plant (cons (plant (cons nil bud)) bud)))) bud)) (plant (cons nil (plant (cons (cons bud (cons nil (plant (cons (plant (plant bud)) bud)))) bud)))))) bud) (cons (cons nil (cons nil bud)) (plant bud))))) (cons nil bud)) (cons (cons nil (cons (cons nil bud) (plant (plant bud)))) (cons (plant (cons (cons nil (plant (cons nil (cons nil (plant (cons nil (plant (cons nil (cons nil (plant (plant (cons nil bud)))))))))))) (cons (plant bud) bud))) (plant (cons nil (cons bud bud)))))))))) (cons (plant (plant (plant (plant (plant bud))))) (plant bud)))))) bud))))))))))

set_option maxRecDepth 8192 in
private theorem reached135 : reg 135=checkpoint135 := by
  rw [←walk_correct 15 120]; rw [reached120]
  apply same_eq
  decide +kernel

private def checkpoint150 : SExp := (cons bud (plant (cons (cons nil (cons (cons (cons nil (cons nil (cons nil bud))) (plant (cons nil (cons bud (cons nil (cons (plant (plant (plant (cons (cons nil (plant bud)) (cons (cons nil bud) (plant (cons (plant bud) (cons nil (cons nil (cons nil (cons nil (cons (plant (cons (plant (plant (cons nil bud))) (cons nil (plant (cons nil (plant (cons nil (cons (cons nil (cons nil (cons nil (cons bud (cons nil (cons nil (plant (cons nil (cons (plant (plant (cons (cons nil (plant (cons nil (plant (plant (cons nil bud)))))) (cons (cons bud (cons nil (cons nil (plant (plant (cons nil (cons (cons (cons (plant bud) bud) (cons (cons nil (plant (plant bud))) (plant (cons (cons nil bud) bud)))) (plant (cons nil (plant (plant (cons nil bud)))))))))))) (plant (cons (cons (plant (plant bud)) (cons (cons nil bud) (cons nil (cons nil bud)))) (plant (cons nil bud)))))))) (cons (plant (plant bud)) (plant (cons (cons bud (plant (cons bud (cons (plant bud) (cons (plant bud) (cons nil bud)))))) bud)))))))))))) (cons (plant (plant (cons nil bud))) (cons nil (cons nil (cons nil bud)))))))))))) bud)))))))))))) bud)))))) (cons bud (plant (cons nil (plant bud)))))) bud)))

set_option maxRecDepth 8192 in
private theorem reached150 : reg 150=checkpoint150 := by
  rw [←walk_correct 15 135]; rw [reached135]
  apply same_eq
  decide +kernel

private def checkpoint165 : SExp := (cons nil (cons bud (cons nil (cons (cons (cons (plant (cons bud (plant (plant (plant (cons (cons (plant (cons nil (cons bud bud))) (cons nil bud)) (plant (plant (cons nil (cons bud (cons nil (cons nil (cons nil (plant bud)))))))))))))) (cons (cons nil (plant (cons bud (cons nil bud)))) (cons nil (plant (plant (cons (plant (cons (plant (cons (cons (plant bud) (cons (cons nil (cons (cons bud (cons nil (plant (cons nil (plant bud))))) (plant (cons bud (cons nil (cons nil (cons (cons (cons (plant (plant bud)) (cons nil bud)) bud) (plant (cons nil (cons bud (plant (cons nil (cons (cons nil (plant (cons nil (plant (plant (cons nil (plant (plant (cons bud (cons (plant (plant (cons nil (cons (cons (plant (plant (cons nil (cons (cons (cons nil (plant bud)) (cons bud (plant (cons nil (cons nil bud))))) (plant bud))))) (cons (plant bud) (cons nil (cons nil (cons nil bud))))) (cons nil (cons nil (plant (cons nil bud)))))))) bud)))))))))) (cons nil (plant (cons (cons nil (cons nil bud)) (cons nil (cons nil (cons (cons nil bud) bud))))))))))))))))))) (plant (cons nil (cons nil bud))))) (plant (cons nil (plant (plant (cons nil (plant bud)))))))) (plant bud))) (plant bud))))))) (cons nil (plant bud))) (plant (cons (cons (plant (cons bud bud)) (cons nil bud)) bud))))))

set_option maxRecDepth 8192 in
private theorem reached165 : reg 165=checkpoint165 := by
  rw [←walk_correct 15 150]; rw [reached150]
  apply same_eq
  decide +kernel

private def checkpoint180 : SExp := (cons bud (plant (cons (cons bud (cons nil (plant (cons bud bud)))) (cons nil (cons (cons (cons nil (plant (cons bud (cons nil (cons nil bud))))) (cons nil bud)) (cons nil (cons (cons bud (cons (cons (cons (plant (cons (plant (plant (cons bud (cons bud (cons nil (cons (cons (plant (plant bud)) (plant (cons nil (plant (cons nil (plant (cons nil bud))))))) (cons bud bud))))))) bud)) (plant (cons (cons nil (plant bud)) (cons nil (cons nil (cons (cons nil (cons nil (cons (plant (cons nil (cons (cons nil (cons (plant (plant bud)) bud)) (cons (cons bud (cons nil (cons (cons (plant (cons nil (cons nil bud))) bud) (cons (cons (plant (cons (plant bud) bud)) (cons nil (cons nil (cons nil (plant (cons nil (cons (plant (plant (cons nil bud))) (cons (plant (cons (cons nil (cons nil (cons nil bud))) (cons bud bud))) (cons bud (plant (cons bud (cons nil (plant (plant (cons (cons nil (plant (cons (cons (cons (cons (plant (cons nil (cons (cons nil (cons (cons bud (plant bud)) (plant (plant bud)))) (plant (cons (cons nil (plant (cons nil bud))) (cons nil (cons bud (plant (cons nil (cons nil (plant (cons bud bud)))))))))))) bud) bud) (plant (plant bud))) bud))) (cons nil bud)))))))))))))))) (plant (cons (cons nil bud) bud)))))) bud)))) (plant bud)))) (plant bud))))))) bud) (cons nil (cons nil bud)))) (cons nil (plant bud)))))))))

set_option maxRecDepth 8192 in
private theorem reached180 : reg 180=checkpoint180 := by
  rw [←walk_correct 15 165]; rw [reached165]
  apply same_eq
  decide +kernel

private def checkpoint195 : SExp := (cons nil (cons bud (cons (cons (plant bud) bud) (cons nil (cons nil (plant (cons (plant (cons (plant (cons nil (plant (plant (plant (cons nil (cons nil bud))))))) (cons nil (cons nil (cons nil (cons bud (cons nil bud))))))) (plant (plant (plant (cons (cons bud (cons (cons (cons (cons nil (cons (cons nil (plant bud)) (plant (cons nil (cons (cons (plant (plant (cons nil (cons nil (cons nil (cons nil (plant (cons nil bud)))))))) (plant (plant (cons nil (cons (cons nil (plant (cons bud bud))) (plant (cons nil (plant (plant (cons nil (plant bud))))))))))) bud))))) (cons (plant (cons nil bud)) (cons nil (plant (cons bud (plant (cons nil bud))))))) (cons nil (plant (cons (cons (plant (cons bud bud)) bud) (cons (cons bud (cons (cons (cons nil (cons (cons (cons nil (cons nil bud)) (plant (cons (cons nil bud) (plant (cons nil bud))))) (cons nil (cons bud (cons bud bud))))) bud) (cons nil (cons bud (cons (cons (cons (cons nil bud) bud) (cons bud (cons nil bud))) (plant (cons nil (cons nil (cons nil (cons nil (cons (cons nil bud) (cons nil (plant (plant bud)))))))))))))) (cons nil (cons nil (plant (cons (cons nil (cons nil (cons bud (cons nil bud)))) (cons bud (cons (cons (cons nil bud) (cons bud bud)) (plant (cons nil (cons nil bud)))))))))))))) (plant (cons nil (cons nil (cons nil (cons nil (cons (plant (plant (cons nil (plant bud)))) (plant (cons (plant (cons nil bud)) (plant (cons bud (cons nil (plant (cons nil (cons bud (cons bud bud))))))))))))))))) (cons bud bud))))))))))))

set_option maxRecDepth 8192 in
private theorem reached195 : reg 195=checkpoint195 := by
  rw [←walk_correct 15 180]; rw [reached180]
  apply same_eq
  decide +kernel

private def checkpoint210 : SExp := (cons bud (plant (cons (cons nil (cons nil (cons (cons (cons (cons (cons nil (cons bud (plant bud))) (plant bud)) bud) (cons (plant (cons (cons bud (plant (cons nil (cons nil (cons nil (cons (plant bud) (cons nil bud))))))) (cons (plant bud) bud))) (cons (plant (cons bud (cons (cons nil (cons (cons nil (plant (cons nil (cons nil (plant bud))))) bud)) (plant (cons bud (cons (cons (plant (cons (plant (cons bud (plant (cons nil (cons (plant bud) (cons nil (cons bud bud))))))) (plant (cons bud (cons (cons nil (cons nil (plant (plant bud)))) (cons (cons nil bud) (cons nil (cons (cons nil (cons (cons nil (plant bud)) (cons (cons nil (cons nil bud)) (cons nil (cons bud bud))))) bud)))))))) (cons (plant (cons nil (cons bud (plant (plant (cons bud (cons (cons (cons (plant (plant bud)) (plant bud)) bud) (cons (plant (plant bud)) (cons nil (cons bud (cons bud (cons (cons nil bud) (cons nil (cons nil (cons nil (cons nil (plant (plant (cons nil (cons nil (cons (plant (cons nil (cons bud (cons bud (plant (plant (cons (plant bud) (plant (cons (cons nil (plant (cons (plant (plant bud)) bud))) (plant bud)))))))))) (plant (plant bud))))))))))))))))))))))) (cons bud bud))) (plant (plant (cons nil (plant (cons nil (cons nil (cons bud (cons (cons nil (plant (cons (cons bud bud) (cons (cons nil (cons nil bud)) (cons (cons (cons (plant (cons nil bud)) (cons nil bud)) (cons nil (cons nil (plant (cons nil (cons bud bud)))))) bud))))) (cons nil (cons nil bud)))))))))))))))) (cons nil (cons (plant bud) (cons nil (plant bud))))))) bud))) bud)))

set_option maxRecDepth 8192 in
private theorem reached210 : reg 210=checkpoint210 := by
  rw [←walk_correct 15 195]; rw [reached195]
  apply same_eq
  decide +kernel

private def checkpoint225 : SExp := (cons nil (cons bud (cons nil (cons nil (plant (cons bud (cons (cons nil (cons bud bud)) (cons nil (cons (plant (cons (cons nil (plant (cons bud (cons nil (plant bud))))) (cons (cons bud (cons (cons (plant bud) bud) (cons nil (plant (cons bud (cons nil (cons nil (cons (cons nil bud) bud)))))))) (cons (cons nil (plant (cons nil (cons (cons nil (cons bud (plant (cons (plant (cons (plant (plant (cons bud (cons (cons (cons nil (cons nil (cons bud (cons nil (cons (cons nil (cons (cons nil (cons (cons nil (plant (cons (plant (cons bud (plant bud))) (plant (plant bud))))) (plant (cons nil bud)))) (cons (plant (cons nil (cons nil (cons bud bud)))) (cons (cons (cons nil (cons nil (cons (cons (plant (cons nil (cons (plant bud) (cons nil (plant (plant (plant bud))))))) bud) bud))) bud) (cons bud (cons (cons nil bud) (cons nil (plant (cons nil (cons nil bud)))))))))) bud))))) (cons (cons (plant (cons (plant (cons nil (cons nil bud))) (cons nil bud))) (cons nil (cons nil (cons (cons nil (plant (cons nil (cons nil (plant (plant (plant (cons bud (cons nil (plant (cons bud (plant (cons (cons nil (cons nil (cons nil (cons nil (cons nil (cons bud (cons nil bud))))))) (cons nil (cons bud bud))))))))))))))) (plant (cons nil (plant (cons nil (plant bud))))))))) (cons nil bud))) bud)))) bud)) (cons nil (plant (cons (cons nil (cons (cons (cons nil (plant (cons nil bud))) (cons nil (plant bud))) (cons (cons (cons nil (plant (cons nil (cons nil (plant (plant (plant (plant bud)))))))) (plant bud)) (cons nil (plant bud))))) (plant bud)))))))) (cons nil (plant (cons nil (cons nil bud)))))))) (cons (plant (cons nil (plant bud))) (cons nil (cons (plant (cons nil (plant (cons nil (plant (plant bud)))))) (cons nil (cons nil bud))))))))) bud)))))))))

set_option maxRecDepth 8192 in
private theorem reached225 : reg 225=checkpoint225 := by
  rw [←walk_correct 15 210]; rw [reached210]
  apply same_eq
  decide +kernel

private def checkpoint240 : SExp := (cons bud (plant (cons nil (cons nil (cons nil (cons (cons bud (cons bud (cons (cons nil bud) (cons (cons bud (cons nil (cons nil (cons (cons nil (cons (cons nil (cons nil (plant bud))) (cons bud (plant (cons bud (plant (plant (cons (cons bud (plant (cons nil (cons nil (cons bud bud))))) (cons nil (plant (plant (plant (cons nil (cons nil (cons (plant bud) (cons (cons (cons nil (cons (plant bud) (cons nil bud))) (plant (plant (cons (plant (cons (cons nil (cons nil (cons (cons nil (cons nil (cons nil (plant (cons (cons nil (cons nil (cons nil bud))) (plant (cons (cons (plant (cons nil (plant (cons nil (plant (cons nil bud)))))) (plant (plant bud))) (plant bud)))))))) (plant (cons bud (cons (plant (plant (cons (cons (plant bud) (cons nil (cons nil bud))) (plant (cons nil (plant (plant (cons nil (cons (cons nil bud) (cons nil (cons (cons (cons nil (plant (cons nil (cons nil (plant (cons nil bud)))))) (cons bud (cons (plant bud) bud))) (cons nil bud)))))))))))) (cons (cons (cons nil bud) (cons (cons (plant (plant bud)) (plant (cons (plant (plant (cons nil (cons (cons nil (cons (cons (cons nil (cons nil (plant (plant (cons nil (cons nil (cons nil (cons nil (cons nil bud))))))))) (cons nil (cons (cons nil (cons nil bud)) bud))) (cons nil (cons bud bud)))) (cons nil (plant bud)))))) (plant (plant bud))))) (plant (cons (plant (cons nil bud)) bud)))) (plant (cons (cons (cons nil bud) (cons bud (plant (cons bud (cons nil (plant (cons bud (plant (cons (cons nil (plant bud)) bud))))))))) (cons (cons nil (cons nil (plant (plant (plant (plant (plant (cons nil bud)))))))) bud)))))))))) bud)) (plant (cons (cons nil bud) (plant (cons nil (plant (cons nil bud)))))))))) (cons nil (cons (cons nil (cons (cons nil bud) (cons nil (cons nil (cons nil (plant (cons nil bud))))))) (cons nil (cons bud bud)))))))))))))))))))) bud)))) (plant bud))))) bud))))))

set_option maxRecDepth 8192 in
private theorem reached240 : reg 240=checkpoint240 := by
  rw [←walk_correct 15 225]; rw [reached225]
  apply same_eq
  decide +kernel

private def checkpoint255 : SExp := (cons nil (cons bud (cons (cons nil (cons nil (cons nil (plant (plant (cons bud (cons nil (plant (cons (cons nil (cons (plant bud) bud)) (cons nil (cons (cons nil (plant (cons (cons (cons nil (cons (plant (cons nil (cons bud (cons nil (cons bud (cons (cons nil bud) bud)))))) (cons (plant (cons bud (cons nil (cons nil (cons nil (plant (cons nil bud))))))) (cons (cons bud (plant (cons (plant (cons nil (cons nil (cons bud (plant (cons (plant (plant (cons nil bud))) (cons nil bud))))))) bud))) (cons (plant (cons (cons bud (plant (cons (cons (cons bud (cons (cons (cons bud bud) (plant (cons bud (cons bud (cons bud (cons nil (cons (cons (cons (cons nil (cons (plant (cons nil (plant bud))) bud)) bud) bud) (cons nil (cons nil bud))))))))) (plant (cons bud (plant (plant (cons nil bud))))))) (plant (cons nil bud))) (cons (cons nil (plant (cons bud (cons (cons (plant bud) bud) (cons (plant (cons nil (cons (plant (plant (plant (cons nil (cons bud (cons nil (cons nil bud))))))) (cons (cons nil (plant bud)) (plant (plant (plant bud))))))) (cons nil (cons nil (plant (plant bud))))))))) (cons (plant (plant (cons nil (cons (cons (cons nil (cons (plant bud) bud)) (cons bud (cons nil (cons nil (plant bud))))) (plant (plant bud)))))) bud))))) (cons nil (cons nil (cons (cons (cons nil (cons nil bud)) (cons nil (cons (cons bud bud) (plant (plant (cons nil (cons nil bud))))))) bud))))) (plant bud)))))) (cons (plant (plant (plant (plant bud)))) (cons (cons nil (plant (cons nil (cons (plant (plant (cons bud (cons nil (plant (plant (cons nil bud))))))) (cons bud (plant (cons (plant (plant (plant (cons nil bud)))) (plant (cons (cons bud (cons nil bud)) (cons nil (cons (plant (plant bud)) (plant (cons nil bud))))))))))))) (cons nil (plant bud))))) (cons (cons (cons nil (plant bud)) (cons (plant bud) bud)) (cons bud (plant (plant (plant bud)))))))) (cons nil bud)))))))))))) bud)))

set_option maxRecDepth 8192 in
private theorem reached255 : reg 255=checkpoint255 := by
  rw [←walk_correct 15 240]; rw [reached240]
  apply same_eq
  decide +kernel

private def checkpoint270 : SExp := (cons bud (plant (cons (cons (cons nil (cons (cons bud (plant bud)) (cons nil (cons (plant (plant (cons bud bud))) (cons nil bud))))) (plant (cons nil (cons nil (cons (plant (cons (plant (cons nil (plant (cons (cons nil (plant (cons (cons (plant (cons (cons (cons bud bud) (plant (cons (cons bud (cons nil (cons (cons (cons nil (plant bud)) (plant (plant (cons bud bud)))) (cons (cons (cons (cons bud (plant (plant (cons nil bud)))) (cons (cons nil bud) (cons nil (plant (plant bud))))) bud) (cons bud (cons nil (plant (plant (plant (cons (cons nil (cons (plant bud) (cons (plant (cons nil (plant (plant (cons nil (cons nil (cons nil (cons bud (plant (cons (plant (cons nil (cons (cons nil (plant (cons (cons nil (plant (cons bud (cons nil (cons nil bud))))) (cons bud (cons (plant bud) (plant bud)))))) (cons bud bud)))) (plant (cons nil bud)))))))))))) (cons nil bud)))) (cons nil (plant bud)))))))))))) bud))) (cons (plant (cons (cons nil (plant (cons (plant (cons bud bud)) (cons (cons nil (plant bud)) (plant (cons nil (plant bud))))))) bud)) (cons nil (plant (cons nil (cons bud (cons nil (cons nil (plant (cons nil (plant (plant (plant (cons nil (cons nil (cons (cons bud (plant (cons (cons (plant (cons (cons bud bud) bud)) bud) (cons bud (cons nil (cons bud bud)))))) (cons (plant (cons (plant bud) bud)) (cons nil (cons nil (plant (cons (cons nil bud) (plant (cons (cons nil bud) (plant bud))))))))))))))))))))))))) (cons (cons nil bud) (plant bud))) (plant (cons nil bud))))) (plant (plant (cons (cons (cons (cons nil bud) bud) (cons (plant bud) (cons nil (plant (plant bud))))) (plant (plant (cons bud (plant (cons (plant (cons nil (cons nil (plant bud)))) (cons nil (cons (cons (cons nil (plant (plant bud))) (plant (cons (plant (cons (cons bud bud) (plant (plant (plant (cons (plant (cons nil (plant (cons nil (cons (plant bud) bud))))) bud)))))) bud))) (cons nil (cons nil (cons nil (cons nil (cons nil bud))))))))))))))))))) bud)) bud))))) (plant (plant (cons nil bud))))))

set_option maxRecDepth 8192 in
private theorem reached270 : reg 270=checkpoint270 := by
  rw [←walk_correct 15 255]; rw [reached255]
  apply same_eq
  decide +kernel

private def checkpoint285 : SExp := (cons nil (cons bud (plant (cons (cons (plant (cons (cons nil (plant (plant (cons nil (cons nil (cons (cons bud (cons nil bud)) (cons (cons nil bud) (plant (plant (cons (cons nil (cons (cons nil (cons nil bud)) (plant (plant (cons nil (cons nil (plant bud))))))) bud)))))))))) (cons (plant bud) (plant (cons (cons (plant bud) (cons (cons bud (plant bud)) (cons nil bud))) (cons (cons nil (cons (cons (plant (cons (cons nil (plant (plant (cons nil (cons nil (cons nil (plant bud))))))) bud)) bud) (cons nil (cons nil bud)))) (cons (cons (cons (cons nil (cons nil (cons (plant (cons nil (plant (cons (plant (cons (cons nil (cons nil (cons (plant (plant (cons nil (cons nil bud)))) (cons (plant (plant bud)) (cons nil bud))))) (cons (plant (cons (cons (plant bud) (cons nil (cons nil (cons (cons (cons (cons nil (cons nil (cons nil bud))) bud) bud) (cons nil (cons (cons (cons nil (plant bud)) bud) bud)))))) (plant (cons bud bud)))) (cons nil bud)))) bud)))) (cons bud (cons (cons nil bud) (cons nil (plant bud))))))) (cons nil (plant (cons nil (plant (cons bud bud)))))) (cons (cons nil (plant bud)) (cons nil (cons (plant (cons nil (cons (plant (cons (cons (plant (cons (cons nil bud) (plant bud))) bud) (cons (plant (plant (cons nil (cons (plant (cons nil (cons nil (cons nil bud)))) bud)))) (cons (cons nil bud) (cons nil (cons (plant (plant bud)) (plant (cons nil (cons (cons nil (cons nil bud)) bud))))))))) bud))) (plant (plant (cons nil (cons nil (cons nil (cons (cons (cons nil (plant (plant (cons (cons nil bud) bud)))) bud) (cons nil (cons (cons nil (cons nil bud)) (cons (cons bud (cons (plant (cons (plant (cons nil (plant (cons nil bud)))) (cons nil (cons nil bud)))) (cons (plant bud) (cons (cons nil bud) (plant (cons nil (cons bud bud))))))) (cons nil (plant (cons nil (plant (cons (plant (plant (plant (cons (plant (cons nil (cons nil (cons nil (cons nil (cons nil bud)))))) (cons bud (plant bud)))))) (cons bud (cons nil (plant (plant (cons nil (plant bud)))))))))))))))))))))))) (cons nil (plant (plant (cons nil (cons (cons bud (plant (plant (cons nil (cons nil (plant bud)))))) bud)))))))))))) (cons nil (cons (plant (cons bud (cons nil bud))) (cons nil bud)))) bud))))

set_option maxRecDepth 8192 in
private theorem reached285 : reg 285=checkpoint285 := by
  rw [←walk_correct 15 270]; rw [reached270]
  apply same_eq
  decide +kernel

private def checkpoint300 : SExp := (cons bud (plant (cons (cons nil (cons (cons nil (cons (cons (cons bud (cons nil bud)) bud) (cons nil (cons nil (cons nil (cons (cons bud (cons (cons nil (cons (cons nil bud) bud)) bud)) (cons nil (cons (plant (cons (plant (cons nil (cons (cons (cons nil bud) (plant bud)) (cons (plant bud) bud)))) (cons (cons (cons nil bud) bud) (plant (plant bud))))) (cons bud (plant (cons (cons nil (cons (cons nil (plant (cons nil (cons nil (cons nil (cons (plant (cons (cons nil (cons nil (cons nil (plant bud)))) (cons bud (cons nil (cons nil (plant bud)))))) (cons bud (cons nil (cons (cons nil (cons bud (cons (cons nil (cons bud bud)) bud))) (plant (plant bud))))))))))) (plant (cons (cons bud (cons bud bud)) (cons nil bud))))) (plant (plant (plant (cons (cons (cons (plant (plant (plant bud))) (plant (plant (cons bud (cons (cons nil bud) (cons (cons nil (cons (plant (plant (plant (cons nil (cons nil bud))))) bud)) bud)))))) (cons (cons nil (cons (plant bud) (cons nil (cons bud (plant (plant (cons bud bud))))))) (plant (plant bud)))) (cons bud (cons nil (plant (cons nil (cons (cons bud (cons nil bud)) (cons bud bud))))))))))))))))))))) (cons (cons (cons nil (plant (plant (cons (cons (cons nil (plant (cons nil bud))) (plant (cons bud bud))) (cons (plant (cons nil (cons (cons nil (cons nil bud)) (plant (plant (plant (cons bud (plant (cons nil (plant bud)))))))))) (cons nil (cons nil (cons nil (cons (cons nil bud) (plant (cons nil (plant (cons (plant (cons nil bud)) (cons (cons nil (plant (cons (plant (plant (cons nil (cons nil (cons nil bud))))) (cons (cons (cons (cons (cons (plant bud) (cons nil (cons nil bud))) (plant bud)) (cons nil (plant (cons nil bud)))) (plant (cons nil (cons (cons nil (cons nil (plant (plant bud)))) (cons bud (cons (cons (cons nil (plant bud)) (cons (cons nil bud) (cons nil (cons nil (cons nil (cons (plant (cons nil (cons nil bud))) (cons nil bud))))))) (cons (cons nil bud) bud))))))) (cons nil (cons nil (cons nil bud))))))) (cons bud (cons nil bud)))))))))))))))) (cons (cons (cons bud bud) (cons bud (cons (cons nil (cons (cons nil (plant (cons nil bud))) bud)) (cons bud (cons bud (cons bud (plant (plant bud)))))))) (cons nil (cons nil bud)))) (cons (cons nil bud) bud)))) (plant bud))))

set_option maxRecDepth 8192 in
private theorem reached300 : reg 300=checkpoint300 := by
  rw [←walk_correct 15 285]; rw [reached285]
  apply same_eq
  decide +kernel

private def checkpoint315 : SExp := (cons nil (cons bud (cons (cons nil (cons (plant bud) (cons (cons nil (cons bud (cons nil bud))) (plant (cons bud bud))))) (plant (cons nil (cons nil (cons nil (cons nil (plant (cons (cons nil (cons nil (cons nil bud))) (cons nil (plant (cons (cons nil bud) (cons nil (cons bud (cons (cons (cons (cons (cons (cons (cons (cons (cons nil (cons nil (cons nil bud))) (cons bud (plant bud))) bud) (plant (cons (cons nil (cons bud (cons nil (cons (cons bud (cons nil (plant (cons bud (cons bud (cons nil (cons nil (cons bud (cons nil bud))))))))) (cons nil (plant bud)))))) (plant bud)))) (plant (cons (cons (cons (plant bud) (plant (cons nil (plant bud)))) (plant (plant (cons (cons nil bud) (cons bud (cons (cons (cons bud (cons bud (cons bud bud))) bud) bud)))))) (plant (cons nil bud))))) (cons (cons bud (cons nil (cons nil (cons nil (plant (cons (cons (cons (plant bud) (cons (plant (cons (cons nil (cons nil (cons nil (cons (cons nil bud) (plant bud))))) (plant (cons nil (cons (cons nil (cons bud (plant (cons nil (cons nil (cons (plant (plant (plant bud))) (cons (cons (cons bud (plant (plant bud))) bud) (cons nil bud)))))))) (plant (cons (cons bud (cons nil (cons (plant (cons bud bud)) (plant bud)))) (cons (plant (cons nil bud)) (plant (plant (cons nil bud))))))))))) (cons nil (cons nil (cons nil (cons bud bud)))))) (cons nil (cons nil (cons (plant bud) bud)))) (cons nil (cons bud bud)))))))) (plant (cons (cons nil (plant (cons (plant bud) (cons (plant (cons nil (cons (cons (cons nil (cons nil (cons nil (cons nil bud)))) (cons nil (plant (cons nil (plant (cons nil bud)))))) (cons bud bud)))) (cons bud (cons (cons bud (plant (cons (cons nil (cons nil bud)) bud))) (cons nil (cons (plant (plant (cons (cons nil (cons bud (cons (cons bud (cons (plant (plant (cons nil (cons (plant bud) bud)))) (plant (cons (plant (cons (cons nil (plant bud)) (plant (cons (cons nil (cons nil (cons (plant (cons nil (cons (cons (cons nil bud) (cons bud (cons nil bud))) (plant bud)))) (cons (cons bud bud) bud)))) bud)))) bud)))) (plant (cons bud (cons nil (plant bud))))))) (cons nil (plant (plant bud)))))) bud)))))))) (plant bud))))) (cons nil bud)) (plant (cons nil (cons (plant (plant (cons nil (cons (plant (cons (cons bud (plant (plant (cons bud bud)))) bud)) bud)))) bud)))) bud))))))))))))))))

set_option maxRecDepth 8192 in
private theorem reached315 : reg 315=checkpoint315 := by
  rw [←walk_correct 15 300]; rw [reached300]
  apply same_eq
  decide +kernel

private def checkpoint330 : SExp := (cons bud (plant (cons (cons (cons (cons nil bud) (cons nil bud)) (plant (cons nil (cons nil (cons (cons (cons (cons nil bud) bud) (plant (cons (cons nil (plant (plant (cons (cons nil (cons (plant bud) (plant (cons nil (cons nil (cons nil (plant (cons nil (cons nil bud))))))))) (cons nil (cons bud (cons (cons bud bud) (cons bud (cons nil (cons (plant (plant (cons (cons nil (cons (cons (cons nil bud) (cons (cons nil (plant (plant (plant (plant (plant (cons nil (cons (plant bud) bud)))))))) (plant (plant (plant (plant (cons nil (plant bud)))))))) (plant (cons (plant bud) bud)))) (cons (cons nil bud) bud)))) (plant (cons (cons (cons nil (cons nil (cons nil (plant (cons (cons bud (cons (cons (plant bud) (cons (plant (plant (cons (cons (plant (plant (cons (cons bud (cons nil (cons (cons (cons bud bud) bud) (cons nil (cons (cons (cons (cons nil bud) (cons nil (cons nil bud))) (plant (cons (plant bud) (plant bud)))) (plant bud)))))) bud))) bud) (cons (cons nil (cons nil (cons (cons (plant bud) (cons nil (cons nil (cons (plant (cons nil (plant (plant bud)))) (plant (plant bud)))))) (cons (plant (cons nil bud)) (cons (cons (plant bud) (plant (cons (cons (cons nil (cons (cons nil (cons nil (cons nil (plant (cons nil (cons nil (cons nil bud))))))) (plant (cons (cons bud bud) bud)))) (cons nil (plant (cons nil (cons (cons nil (plant (cons (cons nil bud) (cons nil (plant (cons nil (cons nil (plant (cons (plant bud) (plant bud)))))))))) (cons nil bud)))))) bud))) bud))))) (plant (plant bud)))))) (cons bud (plant bud)))) (cons bud bud))) (cons bud (cons (cons nil (cons (cons nil bud) (plant (plant (cons (plant (cons (plant (cons nil (cons nil (plant (plant (cons nil (plant (cons (plant bud) bud)))))))) bud)) (cons (plant (cons bud (cons (cons (cons nil (cons nil (plant (cons nil bud)))) (plant (plant (cons (plant (cons nil (cons (cons bud bud) (cons bud bud)))) (plant (cons (cons nil (cons (cons nil (plant bud)) (plant (cons nil bud)))) (cons (cons (plant (plant (cons nil (plant (cons nil bud))))) bud) bud))))))) bud))) (plant bud))))))) (cons nil (cons nil (cons (plant bud) bud)))))))))) bud) (cons (plant (plant (cons bud (cons (cons (cons (cons nil bud) (cons (plant bud) bud)) (cons nil (plant (plant (cons bud (cons nil (plant (cons (plant (cons nil (cons nil (cons bud (plant (plant bud)))))) (plant bud))))))))) (plant bud))))) bud))))))))))))) bud))) (cons nil (cons nil bud))))))) (plant (cons nil bud)))))

set_option maxRecDepth 8192 in
private theorem reached330 : reg 330=checkpoint330 := by
  rw [←walk_correct 15 315]; rw [reached315]
  apply same_eq
  decide +kernel

private theorem initial : tag (reg 330)=true := by rw [reached330]; rfl

theorem stable_from (m : ℕ) (hm : 165 ≤ m) : ∃ x y z, reg (2*m)=pat x y z := by
  induction m,hm using Nat.le_induction with
  | base => exact tag_pat _ initial
  | succ m hm ih =>
    obtain ⟨x,y,z,h⟩ := ih
    rw [show 2*(m+1)=2*m+2 by omega,reg,reg,h]
    exact stable x y z

def orbit : ℕ → SExp
  | 0 => plant (plant bud)
  | n+1 => a122237 (orbit n)

private theorem orbit_iter (n : ℕ) : orbit n = a122237^[n] (plant (plant bud)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit,Function.iterate_succ_apply',ih]

private theorem orbit_size (n : ℕ) : (orbit n).size=n+3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [orbit,a122237,a057548,SExp.size,tr_size,ih]

private theorem pair_orbit (j : ℕ) : ∃ b, orbit (2*j)=plant (cons (reg j) b) := by
  induction j with
  | zero => exact ⟨nil,rfl⟩
  | succ j ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨x,y,h⟩ : ∃ x y, reg j=cons x y := by
      have hs := reg_size j
      cases he : reg j with
      | nil => simp [he,SExp.size] at hs
      | cons x y => exact ⟨_,_,rfl⟩
    obtain ⟨u,v,hv⟩ := tr_cons b nil
    rw [show 2*(j+1)=2*j+1+1 by omega,orbit,orbit,hb,reg,h]
    simp only [a122237,a057548,plant,step,a082358,hv]
    exact ⟨_,rfl⟩

private theorem bits_len (a : SExp) : a.bits.length = 2*a.size := by
  induction a <;> simp_all [SExp.bits,SExp.size] <;> omega

private theorem bits_small (a : SExp) : ∀ i ∈ a.bits, i<2 := by
  induction a with
  | nil => simp [SExp.bits]
  | cons x y hx hy =>
    intro i hi
    simp only [SExp.bits,List.mem_append,List.mem_singleton] at hi
    rcases hi with ((rfl | hi) | rfl) | hi
    · decide
    · exact hx _ hi
    · decide
    · exact hy _ hi

private theorem digits_tree (a : SExp) : (Nat.digits 2 a.toNat).reverse = a.bits := by
  unfold SExp.toNat
  rw [Nat.digits_ofDigits _ (by decide),List.reverse_reverse]
  · intro i hi; exact bits_small _ _ (List.mem_reverse.mp hi)
  · intro h
    cases a with
    | nil => exact (h rfl).elim
    | cons a b => simp [SExp.bits]

private theorem row (n : ℕ) : (Nat.digits 2 (a179757 (n+1))).reverse = (orbit n).bits := by
  simpa [a179757,a179756Tree,orbit_iter,bud,plant] using digits_tree (orbit n)

private abbrev rows (n : ℕ) := (List.range' 1 n).flatMap (fun j => (Nat.digits 2 (a179757 j)).reverse)

private theorem rows_len (n : ℕ) : (rows n).length=n*(n+5) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold rows at *
    rw [List.range'_1_concat,List.flatMap_append,List.length_append,ih]
    simp [Nat.add_comm 1 n,row,bits_len,orbit_size]
    ring

private theorem column (n : ℕ) : a179830 (n+1) = (orbit n).bits.getD n 0 := by
  let k := (n+1+2)^2-8
  have hk : k = n*(n+5)+n+1 := by
    dsimp [k]
    rw [show (n+1+2)^2=n*(n+5)+n+9 by ring]
    omega
  have hk' : n+1 ≤ k := by omega
  change (rows k).getD (k-1) 0 = _
  have split : List.range' 1 k = (List.range' 1 n ++ [n+1]) ++ List.range' (1+(n+1)) (k-(n+1)) := by
    conv_lhs => rw [show k=(n+1)+(k-(n+1)) by omega,←List.range'_append]
    simp [List.range'_1_concat,Nat.add_comm,Nat.add_assoc]
  unfold rows
  rw [split,List.flatMap_append,List.flatMap_append]
  simp only [List.flatMap_singleton,row]
  rw [List.getD_append]
  · rw [List.getD_append_right]
    · change (orbit n).bits.getD (k-1-(rows n).length) 0 = _
      rw [rows_len,hk]
      congr 1 <;> omega
    · change (rows n).length ≤ k-1; rw [rows_len]; omega
  · change k-1 < ((rows n)++(orbit n).bits).length
    rw [List.length_append,rows_len,bits_len,orbit_size]; omega

private theorem pat_suffix (x y z : SExp) :
    ∃ p : List ℕ, (pat x y z).bits = p ++ [1,0,0,0] := by
  refine ⟨[1,1,0,0,1,1] ++ (cons x (cons y z)).bits ++ [0,1,1,0],?_⟩
  simp [pat,plant,bud,SExp.bits,List.append_assoc]

theorem bit_one (m : ℕ) (hm : 165 ≤ m) : a179831 m=1 := by
  obtain ⟨b,hb⟩ := pair_orbit (2*m)
  rw [show 2*(2*m)=4*m by omega] at hb
  obtain ⟨x,y,z,hs⟩ := stable_from m hm
  obtain ⟨p,hp⟩ := pat_suffix x y z
  have hl := bits_len (reg (2*m))
  rw [reg_size,hs,hp] at hl
  simp only [List.length_append,List.length_cons,List.length_nil] at hl
  unfold a179831
  rw [column,hb,hs]
  have he : (plant (cons (pat x y z) b)).bits =
      ([1,1]++p) ++ ([1,0,0,0,0]++b.bits++[0]) := by
    change [1] ++ ([1] ++ (pat x y z).bits ++ [0] ++ b.bits) ++ [0] ++ [] = _
    rw [hp]
    simp [List.append_assoc]
  rw [he,List.getD_append_right]
  · have eq : 4*m-([1,1]++p).length=0 := by simp; omega
    rw [eq]; rfl
  · simp; omega

end OMA.Aux179832

theorem OMA.solution : type_of% @OMA.S_oeis_a179832.main := by
  intro m hm
  exact ⟨by omega, OMA.Aux179832.bit_one m hm⟩
