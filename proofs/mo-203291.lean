import OMAStatements.S_mo_203291
import Mathlib

namespace MO203291Aux
open OMA.S_mo_203291

def gE : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3), (3, 6), (4, 5), (4, 6), (5, 6), (7, 8), (7, 9), (7, 14), (8, 9), (8, 10), (8, 11), (8, 12), (8, 13), (8, 14), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14)]

def hE : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 5), (0, 6), (1, 2), (1, 3), (1, 6), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6)]

def gB (u v : Fin 15) : Bool := gE.contains (u.val, v.val) || gE.contains (v.val, u.val)

def hB (u v : Fin 7) : Bool := hE.contains (u.val, v.val) || hE.contains (v.val, u.val)

def G : SimpleGraph (Fin 15) where
  Adj u v := gB u v = true
  symm := ⟨fun u v h => by unfold gB at *; rw [Bool.or_comm]; exact h⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (gB u v = true))

def H : SimpleGraph (Fin 7) where
  Adj u v := hB u v = true
  symm := ⟨fun u v h => by unfold hB at *; rw [Bool.or_comm]; exact h⟩
  loopless := ⟨by decide⟩

instance : DecidableRel H.Adj := fun u v => inferInstanceAs (Decidable (hB u v = true))

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem certGG : ∀ a0 : Fin 15, ∀ a1 : Fin 15, gB a1 a0 = true → ∀ a2 : Fin 15, gB a2 a0 = true → gB a2 a1 = true → ∀ a3 : Fin 15, gB a3 a1 = true → gB a3 a2 = true → ∀ a4 : Fin 15, gB a4 a0 = true → ∀ a5 : Fin 15, gB a5 a0 = true → gB a5 a4 = true → ∀ a6 : Fin 15, gB a6 a3 = true → gB a6 a4 = true → gB a6 a5 = true → ∀ a7 : Fin 15, ∀ a8 : Fin 15, gB a8 a7 = true → ∀ a9 : Fin 15, gB a9 a7 = true → gB a9 a8 = true → ∀ a10 : Fin 15, gB a10 a8 = true → gB a10 a9 = true → ∀ a11 : Fin 15, gB a11 a8 = true → gB a11 a10 = true → ∀ a12 : Fin 15, gB a12 a8 = true → gB a12 a11 = true → ∀ a13 : Fin 15, gB a13 a8 = true → gB a13 a12 = true → ∀ a14 : Fin 15, gB a14 a7 = true → gB a14 a8 = true → gB a14 a13 = true → Function.Injective ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14] := by
  decide

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem certHH : ∀ a0 : Fin 7, ∀ a1 : Fin 7, hB a1 a0 = true → ∀ a2 : Fin 7, hB a2 a0 = true → hB a2 a1 = true → ∀ a3 : Fin 7, hB a3 a1 = true → hB a3 a2 = true → ∀ a4 : Fin 7, hB a4 a2 = true → hB a4 a3 = true → ∀ a5 : Fin 7, hB a5 a0 = true → hB a5 a3 = true → hB a5 a4 = true → ∀ a6 : Fin 7, hB a6 a0 = true → hB a6 a1 = true → hB a6 a4 = true → hB a6 a5 = true → Function.Injective ![a0, a1, a2, a3, a4, a5, a6] := by
  decide

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem certGH : ∀ a7 : Fin 7, ∀ a8 : Fin 7, hB a8 a7 = true → ∀ a9 : Fin 7, hB a9 a7 = true → hB a9 a8 = true → ∀ a10 : Fin 7, hB a10 a8 = true → hB a10 a9 = true → ∀ a11 : Fin 7, hB a11 a8 = true → hB a11 a10 = true → ∀ a12 : Fin 7, hB a12 a8 = true → hB a12 a11 = true → ∀ a13 : Fin 7, hB a13 a8 = true → hB a13 a12 = true → ∀ a14 : Fin 7, hB a14 a7 = true → hB a14 a8 = true → hB a14 a13 = true → False := by
  decide

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem certHG : ∀ a0 : Fin 15, ∀ a1 : Fin 15, gB a1 a0 = true → ∀ a2 : Fin 15, gB a2 a0 = true → gB a2 a1 = true → ∀ a3 : Fin 15, gB a3 a1 = true → gB a3 a2 = true → ∀ a4 : Fin 15, gB a4 a2 = true → gB a4 a3 = true → ∀ a5 : Fin 15, gB a5 a0 = true → gB a5 a3 = true → gB a5 a4 = true → ∀ a6 : Fin 15, gB a6 a0 = true → gB a6 a1 = true → gB a6 a4 = true → gB a6 a5 = true → False := by
  decide

lemma G_core : IsCore G := by
  intro f
  have h := certGG (f 0) (f 1) (f.map_rel (show G.Adj 1 0 by decide)) (f 2) (f.map_rel (show G.Adj 2 0 by decide)) (f.map_rel (show G.Adj 2 1 by decide)) (f 3) (f.map_rel (show G.Adj 3 1 by decide)) (f.map_rel (show G.Adj 3 2 by decide)) (f 4) (f.map_rel (show G.Adj 4 0 by decide)) (f 5) (f.map_rel (show G.Adj 5 0 by decide)) (f.map_rel (show G.Adj 5 4 by decide)) (f 6) (f.map_rel (show G.Adj 6 3 by decide)) (f.map_rel (show G.Adj 6 4 by decide)) (f.map_rel (show G.Adj 6 5 by decide)) (f 7) (f 8) (f.map_rel (show G.Adj 8 7 by decide)) (f 9) (f.map_rel (show G.Adj 9 7 by decide)) (f.map_rel (show G.Adj 9 8 by decide)) (f 10) (f.map_rel (show G.Adj 10 8 by decide)) (f.map_rel (show G.Adj 10 9 by decide)) (f 11) (f.map_rel (show G.Adj 11 8 by decide)) (f.map_rel (show G.Adj 11 10 by decide)) (f 12) (f.map_rel (show G.Adj 12 8 by decide)) (f.map_rel (show G.Adj 12 11 by decide)) (f 13) (f.map_rel (show G.Adj 13 8 by decide)) (f.map_rel (show G.Adj 13 12 by decide)) (f 14) (f.map_rel (show G.Adj 14 7 by decide)) (f.map_rel (show G.Adj 14 8 by decide)) (f.map_rel (show G.Adj 14 13 by decide))
  have e : (f : Fin 15 → Fin 15) = ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14] := by
    funext i; fin_cases i <;> rfl
  rw [e]; exact h

lemma H_core : IsCore H := by
  intro f
  have h := certHH (f 0) (f 1) (f.map_rel (show H.Adj 1 0 by decide)) (f 2) (f.map_rel (show H.Adj 2 0 by decide)) (f.map_rel (show H.Adj 2 1 by decide)) (f 3) (f.map_rel (show H.Adj 3 1 by decide)) (f.map_rel (show H.Adj 3 2 by decide)) (f 4) (f.map_rel (show H.Adj 4 2 by decide)) (f.map_rel (show H.Adj 4 3 by decide)) (f 5) (f.map_rel (show H.Adj 5 0 by decide)) (f.map_rel (show H.Adj 5 3 by decide)) (f.map_rel (show H.Adj 5 4 by decide)) (f 6) (f.map_rel (show H.Adj 6 0 by decide)) (f.map_rel (show H.Adj 6 1 by decide)) (f.map_rel (show H.Adj 6 4 by decide)) (f.map_rel (show H.Adj 6 5 by decide))
  have e : (f : Fin 7 → Fin 7) = ![f 0, f 1, f 2, f 3, f 4, f 5, f 6] := by
    funext i; fin_cases i <;> rfl
  rw [e]; exact h

lemma G_not_H : ¬ Nonempty (G →g H) := by
  rintro ⟨f⟩
  exact certGH (f 7) (f 8) (f.map_rel (show G.Adj 8 7 by decide)) (f 9) (f.map_rel (show G.Adj 9 7 by decide)) (f.map_rel (show G.Adj 9 8 by decide)) (f 10) (f.map_rel (show G.Adj 10 8 by decide)) (f.map_rel (show G.Adj 10 9 by decide)) (f 11) (f.map_rel (show G.Adj 11 8 by decide)) (f.map_rel (show G.Adj 11 10 by decide)) (f 12) (f.map_rel (show G.Adj 12 8 by decide)) (f.map_rel (show G.Adj 12 11 by decide)) (f 13) (f.map_rel (show G.Adj 13 8 by decide)) (f.map_rel (show G.Adj 13 12 by decide)) (f 14) (f.map_rel (show G.Adj 14 7 by decide)) (f.map_rel (show G.Adj 14 8 by decide)) (f.map_rel (show G.Adj 14 13 by decide))

lemma H_not_G : ¬ Nonempty (H →g G) := by
  rintro ⟨f⟩
  exact certHG (f 0) (f 1) (f.map_rel (show H.Adj 1 0 by decide)) (f 2) (f.map_rel (show H.Adj 2 0 by decide)) (f.map_rel (show H.Adj 2 1 by decide)) (f 3) (f.map_rel (show H.Adj 3 1 by decide)) (f.map_rel (show H.Adj 3 2 by decide)) (f 4) (f.map_rel (show H.Adj 4 2 by decide)) (f.map_rel (show H.Adj 4 3 by decide)) (f 5) (f.map_rel (show H.Adj 5 0 by decide)) (f.map_rel (show H.Adj 5 3 by decide)) (f.map_rel (show H.Adj 5 4 by decide)) (f 6) (f.map_rel (show H.Adj 6 0 by decide)) (f.map_rel (show H.Adj 6 1 by decide)) (f.map_rel (show H.Adj 6 4 by decide)) (f.map_rel (show H.Adj 6 5 by decide))

def phiF : Fin 15 → Fin 7 := ![0, 1, 2, 3, 5, 6, 4, 0, 0, 0, 0, 0, 0, 0, 0]

lemma side (x y : Fin 15) : G.Adj x y → (x.val < 7 ↔ y.val < 7) := by
  revert x y; decide

lemma phi_hom (x y : Fin 15) : x.val < 7 → G.Adj x y → H.Adj (phiF x) (phiF y) := by
  revert x y; decide

def F (p : Fin 15 × Fin 7) : Fin 15 × Fin 7 := if p.1.val < 7 then (p.1, phiF p.1) else p

lemma F_hom (p q : Fin 15 × Fin 7) (h : (directProduct G H).Adj p q) :
    (directProduct G H).Adj (F p) (F q) := by
  obtain ⟨h1, h2⟩ := h
  by_cases hp : p.1.val < 7
  · have hq : q.1.val < 7 := (side _ _ h1).mp hp
    simp only [F, if_pos hp, if_pos hq]
    exact ⟨h1, phi_hom _ _ hp h1⟩
  · have hq : ¬ q.1.val < 7 := fun hq => hp ((side _ _ h1).mpr hq)
    simp only [F, if_neg hp, if_neg hq]
    exact ⟨h1, h2⟩

lemma not_core : ¬ IsCore (directProduct G H) := by
  intro hc
  have := hc ⟨F, fun {p q} h => F_hom p q h⟩
  have e := @this (0, 0) (0, 1) (by simp [F, phiF])
  simp at e

lemma coprime : DirectCoprime G H := by
  rintro ⟨a, R, ha, _, ⟨b, S, e, _, _⟩, ⟨b', S', e', _, _⟩⟩
  have c1 := Fintype.card_congr e
  have c2 := Fintype.card_congr e'
  simp only [Fintype.card_fin, Fintype.card_prod] at c1 c2
  have d1 : a ∣ 15 := ⟨b, c1⟩
  have d2 : a ∣ 7 := ⟨b', c2⟩
  have : a ∣ Nat.gcd 15 7 := Nat.dvd_gcd d1 d2
  have : a ∣ 1 := by simpa using this
  have := Nat.le_of_dvd one_pos this
  omega

end MO203291Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203291.main) := by
  intro h
  exact MO203291Aux.not_core (h 15 7 MO203291Aux.G MO203291Aux.H MO203291Aux.G_core
    MO203291Aux.H_core MO203291Aux.G_not_H MO203291Aux.H_not_G MO203291Aux.coprime)
