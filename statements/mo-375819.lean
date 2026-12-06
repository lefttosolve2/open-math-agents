import Mathlib
/-! # Relation of KR(X) and K(Y) for a double covering
https://mathoverflow.net/questions/375819

Čech description on a common trivializing cover. A point above a chart has a sheet
label in Bool, and the deck map negates it. Use unitary frames on one sheet and
their Real conjugates on the other. The maps `a` are the resulting changes of frame
upstairs (source sheet label last); the quotient coordinates use conjugation on
the second sheet. `f` is a real orthonormal transition cocycle in chosen frames.
-/
namespace OMA.S_mo_375819
abbrev V (n : ℕ) := Fin n → ℂ

def twist {n : ℕ} (s : Bool) (v : V n) : V n := if s then fun k => star (v k) else v

def unitary {n : ℕ} (g : V n → V n) : Prop := Function.Bijective g ∧ (∀ u v, g (u + v) = g u + g v) ∧ (∀ c : ℂ, ∀ v, g (c • v) = c • g v) ∧ ∀ v, ∑ k, ‖g v k‖ ^ 2 = ∑ k, ‖v k‖ ^ 2

theorem main : ∀ {Y I : Type} [TopologicalSpace Y] (n : ℕ), 0 < n → ∀ (U : I → Set Y), (∀ i, IsOpen (U i)) → (∀ y, ∃ i, y ∈ U i) → ∀ (w : I → I → Y → Bool) (f : I → I → Y → V n → V n),
 (∀ i j, ContinuousOn (w i j) (U i ∩ U j)) →
 (∀ i j k y, y ∈ U i → y ∈ U j → y ∈ U k → w i k y = xor (w i j y) (w j k y)) →
 (∀ i j v, ContinuousOn (fun y => f i j y v) (U i ∩ U j)) →
 (∀ i j y, y ∈ U i → y ∈ U j → Function.Bijective (f i j y) ∧ (∀ u v, f i j y (u+v) = f i j y u + f i j y v) ∧ (∀ r : ℝ, ∀ v, f i j y (r • v) = r • f i j y v) ∧ ∀ v, ∑ k, ‖f i j y v k‖ ^ 2 = ∑ k, ‖v k‖ ^ 2) →
 (∀ i j k y, y ∈ U i → y ∈ U j → y ∈ U k → ∀ v, f i k y v = f i j y (f j k y v)) →
 ((∃ a : I → I → Y → Bool → V n → V n,
 (∀ i j s v, ContinuousOn (fun y => a i j y s v) (U i ∩ U j)) ∧
 (∀ i j y, y ∈ U i → y ∈ U j → ∀ s, unitary (a i j y s)) ∧
 (∀ i j k y, y ∈ U i → y ∈ U j → y ∈ U k → ∀ s v, a i k y s v = a i j y (xor s (w j k y)) (a j k y s v)) ∧
 (∀ i j y, y ∈ U i → y ∈ U j → ∀ s v, a i j y (!s) (twist true v) = twist true (a i j y s v)) ∧
 (∀ i j y, y ∈ U i → y ∈ U j → ∀ s v, f i j y (twist s v) = twist (xor s (w i j y)) (a i j y s v))) ↔
 (∀ i j y, y ∈ U i → y ∈ U j → ∀ c : ℂ, ∀ v, f i j y (c • v) = (if w i j y then star c else c) • f i j y v)) := by sorry
end OMA.S_mo_375819
