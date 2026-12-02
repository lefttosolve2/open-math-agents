import Mathlib
/-! # Does Kobayashi isometry map preserve complex geodesics?
https://mathoverflow.net/questions/461119

Present domains either in general coordinates, using the disk-chain definition
of Kobayashi distance, or in the standard upper-half-plane product chart,
where the explicit product distance is available. We use curvature -1 units.
-/
namespace OMA.S_mo_461119
abbrev H := UpperHalfPlane
abbrev D := H × H
def Hol {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : H → E) : Prop := ∃ F : ℂ → E, AnalyticOnNhd ℂ F {z | 0 < z.im} ∧ ∀ z : H, F z = f z
inductive Domain where
 | standardProduct
 | chart (n : ℕ) (hn : 0 < n) (U : Set (Fin n → ℂ)) (ho : IsOpen U) (hc : IsConnected U)
def Pt : Domain → Type
 | .standardProduct => D
 | .chart _ _ U _ _ => U
def Disk : (d : Domain) → (H → Pt d) → Prop
 | .standardProduct, g => Hol (fun z => ((g z).1 : ℂ)) ∧ Hol (fun z => ((g z).2 : ℂ))
 | .chart _ _ _ _ _, g => Hol (fun z => (g z).val)
inductive Chain (d : Domain) : Pt d → Pt d → ℝ → Prop where
 | nil (x) : Chain d x x 0
 | step {x r} (g : H → Pt d) (hg : Disk d g) (a b : H) (prev : Chain d x (g a) r) : Chain d x (g b) (r + dist a b)
noncomputable def K : (d : Domain) → Pt d → Pt d → ℝ
 | .standardProduct, x, y => dist (α := D) x y
 | .chart n hn U ho hc, x, y => sInf {r | Chain (.chart n hn U ho hc) x y r}
def CG (d : Domain) (g : H → Pt d) : Prop := (∀ x y, K d (g x) (g y) = dist x y) ∧ Disk d g
def RG (d : Domain) (g : ℝ → Pt d) : Prop := ∀ x y, K d (g x) (g y) = dist x y
theorem main : ∀ (d e : Domain) (f : Pt d ≃ Pt e), (∀ x y, K e (f x) (f y) = K d x y) → ∀ (a b : ℝ → Pt d), RG d a → RG d b →
 (∃ g, CG d g ∧ Set.range a ⊆ Set.range g ∧ Set.range b ⊆ Set.range g) →
 ∃ g, CG e g ∧ Set.range (f ∘ a) ⊆ Set.range g ∧ Set.range (f ∘ b) ⊆ Set.range g := by sorry
end OMA.S_mo_461119
