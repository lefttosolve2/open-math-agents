import OMAReductions.R_arxiv_2208_08809_R1
import Mathlib

/-!
# Doubling a graph of maximum degree three

Credit: @tyagishubham177
Conjecture: https://arxiv.org/abs/2208.08809
Related subcubic results: https://arxiv.org/abs/2412.04200

A cut gives two sets of opposition constraints, one per shore.
Choose their common coloring f with at most one prescribed value.
For an uncut edge of unequal endpoint degrees we can postpone the
choice of its monochromatic pair. The second function g encodes
these last decisions. The local condition quantifies over every
completion with the selected value at just the edge under test.
-/

namespace OMA.R_arxiv_2208_08809_R1_H2_R1

open OMA.S_arxiv_2208_08809
open scoped Classical

/-- Two matchings of constraints, one prescribed value, then independent
local choices that may depend on the whole first coloring. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (L R : SimpleGraph W)
    (pin : Option W) (safe : (W → Bool) → (W → Bool) → W → Prop),
    (∀ u v w, L.Adj u v → L.Adj u w → v = w) →
    (∀ u v w, R.Adj u v → R.Adj u w → v = w) →
    (∀ f : W → Bool, (∀ u v, L.Adj u v → f u ≠ f v) →
      (∀ u v, R.Adj u v → f u ≠ f v) →
      (∀ e, pin = some e → f e = false) →
      ∀ e, ∃ b, ∀ g : W → Bool, g e = b → safe f g e) →
    ∃ f g, ∀ e, safe f g e

/-- A partial coloring certificate. A frozen edge specifies both copies.
On all other edges both copies receive the same color, chosen either
by the opposition constraints or in the last pass. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → ¬ G.Colorable 2 →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card ≤ 3) →
    ∃ (L R : SimpleGraph (Sym2 (Fin n))) (pin : Option (Sym2 (Fin n)))
      (fixed : Sym2 (Fin n) → Option (Fin 2 → Bool)) (late : Sym2 (Fin n) → Bool),
      (∀ u v w, L.Adj u v → L.Adj u w → v = w) ∧
      (∀ u v w, R.Adj u v → R.Adj u w → v = w) ∧
      ∀ f : Sym2 (Fin n) → Bool, (∀ u v, L.Adj u v → f u ≠ f v) →
        (∀ u v, R.Adj u v → f u ≠ f v) →
        (∀ e, pin = some e → f e = false) →
        ∀ e, ∃ b, ∀ g : Sym2 (Fin n) → Bool, g e = b →
          let c := fun a i => (fixed a).getD (fun _ => if late a then g a else f a) i
          ∀ u v, s(u,v) = e → G.Adj u v → ∀ t : Bool,
            (∃ i : Fin 2, c e i = t) → colDeg G c t u ≠ colDeg G c t v

/-- The remaining graphs have a vertex of degree at least four. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → ¬ G.Colorable 2 →
    (∃ v, 4 ≤ (Finset.univ.filter (fun w => G.Adj v w)).card) →
    ∃ c : Sym2 (Fin n) → Fin 2 → Bool, ∀ u v, G.Adj u v → ∀ b : Bool,
      (∃ i : Fin 2, c s(u,v) i = b) → colDeg G c b u ≠ colDeg G c b v

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2208_08809_R1.H2 := by
  intro selectBits build large n G conn nonbip
  by_cases small : ∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card ≤ 3
  · obtain ⟨L, R, pin, fixed, late, hl, hr, robust⟩ := build n G conn nonbip small
    let paint := fun (f g : Sym2 (Fin n) → Bool) (a : Sym2 (Fin n)) (i : Fin 2) =>
      (fixed a).getD (fun _ => if late a then g a else f a) i
    let safe := fun (f g : Sym2 (Fin n) → Bool) (e : Sym2 (Fin n)) =>
      ∀ u v, s(u,v) = e → G.Adj u v → ∀ t : Bool,
        (∃ i : Fin 2, paint f g e i = t) →
          colDeg G (paint f g) t u ≠ colDeg G (paint f g) t v
    obtain ⟨f, g, ok⟩ := selectBits (Sym2 (Fin n)) L R pin safe hl hr robust
    exact ⟨paint f g, fun u v huv t ht => ok s(u,v) u v rfl huv t ht⟩
  · push Not at small
    obtain ⟨v, hv⟩ := small
    exact large n G conn nonbip ⟨v, by omega⟩

end OMA.R_arxiv_2208_08809_R1_H2_R1
