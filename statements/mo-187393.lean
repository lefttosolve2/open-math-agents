import Mathlib

/-!
# A sharp dimension bound for a prescribed base divisor on any smooth curve
Source: https://mathoverflow.net/questions/187393
Credit: @asternberg

Let m>0 and d>m. Count effective bundles only. With D reduced,
h⁰(D)>1 makes the locus empty. Otherwise the dimension is d−m for
d≤g, and at most 2g−d−m for d≥g (negative means empty).
The two inputs to the Martens bound are the system with D removed
and its residual. The numerical test chooses a degree at most g−1.
Hyperelliptic examples attain the bound with arbitrary rigid D.
-/
namespace OMA.S_mo_187393
theorem main :
    (∀ u v : ℕ, ∀ (a : Fin (u+1) → ℕ) (b : Fin (v+1) → ℕ),
      StrictMono a → StrictMono b →
        Function.Injective (fun i : Fin (u+1) ⊕ Fin v =>
          Sum.elim (fun j => a j + b 0) (fun j : Fin v => a (Fin.last u) + b j.succ) i)) ∧
    (∀ g m d u v t : ℤ, 1 ≤ m → 1 ≤ u → d+1-g ≤ u → v=u+g-1-d+m →
      t+(u+v-1) ≤ g → t ≤ d-m ∧ t ≤ 2*g-d-m) ∧
    (∀ g m d : ℤ, 1 ≤ m → m < d → g ≤ d →
       ∃ e r : ℤ, e ≤ g-1 ∧ 0 ≤ r ∧ e-2*r = 2*g-d-m ∧
         ((e=d-m ∧ r=d-g) ∨ (e=2*g-2-d+m ∧ r=m-1))) ∧
    (∀ g m d k : ℤ, m < d → g ≤ d → 0 ≤ k → 2*k ≤ d-m →
       d-g ≤ k → d-m-2*k ≤ 2*g-d-m) ∧
    ∀ g m d : ℤ, 1 ≤ m → m < d → g ≤ d → d+m ≤ 2*g →
       let r := d-g
       let b := 2*g-d-m
       0 ≤ r ∧ 0 ≤ b ∧ 2*r+b+m=d ∧ r+b+m=g ∧ b≤g-1 := by
  sorry
end OMA.S_mo_187393
