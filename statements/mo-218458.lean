import Mathlib
/-! # Two cardinal obstructions
https://mathoverflow.net/questions/218458 -/
namespace OMA.S_mo_218458
/- Relational first-order syntax with de Bruijn variables, a unary predicate and a ternary relation. -/
variable {n : ℕ}
inductive F : ℕ → Type where
 | eqv {n : ℕ} : Fin n → Fin n → F n
 | pred {n : ℕ} : Fin n → F n
 | rel {n : ℕ} : Fin n → Fin n → Fin n → F n
 | neg {n : ℕ} : F n → F n
 | conj {n : ℕ} : F n → F n → F n
 | ex {n : ℕ} : F (n+1) → F n
structure Str (M : Type) where
 P : M → Prop
 R : M → M → M → Prop
def Sat {M : Type} (s : Str M) : {n : ℕ} → F n → (Fin n → M) → Prop
 | _, .eqv i j, v => v i = v j
 | _, .pred i, v => s.P (v i)
 | _, .rel i j k, v => s.R (v i) (v j) (v k)
 | _, .neg f, v => ¬ Sat s f v
 | _, .conj f g, v => Sat s f v ∧ Sat s g v
 | _, .ex f, v => ∃ x, Sat s f (Fin.cons x v)
def D {M} (s : Str M) (f : F 1) : Set M := fun x => Sat s f (fun _ => x)
def Same {M} (s : Str M) (A : Set M) (x y : M) := ∀ (n : ℕ) (f : F (n+1)) (v : Fin n → M), (∀ i, v i ∈ A) → (Sat s f (Fin.cons x v) ↔ Sat s f (Fin.cons y v))
def Bad {M} (s : Str M) (a b : F 1) := ∃ X : Set M, X.Infinite ∧ X ⊆ D s b ∧ ∀ x ∈ X, ∀ y ∈ X, Same s (D s a) x y
def Models {M} (s : Str M) (T : Set (F 1)) := Nonempty M ∧ ∀ f ∈ T, ∀ v, Sat s f v
theorem main : ∃ (T : Set (F 1)) (φ : F 1) (M : Type) (s : Str M), Models s T ∧ (D s φ).Infinite ∧
 (∀ (n : ℕ) (ψ : ℕ → F 1), ψ 0 = φ → D s (ψ n) = Set.univ → ∃ i < n, Bad s (ψ i) (ψ (i+1))) ∧
 ∃ κ μ : Cardinal.{0}, Cardinal.aleph0 ≤ μ ∧ μ ≤ κ ∧ ¬ ∃ (N : Type) (t : Str N), Models t T ∧ Cardinal.mk N = κ ∧ Cardinal.mk (D t φ) = μ := by sorry
end OMA.S_mo_218458
