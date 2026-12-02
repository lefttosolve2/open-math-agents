import Mathlib
/-! # Contractibility and décalage for simplicial profinite spaces
https://mathoverflow.net/questions/442351 -/
namespace OMA.S_mo_442351
open CategoryTheory Opposite
abbrev SP := SimplexCategoryᵒᵖ ⥤ Profinite.{0}
abbrev V (X : SP) (n : ℕ) := X.obj (op (SimplexCategory.mk n))
abbrev pull (X : SP) {n m : ℕ} (f : SimplexCategory.mk n ⟶ SimplexCategory.mk m) := X.map f.op
abbrev I (n : ℕ) := Fin (n+1) →o Fin 2

def Contract (X : SP) : Prop := ∃ (c : V X 0) (H : ∀ n, I n → C(V X n, V X n)),
 (∀ n x, H n (OrderHom.const _ 0) x = pull X (SimplexCategory.const _ _ 0) c) ∧
 (∀ n x, H n (OrderHom.const _ 1) x = x) ∧
 ∀ n m (f : SimplexCategory.mk n ⟶ SimplexCategory.mk m) t x,
 pull X f (H m t x) = H n (t.comp f.toOrderHom) (pull X f x)

def liftMap {n m : ℕ} (f : SimplexCategory.mk n ⟶ SimplexCategory.mk m) : SimplexCategory.mk (n+1) ⟶ SimplexCategory.mk (m+1) := SimplexCategory.mkHom {
 toFun := Fin.cases 0 (fun i => (f.toOrderHom i).succ)
 monotone' := by
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i
  · simp
  · refine Fin.cases ?_ (fun b => ?_) j
    · simp
    · simpa using fun h : a ≤ b => f.toOrderHom.monotone h }

def Split (X : SP) : Prop := ∃ s : ∀ n, C(V X 0 × V X n, V X (n+1)),
 (∀ n v x, pull X (SimplexCategory.const _ _ 0) (s n (v,x)) = v ∧
 pull X (SimplexCategory.δ 0) (s n (v,x)) = x) ∧
 ∀ n m (f : SimplexCategory.mk n ⟶ SimplexCategory.mk m) v x,
 pull X (liftMap f) (s m (v,x)) = s n (v,pull X f x)

theorem main : ¬ ∃ P : SP → Prop, (∀ X, Contract X → P X) ∧ (∀ X, P X ↔ Split X) := by sorry
end OMA.S_mo_442351
