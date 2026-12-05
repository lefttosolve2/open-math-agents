import OMAStatements.S_mo_181188
import Mathlib

namespace OMA.P181188
open CategoryTheory

def L : SSet.{0} where
  obj k := {f : Fin (k.unop.len + 1) → ℕ // ∀ i j, f i ≤ f j + 1}
  map φ := TypeCat.ofHom (fun f => ⟨fun i => f.1 (φ.unop.toOrderHom i), fun i j => f.2 _ _⟩)
  map_id k := by
    ext a
    rfl
  map_comp f g := by
    ext a
    rfl

def v (m : ℕ) : L.obj (Opposite.op (SimplexCategory.mk 0)) := ⟨fun _ => m, fun _ _ => Nat.le_succ m⟩

def d (x : L.obj (Opposite.op (SimplexCategory.mk 0))) : ℕ := x.1 0

lemma edge_bound (x y : L.obj (Opposite.op (SimplexCategory.mk 0)))
    (h : OMA.S_mo_181188.Edge L x y) : d x ≤ d y + 1 ∧ d y ≤ d x + 1 := by
  obtain ⟨e, rfl, rfl⟩ := h
  exact ⟨e.2 _ _, e.2 _ _⟩

lemma edge_succ (m : ℕ) : OMA.S_mo_181188.Edge L (v m) (v (m + 1)) := by
  refine ⟨⟨![m, m + 1], ?_⟩, ?_, ?_⟩
  · intro i j
    have hk : ∀ k : Fin 2, m ≤ ![m, m + 1] k ∧ ![m, m + 1] k ≤ m + 1 := by
      intro k
      fin_cases k <;> simp
    have hi := hk i
    have hj := hk j
    omega
  · refine Subtype.ext (funext fun (i : Fin 1) => ?_)
    obtain rfl : i = 0 := Fin.eq_zero i
    show ![m, m + 1] ((SimplexCategory.δ (1 : Fin 2)).toOrderHom (0 : Fin 1)) = m
    simp [SimplexCategory.δ]
  · refine Subtype.ext (funext fun (i : Fin 1) => ?_)
    obtain rfl : i = 0 := Fin.eq_zero i
    show ![m, m + 1] ((SimplexCategory.δ (0 : Fin 2)).toOrderHom (0 : Fin 1)) = m + 1
    simp [SimplexCategory.δ]

lemma conn (m : ℕ) : OMA.S_mo_181188.ConnectedByEdges L (v 0) (v m) := by
  induction m with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (edge_succ k))

end OMA.P181188

open OMA.P181188

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181188.main) := by
  intro h
  have hconn : ∀ n, OMA.S_mo_181188.ConnectedByEdges ((fun _ : ℕ => L) n)
      ((fun _ : ℕ => v 0) n) ((fun n : ℕ => v n) n) := fun n => conn n
  have key := h (fun _ => L) (fun _ => v 0) (fun n => v n) hconn
  have rel : ∀ x y : (OMA.S_mo_181188.degreewiseProduct (fun _ : ℕ => L)).obj
      (Opposite.op (SimplexCategory.mk 0)),
      Relation.EqvGen (OMA.S_mo_181188.Edge (OMA.S_mo_181188.degreewiseProduct (fun _ : ℕ => L))) x y →
      ∃ B : ℕ, ∀ n, d (x n) ≤ d (y n) + B ∧ d (y n) ≤ d (x n) + B := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      refine ⟨1, fun n => ?_⟩
      obtain ⟨e, h1, h2⟩ := hxy
      exact edge_bound (x n) (y n) ⟨e n, congrFun h1 n, congrFun h2 n⟩
    | refl x => exact ⟨0, fun n => ⟨le_rfl, le_rfl⟩⟩
    | symm x y _ ih =>
      obtain ⟨B, hB⟩ := ih
      exact ⟨B, fun n => ⟨(hB n).2, (hB n).1⟩⟩
    | trans x y z _ _ ih1 ih2 =>
      obtain ⟨B, hB⟩ := ih1
      obtain ⟨C, hC⟩ := ih2
      refine ⟨B + C, fun n => ?_⟩
      have := hB n
      have := hC n
      omega
  obtain ⟨B, hB⟩ := rel _ _ key
  have h1 := (hB (B + 1)).2
  have e1 : d (v (B + 1)) = B + 1 := rfl
  have e0 : d (v 0) = 0 := rfl
  simp only [e1, e0] at h1
  omega
