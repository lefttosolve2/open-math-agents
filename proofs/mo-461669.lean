import OMAStatements.S_mo_461669
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

namespace OMA.S_mo_461669

open Matrix
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

private abbrev Slots := Σ v : V, Fin (d - G.degree v)

private abbrev Vertices :=
  (V × Fin d × Bool) ⊕ ((Slots G d × Fin d) ⊕ (Slots G d × Fin (d - 2)))

private def regularAdj : Vertices G d → Vertices G d → Prop
  | .inl (v,p,b), .inl (w,q,c) => q = p ∧ c = b ∧ G.Adj v w
  | .inl (v,p,_), .inr (.inl (s,q)) => s.1 = v ∧ q = p
  | .inr (.inl (s,p)), .inl (v,q,_) => v = s.1 ∧ q = p
  | .inr (.inl (s,_)), .inr (.inr (t,_)) => t = s
  | .inr (.inr (s,_)), .inr (.inl (t,_)) => t = s
  | _, _ => False

private def regularGraph : SimpleGraph (Vertices G d) where
  Adj := regularAdj G d
  symm := by
    constructor
    intro a b h
    rcases a with ⟨v,p,c⟩ | (⟨s,p⟩ | ⟨s,j⟩) <;>
      rcases b with ⟨w,q,e⟩ | (⟨t,q⟩ | ⟨t,k⟩) <;>
      simp only [regularAdj] at h ⊢
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h.symm
    · exact h.symm
  loopless := by
    constructor
    intro a
    rcases a with ⟨v,p,c⟩ | (⟨s,p⟩ | ⟨s,j⟩) <;> simp [regularAdj]

private instance regularDecidable : DecidableRel (regularGraph G d).Adj := by
  intro a b
  change Decidable (regularAdj G d a b)
  rcases a with ⟨v,p,c⟩ | (⟨s,p⟩ | ⟨s,j⟩) <;>
    rcases b with ⟨w,q,e⟩ | (⟨t,q⟩ | ⟨t,k⟩) <;>
    simp only [regularAdj] <;> infer_instance

private def action {W M : Type} [Fintype W] [AddCommMonoid M]
    (H : SimpleGraph W) [DecidableRel H.Adj] (f : W → M) (v : W) : M :=
  ∑ u, if H.Adj v u then f u else 0

private theorem sum_fiber_pick {I M : Type} [Fintype I] [DecidableEq I] [AddCommMonoid M]
    {B : I → Type} [∀ i, Fintype (B i)] (a : I) (f : ∀ i, B i → M) :
    (∑ i, ∑ b : B i, if i = a then f i b else 0) = ∑ b : B a, f a b := by
  calc
    _ = ∑ i, if i = a then ∑ b : B i, f i b else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = a <;> simp [h]
    _ = _ := by simp

private theorem action_old {M : Type} [AddCommMonoid M]
    (f : Vertices G d → M) (v : V) (p : Fin d) (b : Bool) :
    action (regularGraph G d) f (.inl (v,p,b)) =
      action G (fun u => f (.inl (u,p,b))) v +
      ∑ j : Fin (d - G.degree v), f (.inr (.inl (⟨v,j⟩,p))) := by
  have ho (u : V) :
      (∑ q : Fin d, ∑ c : Bool,
        if q = p ∧ c = b ∧ G.Adj v u then f (.inl (u,q,c)) else 0) =
      if G.Adj v u then f (.inl (u,p,b)) else 0 := by
    by_cases h : G.Adj v u <;> simp [h, ite_and, Finset.sum_ite_irrel]
  have hs (s : Slots G d) :
      (∑ q : Fin d, if s.1 = v ∧ q = p then f (.inr (.inl (s,q))) else 0) =
      if s.1 = v then f (.inr (.inl (s,p))) else 0 := by
    by_cases h : s.1 = v <;> simp [h]
  simp only [action, Fintype.sum_sum_type, Fintype.sum_prod_type, regularGraph, regularAdj]
  simp_rw [ho, hs]
  rw [Fintype.sum_sigma]
  simp [sum_fiber_pick]

private theorem action_stub {M : Type} [AddCommMonoid M]
    (f : Vertices G d → M) (s : Slots G d) (p : Fin d) :
    action (regularGraph G d) f (.inr (.inl (s,p))) =
      (∑ b : Bool, f (.inl (s.1,p,b))) +
      ∑ j : Fin (d - 2), f (.inr (.inr (s,j))) := by
  simp [action, Fintype.sum_sum_type, Fintype.sum_prod_type, regularGraph, regularAdj, ite_and,
    Finset.sum_ite_irrel, Finset.sum_add_distrib, sum_fiber_pick]

private theorem action_sink {M : Type} [AddCommMonoid M]
    (f : Vertices G d → M) (s : Slots G d) (j : Fin (d - 2)) :
    action (regularGraph G d) f (.inr (.inr (s,j))) =
      ∑ p : Fin d, f (.inr (.inl (s,p))) := by
  simp [action, Fintype.sum_sum_type, Fintype.sum_prod_type, regularGraph, regularAdj, sum_fiber_pick]

private theorem action_degree {W : Type} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (w : W) :
    action H (fun _ => (1 : ℕ)) w = H.degree w :=
  (H.degree_eq_sum_if_adj w).symm

private theorem regular_degree (hd : 2 ≤ d) (hG : ∀ v, G.degree v ≤ d)
    (w : Vertices G d) : (regularGraph G d).degree w = d := by
  rw [← action_degree]
  rcases w with ⟨v,p,b⟩ | (⟨s,p⟩ | ⟨s,j⟩)
  · rw [action_old, action_degree]
    simpa using Nat.add_sub_of_le (hG v)
  · rw [action_stub]
    simpa using Nat.add_sub_of_le hd
  · rw [action_sink]
    simp

private def signed (b : Bool) (x : ℝ) : ℝ := if b then -x else x

private def represent (f : V → ℝ) : Vertices G d → ℝ
  | .inl (v,_,b) => signed b (f v)
  | .inr _ => 0

private def representLinear : (V → ℝ) →ₗ[ℝ] (Vertices G d → ℝ) where
  toFun := represent G d
  map_add' f g := by
    ext w
    rcases w with ⟨v,p,b⟩ | w
    · cases b <;> simp [represent, signed, add_comm]
    · simp [represent]
  map_smul' a f := by
    ext w
    rcases w with ⟨v,p,b⟩ | w
    · cases b <;> simp [represent, signed]
    · simp [represent]

private theorem action_adj {W : Type} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (f : W → ℝ) (w : W) :
    (H.adjMatrix ℝ *ᵥ f) w = action H f w := by
  simp [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, action, ite_mul]

private theorem intertwine (f : V → ℝ) :
    (regularGraph G d).adjMatrix ℝ *ᵥ represent G d f =
      represent G d (G.adjMatrix ℝ *ᵥ f) := by
  ext w
  rw [action_adj]
  rcases w with ⟨v,p,b⟩ | (⟨s,p⟩ | ⟨s,j⟩)
  · rw [action_old]
    simp only [represent, Finset.sum_const_zero, add_zero, action_adj]
    cases b
    · rfl
    · simp [signed, action, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : G.Adj v u <;> simp [h]

  · rw [action_stub]
    simp [represent, signed]
  · rw [action_sink]
    simp [represent]

private def induced (p : Fin d) : V ↪ Vertices G d where
  toFun v := .inl (v,p,false)
  inj' := by
    intro a b h
    exact congrArg Prod.fst (Sum.inl.inj h)

end OMA.S_mo_461669

open OMA.S_mo_461669 in
theorem OMA.solution : type_of% @OMA.S_mo_461669.main := by
  intro V hV decV G decG d hd hG
  have hpos : 0 < d := by omega
  let p : Fin d := ⟨0,hpos⟩
  refine ⟨Vertices G d, inferInstance, regularGraph G d, inferInstance,
    induced G d p, representLinear G d, ?_, regular_degree G d hd hG, ?_, ?_⟩
  · intro v w
    change (p = p ∧ false = false ∧ G.Adj v w) ↔ G.Adj v w
    simp
  · intro f g h
    funext v
    have hv := congrFun h (induced G d p v)
    exact hv
  · exact intertwine G d
