import OMAStatements.S_mo_218180
import Mathlib

open OMA.S_mo_218180

/-- A hidden vertex that is never queried on the all-miss path gets the final answer of that path. -/
theorem OMA.miss218180 {V : Type} [DecidableEq V] (hidden : V) :
    ∀ t : QueryTree V, hidden ∉ t.misses.1 → t.run hidden = t.misses.2 := by
  intro t
  induction t with
  | answer v =>
    intro _
    rfl
  | query q hit miss ih_hit ih_miss =>
    intro h
    simp only [QueryTree.misses, List.mem_cons, not_or] at h
    simp only [QueryTree.run, QueryTree.misses]
    rw [if_neg (fun e => h.1 e.symm)]
    exact ih_miss h.2

theorem OMA.solution : type_of% @OMA.S_mo_218180.main := by
  intro n
  refine ⟨fun v => ⟨⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩, fun w => ?_⟩, ?_⟩
  · show ‖(a • x + b • y) - vertex v‖ ≤ a • ‖x - vertex v‖ + b • ‖y - vertex v‖
    have e : a • x + b • y - vertex v = a • (x - vertex v) + b • (y - vertex v) := by
      calc a • x + b • y - vertex v = a • x + b • y - (a + b) • vertex v := by
            rw [hab, one_smul]
        _ = a • (x - vertex v) + b • (y - vertex v) := by
            rw [smul_sub, smul_sub, add_smul]
            abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    simp only [smul_eq_mul]
    exact le_refl _
  · show ‖vertex w - vertex v‖ = if w = v then 0 else 2
    by_cases h : w = v
    · rw [if_pos h, h, sub_self, norm_zero]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ v i := by
        by_contra hc
        push_neg at hc
        exact h (funext hc)
      apply le_antisymm
      · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_
        simp only [Pi.sub_apply, vertex, Real.norm_eq_abs]
        cases w j <;> cases v j <;> norm_num
      · have h2 := norm_le_pi_norm (vertex w - vertex v) i
        have h3 : ‖(vertex w - vertex v) i‖ = 2 := by
          simp only [Pi.sub_apply, vertex, Real.norm_eq_abs]
          have hi' := hi
          cases hw : w i <;> cases hv : v i <;> simp [hw, hv] at hi' ⊢ <;> norm_num
        linarith
  · intro t ht
    have hcov : ∀ v : Fin n → Bool, v ∈ insert t.misses.2 t.misses.1.toFinset := by
      intro v
      by_cases hv : v ∈ t.misses.1
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hv)
      · have h1 := OMA.miss218180 v t hv
        exact Finset.mem_insert.2 (Or.inl ((ht v).symm.trans h1))
    have hcard : Fintype.card (Fin n → Bool) ≤ (insert t.misses.2 t.misses.1.toFinset).card := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card (fun v _ => hcov v)
    have h1 := Finset.card_insert_le t.misses.2 t.misses.1.toFinset
    have h2 := List.toFinset_card_le t.misses.1
    have h3 : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
    omega
