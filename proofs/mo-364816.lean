import OMAStatements.S_mo_364816
import Mathlib

/-! Correctness of the brute-force enumeration: `tuples` lists every function, and
isomorphism is an equivalence relation, so `find?` picks one canonical member per class. -/

namespace OMA.W364816

open OMA.S_mo_364816

theorem mem_tuples {α : Type} (values : List α) :
    ∀ (n : ℕ) (f : Fin n → α), (∀ i, f i ∈ values) → f ∈ tuples values n := by
  intro n
  induction n with
  | zero =>
    intro f _
    simp only [tuples, List.mem_singleton]
    funext i; exact i.elim0
  | succ n ih =>
    intro f hf
    simp only [tuples, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, hf 0, Fin.tail f, ih _ (fun i => hf _), Fin.cons_self_tail f⟩

theorem iso_refl {n : ℕ} (R : Relation n) (rd : Bool) (t : Table n) : Isomorphic R rd t t :=
  ⟨1, fun a b => rfl, fun _ a b j m => by simp⟩

theorem iso_symm {n : ℕ} {R : Relation n} {rd : Bool} {t u : Table n}
    (h : Isomorphic R rd t u) : Isomorphic R rd u t := by
  obtain ⟨σ, h1, h2⟩ := h
  have e : ∀ x, σ (σ⁻¹ x) = x := fun x => by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  refine ⟨σ⁻¹, fun a b => ?_, fun hr a b j m => ?_⟩
  · have := h1 (σ⁻¹ a) (σ⁻¹ b)
    simp only [e] at this
    exact this.symm
  · have := h2 hr (σ⁻¹ a) (σ⁻¹ b) (σ⁻¹ j) (σ⁻¹ m)
    simp only [e] at this
    exact this.symm

theorem iso_trans {n : ℕ} {R : Relation n} {rd : Bool} {t u w : Table n}
    (h : Isomorphic R rd t u) (h' : Isomorphic R rd u w) : Isomorphic R rd t w := by
  obtain ⟨σ, h1, h2⟩ := h
  obtain ⟨τ, k1, k2⟩ := h'
  refine ⟨τ * σ, fun a b => ?_, fun hr a b j m => ?_⟩
  · rw [h1, k1]; rfl
  · rw [h2 hr, k2 hr]; rfl

theorem pred_eq {n : ℕ} {R : Relation n} {rd : Bool} {t u : Table n}
    (h : Isomorphic R rd t u) :
    (fun w => decide (Isomorphic R rd t w)) = (fun w => decide (Isomorphic R rd u w)) := by
  funext w
  apply decide_eq_decide.2
  exact ⟨fun hw => iso_trans (iso_symm h) hw, fun hw => iso_trans h hw⟩

end OMA.W364816

open OMA.S_mo_364816 OMA.W364816 in
theorem OMA.solution : type_of% @OMA.S_mo_364816.main := by
  intro n R rd
  dsimp only
  have hrep : ∀ t, t ∈ enumerate R rd ↔ t ∈ candidates R ∧
      (candidates R).find? (fun u => decide (Isomorphic R rd t u)) = some t := by
    intro t
    simp [enumerate, List.mem_dedup, List.mem_filter]
  have hval : ∀ t, t ∈ candidates R ↔ Valid R t := by
    intro t
    simp only [candidates, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    intro _
    exact mem_tuples _ n t (fun i => mem_tuples _ n (t i) (fun j => by cases t i j <;> simp))
  refine ⟨List.nodup_dedup _, fun t ht => (hval t).1 ((hrep t).1 ht).1, fun t ht => ?_,
    fun t ht u hu htu => ?_⟩
  · have hmem : t ∈ candidates R := (hval t).2 ht
    obtain ⟨u, hu⟩ : ∃ u, (candidates R).find? (fun u => decide (Isomorphic R rd t u)) = some u := by
      apply Option.isSome_iff_exists.1
      rw [List.find?_isSome]
      exact ⟨t, hmem, decide_eq_true (iso_refl R rd t)⟩
    have hu1 : u ∈ candidates R := List.mem_of_find?_eq_some hu
    have hu2 : Isomorphic R rd t u := by
      have := List.find?_some hu
      simpa only [decide_eq_true_eq] using this
    refine ⟨u, (hrep u).2 ⟨hu1, ?_⟩, hu2⟩
    rw [← pred_eq hu2]
    exact hu
  · have h1 := ((hrep t).1 ht).2
    have h2 := ((hrep u).1 hu).2
    rw [pred_eq htu, h2] at h1
    exact (Option.some.inj h1).symm
