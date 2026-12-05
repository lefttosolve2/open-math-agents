import OMAStatements.S_mo_364816
import Mathlib

open OMA.S_mo_364816

theorem aux_tuples {α : Type} (values : List α) :
    ∀ (n : ℕ) (f : Fin n → α), (∀ i, f i ∈ values) → f ∈ tuples values n := by
  intro n
  induction n with
  | zero =>
    intro f _
    have hf : f = Fin.elim0 := funext (fun i => i.elim0)
    simp [tuples, hf]
  | succ n ih =>
    intro f hf
    simp only [tuples, List.mem_flatMap, List.mem_map]
    exact ⟨f 0, hf 0, Fin.tail f, ih _ (fun i => hf _), Fin.cons_self_tail f⟩

theorem aux_iso_refl {n : ℕ} (R : Relation n) (rd : Bool) (t : Table n) :
    Isomorphic R rd t t :=
  ⟨Equiv.refl _, fun _ _ => rfl, fun _ _ _ _ _ => Iff.rfl⟩

theorem aux_iso_symm {n : ℕ} (R : Relation n) (rd : Bool) {t u : Table n}
    (h : Isomorphic R rd t u) : Isomorphic R rd u t := by
  obtain ⟨σ, h1, h2⟩ := h
  refine ⟨σ.symm, fun a b => ?_, fun hr a b j m => ?_⟩
  · simp [h1]
  · have h3 := h2 hr (σ.symm a) (σ.symm b) (σ.symm j) (σ.symm m)
    simpa using h3.symm

theorem aux_iso_trans {n : ℕ} (R : Relation n) (rd : Bool) {t u v : Table n}
    (h : Isomorphic R rd t u) (h' : Isomorphic R rd u v) : Isomorphic R rd t v := by
  obtain ⟨σ, h1, h2⟩ := h
  obtain ⟨τ, h3, h4⟩ := h'
  refine ⟨σ.trans τ, fun a b => ?_, fun hr a b j m => ?_⟩
  · simp [h1, h3]
  · exact (h2 hr a b j m).trans (h4 hr _ _ _ _)

theorem aux_find {n : ℕ} (R : Relation n) (rd : Bool) {t u : Table n}
    (h : Isomorphic R rd t u) (l : List (Table n)) :
    l.find? (fun x => decide (Isomorphic R rd t x)) =
      l.find? (fun x => decide (Isomorphic R rd u x)) := by
  have hp : (fun x => decide (Isomorphic R rd t x)) =
      (fun x => decide (Isomorphic R rd u x)) := by
    funext x
    exact decide_eq_decide.mpr
      ⟨fun hx => aux_iso_trans R rd (aux_iso_symm R rd h) hx,
        fun hx => aux_iso_trans R rd h hx⟩
  rw [hp]

theorem OMA.solution : type_of% @OMA.S_mo_364816.main := by
  intro n R rd
  show (enumerate R rd).Nodup ∧ (∀ t ∈ enumerate R rd, Valid R t) ∧
    (∀ t, Valid R t → ∃ u ∈ enumerate R rd, Isomorphic R rd t u) ∧
    (∀ t ∈ enumerate R rd, ∀ u ∈ enumerate R rd, Isomorphic R rd t u → t = u)
  have key : ∀ t, t ∈ enumerate R rd ↔ t ∈ candidates R ∧
      (candidates R).find? (fun u => decide (Isomorphic R rd t u)) = some t := by
    intro t
    simp only [enumerate, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
  have hval : ∀ t, t ∈ candidates R ↔ Valid R t := by
    intro t
    simp only [candidates, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨aux_tuples _ n t (fun i => aux_tuples _ n (t i)
        (fun j => by cases t i j <;> simp)), h⟩
  refine ⟨List.nodup_dedup _, fun t ht => (hval t).1 ((key t).1 ht).1, ?_, ?_⟩
  · intro t ht
    have htc := (hval t).2 ht
    cases hf : (candidates R).find? (fun u => decide (Isomorphic R rd t u)) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact (hf t htc (decide_eq_true (aux_iso_refl R rd t))).elim
    | some u =>
      have hu : u ∈ candidates R := List.mem_of_find?_eq_some hf
      have hd : decide (Isomorphic R rd t u) = true :=
        List.find?_some (p := fun x => decide (Isomorphic R rd t x)) (a := u) hf
      have hiso : Isomorphic R rd t u := of_decide_eq_true hd
      exact ⟨u, (key u).2 ⟨hu, (aux_find R rd hiso _).symm.trans hf⟩, hiso⟩
  · intro t ht u hu hiso
    have h1 := ((key t).1 ht).2
    have h2 := ((key u).1 hu).2
    exact Option.some.inj (h1.symm.trans ((aux_find R rd hiso _).trans h2))
