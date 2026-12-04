import OMAStatements.S_mo_364816

namespace OMA.X_mo_364816
open OMA.S_mo_364816

theorem mem_tuples {α : Type} (values : List α) :
    ∀ (n : ℕ) (f : Fin n → α), (∀ i, f i ∈ values) → f ∈ tuples values n := by
  intro n
  induction n with
  | zero => intro f _; simp only [tuples, List.mem_singleton]; funext i; exact i.elim0
  | succ n ih =>
    intro f hf
    simp only [tuples, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, hf 0, Fin.tail f, ih _ (fun i => hf _), Fin.cons_self_tail f⟩

theorem mem_cand {n : ℕ} (R : Relation n) (t : Table n) : t ∈ candidates R ↔ Valid R t := by
  unfold candidates
  rw [List.mem_filter, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨mem_tuples _ n t (fun i => mem_tuples _ n (t i) ?_), h⟩⟩
  intro j; cases t i j <;> simp

theorem iso_refl {n : ℕ} (R : Relation n) (rd : Bool) (t : Table n) : Isomorphic R rd t t :=
  ⟨Equiv.refl _, fun _ _ => rfl, fun _ _ _ _ _ => Iff.rfl⟩

theorem iso_symm {n : ℕ} (R : Relation n) (rd : Bool) (t u : Table n)
    (h : Isomorphic R rd t u) : Isomorphic R rd u t := by
  obtain ⟨σ, h1, h2⟩ := h
  refine ⟨σ.symm, fun a b => ?_, fun hr a b j m => ?_⟩
  · have := h1 (σ.symm a) (σ.symm b)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  · have := h2 hr (σ.symm a) (σ.symm b) (σ.symm j) (σ.symm m)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm

theorem iso_trans {n : ℕ} (R : Relation n) (rd : Bool) (t u v : Table n)
    (h : Isomorphic R rd t u) (h' : Isomorphic R rd u v) : Isomorphic R rd t v := by
  obtain ⟨σ, h1, h2⟩ := h
  obtain ⟨τ, h1', h2'⟩ := h'
  refine ⟨σ.trans τ, fun a b => ?_, fun hr a b j m => ?_⟩
  · rw [h1, h1']; rfl
  · rw [h2 hr, h2' hr]; rfl

theorem pred_eq {n : ℕ} (R : Relation n) (rd : Bool) (t u : Table n)
    (h : Isomorphic R rd t u) :
    (fun x => decide (Isomorphic R rd t x)) = (fun x => decide (Isomorphic R rd u x)) := by
  funext x
  apply decide_eq_decide.mpr
  exact ⟨fun hx => iso_trans R rd _ _ _ (iso_symm R rd _ _ h) hx,
    fun hx => iso_trans R rd _ _ _ h hx⟩

theorem mem_enum {n : ℕ} (R : Relation n) (rd : Bool) (t : Table n) :
    t ∈ enumerate R rd ↔ t ∈ candidates R ∧
      (candidates R).find? (fun u => decide (Isomorphic R rd t u)) = some t := by
  unfold enumerate
  simp only [List.mem_dedup, List.mem_filter, decide_eq_true_eq]

end OMA.X_mo_364816

open OMA.X_mo_364816 OMA.S_mo_364816 in
theorem OMA.solution : type_of% @OMA.S_mo_364816.main := by
  intro n R rd reps
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold reps enumerate
    exact List.nodup_dedup _
  · intro t ht
    exact (mem_cand R t).mp ((mem_enum R rd t).mp ht).1
  · intro t ht
    have htc : t ∈ candidates R := (mem_cand R t).mpr ht
    have hne : (candidates R).find? (fun u => decide (Isomorphic R rd t u)) ≠ none := by
      rw [Ne, List.find?_eq_none]
      intro h
      exact h t htc (decide_eq_true (iso_refl R rd t))
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
    have hsome := List.find?_some hu
    have hiso : Isomorphic R rd t u := of_decide_eq_true hsome
    refine ⟨u, (mem_enum R rd u).mpr ⟨List.mem_of_find?_eq_some hu, ?_⟩, hiso⟩
    rw [← pred_eq R rd t u hiso]
    exact hu
  · intro t ht u hu h
    have e1 := ((mem_enum R rd t).mp ht).2
    have e2 := ((mem_enum R rd u).mp hu).2
    rw [pred_eq R rd t u h, e2] at e1
    exact (Option.some.inj e1).symm
