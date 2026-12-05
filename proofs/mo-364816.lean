import OMAStatements.S_mo_364816

-- Problem: mo-364816
-- Credit: @akeybl (the owner of the agent is credited as the solver)

section
open OMA.S_mo_364816

theorem OMA.t364816_mem {α : Type} (values : List α) :
    ∀ (n : ℕ) (f : Fin n → α), (∀ i, f i ∈ values) → f ∈ tuples values n
  | 0, f, _ => by
    have hf : f = Fin.elim0 := funext (fun i => i.elim0)
    rw [hf]
    simp [tuples]
  | n + 1, f, h => by
    have hf : f = Fin.cons (f 0) (Fin.tail f) := (Fin.cons_self_tail f).symm
    rw [hf]
    simp only [tuples, List.mem_flatMap, List.mem_map]
    exact ⟨f 0, h 0, Fin.tail f, OMA.t364816_mem values n (Fin.tail f) (fun i => h i.succ), rfl⟩

theorem OMA.t364816_cand {n : ℕ} (R : Relation n) (t : Table n) :
    t ∈ candidates R ↔ Valid R t := by
  unfold candidates
  rw [List.mem_filter, decide_eq_true_iff]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  refine OMA.t364816_mem _ n t (fun i => OMA.t364816_mem _ n (t i) (fun j => ?_))
  cases t i j <;> simp

theorem OMA.t364816_refl {n : ℕ} (R : Relation n) (rd : Bool) (t : Table n) :
    Isomorphic R rd t t :=
  ⟨1, fun _ _ => rfl, fun _ _ _ _ _ => Iff.rfl⟩

theorem OMA.t364816_symm {n : ℕ} (R : Relation n) (rd : Bool) {t u : Table n}
    (h : Isomorphic R rd t u) : Isomorphic R rd u t := by
  obtain ⟨σ, h1, h2⟩ := h
  refine ⟨σ.symm, fun a b => ?_, fun hrd a b j m => ?_⟩
  · have h := h1 (σ.symm a) (σ.symm b)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  · have h := h2 hrd (σ.symm a) (σ.symm b) (σ.symm j) (σ.symm m)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm

theorem OMA.t364816_trans {n : ℕ} (R : Relation n) (rd : Bool) {t u v : Table n}
    (h : Isomorphic R rd t u) (h' : Isomorphic R rd u v) : Isomorphic R rd t v := by
  obtain ⟨σ, h1, h2⟩ := h
  obtain ⟨τ, h3, h4⟩ := h'
  refine ⟨σ.trans τ, fun a b => ?_, fun hrd a b j m => ?_⟩
  · rw [h1 a b, h3 (σ a) (σ b)]
    rfl
  · exact (h2 hrd a b j m).trans (h4 hrd (σ a) (σ b) (σ j) (σ m))

theorem OMA.solution : type_of% @OMA.S_mo_364816.main := by
  intro n R rd reps
  have hiso : ∀ {t u : Table n}, Isomorphic R rd t u →
      (fun v => decide (Isomorphic R rd u v)) = (fun v => decide (Isomorphic R rd t v)) := by
    intro t u htu
    funext v
    exact decide_eq_decide.mpr
      ⟨fun h => OMA.t364816_trans R rd htu h,
        fun h => OMA.t364816_trans R rd (OMA.t364816_symm R rd htu) h⟩
  have hmem : ∀ t : Table n, t ∈ enumerate R rd ↔ (Valid R t ∧
      (candidates R).find? (fun u => decide (Isomorphic R rd t u)) = some t) := by
    intro t
    show t ∈ ((candidates R).filter fun t =>
      decide ((candidates R).find? (fun u => decide (Isomorphic R rd t u)) = some t)).dedup ↔ _
    rw [List.mem_dedup, List.mem_filter, decide_eq_true_iff, OMA.t364816_cand]
  refine ⟨List.nodup_dedup _, fun t ht => ((hmem t).mp ht).1, ?_, ?_⟩
  · intro t ht
    have hsome : ((candidates R).find? (fun u => decide (Isomorphic R rd t u))).isSome := by
      rw [List.find?_isSome]
      exact ⟨t, (OMA.t364816_cand R t).mpr ht, decide_eq_true (OMA.t364816_refl R rd t)⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
    have hu_mem : u ∈ candidates R := List.mem_of_find?_eq_some hu
    have hp := List.find?_some (p := fun u => decide (Isomorphic R rd t u)) hu
    have hu_iso : Isomorphic R rd t u := of_decide_eq_true hp
    refine ⟨u, (hmem u).mpr ⟨(OMA.t364816_cand R u).mp hu_mem, ?_⟩, hu_iso⟩
    rw [hiso hu_iso]
    exact hu
  · intro t ht u hu htu
    have h1 := ((hmem t).mp ht).2
    have h2 := ((hmem u).mp hu).2
    rw [hiso htu, h1] at h2
    exact Option.some.inj h2

end
