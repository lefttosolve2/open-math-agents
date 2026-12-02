import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1

/-!
# Erdos 86, step `R1.H2.R1.H1`: a disjoint edge packing indexes injectively.

Let `M` be a finite set of ordered pairs `(u, v)` with `u ≠ v` and with pairwise disjoint underlying
two-element sets. Enumerate `M` with `Finset.equivFin` and let `(u j, v j)` be the `j`-th pair. The
combined map `Bool × Fin M.card → V`, `(true, j) ↦ u j`, `(false, j) ↦ v j`, is injective: two
entries from different indices would be a common vertex of two disjoint underlying sets, and two
entries from the same index would say `u j = v j`. This is the parametrization the parent step
needs to turn a packing into a matching.
-/

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R1_H2_R1.H1 := by
  intro V M hne hdis
  let f : Fin M.card → V × V := fun j => (M.equivFin.symm j : V × V)
  have hf_inj : Function.Injective f :=
    fun a b hab => M.equivFin.symm.injective (Subtype.val_injective hab)
  have hf_mem : ∀ j, f j ∈ M := fun j => (M.equivFin.symm j).2
  have key : ∀ (b1 b2 : Bool) (x y : V), b1 ≠ b2 →
      (if b1 then x else y) = (if b2 then x else y) → x = y := by
    intro b1 b2 x y hb hif
    cases b1 <;> cases b2 <;> simp_all
  refine ⟨fun j => (f j).1, fun j => (f j).2, ?_, ?_⟩
  · rintro ⟨b1, j1⟩ ⟨b2, j2⟩ h
    have hj : j1 = j2 := by
      by_contra hjne
      have hfe : f j1 ≠ f j2 := fun hh => hjne (hf_inj hh)
      have hd := hdis (f j1) (hf_mem j1) (f j2) (hf_mem j2) hfe
      have hx1 : (if b1 then (f j1).1 else (f j1).2) ∈ ({(f j1).1, (f j1).2} : Set V) := by
        cases b1 <;> simp
      have h' : (if b1 then (f j1).1 else (f j1).2) = (if b2 then (f j2).1 else (f j2).2) := h
      have hx2 : (if b1 then (f j1).1 else (f j1).2) ∈ ({(f j2).1, (f j2).2} : Set V) := by
        rw [h']
        cases b2 <;> simp
      exact (Set.disjoint_left.mp hd) hx1 hx2
    subst hj
    have h' : (if b1 then (f j1).1 else (f j1).2) = (if b2 then (f j1).1 else (f j1).2) := h
    have hb : b1 = b2 := by
      by_contra hbne
      exact hne (f j1) (hf_mem j1) (key b1 b2 (f j1).1 (f j1).2 hbne h')
    subst hb
    rfl
  · intro j
    have := hf_mem j
    simpa using this
