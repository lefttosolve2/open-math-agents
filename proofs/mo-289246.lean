import OMAStatements.S_mo_289246
import Mathlib

theorem Hsig {k : ℕ} {d : Fin k → ℕ} (z : Σ i, Fin (d i)) (i : Fin k) (p : z.1 = i) :
    z = ⟨i, Fin.cast (congrArg d p) z.2⟩ := by
  obtain ⟨j, b⟩ := z
  simp only at p
  subst p
  rfl

theorem Hsig2 {k : ℕ} {d : Fin k → ℕ} (z : Σ i, Fin (d i)) (i : Fin k) (b : Fin (d i))
    (p : z.1 = i) (h : z = ⟨i, b⟩) : Fin.cast (congrArg d p) z.2 = b := by
  subst h
  rfl

theorem Hinv1 {k : ℕ} {d : Fin k → ℕ} (w : Equiv.Perm (Σ i, Fin (d i)))
    (hw : ∀ x, (w x).1 = x.1) (i : Fin k) (a : Fin (d i)) :
    w.symm ⟨i, Fin.cast (congrArg d (hw ⟨i, a⟩)) (w ⟨i, a⟩).2⟩ = ⟨i, a⟩ := by
  rw [← Hsig (w ⟨i, a⟩) i (hw ⟨i, a⟩), Equiv.symm_apply_apply]

theorem Hfib {k : ℕ} {d : Fin k → ℕ} (w : Equiv.Perm (Σ i, Fin (d i)))
    (hw : ∀ x, (w x).1 = x.1) : ∃ σ : ∀ i, Equiv.Perm (Fin (d i)),
      Equiv.Perm.sigmaCongrRightHom (fun i => Fin (d i)) σ = w := by
  have hw' : ∀ x, (w.symm x).1 = x.1 := by
    intro x
    have := hw (w.symm x)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  let σ : ∀ i, Equiv.Perm (Fin (d i)) := fun i =>
    { toFun := fun a => Fin.cast (congrArg d (hw ⟨i, a⟩)) (w ⟨i, a⟩).2
      invFun := fun a => Fin.cast (congrArg d (hw' ⟨i, a⟩)) (w.symm ⟨i, a⟩).2
      left_inv := fun a => Hsig2 _ _ _ (hw' _) (Hinv1 w hw i a)
      right_inv := fun a => Hsig2 _ _ _ (hw _) (Hinv1 w.symm hw' i a) }
  refine ⟨σ, ?_⟩
  ext1 x
  obtain ⟨i, a⟩ := x
  show (⟨i, σ i a⟩ : Σ i, Fin (d i)) = w ⟨i, a⟩
  exact (Hsig (w ⟨i, a⟩) i (hw ⟨i, a⟩)).symm

theorem OMA.solution : type_of% @OMA.S_mo_289246.main := by
  refine ⟨?_, ?_⟩
  · intro k _ d _ ι
    refine ⟨Equiv.Perm.sigmaCongrRightHom_injective, ?_⟩
    ext w
    rw [MonoidHom.mem_range]
    constructor
    · rintro ⟨σ, rfl⟩
      intro j x
      rfl
    · intro hw
      have hw2 : ∀ j x, (w x).1 ≤ j ↔ x.1 ≤ j := hw
      apply Hfib w
      intro x
      exact le_antisymm ((hw2 x.1 x).mpr le_rfl) ((hw2 (w x).1 x).mp le_rfl)
  · intro n _
    have hb : OMA.S_mo_289246.borel n = ⊥ := by
      ext w
      simp only [Subgroup.mem_bot]
      constructor
      · intro hw
        have hw2 : ∀ j x, id (w x) ≤ j ↔ id x ≤ j := hw
        ext1 x
        exact le_antisymm ((hw2 x x).mpr le_rfl) ((hw2 (w x) x).mp le_rfl)
      · rintro rfl
        exact (OMA.S_mo_289246.borel n).one_mem
    have hc : ∀ w, OMA.S_mo_289246.cell n w = {w} := by
      intro w
      ext g
      simp only [OMA.S_mo_289246.cell, hb, Subgroup.mem_bot, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, rfl, b, rfl, rfl⟩; simp
      · rintro rfl; exact ⟨1, rfl, 1, rfl, by simp⟩
    refine ⟨hb, hc, ?_⟩
    ext g
    simp only [Set.mem_iUnion, hc, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact ⟨g, rfl⟩
