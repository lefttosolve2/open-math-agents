import OMAStatements.S_mo_289246
import Mathlib

/-!
A permutation lies in flagGroup label iff it preserves every label. With label = id this forces
the identity, so borel n is trivial, each cell is a singleton and the cells cover everything.
A permutation of the sigma type preserving first components acts blockwise: the block maps are
injective self-maps of finite types, hence permutations, and sigmaCongrRight of them is w.
-/

theorem OMA.solution : type_of% @OMA.S_mo_289246.main := by
  have O : ∀ {Y : Type} {k : ℕ} (label : Y → Fin k) (w : Equiv.Perm Y),
      w ∈ OMA.S_mo_289246.flagGroup label ↔ ∀ x, label (w x) = label x := by
    intro Y k label w
    show (∀ j x, label (w x) ≤ j ↔ label x ≤ j) ↔ _
    constructor
    · intro hw x
      exact le_antisymm ((hw (label x) x).mpr le_rfl) ((hw (label (w x)) x).mp le_rfl)
    · intro hw j x
      rw [hw x]
  have hB : ∀ n, OMA.S_mo_289246.borel n = ⊥ := by
    intro n
    rw [Subgroup.eq_bot_iff_forall]
    intro w hw
    exact Equiv.ext fun x => (O id w).mp hw x
  have hC : ∀ n (w : Equiv.Perm (Fin n)), OMA.S_mo_289246.cell n w = {w} := by
    intro n w
    ext g
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [hB, Subgroup.mem_bot] at ha hb
      subst ha hb
      simp
    · rintro rfl
      exact ⟨1, one_mem _, 1, one_mem _, by simp⟩
  refine ⟨?_, fun n _ => ⟨hB n, hC n, Set.eq_univ_of_forall fun g =>
    Set.mem_iUnion.mpr ⟨g, by rw [hC]; exact Set.mem_singleton g⟩⟩⟩
  intro k _ d _ ι
  refine ⟨Equiv.Perm.sigmaCongrRightHom_injective, ?_⟩
  ext w
  rw [MonoidHom.mem_range, O]
  constructor
  · rintro ⟨σ, rfl⟩ ⟨i, y⟩
    rfl
  · intro hw
    have hw1 : ∀ x, (w x).1 = x.1 := hw
    have key : ∀ (i : Fin k) (z : Σ i, Fin (d i)) (hz : z.1 = i),
        (⟨i, Fin.cast (congrArg d hz) z.2⟩ : Σ i, Fin (d i)) = z := by
      rintro i ⟨j, y⟩ hz
      subst hz
      rfl
    let f : ∀ i, Fin (d i) → Fin (d i) := fun i y =>
      Fin.cast (congrArg d (hw1 ⟨i, y⟩)) (w ⟨i, y⟩).2
    have hf : ∀ i y, (⟨i, f i y⟩ : Σ i, Fin (d i)) = w ⟨i, y⟩ :=
      fun i y => key i _ (hw1 ⟨i, y⟩)
    have inj : ∀ i, Function.Injective (f i) := by
      intro i y y' h
      have h2 : w ⟨i, y⟩ = w ⟨i, y'⟩ := by rw [← hf, ← hf, h]
      exact eq_of_heq (Sigma.mk.inj (w.injective h2)).2
    exact ⟨fun i => Equiv.ofBijective (f i) (Finite.injective_iff_bijective.mp (inj i)),
      Equiv.ext fun ⟨i, y⟩ => hf i y⟩
