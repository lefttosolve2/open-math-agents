import OMAStatements.S_mo_129287
import Mathlib

open OMA.S_mo_129287

private noncomputable def omittedEquiv {n : ℕ} (i : Fin (n + 1)) : Fin n ≃ {j // j ≠ i} :=
  Equiv.ofBijective (fun j => ⟨i.succAbove j, Fin.succAbove_ne _ _⟩)
    ⟨fun _ _ h => Fin.succAbove_right_injective (congrArg Subtype.val h),
      fun j => by
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq j.property
        exact ⟨k, Subtype.ext hk⟩⟩

private def restrict {n : ℕ} {i j : Fin (n + 1)}
    (e : Equiv.Perm (Fin (n + 1))) (he : e i = j) : {x // x ≠ i} ≃ {x // x ≠ j} :=
  e.subtypeEquiv (fun _ => by simp [← he])

private noncomputable def inducedPerm {n : ℕ} (i j : Fin (n + 1))
    (e : Equiv.Perm (Fin (n + 1))) (he : e i = j) : Equiv.Perm (Fin n) :=
  (omittedEquiv i).trans ((restrict e he).trans (omittedEquiv j).symm)

private lemma omit_reindex {n : ℕ} {R : Type*} {p : (Fin n → R) → R}
    (hp : ∀ x (σ : Equiv.Perm (Fin n)), p (x ∘ σ) = p x)
    (x : Fin (n + 1) → R) (i j : Fin (n + 1))
    (e : Equiv.Perm (Fin (n + 1))) (he : e i = j) :
    p (x ∘ e ∘ i.succAbove) = p (x ∘ j.succAbove) := by
  rw [← hp (x ∘ j.succAbove) (inducedPerm i j e he)]
  congr 1
  funext k
  change x (e (i.succAbove k)) = x (j.succAbove (inducedPerm i j e he k))
  congr 1
  let w := restrict e he (omittedEquiv i k)
  change w.val = ((omittedEquiv j) ((omittedEquiv j).symm w)).val
  exact (congrArg Subtype.val ((omittedEquiv j).apply_symm_apply w)).symm

theorem OMA.solution : type_of% @OMA.S_mo_129287.main := by
  intro n R _ p u hp
  constructor
  · intro x reps hreps
    unfold omitSum relativeTransfer
    apply Finset.sum_congr rfl
    intro i _
    rw [hreps i]
    rw [← Fin.succAbove_zero, omit_reindex hp x 0 i (reps i) (hreps i)]
  · intro x σ
    unfold omitSum
    calc
      _ = ∑ i, u (x (σ i)) * p (x ∘ (σ i).succAbove) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show ((x ∘ σ) ∘ i.succAbove) = x ∘ σ ∘ i.succAbove by rfl,
          omit_reindex hp x i (σ i) σ rfl]
        rfl
      _ = _ := Equiv.sum_comp σ (fun i => u (x i) * p (x ∘ i.succAbove))
