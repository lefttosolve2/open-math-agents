import OMAStatements.S_mo_19486
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open OMA.S_mo_19486

private def relabel {n m q : ℕ} {b c : Fin m ↪ Fin q} (e : Equiv.Perm (Fin q))
    (he : ∀ j, e (b j) = c j) (x : Completion n m q b) : Completion n m q c :=
  ⟨fun i j => e (x.1 i j), fun i => e.injective.comp (x.2.1 i),
    fun j => e.injective.comp (x.2.2.1 j),
    fun i j => (he j) ▸ (e.injective.ne (x.2.2.2 i j))⟩

private theorem same_count (n m q : ℕ) (b c : Fin m ↪ Fin q) :
    Nat.card (Completion n m q b) = Nat.card (Completion n m q c) := by
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair b c b.injective c.injective
  have hi (j) : e.symm (c j) = b j := by rw [← he, Equiv.symm_apply_apply]
  apply Nat.card_congr
  exact ⟨relabel e he, relabel e.symm hi,
    fun x => Subtype.ext (by funext i j; exact e.symm_apply_apply _),
    fun x => Subtype.ext (by funext i j; exact e.apply_symm_apply _)⟩

theorem OMA.solution : type_of% @OMA.S_mo_19486.main := by
  classical
  intro n m
  have counts (q : ℕ) :
      Nat.card (Σ b : Fin m ↪ Fin q, Completion n m q b) = sample n m q := by
    unfold sample
    split_ifs with h
    · simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
      calc
        _ = ∑ _b : Fin m ↪ Fin q, Fintype.card (Completion n m q (Fin.castLEEmb h)) := by
          apply Finset.sum_congr rfl
          intro b _
          simpa only [Nat.card_eq_fintype_card] using same_count n m q b (Fin.castLEEmb h)
        _ = _ := by simp [Fintype.card_embedding_eq]
    · haveI : IsEmpty (Σ b : Fin m ↪ Fin q, Completion n m q b) :=
        ⟨fun x => h (by simpa using Fintype.card_le_of_embedding x.1)⟩
      exact Nat.card_of_isEmpty
  refine ⟨counts, ?_⟩
  intro P hP hval
  apply Lagrange.eq_interpolate_of_eval_eq
  · exact (Nat.cast_injective (R := ℚ)).injOn
  · simpa using hP
  · intro q _
    rw [hval,counts]
