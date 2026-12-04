import OMAStatements.S_arxiv_2312_16776
import Mathlib

open OMA.S_arxiv_2312_16776

theorem opus43_none {n : ℕ} (i j : Fin n) (k : ℕ) : (step i j)^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, show step i j none = none from rfl, ih]

theorem opus43_great {n : ℕ} (i j : Fin n) (S : Finset (Fin n)) (L : ℕ)
    (h1 : (step i j)^[L] (some S) ≠ none) (h2 : (step i j)^[L + 1] (some S) = none) :
    IsGreatest {k : ℕ | (step i j)^[k] (some S) ≠ none} L := by
  refine ⟨h1, fun k hk => ?_⟩
  by_contra hlt
  push_neg at hlt
  apply hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + (L + 1) := ⟨k - (L + 1), by omega⟩
  rw [Function.iterate_add_apply, h2, opus43_none]

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_16776.main := by
  intro n i j hij S hS
  have hne : i ≠ j := by intro h; rw [h] at hij; omega
  simp only
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
  refine ⟨opus43_great i j S _ ?_ ?_, opus43_great j i S _ ?_ ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp_all [lengthUp, step, weight, Finset.mem_erase, Finset.mem_insert, hne, hne.symm]
  all_goals first
    | (rintro C (rfl | rfl)
       · exact ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩
       · exact ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hne, hj⟩⟩)
    | (intro C hC h
       split_ifs at h with hjC
       · have : j ∈ C.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne, hjC⟩
         rw [h] at this; exact hj this
       · have : j ∈ insert j C := Finset.mem_insert_self j C
         rw [h] at this; exact hj this)
    | (intro C
       refine ⟨⟨?_, ?_⟩, ?_⟩
       · rintro rfl
         refine ⟨Finset.mem_erase.mpr ⟨hne, hi⟩, ?_⟩
         rw [if_neg (by simp), Finset.insert_erase hj]
       · rintro ⟨hiC, h⟩
         split_ifs at h with hjC
         · have : i ∉ C.erase i := Finset.notMem_erase i C
           rw [h] at this; exact absurd hi this
         · rw [← h, Finset.erase_insert hjC]
       · rintro rfl
         funext k
         simp only [weight, Pi.sub_apply, Pi.neg_apply, Pi.single_apply, Finset.mem_erase,
           Finset.mem_insert]
         split_ifs <;> simp_all)
    | (intro C
       refine ⟨⟨?_, ?_⟩, ?_⟩
       · rintro rfl
         refine ⟨Finset.mem_insert_self i S, ?_⟩
         rw [if_pos (Finset.mem_insert_of_mem hj), Finset.erase_insert hi]
       · rintro ⟨hiC, h⟩
         split_ifs at h with hjC
         · rw [← h, Finset.insert_erase hiC]
         · have : i ∈ insert j C := Finset.mem_insert_of_mem hiC
           rw [h] at this; exact absurd this hi
       · rintro rfl
         funext k
         simp only [weight, Pi.sub_apply, Pi.neg_apply, Pi.single_apply, Finset.mem_erase,
           Finset.mem_insert]
         split_ifs <;> simp_all)

