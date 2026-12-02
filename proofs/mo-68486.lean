import OMAStatements.S_mo_68486
import Mathlib

namespace OMA.S_mo_68486

theorem rows_concat {b : ℕ} (base : List (Row b)) (ps : List (Perm b)) (p : Perm b) :
    rows base (ps ++ [p]) = rows base ps ++ block base p := by
  simp [rows, List.flatMap_append, List.append_assoc]

end OMA.S_mo_68486

theorem OMA.solution : type_of% @OMA.S_mo_68486.main := by
  intro b base k
  induction k with
  | zero =>
    intro ps
    simp only [OMA.S_mo_68486.search]
    constructor
    · intro h
      split_ifs at h with hb
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨rfl, by simpa [OMA.S_mo_68486.rows] using hb⟩
      · simp at h
    · rintro ⟨hl, hp⟩
      rw [List.length_eq_zero_iff] at hl
      subst hl
      have hb : base.Pairwise OMA.S_mo_68486.compatible := by
        simpa [OMA.S_mo_68486.rows] using hp
      rw [if_pos hb]
      exact Finset.mem_singleton_self _
  | succ k ih =>
    intro ps
    simp only [OMA.S_mo_68486.search, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨qs, hqs, p, ⟨hp1, hp2⟩, rfl⟩
      obtain ⟨hl, hq⟩ := (ih qs).mp hqs
      refine ⟨by simp [hl], ?_⟩
      rw [OMA.S_mo_68486.rows_concat, List.pairwise_append]
      exact ⟨hq, hp1, hp2⟩
    · rintro ⟨hl, hp⟩
      rcases List.eq_nil_or_concat ps with h | ⟨qs, p, rfl⟩
      · subst h
        simp at hl
      · rw [List.concat_eq_append] at hl hp ⊢
        rw [OMA.S_mo_68486.rows_concat, List.pairwise_append] at hp
        simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
        exact ⟨qs, (ih qs).mpr ⟨hl, hp.1⟩, p, ⟨hp.2.1, hp.2.2⟩, rfl⟩
