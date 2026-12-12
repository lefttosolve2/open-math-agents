import OMAStatements.S_mse_4781908
import Mathlib

open OMA.S_mse_4781908

theorem OMA.solution : type_of% @OMA.S_mse_4781908.main := by
  classical
  intro V _ G k
  constructor
  · rintro ⟨S, hS, hk⟩
    refine ⟨S.image (fun s => (s, true)), S.image (fun s => (s, false)), ?_, ?_, ?_⟩
    · rintro ⟨v, b⟩
      obtain ⟨u, hu, h⟩ := hS v
      refine ⟨(u, true), Finset.mem_image.2 ⟨u, hu, rfl⟩, ?_⟩
      rcases h with h | h
      · subst h
        cases b
        · right; simp [doubled]
        · left; rfl
      · right; exact Or.inl h
    · rintro ⟨v, b⟩
      obtain ⟨u, hu, h⟩ := hS v
      refine ⟨(u, false), Finset.mem_image.2 ⟨u, hu, rfl⟩, ?_⟩
      rcases h with h | h
      · subst h
        cases b
        · left; rfl
        · right; simp [doubled]
      · right; exact Or.inl h
    · have h1 : (S.image (fun s => (s, true))).card ≤ S.card := Finset.card_image_le
      have h2 : (S.image (fun s => (s, false))).card ≤ S.card := Finset.card_image_le
      have h3 : (S.image (fun s => (s, true)) ∩ S.image (fun s => (s, false))) = ∅ := by
        ext ⟨v, b⟩; simp only [Finset.mem_inter, Finset.mem_image, Finset.notMem_empty, iff_false]
        rintro ⟨⟨a, _, h⟩, ⟨c, _, h'⟩⟩
        simp only [Prod.mk.injEq] at h h'
        rw [← h.2] at h'; simp at h'
      rw [h3]; simp; omega
  · rintro ⟨A, B, hA, hB, hc⟩
    have key : ∀ C : Finset (V × Bool), dominates (doubled G) C → dominates G (C.image Prod.fst) := by
      intro C hC v
      obtain ⟨u, hu, h⟩ := hC (v, true)
      refine ⟨u.1, Finset.mem_image.2 ⟨u, hu, rfl⟩, ?_⟩
      rcases h with h | h
      · left; subst h; rfl
      · rcases h with h | h
        · right; exact h
        · left; exact h.1
    by_cases hle : A.card ≤ k
    · exact ⟨_, key A hA, Finset.card_image_le.trans hle⟩
    · refine ⟨_, key B hB, Finset.card_image_le.trans ?_⟩
      omega
