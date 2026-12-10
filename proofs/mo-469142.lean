import OMAStatements.S_mo_469142
import Mathlib

open Finset

theorem Ycount {m : ℕ} (c : Fin m → ℕ) (a : Fin m) (t : List (Fin m)) :
    (∀ b, (a :: t).count b = c b) ↔ (0 < c a ∧ ∀ b, t.count b = OMA.S_mo_469142.Lower c a b) := by
  constructor
  · intro h
    refine ⟨?_, fun b => ?_⟩
    · have := h a; rw [List.count_cons_self] at this; omega
    · unfold OMA.S_mo_469142.Lower
      have := h b
      by_cases hb : b = a
      · subst hb; rw [List.count_cons_self] at this; rw [if_pos rfl]; omega
      · rw [List.count_cons_of_ne (Ne.symm hb)] at this; rw [if_neg hb]; exact this
  · rintro ⟨hpos, h⟩ b
    have := h b
    unfold OMA.S_mo_469142.Lower at this
    by_cases hb : b = a
    · subst hb; rw [List.count_cons_self]; rw [if_pos rfl] at this; omega
    · rw [List.count_cons_of_ne (Ne.symm hb)]; rw [if_neg hb] at this; exact this

theorem Ymain {m : ℕ} (sep : Bool) : ∀ (n : ℕ) (last : Option (Fin m)) (c : Fin m → ℕ),
    ∃ words : Finset (List (Fin m)),
      (∀ w, w ∈ words ↔ OMA.S_mo_469142.Accepted sep last c n w) ∧
      words.card = OMA.S_mo_469142.enumerate sep n last c := by
  classical
  intro n
  induction n with
  | zero =>
    intro last c
    by_cases h : ∀ a, c a = 0
    · refine ⟨{[]}, fun w => ?_, ?_⟩
      · constructor
        · intro hw; rw [mem_singleton] at hw; subst hw
          exact ⟨rfl, fun a => by simp [h a], trivial⟩
        · rintro ⟨hl, _, _⟩; rw [mem_singleton]; exact List.eq_nil_of_length_eq_zero hl
      · simp [OMA.S_mo_469142.enumerate, h]
    · refine ⟨∅, fun w => ?_, ?_⟩
      · simp only [notMem_empty, false_iff]
        rintro ⟨hl, hc, _⟩
        apply h; intro a
        rw [← hc a, List.eq_nil_of_length_eq_zero hl]; simp
      · simp [OMA.S_mo_469142.enumerate, h]
  | succ n ih =>
    intro last c
    choose W hW1 hW2 using ih
    let F := univ.filter (fun a => 0 < c a ∧ OMA.S_mo_469142.Allowed sep last a)
    refine ⟨F.biUnion (fun a => (W (some a) (OMA.S_mo_469142.Lower c a)).image (List.cons a)),
      fun w => ?_, ?_⟩
    · rw [mem_biUnion]
      constructor
      · rintro ⟨a, haF, hw⟩
        rw [mem_image] at hw
        obtain ⟨t, ht, rfl⟩ := hw
        obtain ⟨hl, hc, hs⟩ := (hW1 _ _ t).1 ht
        have haF' := (mem_filter.1 haF).2
        exact ⟨by simp [hl], (Ycount c a t).2 ⟨haF'.1, hc⟩, haF'.2, hs⟩
      · rintro ⟨hl, hc, hs⟩
        cases w with
        | nil => simp at hl
        | cons a t =>
          obtain ⟨hpos, hc'⟩ := (Ycount c a t).1 hc
          refine ⟨a, mem_filter.2 ⟨mem_univ _, hpos, hs.1⟩, mem_image.2 ⟨t, (hW1 _ _ t).2
            ⟨by simpa using hl, hc', hs.2⟩, rfl⟩⟩
    · rw [card_biUnion]
      · simp only [card_image_of_injective _ (List.cons_injective), hW2]
        simp only [OMA.S_mo_469142.enumerate]
        rfl
      · intro a _ b _ hab
        rw [Function.onFun, disjoint_left]
        intro w hwa hwb
        obtain ⟨t, _, rfl⟩ := mem_image.1 hwa
        obtain ⟨t', _, h'⟩ := mem_image.1 hwb
        exact hab ((List.cons.inj h').1).symm

theorem OMA.solution : type_of% @OMA.S_mo_469142.main := fun m n sep last c => Ymain sep n last c
