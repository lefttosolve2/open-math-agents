import OMAStatements.S_mo_336621
import Mathlib

/-!
The centre and the three first vertices of the arms are rays; the centre is adjacent to the
three others, so no ray lies strictly between the centre ray and each of the three arm rays.
Two of the three arm rays lie on the same side of the centre ray, and the closer one then lies
strictly between the centre ray and the farther one: contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_336621.main := by
  have key : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ¬ OMA.S_mo_336621.HasResolutionFan a b c := by
    intro a b c ha hb hc
    rintro ⟨lo, hi, rays, -, -, e, he⟩
    have hP : ∀ i : Fin 3,
        (some (i, 0) : Option (Fin 3 × ℕ)) ∈ OMA.S_mo_336621.vertices a b c := by
      intro i
      fin_cases i
      exacts [ha, hb, hc]
    have hCm : (none : Option (Fin 3 × ℕ)) ∈ OMA.S_mo_336621.vertices a b c := True.intro
    obtain ⟨P, hPv⟩ : ∃ P : Fin 3 → OMA.S_mo_336621.vertices a b c,
        ∀ i, (P i).val = some (i, 0) := ⟨fun i => ⟨_, hP i⟩, fun _ => rfl⟩
    obtain ⟨C, hCv⟩ : ∃ C : OMA.S_mo_336621.vertices a b c, C.val = none := ⟨⟨_, hCm⟩, rfl⟩
    have hadj : ∀ i, ¬ ∃ r ∈ rays, (e C).val < r ∧ r < (e (P i)).val ∨
        (e (P i)).val < r ∧ r < (e C).val := by
      intro i
      have h := he C (P i)
      rw [hPv, hCv] at h
      exact (h.mp rfl).2
    have hval : ∀ u v : OMA.S_mo_336621.vertices a b c, u ≠ v → (e u).val ≠ (e v).val :=
      fun u v huv h => huv (e.injective (Subtype.ext h))
    have hCP : ∀ i, P i ≠ C := by
      intro i h
      have h' := congrArg Subtype.val h
      rw [hPv, hCv] at h'
      cases h'
    have hPP : ∀ i j, i ≠ j → P i ≠ P j := by
      intro i j hij h
      have h' := congrArg Subtype.val h
      rw [hPv, hPv] at h'
      exact hij (Prod.mk.inj (Option.some.inj h')).1
    have hs : ∀ x y y' : ℚ, y ∈ rays → y' ∈ rays → y ≠ y' →
        (¬ ∃ r ∈ rays, x < r ∧ r < y ∨ y < r ∧ r < x) →
        (¬ ∃ r ∈ rays, x < r ∧ r < y' ∨ y' < r ∧ r < x) →
        ¬ (y < x ∧ y' < x) ∧ ¬ (x < y ∧ x < y') := by
      intro x y y' hy hy' hne h1 h2
      constructor
      · rintro ⟨c1, c2⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact h1 ⟨y', hy', Or.inr ⟨h, c2⟩⟩
        · exact h2 ⟨y, hy, Or.inr ⟨h, c1⟩⟩
      · rintro ⟨c1, c2⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact h2 ⟨y, hy, Or.inl ⟨c1, h⟩⟩
        · exact h1 ⟨y', hy', Or.inl ⟨c2, h⟩⟩
    have h01 := hs _ _ _ (e (P 0)).2 (e (P 1)).2 (hval _ _ (hPP 0 1 (by decide))) (hadj 0) (hadj 1)
    have h02 := hs _ _ _ (e (P 0)).2 (e (P 2)).2 (hval _ _ (hPP 0 2 (by decide))) (hadj 0) (hadj 2)
    have h12 := hs _ _ _ (e (P 1)).2 (e (P 2)).2 (hval _ _ (hPP 1 2 (by decide))) (hadj 1) (hadj 2)
    rcases lt_or_gt_of_ne (hval _ _ (hCP 0)) with c0 | c0 <;>
    rcases lt_or_gt_of_ne (hval _ _ (hCP 1)) with c1 | c1 <;>
    rcases lt_or_gt_of_ne (hval _ _ (hCP 2)) with c2 | c2
    · exact h01.1 ⟨c0, c1⟩
    · exact h01.1 ⟨c0, c1⟩
    · exact h02.1 ⟨c0, c2⟩
    · exact h12.2 ⟨c1, c2⟩
    · exact h12.1 ⟨c1, c2⟩
    · exact h02.2 ⟨c0, c2⟩
    · exact h01.2 ⟨c0, c1⟩
    · exact h01.2 ⟨c0, c1⟩
  refine ⟨fun n hn => key 1 1 (n - 3) one_pos one_pos (by omega), key 1 2 2 one_pos two_pos two_pos,
    key 1 2 3 one_pos two_pos (by norm_num), key 1 2 4 one_pos two_pos (by norm_num)⟩
