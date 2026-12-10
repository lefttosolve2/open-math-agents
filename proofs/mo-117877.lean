import OMAStatements.S_mo_117877
import Mathlib
open OMA.S_mo_117877

lemma natSet_bdd (n : ℕ) : BddAbove {k : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ APFreeNat S ∧ S.card = k} := by
  refine ⟨n, ?_⟩
  rintro k ⟨S, hS, _, rfl⟩
  have := Finset.card_le_card hS
  simpa using this

lemma modSet_bdd (m : ℕ) [NeZero m] : BddAbove {k : ℕ | ∃ S : Finset (ZMod m), APFreeMod m S ∧ S.card = k} := by
  refine ⟨m, ?_⟩
  rintro k ⟨S, _, rfl⟩
  have := Finset.card_le_univ S
  simpa [ZMod.card] using this

lemma modSet_ne (m : ℕ) : {k : ℕ | ∃ S : Finset (ZMod m), APFreeMod m S ∧ S.card = k}.Nonempty :=
  ⟨0, ∅, by simp [APFreeMod], rfl⟩

lemma natSet_ne (n : ℕ) : {k : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ APFreeNat S ∧ S.card = k}.Nonempty :=
  ⟨0, ∅, by simp, by simp [APFreeNat], rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_117877.main := by
  intro n hn
  haveI : NeZero n := ⟨by omega⟩
  haveI : NeZero (2 * n) := ⟨by omega⟩
  constructor
  · apply csSup_le_csSup (natSet_bdd n) (modSet_ne n)
    rintro k ⟨S, hS, rfl⟩
    refine ⟨S.image (fun a => a.val + 1), ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨a, _, rfl⟩ := hx
      have := ZMod.val_lt a
      simp only [Finset.mem_Icc]; omega
    · intro x hx y hy z hz hxy hxz hyz hsum
      simp only [Finset.mem_image] at hx hy hz
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      obtain ⟨c, hc, rfl⟩ := hz
      have hab : a ≠ b := fun h => hxy (by rw [h])
      have hac : a ≠ c := fun h => hxz (by rw [h])
      have hbc : b ≠ c := fun h => hyz (by rw [h])
      apply hS a ha b hb c hc hab hac hbc
      have e : a.val + b.val = 2 * c.val := by omega
      have e2 : ((a.val + b.val : ℕ) : ZMod n) = ((2 * c.val : ℕ) : ZMod n) := by rw [e]
      push_cast at e2
      simpa [ZMod.natCast_zmod_val] using e2
    · apply Finset.card_image_of_injective
      intro a b h
      simp only [add_left_inj] at h
      exact ZMod.val_injective n h
  · apply csSup_le_csSup (modSet_bdd (2 * n)) (natSet_ne n)
    rintro k ⟨S, hS, hAP, rfl⟩
    have hmem : ∀ a ∈ S, 1 ≤ a ∧ a ≤ n := fun a ha => by
      have := hS ha; simpa using this
    have hinj : Set.InjOn (fun a : ℕ => (a : ZMod (2 * n))) S := by
      intro a ha b hb h
      simp only at h
      rw [ZMod.natCast_eq_natCast_iff] at h
      have := hmem a ha; have := hmem b hb
      exact Nat.ModEq.eq_of_lt_of_lt h (by omega) (by omega)
    refine ⟨S.image (fun a : ℕ => (a : ZMod (2 * n))), ?_, Finset.card_image_of_injOn hinj⟩
    intro x hx y hy z hz hxy hxz hyz hsum
    simp only [Finset.mem_image] at hx hy hz
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    obtain ⟨c, hc, rfl⟩ := hz
    have hab : a ≠ b := fun h => hxy (by rw [h])
    have hac : a ≠ c := fun h => hxz (by rw [h])
    have hbc : b ≠ c := fun h => hyz (by rw [h])
    apply hAP a ha b hb c hc hab hac hbc
    have e2 : ((a + b : ℕ) : ZMod (2 * n)) = ((2 * c : ℕ) : ZMod (2 * n)) := by
      push_cast; exact hsum
    rw [ZMod.natCast_eq_natCast_iff] at e2
    have h1 := hmem a ha; have h2 := hmem b hb; have h3 := hmem c hc
    have hlt : a + b < 2 * n := by omega
    by_cases hcn : c = n
    · subst hcn
      have e3 : 2 * c ≡ 0 [MOD 2 * c] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
      have := Nat.ModEq.eq_of_lt_of_lt (e2.trans e3) hlt (by omega)
      omega
    · exact Nat.ModEq.eq_of_lt_of_lt e2 hlt (by omega)
