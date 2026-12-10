import OMAStatements.S_mse_2861089
import Mathlib

open OMA.S_mse_2861089

theorem ram_aux {V : Type} [DecidableEq V] (colour : V → V → Bool) (hsym : ∀ x y, colour x y = colour y x) :
    ∀ N : ℕ, ∀ a b : ℕ, a + b = N → ∀ s : Finset V, (a+b).choose a ≤ s.card →
      (∃ t ⊆ s, a+1 ≤ t.card ∧ monochromatic colour true t) ∨
      (∃ t ⊆ s, b+1 ≤ t.card ∧ monochromatic colour false t) := by
  intro N
  induction N with
  | zero =>
    intro a b hab s hs
    have ha : a = 0 := by omega
    subst ha
    have h1 : (0 + b).choose 0 = 1 := Nat.choose_zero_right _
    obtain ⟨x, hx⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
    left
    refine ⟨{x}, by simpa using hx, by simp, ?_⟩
    intro y hy z hz hyz
    simp at hy hz; subst hy; subst hz; exact absurd rfl hyz
  | succ N ih =>
    intro a b hab s hs
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have h1 : (0 + b).choose 0 = 1 := Nat.choose_zero_right _
      obtain ⟨x, hx⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
      left
      refine ⟨{x}, by simpa using hx, by simp, ?_⟩
      intro y hy z hz hyz
      simp at hy hz; subst hy; subst hz; exact absurd rfl hyz
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      have h1 : (a + 0).choose a = 1 := by rw [Nat.add_zero, Nat.choose_self]
      obtain ⟨x, hx⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
      right
      refine ⟨{x}, by simpa using hx, by simp, ?_⟩
      intro y hy z hz hyz
      simp at hy hz; subst hy; subst hz; exact absurd rfl hyz
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hpos : 0 < s.card := lt_of_lt_of_le (Nat.choose_pos (by omega)) hs
    obtain ⟨v, hv⟩ : s.Nonempty := Finset.card_pos.mp hpos
    set R := (s.erase v).filter (fun y => colour v y = true) with hR
    set Bl := (s.erase v).filter (fun y => ¬ colour v y = true) with hBl
    have hcard : R.card + Bl.card = s.card - 1 := by
      rw [hR, hBl, Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
    have hch : (a' + 1 + (b' + 1)).choose (a' + 1) =
        (a' + (b' + 1)).choose a' + (a' + 1 + b').choose (a' + 1) := by
      have e1 : a' + 1 + (b' + 1) = (a' + b' + 1) + 1 := by omega
      have e2 : a' + (b' + 1) = a' + b' + 1 := by omega
      have e3 : a' + 1 + b' = a' + b' + 1 := by omega
      rw [e1, e2, e3, Nat.choose_succ_succ]
    have hRs : R ⊆ s := fun y hy => Finset.mem_of_mem_erase (Finset.mem_filter.1 hy).1
    have hBs : Bl ⊆ s := fun y hy => Finset.mem_of_mem_erase (Finset.mem_filter.1 hy).1
    have hvR : v ∉ R := fun h => by simp [hR] at h
    have hvB : v ∉ Bl := fun h => by simp [hBl] at h
    by_cases hc : (a' + (b' + 1)).choose a' ≤ R.card
    · rcases ih a' (b' + 1) (by omega) R hc with ⟨t, ht, htc, htm⟩ | ⟨t, ht, htc, htm⟩
      · left
        refine ⟨insert v t, ?_, ?_, ?_⟩
        · exact Finset.insert_subset hv (ht.trans hRs)
        · rw [Finset.card_insert_of_notMem (fun h => hvR (ht h))]; omega
        · intro x hx y hy hxy
          rw [Finset.mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact absurd rfl hxy
          · exact (Finset.mem_filter.1 (ht hy)).2
          · rw [hsym]; exact (Finset.mem_filter.1 (ht hx)).2
          · exact htm x hx y hy hxy
      · right; exact ⟨t, ht.trans hRs, htc, htm⟩
    · have hc' : (a' + 1 + b').choose (a' + 1) ≤ Bl.card := by omega
      rcases ih (a' + 1) b' (by omega) Bl hc' with ⟨t, ht, htc, htm⟩ | ⟨t, ht, htc, htm⟩
      · left; exact ⟨t, ht.trans hBs, htc, htm⟩
      · right
        refine ⟨insert v t, ?_, ?_, ?_⟩
        · exact Finset.insert_subset hv (ht.trans hBs)
        · rw [Finset.card_insert_of_notMem (fun h => hvB (ht h))]; omega
        · intro x hx y hy hxy
          rw [Finset.mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact absurd rfl hxy
          · simpa using (Finset.mem_filter.1 (ht hy)).2
          · rw [hsym]; simpa using (Finset.mem_filter.1 (ht hx)).2
          · exact htm x hx y hy hxy

theorem OMA.solution : type_of% @OMA.S_mse_2861089.main := by
  intro V _ colour hsym
  have h1 := fun a b => ram_aux colour hsym (a + b) a b rfl
  refine ⟨h1, ?_⟩
  intro n s hs
  have hc : (n + n).choose n ≤ s.card := by
    refine le_trans ?_ hs
    have := Nat.choose_le_two_pow (n + n) n
    calc (n + n).choose n ≤ 2 ^ (n + n) := this
      _ = 4 ^ n := by rw [← two_mul, pow_mul]; norm_num
  rcases h1 n n s hc with ⟨t, ht, htc, htm⟩ | ⟨t, ht, htc, htm⟩
  · exact ⟨true, t, ht, htc, htm⟩
  · exact ⟨false, t, ht, htc, htm⟩
