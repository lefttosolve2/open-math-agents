import OMAStatements.S_mo_260740
import Mathlib

namespace OMA.Aux_mo_260740

lemma inner_card (n i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ n - 1) :
    ((Finset.Icc 2 (n+1)).filter fun a => ¬ (i + a) % n = 0).card = n - 1 := by
  have hn : 2 ≤ n := by omega
  have key : (Finset.Icc 2 (n+1)).filter (fun a => ¬ (i + a) % n = 0)
      = Finset.Icc 2 (n+1) \ {if i ≤ n - 2 then n - i else n + 1} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      intro h
      apply h2
      split_ifs at h with hh
      · subst h; rw [show i + (n - i) = n by omega]; simp
      · subst h; rw [show i + (n + 1) = n * 1 + (i+1) by ring]
        rw [show i + 1 = n by omega]; simp
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      intro h
      have hd : n ∣ i + a := Nat.dvd_of_mod_eq_zero h
      obtain ⟨c, hc⟩ := hd
      apply h2
      split_ifs with hh
      · have h3 : c < 2 := Nat.lt_of_mul_lt_mul_left (a := n) (by rw [← hc]; omega)
        have h4 : 0 < c := by
          rcases Nat.eq_zero_or_pos c with h | h
          · subst h; omega
          · exact h
        have : c = 1 := by omega
        subst this; omega
      · have h3 : c < 3 := Nat.lt_of_mul_lt_mul_left (a := n) (by rw [← hc]; omega)
        have h4 : 1 < c := Nat.lt_of_mul_lt_mul_left (a := n) (by rw [← hc]; omega)
        have : c = 2 := by omega
        subst this; omega
  rw [key, Finset.card_sdiff_of_subset]
  · simp
  · intro x hx
    simp only [Finset.mem_singleton] at hx
    simp only [Finset.mem_Icc]
    split_ifs at hx <;> omega
  
end OMA.Aux_mo_260740

theorem OMA.solution : type_of% @OMA.S_mo_260740.main := by
  intro n hn
  unfold OMA.S_mo_260740.countAtLeastTwo
  have hfil : ((Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 2 (n + 1)).filter fun p : ℕ × ℕ =>
      ∀ k : ℕ, k < 2 → ((OMA.S_mo_260740.syzygy n p.1 p.2)^[k] p).1 ≠ 0)
      = (Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 2 (n + 1)).filter fun p : ℕ × ℕ =>
        ¬ (p.1 + p.2) % n = 0 := by
    apply Finset.filter_congr
    rintro ⟨i, a⟩ hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    constructor
    · intro h
      have := h 1 (by norm_num)
      simpa [OMA.S_mo_260740.syzygy] using this
    · intro h k hk
      interval_cases k
      · simp; omega
      · simpa [OMA.S_mo_260740.syzygy] using h
  rw [hfil, Finset.card_filter, Finset.sum_product]
  have : ∀ i ∈ Finset.Icc 1 (n - 1),
      (∑ a ∈ Finset.Icc 2 (n + 1), if ¬ (i + a) % n = 0 then 1 else 0) = n - 1 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [← Finset.card_filter]
    exact OMA.Aux_mo_260740.inner_card n i hi.1 hi.2
  rw [Finset.sum_congr rfl this]
  simp [sq]
