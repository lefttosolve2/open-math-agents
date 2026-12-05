import OMAStatements.S_arxiv_2209_04910
import Mathlib

lemma OMA.prime_dvd_card {F : Type} [Field F] [Fintype F] (p : ℕ) (hp : p.Prime)
    (h : (p : F) = 0) : p ∣ Fintype.card F := by
  have h1 : addOrderOf (1 : F) ∣ p := addOrderOf_dvd_of_nsmul_eq_zero (by simpa using h)
  have h2 : addOrderOf (1 : F) ∣ Fintype.card F := addOrderOf_dvd_card
  rcases (Nat.dvd_prime hp).1 h1 with h3 | h3
  · exact absurd (AddMonoid.addOrderOf_eq_one_iff.1 h3) one_ne_zero
  · rwa [h3] at h2

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04910.main := by
  intro F _ _ _ hodd
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have := OMA.prime_dvd_card (F := F) 2 Nat.prime_two (by exact_mod_cast h)
    omega
  have h3' : Fintype.card F % 3 ≠ 0 → (3 : F) ≠ 0 := by
    intro hc h
    have := OMA.prime_dvd_card (F := F) 3 Nat.prime_three (by exact_mod_cast h)
    omega
  refine ⟨fun h3 x hx => ?_, fun h3 => ?_⟩
  · have h3n : (3 : F) ≠ 0 := h3' (by omega)
    obtain ⟨w, hw⟩ : ∃ w : F, w = (3 * x - 1) / 2 := ⟨_, rfl⟩
    have hw1 : w ^ 2 + w + 1 = 0 := by
      have : w ^ 2 + w + 1 = 3 * (3 * x ^ 2 + 1) / (2 * 2) := by
        rw [hw]; field_simp; ring
      rw [this, hx]; simp
    have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw1
    have hwne : w ≠ 1 := by
      intro h; rw [h] at hw1; apply h3n; linear_combination hw1
    have hw0 : w ≠ 0 := by
      intro h; rw [h] at hw3; simp at hw3
    have hd1 : orderOf w ∣ 3 := orderOf_dvd_of_pow_eq_one hw3
    have hd2 : orderOf w ∣ Fintype.card F - 1 :=
      orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one w hw0)
    rcases (Nat.dvd_prime Nat.prime_three).1 hd1 with h | h
    · exact hwne (orderOf_eq_one_iff.1 h)
    · rw [h] at hd2
      have : 0 < Fintype.card F := Fintype.card_pos
      omega
  · have h3n : (3 : F) ≠ 0 := h3' (by omega)
    have hdvd : 3 ∣ Fintype.card Fˣ := by
      rw [Fintype.card_units]; omega
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hdvd
    obtain ⟨w, hw⟩ : ∃ w : F, w = (u : F) := ⟨_, rfl⟩
    have hw3 : w ^ 3 = 1 := by
      have := pow_orderOf_eq_one u
      rw [hu] at this
      rw [hw, ← Units.val_pow_eq_pow_val, this, Units.val_one]
    have hwne : w ≠ 1 := by
      intro h
      have : u = 1 := Units.ext (by rw [← hw, h, Units.val_one])
      rw [this, orderOf_one] at hu
      omega
    have hw1 : w ^ 2 + w + 1 = 0 := by
      have : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination hw3
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h) hwne
      · exact h
    obtain ⟨x, hx⟩ : ∃ x : F, x = (2 * w + 1) / 3 := ⟨_, rfl⟩
    have hx0 : 3 * x ^ 2 + 1 = 0 := by
      have : 3 * x ^ 2 + 1 = 4 * (w ^ 2 + w + 1) / 3 := by
        rw [hx]; field_simp; ring
      rw [this, hw1]; simp
    have hxne : x ≠ -x := by
      intro h
      have h' : 2 * x = 0 := by linear_combination h
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact h2 h''
      · rw [h''] at hx0; simp at hx0
    have hset : (Finset.univ.filter (fun z : F => 3 * z ^ 2 + 1 = 0)) = {x, -x} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hz
        have h4 : (z - x) * (z + x) = 0 := by
          have h5 : 3 * ((z - x) * (z + x)) = 0 := by linear_combination hz - hx0
          rcases mul_eq_zero.1 h5 with h | h
          · exact absurd h h3n
          · exact h
        rcases mul_eq_zero.1 h4 with h | h
        · left; linear_combination h
        · right; linear_combination h
      · rintro (rfl | rfl)
        · exact hx0
        · linear_combination hx0
    rw [hset, Finset.card_pair hxne]
