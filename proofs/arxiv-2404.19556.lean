import OMAStatements.S_arxiv_2404_19556
import Mathlib

open OMA.S_arxiv_2404_19556

namespace OMA.P_arxiv_2404_19556

theorem level (m a : ℝ) (hm : 0 < m) (ha : m ≤ a) :
    ∃ s : ℕ, m * 2 ^ s ≤ a ∧ a < m * 2 ^ (s + 1) := by
  classical
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (a / m) (by norm_num : (1:ℝ) < 2)
  have hex : ∃ t : ℕ, a < m * 2 ^ (t + 1) := by
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hm] at hn
    have : (2:ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; simpa using ha
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    have he : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rw [he] at hmin
    exact not_lt.mp hmin

end OMA.P_arxiv_2404_19556

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_19556.main := by
  intro V E u m M hcard hsum hm hb
  have key : ∀ x, ∃ s : ℕ, m * 2 ^ s ≤ |u x| ∧ |u x| < m * 2 ^ (s + 1) :=
    fun x => OMA.P_arxiv_2404_19556.level m |u x| hm (hb x).1
  choose s hs using key
  have hne : ∀ x, u x ≠ 0 := by
    intro x h
    have := (hb x).1
    rw [h, abs_zero] at this
    linarith
  classical
  let p : V → ℕ := fun x => if 0 < u x then 0 else 1
  let c : V → ℕ := fun x => s x + (s x + p x) % 2
  have hpar : ∀ x, c x % 2 = p x := by
    intro x
    have : p x = 0 ∨ p x = 1 := by
      simp only [p]; split_ifs <;> simp
    show (s x + (s x + p x) % 2) % 2 = p x
    omega
  have hcs : ∀ x, s x ≤ c x ∧ c x ≤ s x + 1 := by
    intro x
    show s x ≤ s x + (s x + p x) % 2 ∧ s x + (s x + p x) % 2 ≤ s x + 1
    omega
  clear_value c
  -- two vertices with the same colour force a strictly larger colour on the third
  have key2 : ∀ a b z, u a + u b + u z = 0 → c a = c b → c b < c z := by
    intro a b z hsum0 hab
    have hpab : p a = p b := by rw [← hpar a, ← hpar b, hab]
    have hsign : (0 < u a ↔ 0 < u b) := by
      simp only [p] at hpab
      split_ifs at hpab with h1 h2 h2
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · constructor <;> intro h <;> exfalso
        · exact h1 (by
            rcases lt_or_gt_of_ne (hne a) with h' | h'
            · exact absurd h (not_lt.mpr h'.le)
            · exact h')
        · rcases lt_or_gt_of_ne (hne b) with h' | h'
          · exact absurd h (not_lt.mpr h'.le)
          · exact h2 h'
    have habs : |u z| = |u a| + |u b| ∧ (0 < u z ↔ ¬ 0 < u a) := by
      rcases lt_or_gt_of_ne (hne a) with ha | ha
      · have hb' : u b < 0 := by
          rcases lt_or_gt_of_ne (hne b) with h | h
          · exact h
          · exact absurd (hsign.mpr h) (not_lt.mpr ha.le)
        rw [abs_of_neg ha, abs_of_neg hb', abs_of_pos (by linarith)]
        constructor
        · linarith
        · constructor
          · intro _; exact not_lt.mpr ha.le
          · intro _; linarith
      · have hb' : 0 < u b := hsign.mp ha
        rw [abs_of_pos ha, abs_of_pos hb', abs_of_neg (by linarith)]
        constructor
        · linarith
        · constructor
          · intro h; linarith
          · intro h; exact absurd ha h
    have hpz : p z ≠ p a := by
      simp only [p]
      by_cases h : 0 < u a
      · have : ¬ 0 < u z := fun hz => (habs.2.mp hz) h
        simp [h, this]
      · have : 0 < u z := habs.2.mpr h
        simp [h, this]
    have h2a : m * 2 ^ (c a) ≤ 2 * |u a| := by
      have h1 : (2:ℝ) ^ (c a) ≤ 2 ^ (s a + 1) := pow_le_pow_right₀ (by norm_num) (hcs a).2
      have h2 := (hs a).1
      rw [pow_succ] at h1
      nlinarith
    have h2b : m * 2 ^ (c a) ≤ 2 * |u b| := by
      have h1 : (2:ℝ) ^ (c a) ≤ 2 ^ (s b + 1) := pow_le_pow_right₀ (by norm_num) (hab ▸ (hcs b).2)
      have h2 := (hs b).1
      rw [pow_succ] at h1
      nlinarith
    have hlt : m * 2 ^ (c a) < m * 2 ^ (s z + 1) := by
      have := (hs z).2
      rw [habs.1] at this
      linarith
    have hlt2 : (2:ℝ) ^ (c a) < 2 ^ (s z + 1) := lt_of_mul_lt_mul_left hlt hm.le
    have hlt3 : c a < s z + 1 := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hlt2
    have hcz := (hcs z).1
    have hpa := hpar a
    have hpz' := hpar z
    omega
  refine ⟨c, ?_, ?_⟩
  · intro x
    have hMm : 0 < M / m := by
      have := (hb x).1; have := (hb x).2
      exact div_pos (by linarith) hm
    have h2s : (2:ℝ) ^ (s x) ≤ M / m := by
      rw [le_div_iff₀ hm]
      have := (hs x).1; have := (hb x).2
      nlinarith
    have hlog : (s x : ℝ) ≤ Real.logb 2 (M / m) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hMm, Real.rpow_natCast]
      exact h2s
    have : (c x : ℝ) ≤ s x + 1 := by exact_mod_cast (hcs x).2
    linarith
  · intro e he
    obtain ⟨a, b, z, hab, haz, hbz, rfl⟩ := Finset.card_eq_three.mp (hcard e he)
    have hs0 : u a + u b + u z = 0 := by
      have := hsum _ he
      rw [Finset.sum_insert (by simp [hab, haz]), Finset.sum_insert (by simp [hbz]),
        Finset.sum_singleton] at this
      linarith
    have k1 := Decidable.imp_iff_not_or.mp (key2 a b z hs0)
    have k2 := Decidable.imp_iff_not_or.mp (key2 a z b (by linarith))
    have k3 := Decidable.imp_iff_not_or.mp (key2 b z a (by linarith))
    by_cases h1 : c b ≤ c a <;> by_cases h2 : c z ≤ c a <;> by_cases h3 : c z ≤ c b <;>
    first
    | (refine ⟨a, by simp, fun y hy hya => ?_⟩
       simp only [Finset.mem_insert, Finset.mem_singleton] at hy
       rcases hy with rfl | rfl | rfl <;> first | exact absurd rfl hya | omega)
    | (refine ⟨b, by simp, fun y hy hya => ?_⟩
       simp only [Finset.mem_insert, Finset.mem_singleton] at hy
       rcases hy with rfl | rfl | rfl <;> first | exact absurd rfl hya | omega)
    | (refine ⟨z, by simp, fun y hy hya => ?_⟩
       simp only [Finset.mem_insert, Finset.mem_singleton] at hy
       rcases hy with rfl | rfl | rfl <;> first | exact absurd rfl hya | omega)
