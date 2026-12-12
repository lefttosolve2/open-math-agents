import OMAStatements.S_mo_486151
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_486151

theorem pg_ge3 (d : Nat) (hd : 4 ≤ d) : 3 ≤ planeGenus d := by
  unfold planeGenus
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 4 := ⟨d - 4, by omega⟩
  have h1 : (e + 4 - 1) * (e + 4 - 2) = (e + 3) * (e + 2) := by
    congr 1
  rw [h1]
  apply (Nat.le_div_iff_mul_le (by norm_num)).2
  nlinarith

theorem rh_key (gH g k R : Nat) (hk : 1 ≤ k) (hg : 1 ≤ g)
    (h : 2 * gH + 2 * k = 2 * k * g + R + 2) : k * (g - 1) + 1 ≤ gH := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have : 2 * k * (g' + 1) = 2 * (k * g') + 2 * k := by ring
  omega

theorem pow_zero_succ (n : Nat) : intPow 0 (n + 1) = 0 := by
  simp [intPow]

theorem pow_one_any (n : Nat) : intPow 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [intPow, ih]

theorem part1a (d gH g k R : Nat) (hk : 1 ≤ k) (hH : gH ≤ planeGenus d)
    (h : 2 * gH + 2 * k = 2 * k * g + R + 2) : g ≤ planeGenus d := by
  rcases Nat.eq_zero_or_pos g with h0 | h0
  · omega
  have := rh_key gH g k R hk h0 h
  have : g - 1 ≤ k * (g - 1) := Nat.le_mul_of_pos_left _ hk
  omega

end OMA.S_mo_486151

open OMA.S_mo_486151 in
theorem OMA.solution : type_of% @OMA.S_mo_486151.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro d gH g k R _ hk hH h
    exact part1a d gH g k R hk hH h
  · intro d gH g k R hd hk hH h hg
    have h3 := pg_ge3 d hd
    have hk' := rh_key gH g k R hk (by omega) h
    have hk1 : k = 1 := by
      by_contra hne
      have : 2 * (g - 1) ≤ k * (g - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    subst hk1
    omega
  · intro d gH g k R hd hk hH h hc
    have h3 := pg_ge3 d hd
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · omega
    have hk' := rh_key gH g k R hk h0 h
    rcases hc with hc | hc
    · have : g - 1 ≤ k * (g - 1) := Nat.le_mul_of_pos_left _ hk
      omega
    · have : 2 * (g - 1) ≤ k * (g - 1) := Nat.mul_le_mul_right _ hc
      omega
  · intro d x y z w1 w2
    rfl
  · intro m hm a b c e h
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    have e1 : 2 * (n + 2) - 1 = (2 * n + 2) + 1 := by omega
    have e2 : n + 2 - 1 = n + 1 := by omega
    have hm0 : (2 * ((n + 2 : Nat) : Int)) ≠ 0 := by omega
    have ha := h 1 0 0 0
    have hb := h 0 1 0 0
    have hc := h 0 0 1 0
    have he := h 0 0 0 1
    simp only [dFx, dFy, dFz, dFw, e1, e2, pow_zero_succ, pow_one_any] at ha hb hc he
    norm_num [pow_one_any] at ha hb hc he
    omega
  · intro m x y z w h
    exact h
  · intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    have e1 : n + 2 - 1 = n + 1 := by omega
    have e3 : (2 * (n + 2) - 1) * (2 * (n + 2) - 2) = 2 * ((2 * n + 3) * (n + 1)) := by
      have : 2 * (n + 2) - 1 = 2 * n + 3 := by omega
      have h2 : 2 * (n + 2) - 2 = 2 * (n + 1) := by omega
      rw [this, h2]; ring
    unfold planeGenus
    rw [e1, e3, Nat.mul_div_cancel_left _ (by norm_num)]
    refine ⟨?_, ?_, ?_⟩
    · ring
    · nlinarith
    · nlinarith
  · decide
