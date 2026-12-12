import OMAStatements.S_mo_486151
import Mathlib

open OMA.S_mo_486151

namespace OMA.P_mo_486151

lemma genus_lower (d : Nat) (hd : 4 ≤ d) : 3 ≤ planeGenus d := by
  have h := Nat.mul_le_mul (show 3 ≤ d - 1 by omega) (show 2 ≤ d - 2 by omega)
  unfold planeGenus
  omega

lemma rh_succ {gH j k R : Nat}
    (h : 2 * gH + 2 * k = 2 * k * (j + 1) + R + 2) :
    2 * gH = 2 * (k * j) + R + 2 := by
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc 2 k j] at h
  omega

lemma genus_bound {d gH g k R : Nat} (hk : 1 ≤ k) (hH : gH ≤ planeGenus d)
    (h : 2 * gH + 2 * k = 2 * k * g + R + 2) : g ≤ planeGenus d := by
  cases g with
  | zero => exact Nat.zero_le _
  | succ j =>
    have hr := rh_succ h
    have hj : j ≤ k * j := by simpa using Nat.mul_le_mul_right j hk
    omega

lemma genus_rigid {d gH g k R : Nat} (hd : 4 ≤ d) (hk : 1 ≤ k)
    (hH : gH ≤ planeGenus d) (h : 2 * gH + 2 * k = 2 * k * g + R + 2)
    (hg : g = planeGenus d) : k = 1 ∧ R = 0 ∧ gH = planeGenus d := by
  have hp := genus_lower d hd
  obtain ⟨j, rfl⟩ : ∃ j : Nat, g = j + 1 := ⟨g - 1, by omega⟩
  have hr := rh_succ h
  have hk1 : k = 1 := by
    by_contra hne
    have hj := Nat.mul_le_mul_right j (show 2 ≤ k by omega)
    omega
  subst k
  rw [Nat.one_mul] at hr
  omega

lemma pow_one (n : Nat) : intPow 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [intPow, ih]

lemma pow_zero_pos (n : Nat) (h : 0 < n) : intPow 0 n = 0 := by
  cases n with
  | zero => omega
  | succ n => simp [intPow]

end OMA.P_mo_486151

open OMA.P_mo_486151

theorem OMA.solution : type_of% @OMA.S_mo_486151.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro d gH g k R _ hk hH h
    exact genus_bound hk hH h
  · intro d gH g k R hd hk hH h hg
    exact genus_rigid hd hk hH h hg
  · intro d gH g k R hd hk hH h hs
    have hb := genus_bound hk hH h
    by_contra hn
    have hg : g = planeGenus d := by omega
    obtain ⟨hk1, _, hEq⟩ := genus_rigid hd hk hH h hg
    omega
  · intros
    rfl
  · intro m hm a b c e h
    have hz : 0 < 2 * m - 1 := by omega
    have hcoef : (2 : Int) * (m : Int) ≠ 0 := mul_ne_zero (by decide) (by omega)
    have ha := h 1 0 0 0
    have hb := h 0 1 0 0
    have hc := h 0 0 1 0
    have he := h 0 0 0 1
    simp [dFx, dFy, dFz, dFw, pow_one, pow_zero_pos _ hz, mul_eq_zero, hcoef] at ha hb hc he
    exact ⟨ha, hb, hc, he⟩
  · intro m x y z w h
    exact h
  · intro m hm
    obtain ⟨t, rfl⟩ : ∃ t : Nat, m = t + 2 := ⟨m - 2, by omega⟩
    have hsub : t + 2 - 1 = t + 1 := by omega
    rw [hsub]
    refine ⟨by ring, ?_, ?_⟩
    · nlinarith [Nat.zero_le (t * t)]
    · unfold planeGenus
      rw [show 2 * (t + 2) - 1 = 2 * t + 3 by omega,
          show 2 * (t + 2) - 2 = 2 * t + 2 by omega]
      have h : 2 * ((t + 1) * (t + 1)) + 2 ≤ (2 * t + 3) * (2 * t + 2) := by
        nlinarith [Nat.zero_le (t * t)]
      omega
  · decide
