import OMAStatements.S_mo_486151
import Mathlib

namespace OMA.Sol486151
open OMA.S_mo_486151

theorem ip1 (k : Nat) : intPow 1 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [intPow, ih]

theorem ip0 (k : Nat) (hk : 1 ≤ k) : intPow 0 k = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp [intPow]

theorem pg_ge (d : Nat) (hd : 4 ≤ d) : 3 ≤ planeGenus d := by
  unfold planeGenus
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 4 := ⟨d - 4, by omega⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have : e + 4 - 1 = e + 3 := by omega
  have h2 : e + 4 - 2 = e + 2 := by omega
  rw [this, h2]; nlinarith

theorem g_le (gH g k R : Nat) (hk : 1 ≤ k) (h : 2 * gH + 2 * k = 2 * k * g + R + 2) : g ≤ gH := by
  by_contra hc
  push_neg at hc
  have : k * (gH + 1) ≤ k * g := Nat.mul_le_mul_left k hc
  nlinarith

theorem p1b (d gH g k R : Nat) (hd : 4 ≤ d) (hk : 1 ≤ k) (hgH : gH ≤ planeGenus d)
    (h : 2 * gH + 2 * k = 2 * k * g + R + 2) (hg : g = planeGenus d) :
    k = 1 ∧ R = 0 ∧ gH = planeGenus d := by
  have h1 := g_le gH g k R hk h
  have h3 := pg_ge d hd
  have hgH : gH = g := by omega
  subst hgH
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have : j * gH ≤ j + 0 := by nlinarith
  have hj : j = 0 := by
    by_contra hj
    have : j * 3 ≤ j * gH := Nat.mul_le_mul_left j (by omega)
    omega
  subst hj
  omega

end OMA.Sol486151

/-- Riemann–Hurwitz `2g_H + 2k = 2kg + R + 2` forces `g ≤ g_H`, with equality at the top genus
`(d-1)(d-2)/2 ≥ 3` only for `k = 1, R = 0`; the polynomial facts are evaluations at unit vectors
and direct Nat arithmetic. -/
theorem OMA.solution : type_of% @OMA.S_mo_486151.main := by
  open OMA.S_mo_486151 OMA.Sol486151 in
  refine ⟨⟨?_, ?_, ?_⟩, fun _ _ _ _ _ _ => rfl, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro d gH g k R _ hk hgH h
    exact (g_le gH g k R hk h).trans hgH
  · intro d gH g k R hd hk hgH h hg
    exact p1b d gH g k R hd hk hgH h hg
  · intro d gH g k R hd hk hgH h hor
    have h1 := (g_le gH g k R hk h)
    rcases hor with hlt | hk2
    · omega
    · by_contra hc
      have : g = planeGenus d := by omega
      have := (p1b d gH g k R hd hk hgH h this).1
      omega
  · intro m hm a b c e h
    have h1 := h 1 0 0 0
    have h2 := h 0 1 0 0
    have h3 := h 0 0 1 0
    have h4 := h 0 0 0 1
    have hm1 : 1 ≤ 2 * m - 1 := by omega
    have hm2 : 1 ≤ m - 1 := by omega
    simp only [dFx, dFy, dFz, dFw, ip0 _ hm1, ip1, ip0 _ hm2, mul_zero, mul_one, zero_mul,
      add_zero, zero_add, mul_comm 0, ne_eq] at h1 h2 h3 h4
    norm_num at h1 h2 h3 h4
    have hm0 : (m : Int) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases h1 with h1 | h1 <;> simp_all
    · rcases h2 with h2 | h2 <;> simp_all
    · rcases h3 with h3 | h3 <;> simp_all
    · rcases h4 with h4 | h4 <;> simp_all
  · intro m x y z w h; exact h
  · intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    have e1 : n + 2 - 1 = n + 1 := by omega
    rw [e1]
    refine ⟨by ring, by nlinarith, ?_⟩
    unfold planeGenus
    have e2 : 2 * (n + 2) - 1 = 2 * n + 3 := by omega
    have e3 : 2 * (n + 2) - 2 = 2 * (n + 1) := by omega
    rw [e2, e3, show (2 * n + 3) * (2 * (n + 1)) = ((2 * n + 3) * (n + 1)) * 2 by ring,
      Nat.mul_div_cancel _ (by norm_num)]
    nlinarith
  · decide
