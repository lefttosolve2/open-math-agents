import OMAStatements.S_mo_486151
import Mathlib

/-!
Elementary arithmetic.  From the Riemann-Hurwitz relation with `k ≥ 1` one gets
`g ≤ gH`; for `d ≥ 4` the plane genus is at least `3`, which gives rigidity and
the strict drop.  The non-cone statement follows by evaluating the hypothesis
at the four coordinate points, and the remaining items are direct computations.
-/

open OMA.S_mo_486151 in
theorem OMA.solution : type_of% @OMA.S_mo_486151.main := by
  have hP : ∀ d : Nat, 4 ≤ d → 3 ≤ planeGenus d := by
    intro d hd
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
    unfold planeGenus
    have h1 : 4 + e - 1 = e + 3 := by omega
    have h2 : 4 + e - 2 = e + 2 := by omega
    rw [h1, h2, Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith [Nat.zero_le (e * e), Nat.zero_le e]
  have key : ∀ gH g k R : Nat, 1 ≤ k → 2 * gH + 2 * k = 2 * k * g + R + 2 → g ≤ gH := by
    intro gH g k R hk h
    by_contra hlt
    rw [not_le] at hlt
    have h1 : k * (gH + 1) ≤ k * g := Nat.mul_le_mul_left k hlt
    have h2 : gH ≤ k * gH := Nat.le_mul_of_pos_left gH hk
    nlinarith [h1, h2, h]
  have big : ∀ P gH g k R : Nat, 3 ≤ P → 2 ≤ k → gH ≤ P → P ≤ g →
      2 * gH + 2 * k = 2 * k * g + R + 2 → False := by
    intro P gH g k R hP3 hk hgH hg h
    have h1 : k * P ≤ k * g := Nat.mul_le_mul_left k hg
    have h2 : 2 * P ≤ k * P := Nat.mul_le_mul_right P hk
    have h3 : k * 3 ≤ k * P := Nat.mul_le_mul_left k hP3
    nlinarith [h1, h2, h3, h]
  have one : ∀ n : Nat, intPow 1 n = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show intPow 1 n * 1 = 1
      rw [ih, mul_one]
  have zero : ∀ n : Nat, intPow 0 (n + 1) = 0 := by
    intro n
    show intPow 0 n * 0 = 0
    exact mul_zero _
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro d gH g k R _ hk hgH h
    exact le_trans (key gH g k R hk h) hgH
  · intro d gH g k R hd hk hgH h hg
    have hP3 := hP d hd
    have hk1 : k = 1 := by
      by_contra hne
      exact big (planeGenus d) gH g k R hP3 (by omega) hgH (le_of_eq hg.symm) h
    subst hk1
    have hle := key gH g 1 R hk h
    have h' : 2 * gH + 2 = 2 * g + R + 2 := by linarith
    omega
  · intro d gH g k R hd hk hgH h hor
    have hP3 := hP d hd
    rcases hor with hlt | hk2
    · exact lt_of_le_of_lt (key gH g k R hk h) hlt
    · by_contra hge
      rw [not_lt] at hge
      exact big (planeGenus d) gH g k R hP3 hk2 hgH hge h
  · intro d x y z w1 w2
    rfl
  · intro m hm a b c e h
    have hm0 : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have e1 : 2 * m - 1 = (2 * m - 2) + 1 := by omega
    have e0 : (1 : ℤ) * 1 + 0 * 0 = 1 := by norm_num
    have e0' : (0 : ℤ) * 0 + 1 * 1 = 1 := by norm_num
    have vx : dFx m 1 0 = 2 * (m : ℤ) := by
      unfold dFx
      rw [e0, one]
      ring
    have vy : dFy m 1 0 = 0 := by
      unfold dFy
      ring
    have vx2 : dFx m 0 1 = 0 := by
      unfold dFx
      ring
    have vy2 : dFy m 0 1 = 2 * (m : ℤ) := by
      unfold dFy
      rw [e0', one]
      ring
    have vx3 : dFx m 0 0 = 0 := by
      unfold dFx
      ring
    have vy3 : dFy m 0 0 = 0 := by
      unfold dFy
      ring
    have vz0 : dFz m 0 = 0 := by
      unfold dFz
      rw [e1, zero]
      ring
    have vz1 : dFz m 1 = 2 * (m : ℤ) := by
      unfold dFz
      rw [one]
      ring
    have vw0 : dFw m 0 = 0 := by
      unfold dFw
      rw [e1, zero]
      ring
    have vw1 : dFw m 1 = 2 * (m : ℤ) := by
      unfold dFw
      rw [one]
      ring
    have cancel : ∀ t : ℤ, t * (2 * (m : ℤ)) = 0 → t = 0 := by
      intro t ht
      rcases mul_eq_zero.mp ht with h0 | h0
      · exact h0
      · exfalso
        linarith
    have h1 := h 1 0 0 0
    rw [vx, vy, vz0, vw0] at h1
    have h2 := h 0 1 0 0
    rw [vx2, vy2, vz0, vw0] at h2
    have h3 := h 0 0 1 0
    rw [vx3, vy3, vz1, vw0] at h3
    have h4 := h 0 0 0 1
    rw [vx3, vy3, vz0, vw1] at h4
    exact ⟨cancel a (by linarith), cancel b (by linarith), cancel c (by linarith),
      cancel e (by linarith)⟩
  · intro m x y z w h
    exact h
  · intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    have s : n + 2 - 1 = n + 1 := by omega
    have pg : planeGenus (2 * (n + 2)) = (2 * n + 3) * (n + 1) := by
      unfold planeGenus
      have a1 : 2 * (n + 2) - 1 = 2 * n + 3 := by omega
      have a2 : 2 * (n + 2) - 2 = 2 * (n + 1) := by omega
      have a3 : (2 * n + 3) * (2 * (n + 1)) = 2 * ((2 * n + 3) * (n + 1)) := by ring
      rw [a1, a2, a3, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [s, pg]
    refine ⟨by ring, ?_, ?_⟩
    · nlinarith [Nat.zero_le (n * n)]
    · nlinarith [Nat.zero_le (n * n)]
  · exact ⟨rfl, rfl⟩
