import OMAReductions.R_Erdos1004_erdos_1004_R1_H2_R1
import Mathlib

/-!
Apply the hypothesis with exponent d + 1 ≥ 2: for k ≥ 1 a run of length k ^ (d + 1) with
pairwise distinct totients contains the run of length k ^ d, which is injectivity on the interval.
-/

open Filter in
theorem OMA.solution : OMA.R_Erdos1004_erdos_1004_R1_H2_R1.H1 := by
  intro h d _
  obtain ⟨K0, hK⟩ := h (d + 1) (by omega)
  filter_upwards [eventually_ge_atTop (max K0 1)] with k hk
  have hk0 : K0 ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  obtain ⟨n, hn, hinj⟩ := hK k hk0
  refine ⟨n, hn, ?_⟩
  have hpow : k ^ d ≤ k ^ (d + 1) := Nat.pow_le_pow_right hk1 (by omega)
  have key : ∀ x y : ℕ, n + 1 ≤ x → x < y → y ≤ n + k ^ d →
      Nat.totient x ≠ Nat.totient y := by
    intro x y hx hxy hy
    have := hinj (x - n - 1) (y - n - 1) (by omega) (by omega)
    rwa [show n + (x - n - 1) + 1 = x by omega, show n + (y - n - 1) + 1 = y by omega] at this
  intro x hx y hy hxy
  rw [Set.mem_Icc] at hx hy
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact key x y hx.1 hlt hy.2 hxy
  · exact key y x hy.1 hlt hx.2 hxy.symm
