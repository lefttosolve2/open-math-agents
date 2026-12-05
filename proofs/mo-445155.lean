import OMAStatements.S_mo_445155
import Mathlib

/-!
Bowen covers with resolution 1 are Hausdorff covers with t = n. Conversely a Hausdorff cover with
diameters exp (-t j) gives Bowen covers of resolution k with n j = floor (t j) - k, whose cost is at
most exp (s * (k + 1)) times the Hausdorff cost; we ask for Hausdorff cost e * exp (-s * (k + 1)).
-/

theorem OMA.solution : type_of% @OMA.S_mo_445155.main := by
  intro A _ d hd K
  ext s
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hs => ?_
  unfold OMA.S_mo_445155.bow OMA.S_mo_445155.haus OMA.S_mo_445155.cheap
  constructor
  · intro hb N e he
    obtain ⟨U, n, hcov, hN, hU, hc⟩ := hb 1 N e he
    refine ⟨U, fun j => (n j : ℝ), hcov, fun j => Nat.cast_le.2 (hN j), ?_, hc⟩
    intro j x hx y hy
    refine (hd x y (n j)).2 fun a ha => ?_
    exact (hd _ _ 1).1 (hU j x hx y hy a ha) 0 Nat.one_pos
  · intro hh k N e he
    have hE : 0 < e * Real.exp (-s * ((k : ℝ) + 1)) := mul_pos he (Real.exp_pos _)
    obtain ⟨U, t, hcov, hN, hU, hc⟩ := hh (N + k) _ hE
    have ht : ∀ j, N + k ≤ ⌊t j⌋₊ := fun j => Nat.le_floor (hN j)
    have h0 : ∀ j, 0 ≤ t j := fun j => le_trans (Nat.cast_nonneg _) (hN j)
    refine ⟨U, fun j => ⌊t j⌋₊ - k, hcov, fun j => show N ≤ ⌊t j⌋₊ - k by have := ht j; omega, ?_, ?_⟩
    · intro j x hx y hy i hi
      have hi' : i < ⌊t j⌋₊ - k := hi
      refine (hd _ _ k).2 fun a ha => ?_
      have h1 : d x y ≤ Real.exp (-(⌊t j⌋₊ : ℝ)) :=
        (hU j x hx y hy).trans (Real.exp_le_exp.2 (neg_le_neg (Nat.floor_le (h0 j))))
      have := ht j
      exact (hd x y _).1 h1 (i + a) (by omega)
    · intro m
      have hk : ∀ j, Real.exp (-s * ((⌊t j⌋₊ - k : ℕ) : ℝ))
          ≤ Real.exp (s * ((k : ℝ) + 1)) * Real.exp (-s * t j) := by
        intro j
        have hc1 : (((⌊t j⌋₊ - k : ℕ) : ℝ)) = (⌊t j⌋₊ : ℝ) - k :=
          Nat.cast_sub (by have := ht j; omega)
        have hc2 := Nat.lt_floor_add_one (t j)
        rw [← Real.exp_add, hc1]
        exact Real.exp_le_exp.2 (by nlinarith)
      have hz : s * ((k : ℝ) + 1) + -s * ((k : ℝ) + 1) = 0 := by ring
      calc ∑ j ∈ Finset.range m, Real.exp (-s * ((⌊t j⌋₊ - k : ℕ) : ℝ))
          ≤ ∑ j ∈ Finset.range m, Real.exp (s * ((k : ℝ) + 1)) * Real.exp (-s * t j) :=
            Finset.sum_le_sum fun j _ => hk j
        _ = Real.exp (s * ((k : ℝ) + 1)) * ∑ j ∈ Finset.range m, Real.exp (-s * t j) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp (s * ((k : ℝ) + 1)) * (e * Real.exp (-s * ((k : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (hc m) (Real.exp_pos _).le
        _ = e := by rw [mul_left_comm, ← Real.exp_add, hz, Real.exp_zero, mul_one]
