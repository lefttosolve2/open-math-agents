import OMAStatements.S_mo_445155

open OMA.S_mo_445155
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_445155.main := by
  intro A _ d hd K
  apply Set.ext
  intro s
  change (0 < s ∧ bow d K s) ↔ (0 < s ∧ haus d K s)
  constructor
  · rintro ⟨hs, hbow⟩
    refine ⟨hs, ?_⟩
    intro N e he
    obtain ⟨U, n, hcover, hcut, hdiam, hcost⟩ := hbow 1 N e he
    refine ⟨U, fun j => (n j : ℝ), hcover, ?_, ?_, hcost⟩
    · intro j
      change (N : ℝ) ≤ (n j : ℝ)
      exact_mod_cast hcut j
    · intro j x hx y hy
      apply (hd x y (n j)).mpr
      intro a ha
      have hshift :=
        (hd (fun b => x (a + b)) (fun b => y (a + b)) 1).mp
          (hdiam j x hx y hy a ha)
      simpa only [Nat.add_zero] using hshift 0 (Nat.zero_lt_succ 0)
  · rintro ⟨hs, hhaus⟩
    refine ⟨hs, ?_⟩
    intro k N e he
    let C : ℝ := Real.exp (s * ((k : ℝ) + 1))
    have hC : 0 < C := Real.exp_pos _
    obtain ⟨U, t, hcover, hcut, hdiam, hcost⟩ :=
      hhaus (N + k) (e / C) (div_pos he hC)
    let n : ℕ → ℕ := fun j => Nat.floor (t j - (k : ℝ))
    have hstart (j : ℕ) : (N : ℝ) ≤ t j - (k : ℝ) := by
      have hj := hcut j
      rw [Nat.cast_add] at hj
      linarith only [hj]
    refine ⟨U, n, hcover, fun j => Nat.le_floor (hstart j), ?_, ?_⟩
    · intro j x hx y hy i hi
      apply (hd (fun a => x (i + a)) (fun a => y (i + a)) k).mpr
      intro a ha
      have hnonneg : (0 : ℝ) ≤ t j - (k : ℝ) :=
        le_trans (Nat.cast_nonneg N) (hstart j)
      have hfloor : (n j : ℝ) ≤ t j - (k : ℝ) := Nat.floor_le hnonneg
      have hlength : ((n j + k : ℕ) : ℝ) ≤ t j := by
        rw [Nat.cast_add]
        linarith only [hfloor]
      have hprefix := (hd x y (n j + k)).mp
        ((hdiam j x hx y hy).trans (Real.exp_le_exp.mpr (neg_le_neg hlength)))
      exact hprefix (i + a) (by omega)
    · intro m
      change (∑ j ∈ Finset.range m, Real.exp (-s * (n j : ℝ))) ≤ e
      calc
        (∑ j ∈ Finset.range m, Real.exp (-s * (n j : ℝ))) ≤
            (∑ j ∈ Finset.range m, C * Real.exp (-s * t j)) := by
          apply Finset.sum_le_sum
          intro j _
          have hround : t j - (k : ℝ) < (n j : ℝ) + 1 :=
            Nat.lt_floor_add_one (t j - (k : ℝ))
          have htime : t j ≤ (n j : ℝ) + ((k : ℝ) + 1) := by
            linarith only [hround]
          have hmul := mul_le_mul_of_nonneg_left htime hs.le
          dsimp only [C]
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith only [hmul]
        _ = C * (∑ j ∈ Finset.range m, Real.exp (-s * t j)) :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ C * (e / C) := mul_le_mul_of_nonneg_left (hcost m) hC.le
        _ = e := by
          simpa only [mul_div_assoc] using mul_div_cancel_left₀ e (ne_of_gt hC)
