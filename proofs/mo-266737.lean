import OMAStatements.S_mo_266737
import Mathlib

/-!
For the rational indicator `f` on `[0,1]`, the upper regularization of a function that equals
`c` on a dense set and is at most `c` everywhere is the constant `c`.  Hence `f_1 = 1`, and if
`f_n = n` then the regularization of `f_n - f` is `n` (irrationals are dense) and that of
`n + f` is `n + 1` (rationals are dense), so `f_{n+1} = n + 1`.  At the limit stage omega a real
valued upper semicontinuous majorant of all the constants `n` would be needed: impossible.
-/

namespace OMA.S_mo_266737.Proof

open OMA.S_mo_266737

abbrev E := Set.Icc (0 : ℝ) 1

theorem dense_aux (P : ℝ → Prop)
    (hP : ∀ a b : ℝ, a < b → ∃ y, a < y ∧ y < b ∧ P y) :
    ∀ x : E, x ∈ closure {y : E | P y.val} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx := x.2
  obtain ⟨y, h1, h2, hy⟩ := hP (max (x.val - ε) 0) (min (x.val + ε) 1) (by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by norm_num⟩⟩)
  have hy0 : 0 ≤ y := le_trans (le_max_right _ _) h1.le
  have hy1 : y ≤ 1 := le_trans h2.le (min_le_right _ _)
  refine ⟨⟨y, hy0, hy1⟩, hy, ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
  simp only
  have e1 := lt_of_le_of_lt (le_max_left _ _) h1
  have e2 := lt_of_lt_of_le h2 (min_le_left _ _)
  constructor <;> linarith

theorem reg_const (v : E → ℝ) (c : ℝ) (D : Set E) (hD : ∀ x, x ∈ closure D)
    (hvD : ∀ x ∈ D, v x = c) (hle : ∀ x, v x ≤ c) : IsReg v (fun _ => c) := by
  refine ⟨⟨upperSemicontinuous_const, fun x => hle x⟩, ?_⟩
  rintro g ⟨hg, hvg⟩ x
  show c ≤ g x
  by_contra hlt
  push Not at hlt
  have hev := hg x c hlt
  -- near `x`, `g < c`, but `D` meets every neighbourhood of `x`
  have hfreq := mem_closure_iff_frequently.mp (hD x)
  obtain ⟨y, hy1, hy2⟩ := (hfreq.and_eventually hev).exists
  have := hvg y
  rw [hvD y hy1] at this
  linarith

theorem rat_dense : ∀ x : E, x ∈ closure {y : E | ∃ q : ℚ, (q : ℝ) = y.val} := by
  refine dense_aux (fun r => ∃ q : ℚ, (q : ℝ) = r) ?_
  intro a b hab
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hab
  exact ⟨q, h1, h2, q, rfl⟩

theorem irr_dense : ∀ x : E, x ∈ closure {y : E | ¬ ∃ q : ℚ, (q : ℝ) = y.val} := by
  refine dense_aux (fun r => ¬ ∃ q : ℚ, (q : ℝ) = r) ?_
  intro a b hab
  obtain ⟨r, hr, h1, h2⟩ := exists_irrational_btwn hab
  refine ⟨r, h1, h2, ?_⟩
  rintro ⟨q, rfl⟩
  exact hr ⟨q, rfl⟩

theorem ri_rat (x : E) (h : ∃ q : ℚ, (q : ℝ) = x.val) : rationalIndicator x = 1 := by
  unfold rationalIndicator; simp [h]

theorem ri_irr (x : E) (h : ¬ ∃ q : ℚ, (q : ℝ) = x.val) : rationalIndicator x = 0 := by
  unfold rationalIndicator; simp only [h]; simp

theorem ri_bounds (x : E) : 0 ≤ rationalIndicator x ∧ rationalIndicator x ≤ 1 := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = x.val
  · rw [ri_rat x h]; norm_num
  · rw [ri_irr x h]; norm_num

theorem reg_f : IsReg rationalIndicator (fun _ => (1 : ℝ)) :=
  reg_const _ 1 _ rat_dense (fun x hx => ri_rat x hx) (fun x => (ri_bounds x).2)

theorem reg_sub (n : ℝ) : IsReg (fun x => n - rationalIndicator x) (fun _ => n) :=
  reg_const _ n _ irr_dense (fun x hx => by rw [ri_irr x hx]; ring)
    (fun x => by linarith [(ri_bounds x).1])

theorem reg_add (n : ℝ) : IsReg (fun x => n + rationalIndicator x) (fun _ => n + 1) :=
  reg_const _ (n + 1) _ rat_dense (fun x hx => by rw [ri_rat x hx])
    (fun x => by linarith [(ri_bounds x).2])

end OMA.S_mo_266737.Proof

open OMA.S_mo_266737 OMA.S_mo_266737.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_266737.main := by
  refine ⟨ri_bounds, ?_⟩
  rintro ⟨a, h1, hstep, hlim⟩
  -- the finite stages are constants
  have hfin : ∀ n : ℕ, a ((n + 1 : ℕ) : Ordinal) = fun _ => ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero =>
      have := h1 (by
        have := Ordinal.natCast_lt_omega0 1
        exact_mod_cast this.le)
      simp only [Nat.cast_zero, zero_add]
      rw [show ((0 + 1 : ℕ) : Ordinal) = 1 by simp]
      exact this.unique reg_f
    | succ n ih =>
      have hpos : (0 : Ordinal) < ((n + 1 : ℕ) : Ordinal) := by exact_mod_cast Nat.succ_pos n
      have hle : ((n + 1 : ℕ) : Ordinal) + 1 ≤ Ordinal.omega0 := by
        have := Ordinal.natCast_lt_omega0 (n + 2)
        rw [show ((n + 1 : ℕ) : Ordinal) + 1 = ((n + 2 : ℕ) : Ordinal) from (Nat.cast_succ (n + 1)).symm]
        exact this.le
      obtain ⟨b, hb1, hb2⟩ := hstep _ hpos hle
      rw [ih] at hb1
      have hb : b = fun _ => (n : ℝ) + 1 := hb1.unique (reg_sub ((n : ℝ) + 1))
      rw [hb] at hb2
      rw [show ((n + 1 + 1 : ℕ) : Ordinal) = ((n + 1 : ℕ) : Ordinal) + 1 from Nat.cast_succ (n + 1)]
      have := hb2.unique (reg_add ((n : ℝ) + 1))
      rw [this]
      funext x
      push_cast
      ring
  have hom := (hlim Ordinal.omega0 Ordinal.isSuccLimit_omega0 le_rfl).1.2
  let x0 : E := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (a Ordinal.omega0 x0)
  have hn' := hom ((n + 1 : ℕ) : Ordinal) (by exact_mod_cast Nat.succ_pos n)
    (Ordinal.natCast_lt_omega0 _) x0
  rw [hfin n] at hn'
  simp only at hn'
  linarith
