import OMAStatements.S_mo_395813
import Mathlib

open Metric

private theorem proper_case {X : Type*} [MetricSpace X] [ProperSpace X] (c : ℕ → X) (r : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ r n) (hd : ∀ n, closedBall (c (n + 1)) (r (n + 1)) ⊆ closedBall (c n) (r n)) :
    (⋂ n, closedBall (c n) (r n)).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ hd
    (fun n => nonempty_closedBall.2 (h0 n)) (isCompact_closedBall _ _)
    (fun _ => isClosed_closedBall)

private theorem half_pow (n : ℕ) : (1 : ℝ) / 2 ^ n = 2 * (1 / 2 ^ (n + 1)) := by
  rw [pow_succ]; field_simp

theorem OMA.solution : type_of% @OMA.S_mo_395813.main := by
  refine ⟨fun c r h0 hd => proper_case c r h0 hd, fun c r h0 hd => proper_case c r h0 hd, ?_⟩
  intro h
  set s : ℝ := Real.sqrt 2 with hs
  let f : ℕ → ℤ := fun n => ⌊s * 2 ^ n⌋
  let A : ℕ → ℝ := fun n => (f n : ℝ) / 2 ^ n
  let c : ℕ → ℚ := fun n => (f n : ℚ) / 2 ^ n + 1 / 2 ^ (n + 1)
  have hc : ∀ n, ((c n : ℚ) : ℝ) = A n + 1 / 2 ^ (n + 1) := by
    intro n; simp [c, A]
  have hpos : ∀ n, (0 : ℝ) < 2 ^ n := fun n => by positivity
  have hfl : ∀ n, A n ≤ s ∧ s < A n + 1 / 2 ^ n := by
    intro n
    have h1 := Int.floor_le (s * 2 ^ n)
    have h2 := Int.lt_floor_add_one (s * 2 ^ n)
    simp only [A, f]
    constructor
    · rw [div_le_iff₀ (hpos n)]; exact h1
    · rw [← add_div, lt_div_iff₀ (hpos n)]; exact h2
  have hstep : ∀ n, 2 * f n ≤ f (n + 1) ∧ f (n + 1) ≤ 2 * f n + 1 := by
    intro n
    have e : s * 2 ^ (n + 1) = 2 * (s * 2 ^ n) := by ring
    have h1 := Int.floor_le (s * 2 ^ n)
    have h2 := Int.lt_floor_add_one (s * 2 ^ n)
    have h3 := Int.floor_le (s * 2 ^ (n + 1))
    have h4 := Int.lt_floor_add_one (s * 2 ^ (n + 1))
    rw [e] at h3 h4
    simp only [f]
    constructor
    · apply Int.le_floor.2; rw [e]; push_cast; linarith
    · have : ((⌊2 * (s * 2 ^ n)⌋ : ℤ) : ℝ) < 2 * (⌊s * 2 ^ n⌋ : ℝ) + 2 := by linarith
      rw [e]
      have : ⌊2 * (s * 2 ^ n)⌋ < 2 * ⌊s * 2 ^ n⌋ + 2 := by exact_mod_cast this
      omega
  have hmem : ∀ (n : ℕ) (x : ℚ), x ∈ closedBall (c n) (1 / 2 ^ (n + 1)) ↔
      A n ≤ x ∧ (x : ℝ) ≤ A n + 1 / 2 ^ n := by
    intro n x
    rw [mem_closedBall, Rat.dist_eq, hc, abs_le, half_pow n]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  have hA : ∀ n, A n ≤ A (n + 1) ∧ A (n + 1) + 1 / 2 ^ (n + 1) ≤ A n + 1 / 2 ^ n := by
    intro n
    obtain ⟨h1, h2⟩ := hstep n
    have h1' : (2 * f n : ℝ) ≤ f (n + 1) := by exact_mod_cast h1
    have h2' : (f (n + 1) : ℝ) ≤ 2 * f n + 1 := by exact_mod_cast h2
    have e1 : A n = (2 * f n : ℝ) / 2 ^ (n + 1) := by
      simp only [A]; rw [pow_succ]; field_simp
    have e2 : A n + 1 / 2 ^ n = (2 * f n + 2 : ℝ) / 2 ^ (n + 1) := by
      simp only [A]; rw [pow_succ]; field_simp
    have e3 : A (n + 1) + 1 / 2 ^ (n + 1) = (f (n + 1) + 1 : ℝ) / 2 ^ (n + 1) := by
      simp only [A]; field_simp
    constructor
    · rw [e1]; show _ ≤ (f (n + 1) : ℝ) / 2 ^ (n + 1)
      exact div_le_div_of_nonneg_right h1' (hpos _).le
    · rw [e3, e2]; exact div_le_div_of_nonneg_right (by linarith) (hpos _).le
  obtain ⟨x, hx⟩ := h c (fun n => 1 / 2 ^ (n + 1)) (fun n => by positivity) (by
    intro n y hy
    rw [hmem] at hy ⊢
    obtain ⟨a1, a2⟩ := hA n
    constructor <;> linarith [hy.1, hy.2])
  rw [Set.mem_iInter] at hx
  have hne : (x : ℝ) ≠ s := by
    intro e
    exact irrational_sqrt_two ⟨x, e⟩
  have hd : 0 < |(x : ℝ) - s| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 := (hmem n x).1 (hx n)
  have h2 := hfl n
  have : |(x : ℝ) - s| ≤ 1 / 2 ^ n := by
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [div_pow, one_pow] at hn
  linarith
