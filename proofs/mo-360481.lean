import OMAStatements.S_mo_360481
import Mathlib

open OMA.S_mo_360481

namespace OMAH360481

theorem bracket_zero (x y : ℝ) : bracket x y 0 = (min x y, max x y) := rfl

theorem bracket_succ (x y : ℝ) (n : ℕ) :
    bracket x y (n+1) = (Real.sqrt ((bracket x y n).1 * (bracket x y n).2),
      ((bracket x y n).1 + (bracket x y n).2)/2) := rfl

theorem bracket_inv (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    0 ≤ (bracket x y n).1 ∧ (bracket x y n).1 ≤ (bracket x y n).2 := by
  induction n with
  | zero =>
    rw [bracket_zero]
    exact ⟨le_min hx hy, min_le_max⟩
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    rw [bracket_succ]
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    show Real.sqrt ((bracket x y n).1 * (bracket x y n).2)
      ≤ ((bracket x y n).1 + (bracket x y n).2)/2
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg ((bracket x y n).1 - (bracket x y n).2)]

theorem bracket_fst_le_succ (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (bracket x y n).1 ≤ (bracket x y (n+1)).1 := by
  obtain ⟨h0, h1⟩ := bracket_inv x y hx hy n
  rw [bracket_succ]
  show (bracket x y n).1 ≤ Real.sqrt ((bracket x y n).1 * (bracket x y n).2)
  rw [Real.le_sqrt h0 (mul_nonneg h0 (le_trans h0 h1))]
  nlinarith

theorem bracket_snd_succ_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (bracket x y (n+1)).2 ≤ (bracket x y n).2 := by
  obtain ⟨h0, h1⟩ := bracket_inv x y hx hy n
  rw [bracket_succ]
  show ((bracket x y n).1 + (bracket x y n).2)/2 ≤ (bracket x y n).2
  linarith

theorem bracket_fst_mono (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) {n m : ℕ} (h : n ≤ m) :
    (bracket x y n).1 ≤ (bracket x y m).1 :=
  monotone_nat_of_le_succ (f := fun k => (bracket x y k).1) (bracket_fst_le_succ x y hx hy) h

theorem bracket_snd_anti (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) {n m : ℕ} (h : n ≤ m) :
    (bracket x y m).2 ≤ (bracket x y n).2 :=
  antitone_nat_of_succ_le (f := fun k => (bracket x y k).2) (bracket_snd_succ_le x y hx hy) h

theorem bracket_gap (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (bracket x y n).2 - (bracket x y n).1
      ≤ ((bracket x y 0).2 - (bracket x y 0).1) / 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := bracket_fst_le_succ x y hx hy n
    have h2 : (bracket x y (n+1)).2 = ((bracket x y n).1 + (bracket x y n).2)/2 := rfl
    rw [pow_succ, ← div_div]
    linarith

theorem bracket_fst_le_snd (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n m : ℕ) :
    (bracket x y n).1 ≤ (bracket x y m).2 := by
  have h1 := bracket_fst_mono x y hx hy (le_max_left n m)
  have h2 := bracket_snd_anti x y hx hy (le_max_right n m)
  have h3 := (bracket_inv x y hx hy (max n m)).2
  linarith

theorem bracket_fst_le_agm (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (bracket x y n).1 ≤ agm x y := by
  unfold agm
  refine le_csSup ⟨(bracket x y 0).2, ?_⟩ (Set.mem_range_self n)
  rintro _ ⟨m, rfl⟩
  exact bracket_fst_le_snd x y hx hy m 0

theorem agm_le_bracket_snd (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    agm x y ≤ (bracket x y n).2 := by
  unfold agm
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨m, rfl⟩
  exact bracket_fst_le_snd x y hx hy m n

theorem exists_fst_gt (x y t : ℝ) (h : t < agm x y) : ∃ n, t < (bracket x y n).1 := by
  unfold agm at h
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) h
  exact ⟨n, hn⟩

theorem exists_snd_lt (x y t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : agm x y < t) :
    ∃ n, (bracket x y n).2 < t := by
  have hD0 : 0 ≤ (bracket x y 0).2 - (bracket x y 0).1 := by
    have := (bracket_inv x y hx hy 0).2
    linarith
  have hδ0 : 0 < t - agm x y := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (((bracket x y 0).2 - (bracket x y 0).1) / (t - agm x y))
  refine ⟨n, ?_⟩
  have h2n : (n:ℝ) < 2^n := by exact_mod_cast Nat.lt_two_pow_self
  have hgap := bracket_gap x y hx hy n
  have hl := bracket_fst_le_agm x y hx hy n
  have hlt : ((bracket x y 0).2 - (bracket x y 0).1) / 2^n < t - agm x y := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ0] at hn
    nlinarith [mul_pos hδ0 (sub_pos.2 h2n)]
  linarith

theorem bracket_self (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : bracket x x n = (x, x) := by
  induction n with
  | zero => rw [bracket_zero, min_self, max_self]
  | succ n ih =>
    rw [bracket_succ, ih]
    show (Real.sqrt (x * x), (x + x)/2) = (x, x)
    rw [Real.sqrt_mul_self hx, add_self_div_two]

theorem agm_self (x : ℝ) (hx : 0 ≤ x) : agm x x = x := by
  unfold agm
  have h : (fun n => (bracket x x n).1) = fun _ => x := by
    funext n
    rw [bracket_self x hx n]
  rw [h, Set.range_const, csSup_singleton]

end OMAH360481

theorem OMA.solution : type_of% @OMA.S_mo_360481.main := by
  intro b ε f p q hε hp hq hpb hqb
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a, d, c, e, hall, habs⟩
    have hx : (0:ℝ) ≤ (a:ℝ)/d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hy : (0:ℝ) ≤ (c:ℝ)/e := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [abs_lt] at habs
    obtain ⟨hA1, hA2⟩ := habs
    have hlow : (p:ℝ)/q - ε < agm ((a:ℝ)/d) ((c:ℝ)/e) := by linarith
    have hup : agm ((a:ℝ)/d) ((c:ℝ)/e) < (p:ℝ)/q + ε := by linarith
    obtain ⟨n₁, hn₁⟩ := OMAH360481.exists_fst_gt _ _ _ hlow
    obtain ⟨n₂, hn₂⟩ := OMAH360481.exists_snd_lt _ _ _ hx hy hup
    refine ⟨max n₁ n₂, a, d, c, e, hall, ?_⟩
    show (p:ℝ)/q - ε < (bracket ((a:ℝ)/d) ((c:ℝ)/e) (max n₁ n₂)).1
      ∧ (bracket ((a:ℝ)/d) ((c:ℝ)/e) (max n₁ n₂)).2 < (p:ℝ)/q + ε
    have h1 := OMAH360481.bracket_fst_mono _ _ hx hy (le_max_left n₁ n₂)
    have h2 := OMAH360481.bracket_snd_anti _ _ hx hy (le_max_right n₁ n₂)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨n, a, d, c, e, hall, hz⟩
    have hx : (0:ℝ) ≤ (a:ℝ)/d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hy : (0:ℝ) ≤ (c:ℝ)/e := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h12 : (p:ℝ)/q - ε < (bracket ((a:ℝ)/d) ((c:ℝ)/e) n).1
      ∧ (bracket ((a:ℝ)/d) ((c:ℝ)/e) n).2 < (p:ℝ)/q + ε := hz
    obtain ⟨h1, h2⟩ := h12
    have hl := OMAH360481.bracket_fst_le_agm _ _ hx hy n
    have hu := OMAH360481.agm_le_bracket_snd _ _ hx hy n
    exact ⟨a, d, c, e, hall, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  · intro _ _
    have hx : (0:ℝ) ≤ (p:ℝ)/q := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [OMAH360481.agm_self _ hx, sub_self, abs_zero]
    exact hε
