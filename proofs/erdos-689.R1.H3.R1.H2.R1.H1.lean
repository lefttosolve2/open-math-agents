import OMAReductions.R_erdos_689_R1_H3_R1_H2_R1
import Mathlib

/- Formalization: Linmiao Xu (linrock/math-proofs, Palomar PALOMAR-2026-09-20-000002, commit 54f2725,
Apache-2.0), following Przemek Chojecki's manuscript; ported by @FarzanAhmedHossain. -/

section
section SWShims
open ArithmeticFunction Complex
set_option maxHeartbeats 4000000 in
abbrev _root_.OMAStop3 : Prop :=
  ∀ (y : ℝ) (hy : 1 < y) (σ : ℝ) (hσ : 0 < σ), (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
        ((y : ℂ) ^ ((σ : ℂ) + t * I)) / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))
      = 1 - 1 / (y : ℂ)
set_option maxHeartbeats 4000000 in
abbrev _root_.OMAStop4 : Prop :=
  ∀ (y : ℝ) (hy0 : 0 < y) (hy : y < 1) (σ : ℝ) (hσ : 0 < σ), (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
        ((y : ℂ) ^ ((σ : ℂ) + t * I)) / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))
      = 0
set_option maxHeartbeats 4000000 in
abbrev _root_.OMAStop2 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n) - x|
      ≤ C * x * Real.exp (-c * Real.log x ^ ((1:ℝ)/10))
end SWShims
open DirichletCharacter Complex
set_option maxHeartbeats 1000000 in
open Finset in
lemma char_range_period (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∑ j ∈ Finset.range N, χ ((j : ZMod N)) = 0 := by
  have hbij : ∑ j ∈ Finset.range N, χ ((j : ZMod N)) = ∑ a : ZMod N, χ a := by
    apply Finset.sum_nbij' (i := fun j : ℕ => ((j : ZMod N))) (j := fun a : ZMod N => a.val)
    · intro j _
      exact Finset.mem_univ _
    · intro a _
      rw [Finset.mem_range]
      exact ZMod.val_lt a
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ZMod.val_natCast_of_lt hj
    · intro a _
      exact ZMod.natCast_rightInverse a
    · intro j _
      rfl
  rw [hbij]
  exact MulChar.sum_eq_zero_of_ne_one hχ
set_option maxHeartbeats 1000000 in
open Finset in
lemma char_partial_sum_bound (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (x : ℕ) : ‖∑ n ∈ Finset.range x, χ ((n : ZMod N))‖ ≤ N := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)

  have hfull : ∀ k : ℕ, ∑ n ∈ Finset.range (N * k), χ ((n : ZMod N)) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
      have hshift : ∀ j : ℕ, χ (((N * k + j : ℕ) : ZMod N)) = χ ((j : ZMod N)) := by
        intro j
        congr 1
        push_cast
        simp [ZMod.natCast_self]
      rw [Finset.sum_congr rfl (fun j _ => hshift j)]
      exact char_range_period N χ hχ

  have hsplit : ∑ n ∈ Finset.range x, χ ((n : ZMod N))
      = ∑ n ∈ Finset.range (N * (x / N) + x % N), χ ((n : ZMod N)) := by
    rw [Nat.div_add_mod]
  rw [hsplit, Finset.sum_range_add, hfull, zero_add]
  have hshift : ∀ j : ℕ, χ (((N * (x / N) + j : ℕ) : ZMod N)) = χ ((j : ZMod N)) := by
    intro j
    congr 1
    push_cast
    simp [ZMod.natCast_self]
  rw [Finset.sum_congr rfl (fun j _ => hshift j)]
  calc ‖∑ j ∈ Finset.range (x % N), χ ((j : ZMod N))‖
      ≤ ∑ j ∈ Finset.range (x % N), ‖χ ((j : ZMod N))‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (x % N), 1 :=
        Finset.sum_le_sum (fun j _ => χ.norm_le_one _)
    _ = ((x % N : ℕ) : ℝ) := by simp
    _ ≤ N := by
        have h := (Nat.mod_lt x hN0).le
        exact_mod_cast h
set_option maxHeartbeats 1000000 in
open intervalIntegral in
lemma cpow_diff_kernel_bound (n : ℕ) (hn : 1 ≤ n) (s : ℂ) (hσ : 0 < s.re) :
    ‖((n : ℂ)) ^ (-s) - (((n + 1 : ℕ) : ℂ)) ^ (-s)‖
      ≤ (‖s‖ / s.re) * ((n : ℝ) ^ (-s.re) - ((n + 1 : ℕ) : ℝ) ^ (-s.re)) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hσ
  have hnR : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hab : (n:ℝ) ≤ ((n+1 : ℕ):ℝ) := by exact_mod_cast Nat.le_succ n
  have h0notin : (0:ℝ) ∉ Set.uIcc ((n:ℝ)) (((n+1 : ℕ)):ℝ) := by
    rw [Set.uIcc_of_le hab]
    intro h0
    rw [Set.mem_Icc] at h0
    linarith [h0.1]

  have hr : (-s - 1 : ℂ) ≠ -1 := by
    intro h
    apply hs0
    have : -s = 0 := by linear_combination h
    linear_combination -this
  have hint := integral_cpow (a := (n:ℝ)) (b := ((n+1 : ℕ):ℝ)) (r := -s - 1)
    (Or.inr ⟨hr, h0notin⟩)
  have hexp : (-s - 1 : ℂ) + 1 = -s := by ring
  rw [hexp] at hint
  have hFTC : ((n : ℂ)) ^ (-s) - (((n + 1 : ℕ) : ℂ)) ^ (-s)
      = s * ∫ x in ((n:ℝ))..(((n+1 : ℕ)):ℝ), ((x:ℂ)) ^ (-s - 1) := by
    rw [hint]
    have hcast1 : (((n:ℝ)) : ℂ) = ((n : ℕ) : ℂ) := by push_cast; rfl
    have hcast2 : ((((n+1 : ℕ)):ℝ) : ℂ) = (((n+1) : ℕ) : ℂ) := by push_cast; rfl
    rw [hcast1, hcast2]
    field_simp
    ring
  rw [hFTC, norm_mul]

  have hnorm_int : ‖∫ x in ((n:ℝ))..(((n+1 : ℕ)):ℝ), ((x:ℂ)) ^ (-s - 1)‖
      ≤ ∫ x in ((n:ℝ))..(((n+1 : ℕ)):ℝ), x ^ (-s.re - 1) := by
    have h1 : ‖∫ x in ((n:ℝ))..(((n+1 : ℕ)):ℝ), ((x:ℂ)) ^ (-s - 1)‖
        ≤ ∫ x in ((n:ℝ))..(((n+1 : ℕ)):ℝ), ‖((x:ℂ)) ^ (-s - 1)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have h2 : ∫ x in ((n:ℝ))..(((n+1 : ℕ)):ℝ), ‖((x:ℂ)) ^ (-s - 1)‖
        = ∫ x in ((n:ℝ))..(((n+1 : ℕ)):ℝ), x ^ (-s.re - 1) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      dsimp only
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      norm_num
    linarith [h1, h2.le, h2.ge]
  have hreal : ∫ x in ((n:ℝ))..(((n+1 : ℕ)):ℝ), x ^ (-s.re - 1)
      = ((n : ℝ) ^ (-s.re) - ((n + 1 : ℕ) : ℝ) ^ (-s.re)) / s.re := by
    have hrne : (-s.re - 1 : ℝ) ≠ -1 := by
      intro h
      have : s.re = 0 := by linarith
      linarith
    have h := integral_rpow (a := (n:ℝ)) (b := ((n+1 : ℕ):ℝ)) (r := -s.re - 1)
      (Or.inr ⟨hrne, h0notin⟩)
    rw [show (-s.re - 1 : ℝ) + 1 = -s.re by ring] at h
    rw [h]
    field_simp
    ring
  rw [hreal] at hnorm_int
  have hσne : s.re ≠ 0 := hσ.ne'
  have hmono : 0 ≤ ((n : ℝ) ^ (-s.re) - ((n + 1 : ℕ) : ℝ) ^ (-s.re)) := by
    have h1 : ((n + 1 : ℕ) : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (-s.re) := by
      apply Real.rpow_le_rpow_of_nonpos (by linarith) hab (by linarith)
    linarith
  calc ‖s‖ * ‖∫ x in ((n:ℝ))..(((n+1 : ℕ)):ℝ), ((x:ℂ)) ^ (-s - 1)‖
      ≤ ‖s‖ * (((n : ℝ) ^ (-s.re) - ((n + 1 : ℕ) : ℝ) ^ (-s.re)) / s.re) :=
        mul_le_mul_of_nonneg_left hnorm_int (norm_nonneg s)
    _ = (‖s‖ / s.re) * ((n : ℝ) ^ (-s.re) - ((n + 1 : ℕ) : ℝ) ^ (-s.re)) := by
        field_simp
set_option maxHeartbeats 1000000 in
open Finset in
lemma char_twisted_partial_bound (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (s : ℂ) (hσ : 0 < s.re) (x : ℕ) :
    ‖∑ n ∈ Finset.range x, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s)‖
      ≤ (N : ℝ) * (2 + ‖s‖ / s.re) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hσ
  have hNnn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have hfac : (0:ℝ) ≤ 2 + ‖s‖ / s.re := by positivity
  rcases Nat.lt_or_ge x 2 with hx2 | hx2
  ·
    interval_cases x
    · simp
      positivity
    · rw [Finset.sum_range_one]
      rw [show ((0 : ℕ) : ℂ) ^ (-s) = 0 by
        rw [Nat.cast_zero]; exact Complex.zero_cpow (neg_ne_zero.mpr hs0)]
      rw [mul_zero, norm_zero]
      positivity

  have habel := Finset.sum_range_by_parts
    (f := fun n : ℕ => ((n : ℂ)) ^ (-s)) (g := fun n : ℕ => χ ((n : ZMod N))) (n := x)
  simp only [smul_eq_mul] at habel
  have hswap : ∑ n ∈ Finset.range x, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s)
      = ∑ n ∈ Finset.range x, ((n : ℂ)) ^ (-s) * χ ((n : ZMod N)) := by
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hswap, habel]
  set A : ℕ → ℂ := fun t => ∑ j ∈ Finset.range t, χ ((j : ZMod N)) with hA
  have hAbound : ∀ t, ‖A t‖ ≤ N := fun t => char_partial_sum_bound N χ hχ t

  have hstep : ∀ i ∈ Finset.range (x - 1),
      ‖(((i + 1 : ℕ) : ℂ) ^ (-s) - ((i : ℂ)) ^ (-s)) * A (i + 1)‖
      ≤ (if i = 0 then (1:ℝ)
         else (‖s‖ / s.re) * ((i : ℝ) ^ (-s.re) - ((i + 1 : ℕ) : ℝ) ^ (-s.re))) * N := by
    intro i _
    rw [norm_mul]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [if_pos rfl]
      apply mul_le_mul _ (hAbound 1) (norm_nonneg _) (by norm_num)
      rw [show ((0 : ℕ) : ℂ) ^ (-s) = 0 by
        rw [Nat.cast_zero]; exact Complex.zero_cpow (neg_ne_zero.mpr hs0)]
      rw [sub_zero]
      rw [show (((0 + 1 : ℕ)) : ℂ) = 1 by norm_num, Complex.one_cpow, norm_one]
    · rw [if_neg hi0.ne']
      apply mul_le_mul _ (hAbound (i + 1)) (norm_nonneg _) ?_
      · rw [← norm_neg]
        rw [show -(((i + 1 : ℕ) : ℂ) ^ (-s) - ((i : ℂ)) ^ (-s))
            = ((i : ℂ)) ^ (-s) - ((i + 1 : ℕ) : ℂ) ^ (-s) by ring]
        exact cpow_diff_kernel_bound i hi0 s hσ
      · have := cpow_diff_kernel_bound i hi0 s hσ
        have h0 : (0:ℝ) ≤ ‖((i : ℂ)) ^ (-s) - ((i + 1 : ℕ) : ℂ) ^ (-s)‖ := norm_nonneg _
        linarith

  have htele : ∑ i ∈ Finset.range (x - 1),
      (if i = 0 then (1:ℝ)
       else (‖s‖ / s.re) * ((i : ℝ) ^ (-s.re) - ((i + 1 : ℕ) : ℝ) ^ (-s.re)))
      ≤ 1 + ‖s‖ / s.re := by
    have hm : 1 ≤ x - 1 := by omega
    rw [show x - 1 = 1 + (x - 2) by omega, Finset.sum_range_add]
    rw [Finset.sum_range_one, if_pos rfl]
    have hrest : ∑ i ∈ Finset.range (x - 2),
        (if 1 + i = 0 then (1:ℝ)
         else (‖s‖ / s.re) * (((1 + i : ℕ) : ℝ) ^ (-s.re) - ((1 + i + 1 : ℕ) : ℝ) ^ (-s.re)))
        ≤ ‖s‖ / s.re := by
      have hcongr : ∀ i ∈ Finset.range (x - 2),
          (if 1 + i = 0 then (1:ℝ)
           else (‖s‖ / s.re) * (((1 + i : ℕ) : ℝ) ^ (-s.re) - ((1 + i + 1 : ℕ) : ℝ) ^ (-s.re)))
          = (‖s‖ / s.re) * (((i + 1 : ℕ) : ℝ) ^ (-s.re) - ((i + 2 : ℕ) : ℝ) ^ (-s.re)) := by
        intro i _
        rw [if_neg (by omega), show 1 + i = i + 1 from by omega]
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
      have htel : ∑ i ∈ Finset.range (x - 2),
          (((i + 1 : ℕ) : ℝ) ^ (-s.re) - ((i + 2 : ℕ) : ℝ) ^ (-s.re))
          = ((1 : ℕ) : ℝ) ^ (-s.re) - ((x - 1 : ℕ) : ℝ) ^ (-s.re) := by
        have h := Finset.sum_range_sub' (f := fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ (-s.re))
          (n := x - 2)
        calc ∑ i ∈ Finset.range (x - 2),
            (((i + 1 : ℕ) : ℝ) ^ (-s.re) - ((i + 2 : ℕ) : ℝ) ^ (-s.re))
            = ∑ i ∈ Finset.range (x - 2),
              ((((i + 1 : ℕ)) : ℝ) ^ (-s.re) - (((i + 1 + 1 : ℕ)) : ℝ) ^ (-s.re)) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [show (i + 2 : ℕ) = i + 1 + 1 from by omega]
          _ = (((0 + 1 : ℕ)) : ℝ) ^ (-s.re) - (((x - 2 + 1 : ℕ)) : ℝ) ^ (-s.re) := h
          _ = ((1 : ℕ) : ℝ) ^ (-s.re) - ((x - 1 : ℕ) : ℝ) ^ (-s.re) := by
              rw [show (0 + 1 : ℕ) = 1 from rfl, show x - 2 + 1 = x - 1 from by omega]
      rw [htel]
      have h1 : ((1 : ℕ) : ℝ) ^ (-s.re) = 1 := by
        norm_num
      have h2 : (0:ℝ) ≤ ((x - 1 : ℕ) : ℝ) ^ (-s.re) := by positivity
      rw [h1]
      have hq : (0:ℝ) ≤ ‖s‖ / s.re := by positivity
      nlinarith [mul_nonneg hq h2]
    exact add_le_add (le_refl (1:ℝ)) hrest

  calc ‖((x - 1 : ℕ) : ℂ) ^ (-s) * A x
        - ∑ i ∈ Finset.range (x - 1),
            ((((i + 1 : ℕ) : ℂ)) ^ (-s) - ((i : ℂ)) ^ (-s)) * A (i + 1)‖
      ≤ ‖((x - 1 : ℕ) : ℂ) ^ (-s) * A x‖
        + ‖∑ i ∈ Finset.range (x - 1),
            ((((i + 1 : ℕ) : ℂ)) ^ (-s) - ((i : ℂ)) ^ (-s)) * A (i + 1)‖ := norm_sub_le _ _
    _ ≤ 1 * (N : ℝ)
        + ∑ i ∈ Finset.range (x - 1),
            (if i = 0 then (1:ℝ)
             else (‖s‖ / s.re) * ((i : ℝ) ^ (-s.re) - ((i + 1 : ℕ) : ℝ) ^ (-s.re))) * N := by
        apply add_le_add
        · rw [norm_mul]
          apply mul_le_mul _ (hAbound x) (norm_nonneg _) (by norm_num)
          rw [show ((x - 1 : ℕ) : ℂ) = (((x - 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl]
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.sub_pos_of_lt (by omega))]
          simp only [Complex.neg_re]
          apply Real.rpow_le_one_of_one_le_of_nonpos
          · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by omega)
          · linarith
        · exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum hstep)
    _ = 1 * (N : ℝ) + (∑ i ∈ Finset.range (x - 1),
            (if i = 0 then (1:ℝ)
             else (‖s‖ / s.re) * ((i : ℝ) ^ (-s.re) - ((i + 1 : ℕ) : ℝ) ^ (-s.re)))) * N := by
        rw [Finset.sum_mul]
    _ ≤ 1 * (N : ℝ) + (1 + ‖s‖ / s.re) * N := by
        have := mul_le_mul_of_nonneg_right htele hNnn
        linarith
    _ = (N : ℝ) * (2 + ‖s‖ / s.re) := by ring
set_option maxHeartbeats 1000000 in
open Finset in
lemma char_twisted_tail_bound (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (s : ℂ) (hσ : 0 < s.re) (x y : ℕ) (hx : 1 ≤ x) (hxy : x < y) :
    ‖∑ n ∈ Finset.Ico x y, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s)‖
      ≤ (N : ℝ) * ((x : ℝ) ^ (-s.re) * (2 + ‖s‖ / s.re)) := by
  have hNnn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have hxR : (1:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx
  have hxσ : (0:ℝ) < (x:ℝ) ^ (-s.re) := by positivity
  set A : ℕ → ℂ := fun t => ∑ j ∈ Finset.range t, χ ((j : ZMod N)) with hA
  have hAbound : ∀ t, ‖A t‖ ≤ N := fun t => char_partial_sum_bound N χ hχ t
  have hnormpow : ∀ k : ℕ, 1 ≤ k → ‖((k : ℂ)) ^ (-s)‖ = (k : ℝ) ^ (-s.re) := by
    intro k hk
    rw [Complex.norm_natCast_cpow_of_pos (by omega) (-s), Complex.neg_re]
  have hanti : ∀ k : ℕ, x ≤ k → ((k : ℝ)) ^ (-s.re) ≤ ((x : ℝ)) ^ (-s.re) := by
    intro k hk
    apply Real.rpow_le_rpow_of_nonpos (by linarith) (by exact_mod_cast hk) (by linarith)

  have habel := Finset.sum_Ico_by_parts
    (f := fun n : ℕ => ((n : ℂ)) ^ (-s)) (g := fun n : ℕ => χ ((n : ZMod N))) hxy
  simp only [smul_eq_mul] at habel
  have hswap : ∑ n ∈ Finset.Ico x y, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s)
      = ∑ n ∈ Finset.Ico x y, ((n : ℂ)) ^ (-s) * χ ((n : ZMod N)) :=
    Finset.sum_congr rfl (fun n _ => by ring)
  rw [hswap, habel]

  have hp1 : ‖((y - 1 : ℕ) : ℂ) ^ (-s) * A y‖ ≤ (x : ℝ) ^ (-s.re) * N := by
    rw [norm_mul, hnormpow (y - 1) (by omega)]
    apply mul_le_mul (hanti (y - 1) (by omega)) (hAbound y) (norm_nonneg _) hxσ.le
  have hp2 : ‖((x : ℕ) : ℂ) ^ (-s) * A x‖ ≤ (x : ℝ) ^ (-s.re) * N := by
    rw [norm_mul, hnormpow x hx]
    apply mul_le_mul le_rfl (hAbound x) (norm_nonneg _) hxσ.le
  have hp3 : ‖∑ i ∈ Finset.Ico x (y - 1),
      ((((i + 1 : ℕ) : ℂ)) ^ (-s) - ((i : ℂ)) ^ (-s)) * A (i + 1)‖
      ≤ (‖s‖ / s.re) * (x : ℝ) ^ (-s.re) * N := by
    calc ‖∑ i ∈ Finset.Ico x (y - 1),
        ((((i + 1 : ℕ) : ℂ)) ^ (-s) - ((i : ℂ)) ^ (-s)) * A (i + 1)‖
        ≤ ∑ i ∈ Finset.Ico x (y - 1),
          ‖((((i + 1 : ℕ) : ℂ)) ^ (-s) - ((i : ℂ)) ^ (-s)) * A (i + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.Ico x (y - 1),
          ((‖s‖ / s.re) * ((i : ℝ) ^ (-s.re) - ((i + 1 : ℕ) : ℝ) ^ (-s.re))) * N := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_Ico] at hi
          rw [norm_mul]
          refine mul_le_mul ?_ (hAbound (i + 1)) (norm_nonneg _) ?_
          · rw [← norm_neg, show -(((((i + 1 : ℕ) : ℂ)) ^ (-s)) - ((i : ℂ)) ^ (-s))
                = ((i : ℂ)) ^ (-s) - (((i + 1 : ℕ) : ℂ)) ^ (-s) by ring]
            exact cpow_diff_kernel_bound i (by omega) s hσ
          · have h := cpow_diff_kernel_bound i (by omega) s hσ
            have h0 : (0:ℝ) ≤ ‖((i : ℂ)) ^ (-s) - (((i + 1 : ℕ) : ℂ)) ^ (-s)‖ :=
              norm_nonneg _
            linarith
      _ = (‖s‖ / s.re) * (∑ i ∈ Finset.Ico x (y - 1),
            ((i : ℝ) ^ (-s.re) - ((i + 1 : ℕ) : ℝ) ^ (-s.re))) * N := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (‖s‖ / s.re) * (x : ℝ) ^ (-s.re) * N := by
          apply mul_le_mul_of_nonneg_right _ hNnn
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rcases Nat.lt_or_ge x (y - 1) with hlt | hge
          · have htel : ∑ i ∈ Finset.Ico x (y - 1),
                ((i : ℝ) ^ (-s.re) - ((i + 1 : ℕ) : ℝ) ^ (-s.re))
                = (x : ℝ) ^ (-s.re) - ((y - 1 : ℕ) : ℝ) ^ (-s.re) := by
              rw [Finset.sum_Ico_eq_sum_range]
              have hcongr : ∀ j ∈ Finset.range (y - 1 - x),
                  (((x + j : ℕ) : ℝ) ^ (-s.re) - (((x + j) + 1 : ℕ) : ℝ) ^ (-s.re))
                  = (fun t : ℕ => ((x + t : ℕ) : ℝ) ^ (-s.re)) j
                    - (fun t : ℕ => ((x + t : ℕ) : ℝ) ^ (-s.re)) (j + 1) := by
                intro j _
                rfl
              rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub']
              rw [show x + 0 = x from by omega, show x + (y - 1 - x) = y - 1 from by omega]
            rw [htel]
            have h2 : (0:ℝ) ≤ ((y - 1 : ℕ) : ℝ) ^ (-s.re) := by positivity
            linarith
          · have hempty : Finset.Ico x (y - 1) = ∅ := Finset.Ico_eq_empty (by omega)
            rw [hempty, Finset.sum_empty]
            positivity
  calc ‖((y - 1 : ℕ) : ℂ) ^ (-s) * A y - ((x : ℕ) : ℂ) ^ (-s) * A x
        - ∑ i ∈ Finset.Ico x (y - 1),
            ((((i + 1 : ℕ) : ℂ)) ^ (-s) - ((i : ℂ)) ^ (-s)) * A (i + 1)‖
      ≤ ‖((y - 1 : ℕ) : ℂ) ^ (-s) * A y - ((x : ℕ) : ℂ) ^ (-s) * A x‖
        + ‖∑ i ∈ Finset.Ico x (y - 1),
            ((((i + 1 : ℕ) : ℂ)) ^ (-s) - ((i : ℂ)) ^ (-s)) * A (i + 1)‖ := norm_sub_le _ _
    _ ≤ (‖((y - 1 : ℕ) : ℂ) ^ (-s) * A y‖ + ‖((x : ℕ) : ℂ) ^ (-s) * A x‖)
        + ‖∑ i ∈ Finset.Ico x (y - 1),
            ((((i + 1 : ℕ) : ℂ)) ^ (-s) - ((i : ℂ)) ^ (-s)) * A (i + 1)‖ := by
        have := norm_sub_le (((y - 1 : ℕ) : ℂ) ^ (-s) * A y) (((x : ℕ) : ℂ) ^ (-s) * A x)
        linarith
    _ ≤ ((x : ℝ) ^ (-s.re) * N + (x : ℝ) ^ (-s.re) * N)
        + (‖s‖ / s.re) * (x : ℝ) ^ (-s.re) * N := by
        linarith [hp1, hp2, hp3]
    _ = (N : ℝ) * ((x : ℝ) ^ (-s.re) * (2 + ‖s‖ / s.re)) := by ring
set_option maxHeartbeats 1000000 in
open Finset in
lemma twisted_partial_differentiable (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (x : ℕ) :
    Differentiable ℂ (fun s : ℂ =>
      ∑ n ∈ Finset.Ico 1 x, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s)) := by
  apply Differentiable.fun_sum
  intro n hn
  rw [Finset.mem_Ico] at hn
  have hne : ((n : ℂ)) ≠ 0 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mp hn.1
  apply Differentiable.const_mul
  exact (differentiable_neg).const_cpow (Or.inl hne)
set_option maxHeartbeats 1000000 in
open Finset in
lemma twisted_partial_tendsto (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (s : ℂ) (hs : 1 < s.re) :
    Filter.Tendsto (fun x : ℕ =>
        ∑ n ∈ Finset.Ico 1 x, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s))
      Filter.atTop (nhds (LSeries ((fun n : ℕ ↦ (χ n : ℂ))) s)) := by
  have hσ : 0 < s.re := lt_trans one_pos hs
  have hs0 : s ≠ 0 := fun h => by simp [h] at hσ
  have hsum : LSeriesSummable ((fun n : ℕ ↦ (χ n : ℂ))) s := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ hs
    intro n hn
    exact χ.norm_le_one _
  have hterm_eq : ∀ n : ℕ, 1 ≤ n →
      LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) s n = χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s) := by
    intro n hn
    rw [LSeries.term_of_ne_zero (by omega), Complex.cpow_neg, div_eq_mul_inv]
  have hbridge : ∀ x : ℕ, ∑ n ∈ Finset.range x, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) s n
      = ∑ n ∈ Finset.Ico 1 x, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s) := by
    intro x
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hx0]
    rw [show ∑ n ∈ Finset.Ico 0 1, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) s n = 0 by
      rw [Finset.sum_Ico_eq_sum_range]
      simp [LSeries.term_zero]]
    rw [zero_add]
    exact Finset.sum_congr rfl (fun n hn => hterm_eq n (Finset.mem_Ico.mp hn).1)
  have htend := hsum.hasSum.tendsto_sum_nat
  rw [show (fun x : ℕ => ∑ n ∈ Finset.range x, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) s n)
      = (fun x : ℕ => ∑ n ∈ Finset.Ico 1 x, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s)) from
    funext hbridge] at htend
  exact htend
set_option maxHeartbeats 1000000 in
open Finset Filter in
lemma twisted_partial_uniformCauchy (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (σ₀ R : ℝ) (hσ₀ : 0 < σ₀) (hR : 0 ≤ R) :
    UniformCauchySeqOn (fun x : ℕ => fun s : ℂ =>
        ∑ n ∈ Finset.Ico 1 x, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s))
      Filter.atTop {s : ℂ | σ₀ ≤ s.re ∧ ‖s‖ ≤ R} := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  set C : ℝ := (N:ℝ) * (2 + R / σ₀) + 1 with hCdef
  have hC : (0:ℝ) < C := by positivity
  have htend : Filter.Tendsto (fun k : ℕ => C * (k : ℝ) ^ (-σ₀))
      Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun k : ℕ => ((k : ℝ)) ^ (-σ₀)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hσ₀).comp tendsto_natCast_atTop_atTop
    simpa using h2.const_mul C
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  refine ⟨max K₀ 1, fun m hm n hn s hsmem => ?_⟩
  obtain ⟨hs1, hs2⟩ := hsmem
  have hσ : 0 < s.re := lt_of_lt_of_le hσ₀ hs1

  have hside : ∀ a b : ℕ, max K₀ 1 ≤ a → a < b →
      dist (∑ k ∈ Finset.Ico 1 a, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s))
        (∑ k ∈ Finset.Ico 1 b, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s)) < ε := by
    intro a b ha hab
    have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
    have haK : K₀ ≤ a := le_trans (le_max_left _ _) ha
    have hsplit : ∑ k ∈ Finset.Ico 1 b, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s)
        = (∑ k ∈ Finset.Ico 1 a, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s))
          + ∑ k ∈ Finset.Ico a b, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s) :=
      (Finset.sum_Ico_consecutive _ ha1 hab.le).symm
    rw [dist_eq_norm, hsplit]
    rw [show (∑ k ∈ Finset.Ico 1 a, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s))
        - ((∑ k ∈ Finset.Ico 1 a, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s))
          + ∑ k ∈ Finset.Ico a b, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s))
        = -(∑ k ∈ Finset.Ico a b, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s)) by ring]
    rw [norm_neg]
    have htail := char_twisted_tail_bound N χ hχ s hσ a b ha1 hab
    have haR : (1:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha1
    have hmono1 : ((a:ℝ)) ^ (-s.re) ≤ ((a:ℝ)) ^ (-σ₀) :=
      Real.rpow_le_rpow_of_exponent_le haR (by linarith)
    have hmono2 : ‖s‖ / s.re ≤ R / σ₀ := by
      gcongr
    have hbound2 : (N : ℝ) * ((a : ℝ) ^ (-s.re) * (2 + ‖s‖ / s.re))
        ≤ C * (a : ℝ) ^ (-σ₀) := by
      have h1 : (0:ℝ) ≤ (a:ℝ) ^ (-s.re) := by positivity
      have h2 : (0:ℝ) ≤ 2 + ‖s‖ / s.re := by positivity
      have h3 : (a : ℝ) ^ (-s.re) * (2 + ‖s‖ / s.re)
          ≤ (a : ℝ) ^ (-σ₀) * (2 + R / σ₀) := by
        apply mul_le_mul hmono1 (by linarith) h2 (by positivity)
      have h4 : (N:ℝ) * ((a : ℝ) ^ (-s.re) * (2 + ‖s‖ / s.re))
          ≤ (N:ℝ) * ((a : ℝ) ^ (-σ₀) * (2 + R / σ₀)) :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg N)
      have h5 : (N:ℝ) * ((a : ℝ) ^ (-σ₀) * (2 + R / σ₀))
          ≤ C * (a : ℝ) ^ (-σ₀) := by
        rw [hCdef]
        have h6 : (0:ℝ) ≤ (a:ℝ) ^ (-σ₀) := by positivity
        nlinarith
      linarith
    calc ‖∑ k ∈ Finset.Ico a b, χ ((k : ZMod N)) * ((k : ℂ)) ^ (-s)‖
        ≤ (N : ℝ) * ((a : ℝ) ^ (-s.re) * (2 + ‖s‖ / s.re)) := htail
      _ ≤ C * (a : ℝ) ^ (-σ₀) := hbound2
      _ < ε := hK₀ a haK
  rcases lt_trichotomy m n with h | h | h
  · exact hside m n hm h
  · subst h
    rw [dist_self]
    exact hε
  · rw [dist_comm]
    exact hside n m hn h
set_option maxHeartbeats 1000000 in
open Finset Filter in
theorem LFunction_strip_bound (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (s : ℂ) (hσ : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (N : ℝ) * (2 + ‖s‖ / s.re) := by
  classical
  set U : Set ℂ := {z : ℂ | 0 < z.re} with hU
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUconv : Convex ℝ U := convex_halfSpace_re_gt 0
  set P : ℕ → ℂ → ℂ := fun x z =>
    ∑ n ∈ Finset.Ico 1 x, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-z) with hP

  have hcau : ∀ z ∈ U, CauchySeq (fun x => P x z) := by
    intro z hz
    have hz' : 0 < z.re := hz
    have huc := twisted_partial_uniformCauchy N χ hχ (z.re) (‖z‖) hz' (norm_nonneg z)
    have hmem : z ∈ {w : ℂ | z.re ≤ w.re ∧ ‖w‖ ≤ ‖z‖} := ⟨le_refl _, le_refl _⟩
    exact huc.cauchySeq hmem
  set F : ℂ → ℂ := fun z => limUnder Filter.atTop (fun x => P x z) with hF
  have hFtend : ∀ z ∈ U, Filter.Tendsto (fun x => P x z) Filter.atTop (nhds (F z)) := by
    intro z hz
    exact (hcau z hz).tendsto_limUnder

  have hlocal : TendstoLocallyUniformlyOn P F Filter.atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hUopen]
    intro K hKU hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact tendstoUniformlyOn_empty
    ·
      obtain ⟨z₀, hz₀K, hz₀min⟩ := hK.exists_isMinOn hKne
        (Complex.continuous_re.continuousOn)
      obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
      have hσ₀ : 0 < z₀.re := hKU hz₀K
      have hsub : K ⊆ {w : ℂ | z₀.re ≤ w.re ∧ ‖w‖ ≤ max R 0} := by
        intro w hw
        constructor
        · exact hz₀min hw
        · have := hR hw
          rw [Metric.mem_ball, dist_zero_right] at this
          exact le_trans this.le (le_max_left _ _)
      have huc := twisted_partial_uniformCauchy N χ hχ (z₀.re) (max R 0) hσ₀
        (le_max_right _ _)
      have hucK := huc.mono hsub
      exact hucK.tendstoUniformlyOn_of_tendsto (fun z hz => hFtend z (hKU hz))

  have hFdiff : DifferentiableOn ℂ F U :=
    hlocal.differentiableOn
      (Filter.Eventually.of_forall (fun x => (twisted_partial_differentiable N χ x).differentiableOn))
      hUopen

  have hagree : ∀ z : ℂ, 1 < z.re → F z = DirichletCharacter.LFunction χ z := by
    intro z hz
    have h1 := hFtend z (by simp only [hU, Set.mem_setOf_eq]; linarith)
    have h2 := twisted_partial_tendsto N χ z hz
    have := tendsto_nhds_unique h1 h2
    rw [this, DirichletCharacter.LFunction_eq_LSeries _ hz]

  have hLdiff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have heq : Set.EqOn F (DirichletCharacter.LFunction χ) U := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hFdiff.analyticOnNhd hUopen) (hLdiff.analyticOnNhd hUopen)
      hUconv.isPreconnected (show (2 : ℂ) ∈ U by simp [hU])
    have hV : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) := by
      apply IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re)
      simp
    exact Filter.eventuallyEq_of_mem hV (fun z hz => hagree z hz)

  have hsU : s ∈ U := hσ
  rw [← heq hsU]
  have htends := hFtend s hsU
  apply le_of_tendsto htends.norm
  apply Filter.Eventually.of_forall
  intro x

  have hzero : χ (((0 : ℕ) : ZMod N)) * (((0 : ℕ) : ℂ)) ^ (-s) = 0 := by
    rw [show (((0 : ℕ)) : ℂ) ^ (-s) = 0 by
      rw [Nat.cast_zero]
      exact Complex.zero_cpow (neg_ne_zero.mpr (fun h => by simp [h] at hσ))]
    rw [mul_zero]
  have hbridge : P x s = ∑ n ∈ Finset.range x, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s) := by
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp [hP]
    rw [hP]
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hx0]
    rw [show ∑ n ∈ Finset.Ico (0:ℕ) 1, χ ((n : ZMod N)) * ((n : ℂ)) ^ (-s) = 0 by
      rw [Finset.sum_Ico_eq_sum_range]
      simpa using hzero]
    rw [zero_add]
  rw [hbridge]
  exact char_twisted_partial_bound N χ hχ s hσ x
set_option maxHeartbeats 1000000 in
lemma LFunction_window_bound (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (σ₀ R : ℝ) (hσ₀ : 0 < σ₀) (hR : 0 ≤ R) (s : ℂ)
    (hs1 : σ₀ ≤ s.re) (hs2 : ‖s‖ ≤ R) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (N : ℝ) * (2 + R / σ₀) := by
  have hσ : 0 < s.re := lt_of_lt_of_le hσ₀ hs1
  calc ‖DirichletCharacter.LFunction χ s‖
      ≤ (N : ℝ) * (2 + ‖s‖ / s.re) := LFunction_strip_bound N χ hχ s hσ
    _ ≤ (N : ℝ) * (2 + R / σ₀) := by
        gcongr
set_option maxHeartbeats 1000000 in
open Finset in
lemma LFunction_two_lower_uniform (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) :
    2 - Real.pi ^ 2 / 6 ≤ ‖DirichletCharacter.LFunction χ 2‖ := by
  have h2re : (1:ℝ) < ((2:ℂ)).re := by norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries _ h2re]
  have hsum : LSeriesSummable ((fun n : ℕ ↦ (χ n : ℂ))) 2 := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ h2re
    intro n hn
    exact χ.norm_le_one _

  have hsplit := hsum.sum_add_tsum_nat_add 2
  have hterm0 : LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 0 = 0 := LSeries.term_zero _ _
  have hterm1 : LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero]
    simp
  have hhead : ∑ i ∈ Finset.range 2, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 i = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hterm0, hterm1, zero_add]

  have hbasel : Summable (fun n : ℕ => (1:ℝ) / ((n:ℝ)) ^ 2) := hasSum_zeta_two.summable
  have htails : Summable (fun i : ℕ => (1:ℝ) / (((i + 2 : ℕ)):ℝ) ^ 2) := by
    exact_mod_cast (summable_nat_add_iff 2).mpr hbasel
  have htermbound : ∀ i : ℕ, ‖LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2)‖ ≤ (1:ℝ) / (((i + 2 : ℕ)):ℝ) ^ 2 := by
    intro i
    rw [LSeries.term_of_ne_zero (by omega)]
    rw [norm_div]
    have hpow : ‖(((i + 2 : ℕ)) : ℂ) ^ (2 : ℂ)‖ = (((i + 2 : ℕ)):ℝ) ^ 2 := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega)]
      rw [show ((2:ℂ)).re = (2:ℝ) by norm_num]
      rw [Real.rpow_two]
    rw [hpow]
    have hnum : ‖((fun n : ℕ ↦ (χ n : ℂ))) ((i + 2 : ℕ))‖ ≤ 1 := χ.norm_le_one _
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have htailnorm : ‖∑' i : ℕ, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2)‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    have hsumtail : Summable (fun i : ℕ => LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2)) :=
      (summable_nat_add_iff 2).mpr hsum
    calc ‖∑' i : ℕ, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2)‖
        ≤ ∑' i : ℕ, ‖LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2)‖ := norm_tsum_le_tsum_norm hsumtail.norm
      _ ≤ ∑' i : ℕ, (1:ℝ) / (((i + 2 : ℕ)):ℝ) ^ 2 :=
          Summable.tsum_mono hsumtail.norm htails (fun i => htermbound i)
      _ = Real.pi ^ 2 / 6 - 1 := by
          have hfull := hasSum_zeta_two.summable.sum_add_tsum_nat_add 2
          have hh : ∑ i ∈ Finset.range 2, (1:ℝ) / ((i:ℝ)) ^ 2 = 1 := by
            rw [Finset.sum_range_succ, Finset.sum_range_one]
            norm_num
          rw [hh, hasSum_zeta_two.tsum_eq] at hfull
          have : ∑' (i : ℕ), (1:ℝ) / ((((i + 2 : ℕ)):ℝ)) ^ 2
              = Real.pi ^ 2 / 6 - 1 := by
            push_cast at hfull ⊢
            linarith
          exact this

  have hLS : LSeries ((fun n : ℕ ↦ (χ n : ℂ))) 2 = 1 + ∑' i : ℕ, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2) := by
    rw [LSeries, ← hsplit, hhead]
  rw [hLS]
  have htri := norm_sub_le (1 + ∑' i : ℕ, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2))
    (∑' i : ℕ, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2))
  have hone : ‖(1 + ∑' i : ℕ, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2))
      - ∑' i : ℕ, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2)‖ = 1 := by
    rw [show (1 + ∑' i : ℕ, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2))
        - ∑' i : ℕ, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ))) 2 (i + 2) = 1 by ring]
    norm_num
  rw [hone] at htri
  linarith [htailnorm, htri]
set_option maxHeartbeats 1000000 in
open Finset in
lemma logDeriv_sub_const (ρ z : ℂ) (hz : z ≠ ρ) :
    logDeriv (fun w => w - ρ) z = 1 / (z - ρ) := by
  rw [logDeriv_apply]
  rw [deriv_sub_const, deriv_id'']
set_option maxHeartbeats 1000000 in
open Metric Complex in
lemma exists_exp_eq_of_ne_zero (g : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hg : DifferentiableOn ℂ g (ball c R))
    (hne : ∀ z ∈ ball c R, g z ≠ 0) :
    ∃ h : ℂ → ℂ, h c = 0 ∧ (∀ z ∈ ball c R, HasDerivAt h (deriv g z / g z) z) ∧
      ∀ z ∈ ball c R, g z = g c * Complex.exp (h z) := by
  by_cases hR : R ≤ 0
  · exact ⟨fun _ => 0, rfl, fun z hz => absurd hz (by simp [ball_eq_empty.mpr hR]),
      fun z hz => absurd hz (by simp [ball_eq_empty.mpr hR])⟩
  push_neg at hR
  have hcball : c ∈ ball c R := mem_ball_self hR

  have hganal : AnalyticOnNhd ℂ g (ball c R) := hg.analyticOnNhd isOpen_ball
  have hderivg : DifferentiableOn ℂ (deriv g) (ball c R) :=
    (hganal.deriv).differentiableOn
  have hφ : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c R) :=
    hderivg.div hg hne

  obtain ⟨h, hc0, hd⟩ := (hφ.isExactOn_ball).with_val_at c 0
  refine ⟨h, hc0, fun z hz => hd z hz, ?_⟩

  set k : ℂ → ℂ := fun z => g z * Complex.exp (-h z) with hk
  have hkderiv : ∀ z ∈ ball c R, HasDerivAt k 0 z := by
    intro z hz
    have h1 : HasDerivAt g (deriv g z) z :=
      ((hg.differentiableAt (isOpen_ball.mem_nhds hz))).hasDerivAt
    have h2 : HasDerivAt (fun w => Complex.exp (-h w))
        (Complex.exp (-h z) * (-(deriv g z / g z))) z := by
      have := ((hd z hz).neg).cexp
      simpa using this
    rw [hk]
    have hgφ : g z * (deriv g z / g z) = deriv g z := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ (hne z hz)
    have h3 := h1.mul h2
    have heq : deriv g z * Complex.exp (-h z)
        + g z * (Complex.exp (-h z) * -(deriv g z / g z)) = 0 := by
      calc deriv g z * Complex.exp (-h z)
            + g z * (Complex.exp (-h z) * -(deriv g z / g z))
          = deriv g z * Complex.exp (-h z)
            - Complex.exp (-h z) * (g z * (deriv g z / g z)) := by ring
        _ = 0 := by rw [hgφ]; ring
    exact heq ▸ h3

  have hconst : ∀ z ∈ ball c R, k z = k c := by
    intro z hz
    apply Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (convex_ball c R)
    · intro x hx
      exact ((hkderiv x hx).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [fderivWithin_of_isOpen isOpen_ball hx]
      exact ((hkderiv x hx).hasFDerivAt).fderiv.trans (by ext; simp)
    · exact hz
    · exact hcball
  intro z hz
  have hkz := hconst z hz
  rw [hk] at hkz
  simp only at hkz
  rw [hc0] at hkz
  simp at hkz
  rw [← hkz, mul_assoc, ← Complex.exp_add]
  simp
set_option maxHeartbeats 1000000 in
open Metric Complex in
lemma logDeriv_bound_of_ne_zero (g : ℂ → ℂ) (c : ℂ) (R Mb ml : ℝ)
    (hR : 0 < R) (hg : DifferentiableOn ℂ g (ball c R))
    (hne : ∀ z ∈ ball c R, g z ≠ 0)
    (hMb : ∀ z ∈ ball c R, ‖g z‖ ≤ Mb) (hml : 0 < ml) (hlow : ml ≤ ‖g c‖)
    (z : ℂ) (hz : z ∈ ball c (R / 4)) :
    ‖deriv g z / g z‖ ≤ 8 * (Real.log (Mb / ml) + 1) / R := by
  obtain ⟨h, hc0, hd, hexp⟩ := exists_exp_eq_of_ne_zero g c R hg hne
  set M : ℝ := Real.log (Mb / ml) + 1 with hM
  have hcball : c ∈ ball c R := mem_ball_self hR
  have hgcpos : 0 < ‖g c‖ := lt_of_lt_of_le hml hlow
  have hMbml : ml ≤ Mb := le_trans hlow (hMb c hcball)
  have hM0 : 0 < M := by
    have : (0:ℝ) ≤ Real.log (Mb / ml) :=
      Real.log_nonneg ((one_le_div hml).mpr hMbml)
    linarith

  have hre : ∀ w ∈ ball c R, (h w).re ≤ M := by
    intro w hw
    have hnorm : ‖g w‖ = ‖g c‖ * Real.exp ((h w).re) := by
      rw [hexp w hw, norm_mul, Complex.norm_exp]
    have hgwpos : 0 < ‖g w‖ := norm_pos_iff.mpr (hne w hw)
    have hlog : Real.log ‖g w‖ = Real.log ‖g c‖ + (h w).re := by
      rw [hnorm, Real.log_mul hgcpos.ne' (Real.exp_ne_zero _), Real.log_exp]
    have h1 : Real.log ‖g w‖ ≤ Real.log Mb := Real.log_le_log hgwpos (hMb w hw)
    have h2 : Real.log ml ≤ Real.log ‖g c‖ := Real.log_le_log hml hlow
    have h3 : Real.log (Mb / ml) = Real.log Mb - Real.log ml :=
      Real.log_div (by linarith) hml.ne'
    rw [hM]
    linarith

  set h₀ : ℂ → ℂ := fun w => h (c + w) with hh₀
  have hmem : ∀ w : ℂ, w ∈ ball (0:ℂ) R → c + w ∈ ball c R := by
    intro w hw
    rw [mem_ball] at hw ⊢
    simpa [dist_eq_norm] using hw
  have hh₀0 : h₀ 0 = 0 := by
    rw [hh₀]
    simpa using hc0
  have hh₀diff : DifferentiableOn ℂ h₀ (ball 0 R) := by
    intro w hw
    exact (((hd (c + w) (hmem w hw)).differentiableAt).comp w
      ((differentiableAt_const c).add differentiableAt_id)).differentiableWithinAt
  have hh₀re : Set.MapsTo h₀ (ball 0 R) {w : ℂ | w.re ≤ M} := by
    intro w hw
    exact hre (c + w) (hmem w hw)

  have hhbound : ∀ w ∈ ball c (R / 2), ‖h w‖ ≤ 2 * M := by
    intro w hw
    have hwc : ‖w - c‖ < R / 2 := by
      rw [mem_ball, dist_eq_norm] at hw
      exact hw
    have hw0 : w - c ∈ ball (0:ℂ) R := by
      rw [mem_ball, dist_zero_right]
      linarith
    have hbc := Complex.borelCaratheodory hM0 hh₀diff hh₀re hR hw0
    have hval : h₀ (w - c) = h w := by
      rw [hh₀]
      simp
    have hzeroterm : ‖h₀ 0‖ = 0 := by
      rw [hh₀0, norm_zero]
    rw [hval, hzeroterm] at hbc
    simp only [zero_mul, zero_div, add_zero] at hbc
    have hden : R / 2 ≤ R - ‖w - c‖ := by linarith
    have hdenpos : (0:ℝ) < R - ‖w - c‖ := by linarith [norm_nonneg (w - c)]
    calc ‖h w‖ ≤ 2 * M * ‖w - c‖ / (R - ‖w - c‖) := hbc
      _ ≤ 2 * M * (R / 2) / (R / 2) := by
          gcongr <;> linarith
      _ = 2 * M := by field_simp

  have hzc : ‖z - c‖ < R / 4 := by
    rw [mem_ball, dist_eq_norm] at hz
    exact hz
  have hzball : z ∈ ball c R := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hr4 : (0:ℝ) < R / 4 := by linarith
  have hsub : closedBall z (R / 4) ⊆ ball c R := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_ball, dist_eq_norm]
    calc ‖y - c‖ = ‖(y - z) + (z - c)‖ := by ring_nf
      _ ≤ ‖y - z‖ + ‖z - c‖ := norm_add_le _ _
      _ < R / 4 + R / 4 := by linarith
      _ ≤ R := by linarith
  have hdiffh : DifferentiableOn ℂ h (ball c R) := by
    intro y hy
    exact ((hd y hy).differentiableAt).differentiableWithinAt
  have hdccl : DiffContOnCl ℂ h (ball z (R / 4)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hr4.ne']
    exact hdiffh.mono hsub
  have hsphere : ∀ y ∈ sphere z (R / 4), ‖h y‖ ≤ 2 * M := by
    intro y hy
    rw [mem_sphere_iff_norm] at hy
    apply hhbound
    rw [mem_ball, dist_eq_norm]
    calc ‖y - c‖ = ‖(y - z) + (z - c)‖ := by ring_nf
      _ ≤ ‖y - z‖ + ‖z - c‖ := norm_add_le _ _
      _ < R / 4 + R / 4 := by
          rw [hy]
          linarith
      _ = R / 2 := by ring
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr4 hdccl hsphere
  have hderiv_eq : deriv h z = deriv g z / g z := (hd z hzball).deriv
  rw [hderiv_eq] at hcauchy
  calc ‖deriv g z / g z‖ ≤ 2 * M / (R / 4) := hcauchy
    _ = 8 * M / R := by
        field_simp
        ring
set_option maxHeartbeats 1000000 in
open Metric Complex Finset in
lemma logDeriv_prod_pow (S : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) (hz : ∀ ρ ∈ S, z ≠ ρ) :
    logDeriv (fun w => ∏ ρ ∈ S, (w - ρ) ^ (m ρ)) z
      = ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ) := by
  have hfac : ∀ ρ ∈ S, (fun w : ℂ => (w - ρ) ^ (m ρ)) z ≠ 0 := by
    intro ρ hρ
    exact pow_ne_zero _ (sub_ne_zero_of_ne (hz ρ hρ))
  have hfacd : ∀ ρ ∈ S, DifferentiableAt ℂ (fun w : ℂ => (w - ρ) ^ (m ρ)) z := by
    intro ρ _
    exact ((differentiable_id.sub_const ρ).pow _).differentiableAt
  rw [show logDeriv (fun w : ℂ => ∏ ρ ∈ S, (w - ρ) ^ (m ρ)) z
      = ∑ ρ ∈ S, logDeriv (fun w : ℂ => (w - ρ) ^ (m ρ)) z from
    logDeriv_prod hfac hfacd]
  apply Finset.sum_congr rfl
  intro ρ hρ
  have h1 : logDeriv (fun w : ℂ => (w - ρ) ^ (m ρ)) z
      = (m ρ : ℂ) * logDeriv (fun w : ℂ => w - ρ) z := by
    have := logDeriv_fun_zpow (f := fun w : ℂ => w - ρ) (x := z)
      ((differentiable_id.sub_const ρ).differentiableAt) (m ρ : ℤ)
    simpa using this
  rw [h1, logDeriv_sub_const ρ z (hz ρ hρ)]
  ring
set_option maxHeartbeats 1000000 in
open Metric Complex Finset in
lemma landau_of_factorization (f g : ℂ → ℂ) (c : ℂ) (R Mb ml : ℝ) (S : Finset ℂ)
    (m : ℂ → ℕ) (hR : 0 < R)
    (hfac : ∀ z ∈ ball c R, f z = g z * ∏ ρ ∈ S, (z - ρ) ^ (m ρ))
    (hg : DifferentiableOn ℂ g (ball c R)) (hgne : ∀ z ∈ ball c R, g z ≠ 0)
    (hMb : ∀ z ∈ ball c R, ‖g z‖ ≤ Mb) (hml : 0 < ml) (hlow : ml ≤ ‖g c‖)
    (z : ℂ) (hz : z ∈ ball c (R / 4)) (hzS : ∀ ρ ∈ S, z ≠ ρ) :
    ‖logDeriv f z - ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)‖
      ≤ 8 * (Real.log (Mb / ml) + 1) / R := by
  have hzR : z ∈ ball c R := by
    rw [mem_ball] at hz ⊢
    linarith [hz]

  have hPne : (fun w : ℂ => ∏ ρ ∈ S, (w - ρ) ^ (m ρ)) z ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro ρ hρ
    exact pow_ne_zero _ (sub_ne_zero_of_ne (hzS ρ hρ))
  have hPd : DifferentiableAt ℂ (fun w : ℂ => ∏ ρ ∈ S, (w - ρ) ^ (m ρ)) z := by
    apply DifferentiableAt.fun_finsetProd
    intro ρ _
    exact ((differentiable_id.sub_const ρ).pow _).differentiableAt
  have hgd : DifferentiableAt ℂ g z :=
    hg.differentiableAt (isOpen_ball.mem_nhds hzR)
  have hlog_eq : logDeriv f z = logDeriv g z + ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ) := by
    have hfeq : f =ᶠ[nhds z] (fun w => g w * ∏ ρ ∈ S, (w - ρ) ^ (m ρ)) := by
      filter_upwards [isOpen_ball.mem_nhds hzR] with w hw
      exact hfac w hw
    rw [logDeriv_apply, Filter.EventuallyEq.deriv_eq hfeq, hfeq.eq_of_nhds,
      ← logDeriv_apply]
    rw [logDeriv_mul z (hgne z hzR) hPne hgd hPd]
    rw [logDeriv_prod_pow S m z hzS]
  rw [hlog_eq]
  rw [show logDeriv g z + ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)
      - ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ) = logDeriv g z by ring]
  rw [logDeriv_apply]
  exact logDeriv_bound_of_ne_zero g c R Mb ml hR hg hgne hMb hml hlow z hz
set_option maxHeartbeats 1000000 in
open Metric in
lemma zeros_finite_of_ne_center (f : ℂ → ℂ) (c : ℂ) (R₁ R : ℝ)
    (hR : 0 < R) (hRR : R < R₁)
    (hf : DifferentiableOn ℂ f (ball c R₁)) (hfc : f c ≠ 0) :
    {z | z ∈ closedBall c R ∧ f z = 0}.Finite := by
  have hanal : AnalyticOnNhd ℂ f (ball c R₁) := hf.analyticOnNhd isOpen_ball
  have hsub : closedBall c R ⊆ ball c R₁ := closedBall_subset_ball hRR
  have hcball : c ∈ ball c R₁ := mem_ball_self (lt_trans hR hRR)
  have hnotloc : ∀ z ∈ ball c R₁, ¬ (∀ᶠ w in nhds z, f w = 0) := by
    intro z hz hev
    have heq : Set.EqOn f 0 (ball c R₁) :=
      hanal.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball c R₁).isPreconnected hz hev
    exact hfc (heq hcball)
  set Z : Set ℂ := {z | z ∈ closedBall c R ∧ f z = 0} with hZ

  have hfcont : ContinuousOn f (closedBall c R) := (hf.mono hsub).continuousOn
  have hZclosed : IsClosed Z := by
    have h1 : Z = closedBall c R ∩ f ⁻¹' {0} := by
      ext w
      simp [hZ, Set.mem_inter_iff]
    rw [h1]
    exact hfcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
  have hZcompact : IsCompact Z :=
    (isCompact_closedBall c R).of_isClosed_subset hZclosed
      (by intro w hw; exact hw.1)

  have hZdisc : IsDiscrete Z := by
    rw [isDiscrete_iff_nhdsNE]
    intro z hzZ
    obtain ⟨hzball, hz0⟩ := hzZ
    have hzb : z ∈ ball c R₁ := hsub hzball
    rcases (hanal z hzb).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd h (hnotloc z hzb)
    · rw [Filter.inf_principal_eq_bot]
      filter_upwards [h] with w hw
      intro hwZ
      exact hw hwZ.2
  exact hZcompact.finite hZdisc
set_option maxHeartbeats 1000000 in
open Metric in
lemma peel_zero (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (ρ : ℂ) (hρ : ρ ∈ U) (n : ℕ) (hn : analyticOrderAt f ρ = n) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ g ρ ≠ 0 ∧
      ∀ z ∈ U, f z = (z - ρ) ^ n * g z := by
  have hanal : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  obtain ⟨g₀, hg₀anal, hg₀ne, hg₀ev⟩ :=
    ((hanal ρ hρ).analyticOrderAt_eq_natCast).mp hn
  classical
  set g : ℂ → ℂ := fun z => if z = ρ then g₀ ρ else f z / (z - ρ) ^ n with hg
  have hg_near : g =ᶠ[nhds ρ] g₀ := by
    filter_upwards [hg₀ev] with z hz
    by_cases hzρ : z = ρ
    · simp [hg, hzρ]
    · simp only [hg, if_neg hzρ]
      rw [hz, smul_eq_mul]
      field_simp [sub_ne_zero_of_ne hzρ]
  have hgρ : g ρ = g₀ ρ := by
    simp [hg]
  refine ⟨g, ?_, by rw [hgρ]; exact hg₀ne, ?_⟩
  ·
    intro z hz
    by_cases hzρ : z = ρ
    · subst hzρ
      exact ((hg₀anal.differentiableAt).congr_of_eventuallyEq hg_near
        ).differentiableWithinAt
    · have hev : g =ᶠ[nhds z] (fun w => f w / (w - ρ) ^ n) := by
        have hopen : IsOpen (U \ {ρ}) := hU.sdiff isClosed_singleton
        filter_upwards [hopen.mem_nhds ⟨hz, by simpa using hzρ⟩] with w hw
        simp only [hg, if_neg (show w ≠ ρ by simpa using hw.2)]
      have hd : DifferentiableAt ℂ (fun w => f w / (w - ρ) ^ n) z := by
        apply DifferentiableAt.div
        · exact hf.differentiableAt (hU.mem_nhds hz)
        · exact ((differentiable_id.sub_const ρ).pow n).differentiableAt
        · exact pow_ne_zero _ (sub_ne_zero_of_ne hzρ)
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  ·
    intro z hz
    by_cases hzρ : z = ρ
    · rw [hzρ]
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · have h0 := hg₀ev.self_of_nhds
        simp only [pow_zero, one_mul] at h0 ⊢
        simp [hg, h0]
      · have hfρ : f ρ = 0 := by
          have := hg₀ev.self_of_nhds
          rw [this]
          simp [zero_pow hn0.ne']
        rw [hfρ, sub_self, zero_pow hn0.ne', zero_mul]
    · simp only [hg, if_neg hzρ]
      field_simp [pow_ne_zero n (sub_ne_zero_of_ne hzρ)]
set_option maxHeartbeats 1000000 in
open Metric in
lemma analyticOrderAt_peel (f g : ℂ → ℂ) (ρ σ : ℂ) (n : ℕ) (hσρ : σ ≠ ρ)
    (hg : AnalyticAt ℂ g σ) (hev : ∀ᶠ z in nhds σ, f z = (z - ρ) ^ n * g z) :
    analyticOrderAt f σ = analyticOrderAt g σ := by
  have hpow : AnalyticAt ℂ (fun z : ℂ => (z - ρ) ^ n) σ :=
    ((analyticAt_id.sub analyticAt_const).pow n)
  have h1 : analyticOrderAt f σ
      = analyticOrderAt (fun z => (z - ρ) ^ n * g z) σ :=
    analyticOrderAt_congr hev
  have h2 : analyticOrderAt (fun z => (z - ρ) ^ n * g z) σ
      = analyticOrderAt (fun z : ℂ => (z - ρ) ^ n) σ + analyticOrderAt g σ := by
    have h := analyticOrderAt_smul (f := fun z : ℂ => (z - ρ) ^ n) (g := g)
      (z₀ := σ) hpow hg
    simp only [smul_eq_mul] at h
    exact h
  have h3 : analyticOrderAt (fun z : ℂ => (z - ρ) ^ n) σ = 0 := by
    rw [analyticOrderAt_eq_zero]
    right
    exact pow_ne_zero _ (sub_ne_zero_of_ne hσρ)
  rw [h1, h2, h3, zero_add]
set_option maxHeartbeats 1000000 in
open Metric in
lemma exists_zero_factorization' (c : ℂ) (R₁ R : ℝ) (hR : 0 < R) (hRR : R < R₁) :
    ∀ (k : ℕ) (f : ℂ → ℂ), DifferentiableOn ℂ f (ball c R₁) → f c ≠ 0 →
    ∀ (hfin : {z | z ∈ closedBall c R ∧ f z = 0}.Finite), hfin.toFinset.card = k →
    ∃ (S : Finset ℂ) (m : ℂ → ℕ) (g : ℂ → ℂ),
      (∀ ρ ∈ S, ρ ∈ closedBall c R ∧ f ρ = 0) ∧
      (∀ ρ ∈ S, m ρ = analyticOrderNatAt f ρ) ∧
      DifferentiableOn ℂ g (ball c R₁) ∧
      (∀ z ∈ closedBall c R, g z ≠ 0) ∧
      (∀ z ∈ ball c R₁, f z = g z * ∏ ρ ∈ S, (z - ρ) ^ (m ρ)) := by
  intro k
  induction k with
  | zero =>
    intro f hf hfc hfin hcard
    refine ⟨∅, fun _ => 0, f, by simp, by simp, hf, ?_, by simp⟩
    intro z hz
    intro hz0
    have : z ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨hz, hz0⟩
    rw [Finset.card_eq_zero] at hcard
    rw [hcard] at this
    simp at this
  | succ k ih =>
    intro f hf hfc hfin hcard

    have hne : hfin.toFinset.Nonempty := by
      rw [← Finset.card_pos, hcard]
      omega
    obtain ⟨ρ, hρmem⟩ := hne
    rw [Set.Finite.mem_toFinset] at hρmem
    obtain ⟨hρball, hρ0⟩ := hρmem
    have hρball' : ρ ∈ ball c R₁ := closedBall_subset_ball hRR hρball
    have hcball : c ∈ ball c R₁ := mem_ball_self (lt_trans hR hRR)

    have hanal : AnalyticOnNhd ℂ f (ball c R₁) := hf.analyticOnNhd isOpen_ball
    have hnotloc : ¬ (∀ᶠ w in nhds ρ, f w = 0) := by
      intro hev
      have heq : Set.EqOn f 0 (ball c R₁) :=
        hanal.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball c R₁).isPreconnected hρball' hev
      exact hfc (heq hcball)
    have hordtop : analyticOrderAt f ρ ≠ ⊤ := by
      intro htop
      exact hnotloc (analyticOrderAt_eq_top.mp htop)
    set n : ℕ := analyticOrderNatAt f ρ with hn
    have hncast : (n : ℕ∞) = analyticOrderAt f ρ := Nat.cast_analyticOrderNatAt hordtop
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h
      · exfalso
        have hoz : analyticOrderAt f ρ = ((0 : ℕ) : ℕ∞) := by
          rw [← hncast, h0]
        rw [Nat.cast_zero, analyticOrderAt_eq_zero] at hoz
        rcases hoz with h | h
        · exact h (hanal ρ hρball')
        · exact h hρ0
      · exact h

    obtain ⟨g₁, hg₁diff, hg₁ρ, hg₁fac⟩ :=
      peel_zero f (ball c R₁) isOpen_ball hf ρ hρball' n hncast.symm

    have hg₁c : g₁ c ≠ 0 := by
      intro h0
      apply hfc
      rw [hg₁fac c hcball, h0, mul_zero]
    have hZeq : {z | z ∈ closedBall c R ∧ g₁ z = 0}
        = {z | z ∈ closedBall c R ∧ f z = 0} \ {ρ} := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hwball, hw0⟩
        refine ⟨⟨hwball, ?_⟩, ?_⟩
        · rw [hg₁fac w (closedBall_subset_ball hRR hwball), hw0, mul_zero]
        · intro hwρ
          rw [hwρ] at hw0
          exact hg₁ρ hw0
      · rintro ⟨⟨hwball, hw0⟩, hwρ⟩
        refine ⟨hwball, ?_⟩
        have := hg₁fac w (closedBall_subset_ball hRR hwball)
        rw [this] at hw0
        rcases mul_eq_zero.mp hw0 with h | h
        · exact absurd h (pow_ne_zero _ (sub_ne_zero_of_ne hwρ))
        · exact h
    have hfin₁ : {z | z ∈ closedBall c R ∧ g₁ z = 0}.Finite := by
      rw [hZeq]
      exact hfin.diff
    have hcard₁ : hfin₁.toFinset.card = k := by
      have htf : hfin₁.toFinset = hfin.toFinset.erase ρ := by
        ext w
        simp only [Set.Finite.mem_toFinset, Finset.mem_erase]
        rw [hZeq]
        simp only [Set.mem_diff, Set.mem_singleton_iff, Set.mem_setOf_eq]
        tauto
      rw [htf, Finset.card_erase_of_mem (by
        rw [Set.Finite.mem_toFinset]
        exact ⟨hρball, hρ0⟩), hcard]
      omega

    obtain ⟨S₁, m₁, g, hS₁, hm₁, hgdiff, hgne, hgfac⟩ := ih g₁ hg₁diff hg₁c hfin₁ hcard₁

    have hρS₁ : ρ ∉ S₁ := by
      intro hmem
      have := (hS₁ ρ hmem).2
      exact hg₁ρ this
    refine ⟨insert ρ S₁, fun x => if x = ρ then n else m₁ x, g, ?_, ?_, hgdiff, hgne, ?_⟩
    · intro σ hσ
      rcases Finset.mem_insert.mp hσ with rfl | hσ₁
      · exact ⟨hρball, hρ0⟩
      · obtain ⟨hσball, hσ0⟩ := hS₁ σ hσ₁
        refine ⟨hσball, ?_⟩
        rw [hg₁fac σ (closedBall_subset_ball hRR hσball), hσ0, mul_zero]
    · intro σ hσ
      rcases Finset.mem_insert.mp hσ with rfl | hσ₁
      · dsimp only
        rw [if_pos rfl, hn]
      · have hσρ : σ ≠ ρ := by
          intro h
          rw [h] at hσ₁
          exact hρS₁ hσ₁
        dsimp only
        rw [if_neg hσρ, hm₁ σ hσ₁]
        have hσball' : σ ∈ ball c R₁ :=
          closedBall_subset_ball hRR (hS₁ σ hσ₁).1
        have hord : analyticOrderAt f σ = analyticOrderAt g₁ σ := by
          apply analyticOrderAt_peel f g₁ ρ σ n hσρ
            ((hg₁diff.analyticOnNhd isOpen_ball) σ hσball')
          filter_upwards [isOpen_ball.mem_nhds hσball'] with w hw
          exact hg₁fac w hw
        rw [analyticOrderNatAt, analyticOrderNatAt, hord]
    · intro z hz
      rw [hg₁fac z hz, hgfac z hz, Finset.prod_insert hρS₁]
      dsimp only
      rw [if_pos rfl]
      have hcongr : ∏ σ ∈ S₁, (z - σ) ^ (if σ = ρ then n else m₁ σ)
          = ∏ σ ∈ S₁, (z - σ) ^ (m₁ σ) := by
        apply Finset.prod_congr rfl
        intro σ hσ
        rw [if_neg (by
          intro h
          rw [h] at hσ
          exact hρS₁ hσ)]
      rw [hcongr]
      ring
set_option maxHeartbeats 1000000 in
open Metric MeromorphicOn in
lemma sum_m_le_jensen (f : ℂ → ℂ) (c : ℂ) (r R M : ℝ) (hr : 0 < r) (hrR : r < R)
    (hM : 1 ≤ M) (h₁f : AnalyticOnNhd ℂ f (closedBall c R)) (h₂f : f c ≠ 0)
    (fbound : ∀ z ∈ sphere c R, ‖f z‖ ≤ M)
    (S : Finset ℂ) (m : ℂ → ℕ)
    (hS : ∀ ρ ∈ S, ρ ∈ closedBall c r ∧ f ρ = 0)
    (hm : ∀ ρ ∈ S, m ρ = analyticOrderNatAt f ρ) :
    (∑ ρ ∈ S, (m ρ : ℝ)) ≤ Real.log (M / ‖f c‖) / Real.log (R / r) := by
  have hrabs : |r| = r := abs_of_pos hr
  have hRabs : |R| = R := abs_of_pos (lt_trans hr hrR)
  have h₁f' : AnalyticOnNhd ℂ f (closedBall c |R|) := by rwa [hRabs]
  have fbound' : ∀ z ∈ sphere c |R|, ‖f z‖ ≤ M := by rwa [hRabs]
  have hjensen := AnalyticOnNhd.sum_divisor_le (c := c) (r := r) (R := R) (M := M)
    (by rwa [hrabs]) (by rwa [hrabs, hRabs]) hM h₁f' h₂f fbound'

  have hordtop : ∀ z ∈ closedBall c R, analyticOrderAt f z ≠ ⊤ := by
    intro z hz htop
    rw [analyticOrderAt_eq_top] at htop
    have heq : Set.EqOn f 0 (closedBall c R) :=
      h₁f.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_closedBall c R).isPreconnected hz htop
    exact h₂f (heq (mem_closedBall_self (by linarith)))

  have hdiv : ∀ ρ ∈ S, MeromorphicOn.divisor f (closedBall c |r|) ρ = (m ρ : ℤ) := by
    intro ρ hρ
    obtain ⟨hρball, hρ0⟩ := hS ρ hρ
    have hρball' : ρ ∈ closedBall c |r| := by rwa [hrabs]
    have h₁f'' : AnalyticOnNhd ℂ f (closedBall c |r|) := by
      apply h₁f.mono
      rw [hrabs]
      gcongr
    rw [h₁f''.divisor_apply hρball']
    have hne : analyticOrderAt f ρ ≠ ⊤ :=
      hordtop ρ (by rw [hrabs] at hρball'; exact closedBall_subset_closedBall hrR.le hρball')
    rw [hm ρ hρ, analyticOrderNatAt]
    lift analyticOrderAt f ρ to ℕ using hne with n hn
    simp

  set D := MeromorphicOn.divisor f (closedBall c |r|) with hD
  have hfin : (Function.support (D : ℂ → ℤ)).Finite := by
    have := D.finiteSupport (isCompact_closedBall c |r|)
    exact this
  have hnonneg : ∀ u, 0 ≤ D u := by
    intro u
    by_cases hu : u ∈ closedBall c |r|
    · have h₁f'' : AnalyticOnNhd ℂ f (closedBall c |r|) := by
        apply h₁f.mono
        rw [hrabs]
        gcongr
      rw [h₁f''.divisor_apply hu]
      cases hord : analyticOrderAt f u with
      | top => simp
      | coe n => simp
    · rcases eq_or_ne (D u) 0 with h | h
      · rw [h]
      · exact absurd (D.supportWithinDomain (Function.mem_support.mpr h)) hu
  have hSsub : S ⊆ hfin.toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    rw [hdiv ρ hρ]
    obtain ⟨hρball, hρ0⟩ := hS ρ hρ

    have hord1 : analyticOrderAt f ρ ≠ 0 := by
      intro h0
      rw [analyticOrderAt_eq_zero] at h0
      rcases h0 with h | h
      · exact h (h₁f ρ (closedBall_subset_closedBall hrR.le hρball))
      · exact h hρ0
    have hne : analyticOrderAt f ρ ≠ ⊤ :=
      hordtop ρ (closedBall_subset_closedBall hrR.le hρball)
    rw [hm ρ hρ, analyticOrderNatAt]
    intro hc
    apply hord1
    have : (analyticOrderAt f ρ).toNat = 0 := by exact_mod_cast hc
    rw [← ENat.coe_toNat hne, this]
    rfl
  have hsum_le : (∑ ρ ∈ S, (m ρ : ℤ)) ≤ ∑ᶠ u, D u := by
    rw [finsum_eq_sum (D : ℂ → ℤ) hfin]
    calc ∑ ρ ∈ S, (m ρ : ℤ) = ∑ ρ ∈ S, D ρ := by
          apply Finset.sum_congr rfl
          intro ρ hρ
          rw [hdiv ρ hρ]
      _ ≤ ∑ u ∈ hfin.toFinset, D u :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun u _ _ => hnonneg u)
  calc (∑ ρ ∈ S, (m ρ : ℝ)) = ((∑ ρ ∈ S, (m ρ : ℤ) : ℤ) : ℝ) := by push_cast; rfl
    _ ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by exact_mod_cast hsum_le
    _ ≤ Real.log (M / ‖f c‖) / Real.log (R / r) := by exact_mod_cast hjensen
set_option maxHeartbeats 1000000 in
open Metric in
lemma peeled_g_bounds (f g : ℂ → ℂ) (c : ℂ) (R₁ r R₂ Mb ml : ℝ) (S : Finset ℂ)
    (m : ℂ → ℕ) (hr : 0 < r) (hrR₂ : r < R₂) (hR₂R₁ : R₂ < R₁)
    (hfb : ∀ z ∈ ball c R₁, ‖f z‖ ≤ Mb) (hml : 0 < ml) (hmlc : ml ≤ ‖f c‖)
    (hS : ∀ ρ ∈ S, ρ ∈ closedBall c r ∧ f ρ = 0)
    (hgdiff : DifferentiableOn ℂ g (ball c R₁))
    (hfac : ∀ z ∈ ball c R₁, f z = g z * ∏ ρ ∈ S, (z - ρ) ^ (m ρ)) :
    ml / r ^ (∑ ρ ∈ S, m ρ) ≤ ‖g c‖ ∧
    ∀ z ∈ closedBall c R₂, ‖g z‖ ≤ Mb / (R₂ - r) ^ (∑ ρ ∈ S, m ρ) := by
  set K : ℕ := ∑ ρ ∈ S, m ρ with hK
  have hcball : c ∈ ball c R₁ := mem_ball_self (by linarith)
  have hMb0 : 0 ≤ Mb := le_trans (norm_nonneg _) (hfb c hcball)
  have hfc0 : f c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hmlc
    linarith
  have hnorm_eq : ∀ w ∈ ball c R₁, ‖f w‖ = ‖g w‖ * ∏ ρ ∈ S, ‖w - ρ‖ ^ (m ρ) := by
    intro w hw
    rw [hfac w hw, norm_mul, norm_prod]
    congr 1
    exact Finset.prod_congr rfl (fun ρ _ => norm_pow _ _)
  constructor
  ·
    have hcρ : ∀ ρ ∈ S, c ≠ ρ := by
      intro ρ hρ hc
      exact hfc0 (hc ▸ (hS ρ hρ).2)
    have hprod_pos : (0:ℝ) < ∏ ρ ∈ S, ‖c - ρ‖ ^ (m ρ) :=
      Finset.prod_pos (fun ρ hρ =>
        pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_ne (hcρ ρ hρ))) _)
    have hprod_le : ∏ ρ ∈ S, ‖c - ρ‖ ^ (m ρ) ≤ r ^ K := by
      rw [hK, ← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_le_prod
      · intro ρ _
        positivity
      · intro ρ hρ
        apply pow_le_pow_left₀ (norm_nonneg _)
        have := (hS ρ hρ).1
        rwa [mem_closedBall, dist_comm, dist_eq_norm] at this
    have hgc_eq : ‖g c‖ = ‖f c‖ / ∏ ρ ∈ S, ‖c - ρ‖ ^ (m ρ) := by
      rw [hnorm_eq c hcball]
      field_simp
    rw [hgc_eq]
    calc ml / r ^ K ≤ ‖f c‖ / r ^ K := by gcongr
      _ ≤ ‖f c‖ / ∏ ρ ∈ S, ‖c - ρ‖ ^ (m ρ) := by
          gcongr
  ·
    have hRr : (0:ℝ) < R₂ - r := by linarith
    have hRrK : (0:ℝ) < (R₂ - r) ^ K := by positivity
    have hbdry : ∀ w ∈ sphere c R₂, ‖g w‖ ≤ Mb / (R₂ - r) ^ K := by
      intro w hw
      rw [mem_sphere_iff_norm] at hw
      have hwball : w ∈ ball c R₁ := by
        rw [mem_ball, dist_eq_norm, hw]
        linarith
      have hprod_ge : (R₂ - r) ^ K ≤ ∏ ρ ∈ S, ‖w - ρ‖ ^ (m ρ) := by
        rw [hK, ← Finset.prod_pow_eq_pow_sum]
        apply Finset.prod_le_prod
        · intro ρ _
          exact pow_nonneg hRr.le _
        · intro ρ hρ
          apply pow_le_pow_left₀ hRr.le
          have hρr := (hS ρ hρ).1
          rw [mem_closedBall, dist_comm, dist_eq_norm] at hρr
          calc R₂ - r ≤ ‖w - c‖ - ‖c - ρ‖ := by
                rw [hw]
                linarith
            _ ≤ ‖w - ρ‖ := by
                have h1 := norm_add_le (w - ρ) (ρ - c)
                have h2 : (w - ρ) + (ρ - c) = w - c := by ring
                rw [h2] at h1
                have h3 : ‖ρ - c‖ = ‖c - ρ‖ := by rw [norm_sub_rev]
                linarith
      have h1 : ‖g w‖ * (R₂ - r) ^ K ≤ Mb := by
        calc ‖g w‖ * (R₂ - r) ^ K ≤ ‖g w‖ * ∏ ρ ∈ S, ‖w - ρ‖ ^ (m ρ) := by
              gcongr
          _ = ‖f w‖ := (hnorm_eq w hwball).symm
          _ ≤ Mb := hfb w hwball
      exact (le_div_iff₀ hRrK).mpr h1
    intro z hz
    have hR₂0 : R₂ ≠ 0 := by linarith
    have hdccl : DiffContOnCl ℂ g (ball c R₂) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball c hR₂0]
      exact hgdiff.mono (closedBall_subset_ball hR₂R₁)
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdccl
    · intro w hw
      rw [frontier_ball c hR₂0] at hw
      exact hbdry w hw
    · rw [closure_ball c hR₂0]
      exact hz
set_option maxHeartbeats 1000000 in
open Metric in
theorem landau_log_deriv (f : ℂ → ℂ) (c : ℂ) (R₁ R Mb ml : ℝ) (hR : 0 < R)
    (hRR : 2 * R < R₁) (hf : DifferentiableOn ℂ f (ball c R₁))
    (hfb : ∀ z ∈ ball c R₁, ‖f z‖ ≤ Mb) (hml : 0 < ml) (hmlc : ml ≤ ‖f c‖) :
    ∃ (S : Finset ℂ) (m : ℂ → ℕ),
      (∀ ρ ∈ S, ρ ∈ closedBall c R ∧ f ρ = 0) ∧
      (∀ ρ ∈ S, m ρ = analyticOrderNatAt f ρ) ∧
      (∀ ρ ∈ closedBall c R, f ρ = 0 → ρ ∈ S) ∧
      ∀ z ∈ ball c (R / 4), (∀ ρ ∈ S, z ≠ ρ) →
        ‖logDeriv f z - ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)‖
          ≤ 8 * (Real.log (Mb / ml) + 1) / R := by
  have hRR₁ : R < R₁ := by linarith
  have hfc0 : f c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hmlc
    linarith
  have hfin := zeros_finite_of_ne_center f c R₁ R hR hRR₁ hf hfc0
  obtain ⟨S, m, g, hSz, hm, hgdiff, hgne, hfac⟩ :=
    exists_zero_factorization' c R₁ R hR hRR₁ hfin.toFinset.card f hf hfc0 hfin rfl
  obtain ⟨hanchor, hsup⟩ :=
    peeled_g_bounds f g c R₁ R (2 * R) Mb ml S m hR (by linarith) hRR
      hfb hml hmlc hSz hgdiff hfac
  set K : ℕ := ∑ ρ ∈ S, m ρ with hK
  have hRK : (0:ℝ) < R ^ K := by positivity
  have h2RR : 2 * R - R = R := by ring
  rw [h2RR] at hsup
  have hcomplete : ∀ ρ₀ ∈ closedBall c R, f ρ₀ = 0 → ρ₀ ∈ S := by
    intro ρ₀ hρ₀ hf0
    by_contra hρS
    have hfaceq := hfac ρ₀ ((closedBall_subset_ball hRR₁) hρ₀)
    rw [hf0] at hfaceq
    have hg0 : g ρ₀ ≠ 0 := hgne ρ₀ hρ₀
    have hprod : ∏ ρ ∈ S, (ρ₀ - ρ) ^ (m ρ) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro ρ hρ
      exact pow_ne_zero _ (sub_ne_zero_of_ne (fun hEq => hρS (hEq ▸ hρ)))
    exact (mul_ne_zero hg0 hprod) hfaceq.symm
  refine ⟨S, m, hSz, hm, hcomplete, ?_⟩
  intro z hz hzS
  have hbound := landau_of_factorization f g c R (Mb / R ^ K) (ml / R ^ K) S m hR
    (fun w hw => hfac w (ball_subset_ball hRR₁.le hw))
    (hgdiff.mono (ball_subset_ball hRR₁.le))
    (fun w hw => hgne w (ball_subset_closedBall hw))
    (fun w hw => hsup w (closedBall_subset_closedBall (by linarith)
      (ball_subset_closedBall hw)))
    (by positivity) hanchor z hz hzS
  have hratio : Mb / R ^ K / (ml / R ^ K) = Mb / ml := by
    field_simp
  rwa [hratio] at hbound
set_option maxHeartbeats 1000000 in
open scoped ArithmeticFunction ArithmeticFunction.Moebius in
lemma LFunction_anchor_euler (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ)
    (hs : 1 < s.re) :
    (∑' n : ℕ, 1 / (n : ℝ) ^ s.re)⁻¹ ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  set S : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ s.re with hSdef
  have hmaj : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) :=
    Real.summable_one_div_nat_rpow.mpr hs
  have hS1 : (1:ℝ) ≤ S := by
    have h1 : 1 / ((1:ℕ) : ℝ) ^ s.re = 1 := by norm_num
    calc (1:ℝ) = 1 / ((1:ℕ) : ℝ) ^ s.re := h1.symm
      _ ≤ S := hmaj.le_tsum 1 (fun i _ => by positivity)
  have hS0 : (0:ℝ) < S := by linarith
  have hμsum : LSeriesSummable ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s :=
    DirichletCharacter.LSeriesSummable_mul χ
      (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)

  have hMle : ‖LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s‖ ≤ S := by
    calc ‖LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s‖ ≤ ∑' n, ‖LSeries.term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s n‖ :=
          norm_tsum_le_tsum_norm hμsum.norm
      _ ≤ S := by
          apply hμsum.norm.tsum_mono hmaj
          intro n
          dsimp only
          rcases Nat.eq_zero_or_pos n with rfl | hn0
          · simp [LSeries.term_zero]
            positivity
          · rw [LSeries.term_of_ne_zero hn0.ne']
            rw [norm_div, Complex.norm_natCast_cpow_of_pos hn0]
            apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos
              (show (0:ℝ) < (n:ℝ) by exact_mod_cast hn0) s.re).le
            show ‖χ ((n : ZMod N)) * ((μ n : ℤ) : ℂ)‖ ≤ 1
            rw [norm_mul]
            calc ‖χ ((n : ZMod N))‖ * ‖((μ n : ℤ) : ℂ)‖
                ≤ 1 * 1 := by
                  apply mul_le_mul (χ.norm_le_one _) _ (norm_nonneg _) zero_le_one
                  rw [Complex.norm_intCast]
                  exact_mod_cast ArithmeticFunction.abs_moebius_le_one
              _ = 1 := one_mul 1

  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have h1 : (1:ℝ) ≤ ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) s‖ * S := by
    calc (1:ℝ) = ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) s * LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s‖ := by rw [hmul, norm_one]
      _ = ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) s‖ * ‖LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s‖ := norm_mul _ _
      _ ≤ ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) s‖ * S := by
          apply mul_le_mul_of_nonneg_left hMle (norm_nonneg _)
  rw [inv_eq_one_div, div_le_iff₀ hS0]
  linarith
set_option maxHeartbeats 1000000 in
lemma tsum_one_div_nat_rpow_le (σ : ℝ) (hσ : 1 < σ) :
    ∑' n : ℕ, 1 / (n : ℝ) ^ σ ≤ σ / (σ - 1) := by
  have hσ0 : (0:ℝ) < σ := by linarith
  have hσ1 : σ - 1 ≠ 0 := by linarith
  have hσ1' : (0:ℝ) < σ - 1 := by linarith
  have hmaj : Summable (fun n : ℕ => 1 / (n : ℝ) ^ σ) :=
    Real.summable_one_div_nat_rpow.mpr hσ
  apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
  intro N
  rcases Nat.lt_or_ge N 2 with hN | hN
  ·
    interval_cases N
    · simp
      positivity
    · rw [Finset.sum_range_one, Nat.cast_zero, Real.zero_rpow (by linarith), div_zero]
      positivity
  ·
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 2) hN]
    have hhead : ∑ i ∈ Finset.Ico (0:ℕ) 2, 1 / (i : ℝ) ^ σ = 1 := by
      rw [Nat.Ico_zero_eq_range]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      rw [Nat.cast_zero, Real.zero_rpow (by linarith), div_zero, zero_add]
      norm_num
    have htail : ∑ i ∈ Finset.Ico 2 N, 1 / (i : ℝ) ^ σ ≤ 1 / (σ - 1) := by
      have hshift : ∑ i ∈ Finset.Ico 2 N, 1 / (i : ℝ) ^ σ
          = ∑ i ∈ Finset.Ico 1 (N - 1), (fun x : ℝ => x ^ (-σ)) ((i + 1 : ℕ) : ℝ) := by
        rw [show (2:ℕ) = 1 + 1 by rfl, show N = (N - 1) + 1 by omega]
        rw [← Finset.sum_Ico_add]
        apply Finset.sum_congr rfl
        intro i hi
        simp only
        rw [Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div]
        congr 2
        push_cast
        ring
      rw [hshift]
      have hab : (1:ℕ) ≤ N - 1 := by omega
      have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Icc ((1:ℕ):ℝ) ((N-1:ℕ):ℝ)) := by
        intro x hx y hy hxy
        simp only
        have hx0 : (0:ℝ) < x := lt_of_lt_of_le one_pos (by exact_mod_cast hx.1)
        have hy0 : (0:ℝ) < y := lt_of_lt_of_le hx0 hxy
        rw [Real.rpow_neg hx0.le, Real.rpow_neg hy0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx0 σ)
          (Real.rpow_le_rpow hx0.le hxy hσ0.le)
      have hint := AntitoneOn.sum_le_integral_Ico hab hanti
      apply le_trans hint
      have hN1 : ((1:ℕ):ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hab
      have h0mem : (0:ℝ) ∉ Set.uIcc ((1:ℕ):ℝ) ((N-1:ℕ):ℝ) := by
        rw [Set.uIcc_of_le hN1]
        rintro ⟨h0, -⟩
        norm_num at h0
      rw [integral_rpow (Or.inr ⟨by linarith, h0mem⟩)]
      rw [Nat.cast_one, Real.one_rpow]
      have hpow0 : (0:ℝ) ≤ ((N - 1 : ℕ) : ℝ) ^ (-σ + 1) :=
        Real.rpow_nonneg (by linarith) _
      have heq : (((N - 1 : ℕ) : ℝ) ^ (-σ + 1) - 1) / (-σ + 1)
          = (1 - ((N - 1 : ℕ) : ℝ) ^ (-σ + 1)) / (σ - 1) := by
        rw [show (-σ + 1) = -(σ - 1) by ring, div_neg, ← neg_div]
        congr 1
        ring
      rw [heq]
      gcongr
      linarith
    calc ∑ i ∈ Finset.Ico (0:ℕ) 2, 1 / (i : ℝ) ^ σ + ∑ i ∈ Finset.Ico (2:ℕ) N, 1 / (i : ℝ) ^ σ
        ≤ 1 + 1 / (σ - 1) := by
          rw [hhead]
          linarith [htail]
      _ = σ / (σ - 1) := by
          field_simp
          ring
set_option maxHeartbeats 1000000 in
lemma LFunction_anchor_quantitative (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (s : ℂ) (hs : 1 < s.re) :
    (s.re - 1) / s.re ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hσ1' : (0:ℝ) < s.re - 1 := by linarith
  have hσ0 : (0:ℝ) < s.re := by linarith
  have hmaj : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) :=
    Real.summable_one_div_nat_rpow.mpr hs
  have hS1 : (1:ℝ) ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := by
    have h1 : 1 / ((1:ℕ) : ℝ) ^ s.re = 1 := by norm_num
    calc (1:ℝ) = 1 / ((1:ℕ) : ℝ) ^ s.re := h1.symm
      _ ≤ _ := hmaj.le_tsum 1 (fun i _ => by positivity)
  have hS0 : (0:ℝ) < ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := by linarith
  calc (s.re - 1) / s.re = (s.re / (s.re - 1))⁻¹ := by
        rw [inv_div]
    _ ≤ (∑' n : ℕ, 1 / (n : ℝ) ^ s.re)⁻¹ :=
        inv_anti₀ hS0 (tsum_one_div_nat_rpow_le s.re hs)
    _ ≤ ‖DirichletCharacter.LFunction χ s‖ := LFunction_anchor_euler N χ s hs
set_option maxHeartbeats 1000000 in
open Metric in
theorem landau_LFunction (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (σ₀ t : ℝ) (hσ₀ : 1 < σ₀) (hσ₀2 : σ₀ ≤ 2) :
    ∃ (S : Finset ℂ) (m : ℂ → ℕ),
      (∀ ρ ∈ S, ρ ∈ closedBall ((σ₀ : ℂ) + t * Complex.I) (1/5) ∧
        DirichletCharacter.LFunction χ ρ = 0) ∧
      (∀ ρ ∈ S, m ρ = analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) ∧
      (∀ ρ ∈ closedBall ((σ₀ : ℂ) + t * Complex.I) (1/5),
        DirichletCharacter.LFunction χ ρ = 0 → ρ ∈ S) ∧
      (∀ ρ ∈ S, 1 ≤ m ρ) ∧
      ∀ z ∈ ball ((σ₀ : ℂ) + t * Complex.I) (1/20), (∀ ρ ∈ S, z ≠ ρ) →
        ‖logDeriv (DirichletCharacter.LFunction χ) z - ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)‖
          ≤ 40 * (Real.log ((N : ℝ) * (2 * |t| + 7) * σ₀ / (σ₀ - 1)) + 1) := by
  set c : ℂ := (σ₀ : ℂ) + t * Complex.I with hc
  have hcre : c.re = σ₀ := by
    rw [hc]
    simp
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  set Mb : ℝ := (N : ℝ) * (2 * |t| + 7) with hMb
  set ml : ℝ := (σ₀ - 1) / σ₀ with hml_def
  have hml : 0 < ml := div_pos (by linarith) (by linarith)
  have hmlc : ml ≤ ‖DirichletCharacter.LFunction χ c‖ := by
    have := LFunction_anchor_quantitative N χ c (by rw [hcre]; exact hσ₀)
    rwa [hcre] at this
  have hfb : ∀ z ∈ ball c (1/2), ‖DirichletCharacter.LFunction χ z‖ ≤ Mb := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hre : (1/2 : ℝ) ≤ z.re := by
      have h1 : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
      have h2 : |z.re - c.re| < 1/2 := by
        rw [← Complex.sub_re]
        exact lt_of_le_of_lt h1 hz
      have h3 := (abs_lt.mp h2).1
      rw [hcre] at h3
      linarith
    have hnorm : ‖z‖ ≤ |t| + 5/2 := by
      have hcnorm : ‖c‖ ≤ σ₀ + |t| := by
        calc ‖c‖ ≤ ‖(σ₀ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |σ₀| + |t| := by
              rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
              simp [Real.norm_eq_abs]
          _ = σ₀ + |t| := by rw [abs_of_pos (by linarith)]
      calc ‖z‖ = ‖c + (z - c)‖ := by ring_nf
        _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
        _ ≤ (σ₀ + |t|) + 1/2 := by
            apply add_le_add hcnorm hz.le
        _ ≤ |t| + 5/2 := by linarith
    have hw := LFunction_window_bound N χ hχ (1/2) (|t| + 5/2) (by norm_num)
      (by positivity) z hre hnorm
    calc ‖DirichletCharacter.LFunction χ z‖ ≤ (N : ℝ) * (2 + (|t| + 5/2) / (1/2)) := hw
      _ = Mb := by
          rw [hMb]
          ring
  obtain ⟨S, m, hSz, hm, hcomp, hbound⟩ := landau_log_deriv
    (DirichletCharacter.LFunction χ) c (1/2) (1/5) Mb ml (by norm_num) (by norm_num)
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn) hfb hml hmlc
  have hLne : DirichletCharacter.LFunction χ 2 ≠ 0 := by
    have h2 := LFunction_two_lower_uniform N χ hχ
    intro h0
    rw [h0, norm_zero] at h2
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hmpos : ∀ ρ ∈ S, 1 ≤ m ρ := by
    intro ρ hρ
    have hLρ : DirichletCharacter.LFunction χ ρ = 0 := (hSz ρ hρ).2
    have hAnal : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ :=
      (DirichletCharacter.differentiable_LFunction hχ).analyticAt ρ
    have hordtop : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ ⊤ := by
      intro htop
      have hev := analyticOrderAt_eq_top.mp htop
      have hanalU : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ :=
        fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
      have hzero := hanalU.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ ρ) hev
      exact hLne (hzero (Set.mem_univ 2))
    have hordzero : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ 0 := by
      intro h0
      rcases analyticOrderAt_eq_zero.mp h0 with h | h
      · exact h hAnal
      · exact h hLρ
    rw [hm ρ hρ, analyticOrderNatAt]
    apply Nat.one_le_iff_ne_zero.mpr
    intro h0
    rcases ENat.toNat_eq_zero.mp h0 with h | h
    · exact hordzero h
    · exact hordtop h
  refine ⟨S, m, hSz, hm, hcomp, hmpos, ?_⟩
  intro z hz hzS
  have hz' : z ∈ ball c ((1/5) / 4) := by
    rw [show ((1:ℝ)/5) / 4 = 1/20 by norm_num]
    exact hz
  have hb := hbound z hz' hzS
  have hconst : 8 * (Real.log (Mb / ml) + 1) / (1/5)
      = 40 * (Real.log (Mb / ml) + 1) := by ring
  have hratio : Mb / ml = (N : ℝ) * (2 * |t| + 7) * σ₀ / (σ₀ - 1) := by
    rw [hMb, hml_def]
    field_simp
  rw [hconst, hratio] at hb
  exact hb
section ConjSymmetry
open Finset Filter Metric Topology
end ConjSymmetry
section ZetaWindow
open Finset Filter Topology Metric
end ZetaWindow
section TrivCharHeight
open Metric
end TrivCharHeight
section Quad341
open Metric
end Quad341
open PowerSeries ArithmeticFunction Finset Filter
set_option maxHeartbeats 2000000 in
abbrev _root_.OMAStop1 : Prop :=
  ∀ (ε : ℝ) (hε0 : 0 < ε), ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ β γ : ℝ, DirichletCharacter.LFunction χ ((β:ℂ) + γ*Complex.I) = 0 →
      β ≤ 1 - c * ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*|γ|+7)) + 20)
section LandauCount
open Metric
set_option maxHeartbeats 2000000 in
theorem landau_LFunction_count (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (σ₀ t : ℝ) (hσ₀ : 1 < σ₀) (hσ₀2 : σ₀ ≤ 2) :
    ∃ (S : Finset ℂ) (m : ℂ → ℕ),
      (∀ ρ ∈ S, ρ ∈ closedBall ((σ₀ : ℂ) + t * Complex.I) (1/5) ∧
        DirichletCharacter.LFunction χ ρ = 0) ∧
      (∀ ρ ∈ S, m ρ = analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) ∧
      (∀ ρ ∈ closedBall ((σ₀ : ℂ) + t * Complex.I) (1/5),
        DirichletCharacter.LFunction χ ρ = 0 → ρ ∈ S) ∧
      (∀ ρ ∈ S, 1 ≤ m ρ) ∧
      ((∑ ρ ∈ S, (m ρ : ℝ)) ≤ 2 * Real.log ((N : ℝ) * (2 * |t| + 7) * σ₀ / (σ₀ - 1))) ∧
      ∀ z ∈ ball ((σ₀ : ℂ) + t * Complex.I) (1/20), (∀ ρ ∈ S, z ≠ ρ) →
        ‖logDeriv (DirichletCharacter.LFunction χ) z - ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)‖
          ≤ 40 * (Real.log ((N : ℝ) * (2 * |t| + 7) * σ₀ / (σ₀ - 1)) + 1) := by
  obtain ⟨S, m, hSz, hm, hcomp, hmpos, hbound⟩ := landau_LFunction N χ hχ σ₀ t hσ₀ hσ₀2
  refine ⟨S, m, hSz, hm, hcomp, hmpos, ?_, hbound⟩
  have hN1r : (1:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  set c : ℂ := (σ₀ : ℂ) + t * Complex.I with hc
  have hcre : c.re = σ₀ := by rw [hc]; simp
  have hcnorm : ‖c‖ ≤ σ₀ + |t| := by
    rw [hc]
    calc ‖(σ₀:ℂ) + t*Complex.I‖ ≤ ‖(σ₀:ℂ)‖ + ‖(t:ℂ)*Complex.I‖ := norm_add_le _ _
      _ = |σ₀| + |t| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
          simp [Real.norm_eq_abs]
      _ = σ₀ + |t| := by rw [abs_of_pos (by linarith)]

  have hanchor := LFunction_anchor_quantitative N χ c (by rw [hcre]; exact hσ₀)
  rw [hcre] at hanchor
  have hml0 : (0:ℝ) < (σ₀-1)/σ₀ := by
    apply div_pos <;> linarith
  have hfc0 : DirichletCharacter.LFunction χ c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hanchor
    linarith

  have hM1 : (1:ℝ) ≤ (N:ℝ) * (2*|t|+7) := by nlinarith [abs_nonneg t]
  have hfbound : ∀ z ∈ sphere c (2/5),
      ‖DirichletCharacter.LFunction χ z‖ ≤ (N:ℝ) * (2*|t|+7) := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    have hzre : (3:ℝ)/5 ≤ z.re := by
      have h1 : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm _
      rw [hz] at h1
      have h2 := (abs_le.mp h1).1
      rw [Complex.sub_re, hcre] at h2
      linarith
    have hznorm : ‖z‖ ≤ |t| + 12/5 := by
      calc ‖z‖ = ‖c + (z - c)‖ := by ring_nf
        _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
        _ = ‖c‖ + 2/5 := by rw [hz]
        _ ≤ (σ₀ + |t|) + 2/5 := by linarith [hcnorm]
        _ ≤ |t| + 12/5 := by linarith
    have h3 := LFunction_window_bound N χ hχ (3/5) (|t| + 12/5) (by norm_num)
      (by positivity) z hzre hznorm
    calc ‖DirichletCharacter.LFunction χ z‖ ≤ (N:ℝ) * (2 + (|t| + 12/5)/(3/5)) := h3
      _ ≤ (N:ℝ) * (2*|t|+7) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          have h6 : (|t| + 12/5)/((3:ℝ)/5) = (5/3)*|t| + 4 := by ring
          linarith [abs_nonneg t, h6.le, h6.ge]

  have hanal : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (closedBall c (2/5)) :=
    fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hjensen := sum_m_le_jensen (DirichletCharacter.LFunction χ) c (1/5) (2/5)
    ((N:ℝ) * (2*|t|+7)) (by norm_num) (by norm_num) hM1 hanal hfc0 hfbound S m hSz hm

  have hlog2 : Real.log ((2:ℝ)/5 / (1/5)) = Real.log 2 := by norm_num
  rw [hlog2] at hjensen
  have hl2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hfcpos : (0:ℝ) < ‖DirichletCharacter.LFunction χ c‖ := by
    have := norm_nonneg (DirichletCharacter.LFunction χ c)
    rcases lt_or_eq_of_le this with h | h
    · exact h
    · exact absurd (norm_eq_zero.mp h.symm) hfc0
  have hargpos : (0:ℝ) < (N:ℝ) * (2*|t|+7) * σ₀ / (σ₀-1) := by
    apply div_pos (by nlinarith [abs_nonneg t]) (by linarith)
  have hlogmono : Real.log ((N:ℝ) * (2*|t|+7) / ‖DirichletCharacter.LFunction χ c‖)
      ≤ Real.log ((N:ℝ) * (2*|t|+7) * σ₀ / (σ₀-1)) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hfcpos (by linarith : (0:ℝ) < σ₀-1)]
    have h4 : (σ₀-1)/σ₀ * σ₀ = σ₀ - 1 := by
      field_simp
    have h5 := mul_le_mul_of_nonneg_left hanchor
      (by nlinarith [abs_nonneg t] : (0:ℝ) ≤ (N:ℝ) * (2*|t|+7) * σ₀)
    nlinarith [h5, h4.le, h4.ge, hfcpos, hanchor, hml0]
  have hlogpos : (0:ℝ) ≤ Real.log ((N:ℝ) * (2*|t|+7) * σ₀ / (σ₀-1)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith : (0:ℝ) < σ₀-1)]
    nlinarith [abs_nonneg t]
  calc (∑ ρ ∈ S, (m ρ : ℝ))
      ≤ Real.log ((N:ℝ) * (2*|t|+7) / ‖DirichletCharacter.LFunction χ c‖) / Real.log 2 :=
        hjensen
    _ ≤ Real.log ((N:ℝ) * (2*|t|+7) * σ₀ / (σ₀-1)) / Real.log 2 := by
        rw [div_le_div_iff₀ (by linarith : (0:ℝ) < Real.log 2)
          (by linarith : (0:ℝ) < Real.log 2)]
        nlinarith [hlogmono, hl2]
    _ ≤ 2 * Real.log ((N:ℝ) * (2*|t|+7) * σ₀ / (σ₀-1)) := by
        rw [div_le_iff₀ (by linarith : (0:ℝ) < Real.log 2)]
        nlinarith [hlogpos, hl2]
end LandauCount
open DirichletCharacter Complex Metric
section CrossFileInputs
set_option maxHeartbeats 1000000 in
theorem contour_zero_distance (hOMAStop1 : _root_.OMAStop1) (ε : ℝ) (hε0 : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
    ∀ T : ℝ, 0 ≤ T → ∀ s : ℂ, |s.im| ≤ T →
    1 - c * ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20) / 2 ≤ s.re →
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → ‖s - ρ‖ ≤ 1 →
    c * ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20) / 2 ≤ ‖s - ρ‖ := by
  obtain ⟨c, hc0, hc⟩ := hOMAStop1 ε hε0
  refine ⟨c, hc0, ?_⟩
  intro N _ χ hχ1 T hT0 s hsim hsre ρ hρz hρnear
  have hN1r : (1:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hρform : ((ρ.re : ℝ) : ℂ) + (ρ.im : ℝ) * Complex.I = ρ := Complex.re_add_im ρ
  have hzero' : DirichletCharacter.LFunction χ (((ρ.re : ℝ) : ℂ)
      + (ρ.im : ℝ) * Complex.I) = 0 := by
    rw [hρform]
    exact hρz
  have h1 := hc N χ hχ1 ρ.re ρ.im hzero'
  have him : |ρ.im| ≤ T + 1 := by
    have h2 : |ρ.im - s.im| ≤ ‖ρ - s‖ := by
      have h3 : (ρ - s).im = ρ.im - s.im := by rw [Complex.sub_im]
      rw [← h3]
      exact Complex.abs_im_le_norm _
    have h4 : ‖ρ - s‖ = ‖s - ρ‖ := by
      rw [← norm_neg]
      congr 1
      ring
    have h5 := abs_sub_abs_le_abs_sub ρ.im s.im
    linarith [h2, h4.le, h4.ge, hsim, hρnear, h5]
  obtain ⟨LT, hLTdef⟩ : ∃ x : ℝ, x = Real.log ((N:ℝ)*(4*(T+1)+7)) + 20 := ⟨_, rfl⟩
  obtain ⟨Lρ, hLρdef⟩ : ∃ x : ℝ, x = Real.log ((N:ℝ)*(4*|ρ.im|+7)) + 20 := ⟨_, rfl⟩
  rw [← hLTdef] at hsre ⊢
  rw [← hLρdef] at h1
  have hg0' : (0:ℝ) ≤ |ρ.im| := abs_nonneg _
  have hLρ20 : 20 ≤ Lρ := by
    rw [hLρdef]
    have : (0:ℝ) ≤ Real.log ((N:ℝ)*(4*|ρ.im|+7)) :=
      Real.log_nonneg (by nlinarith)
    linarith
  have hLT20 : 20 ≤ LT := by
    rw [hLTdef]
    have : (0:ℝ) ≤ Real.log ((N:ℝ)*(4*(T+1)+7)) :=
      Real.log_nonneg (by nlinarith)
    linarith
  have hLmono : Lρ ≤ LT := by
    rw [hLρdef, hLTdef]
    have h6 : (N:ℝ)*(4*|ρ.im|+7) ≤ (N:ℝ)*(4*(T+1)+7) := by nlinarith [him, hN1r]
    have h7 := Real.log_le_log (by nlinarith : (0:ℝ) < (N:ℝ)*(4*|ρ.im|+7)) h6
    linarith
  have hNe0 : (0:ℝ) < ((N:ℝ))^(-ε) := Real.rpow_pos_of_pos (by linarith) _
  have hgap : c * ((N:ℝ))^(-ε) / LT ≤ c * ((N:ℝ))^(-ε) / Lρ := by
    apply div_le_div_of_nonneg_left (by positivity) (by linarith) hLmono
  have hre : s.re - ρ.re ≤ ‖s - ρ‖ := by
    have h8 : (s - ρ).re = s.re - ρ.re := by rw [Complex.sub_re]
    calc s.re - ρ.re = (s - ρ).re := h8.symm
      _ ≤ |(s - ρ).re| := le_abs_self _
      _ ≤ ‖s - ρ‖ := Complex.abs_re_le_norm _
  linarith [h1, hgap, hre, hsre]
set_option maxHeartbeats 2000000 in
theorem contour_logDeriv_bound (hOMAStop1 : _root_.OMAStop1) (ε : ℝ) (hε0 : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 1 ≤ C ∧
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
    ∀ T : ℝ, 0 ≤ T → ∀ s : ℂ, |s.im| ≤ T →
    1 - c * ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20) / 2 ≤ s.re →
    s.re ≤ 1 + c * ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20) →
    ‖logDeriv (DirichletCharacter.LFunction χ) s‖
      ≤ C * ((N:ℝ))^ε * (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20)^2 := by
  obtain ⟨c₀, hc₀0, hc₀⟩ := (contour_zero_distance (hOMAStop1 := hOMAStop1)) ε hε0
  obtain ⟨c, hcdef⟩ : ∃ x : ℝ, x = min c₀ (1/2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hcdef]
    exact lt_min hc₀0 (by norm_num)
  have hc12 : c ≤ 1/2 := by rw [hcdef]; exact min_le_right _ _
  have hcc₀ : c ≤ c₀ := by rw [hcdef]; exact min_le_left _ _
  have hlogc0 : 0 ≤ Real.log (1/c) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hc0]
    linarith
  obtain ⟨Kc, hKcdef⟩ : ∃ x : ℝ, x = 3 + ε + Real.log (1/c) := ⟨_, rfl⟩
  have hKc3 : 3 ≤ Kc := by rw [hKcdef]; linarith
  obtain ⟨C, hCdef⟩ : ∃ x : ℝ, x = 4*Kc/c + 80*Kc := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by
    rw [hCdef]
    have h1 : (0:ℝ) ≤ 4*Kc/c := by positivity
    linarith [hKc3]
  refine ⟨c, C, hc0, hc12, hC1, ?_⟩
  intro N _ χ hχ1 T hT0 s hsim hsre1 hsre2
  have hN1r : (1:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hNe0 : (0:ℝ) < ((N:ℝ))^(-ε) := Real.rpow_pos_of_pos (by linarith) _
  have hNe1 : ((N:ℝ))^(-ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1r (by linarith)
  have hNp1 : (1:ℝ) ≤ ((N:ℝ))^ε :=
    Real.one_le_rpow hN1r (by linarith)
  have hNcancel : ((N:ℝ))^(-ε) * ((N:ℝ))^ε = 1 := by
    rw [← Real.rpow_add (by linarith : (0:ℝ) < (N:ℝ))]
    simp
  obtain ⟨LT, hLTdef⟩ : ∃ x : ℝ, x = Real.log ((N:ℝ)*(4*(T+1)+7)) + 20 := ⟨_, rfl⟩
  rw [← hLTdef] at hsre1 hsre2 ⊢
  have hargT1 : (1:ℝ) ≤ (N:ℝ)*(4*(T+1)+7) := by nlinarith
  have hLT20 : 20 ≤ LT := by
    rw [hLTdef]
    have := Real.log_nonneg hargT1
    linarith
  obtain ⟨g, hgdef⟩ : ∃ x : ℝ, x = c * ((N:ℝ))^(-ε) / LT := ⟨_, rfl⟩
  rw [← hgdef] at hsre1 hsre2
  have hg0 : 0 < g := by
    rw [hgdef]
    positivity
  have hg40 : g ≤ 1/40 := by
    rw [hgdef, div_le_iff₀ (by linarith : (0:ℝ) < LT)]
    nlinarith [hNe1, hNe0.le, hc12, hLT20, hc0]

  obtain ⟨S, m, hSz, hm, hcomp, hmpos, hcount, hbound⟩ :=
    landau_LFunction_count N χ hχ1 (1+g) s.im (by linarith) (by linarith)
  have hs1g : (1 + g) - 1 = g := by ring
  rw [hs1g] at hcount hbound

  have hsc : ‖s - (((1+g : ℝ) : ℂ) + s.im * Complex.I)‖ = |s.re - (1+g)| := by
    have h1 : s - (((1+g : ℝ) : ℂ) + s.im * Complex.I)
        = ((s.re - (1+g) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
      · simp [Complex.sub_im, Complex.add_im, Complex.mul_im]
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
  have hsc20 : ‖s - (((1+g : ℝ) : ℂ) + s.im * Complex.I)‖ ≤ 3/80 := by
    rw [hsc, abs_le]
    constructor <;> nlinarith [hsre1, hsre2, hg0, hg40]
  have hsball : s ∈ ball (((1+g : ℝ) : ℂ) + s.im * Complex.I) (1/20) := by
    rw [mem_ball, dist_eq_norm]
    calc ‖s - (((1+g : ℝ) : ℂ) + s.im * Complex.I)‖ ≤ 3/80 := hsc20
      _ < 1/20 := by norm_num

  have hsre1' : 1 - c₀ * ((N:ℝ))^(-ε)
      / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20) / 2 ≤ s.re := by
    rw [← hLTdef]
    have h3 : c * ((N:ℝ))^(-ε) / LT ≤ c₀ * ((N:ℝ))^(-ε) / LT := by
      rw [div_le_div_iff₀ (by linarith : (0:ℝ) < LT) (by linarith : (0:ℝ) < LT)]
      have h4 := mul_le_mul_of_nonneg_right hcc₀ hNe0.le
      nlinarith [h4, hLT20]
    linarith [hsre1, h3, hgdef.le, hgdef.ge]
  have hdist : ∀ ρ ∈ S, g/2 ≤ ‖s - ρ‖ := by
    intro ρ hρ
    obtain ⟨hρball, hρzero⟩ := hSz ρ hρ
    rw [mem_closedBall, dist_eq_norm] at hρball
    have h1 : ‖s - ρ‖ ≤ 1 := by
      have h1b : ‖(((1+g : ℝ) : ℂ) + s.im * Complex.I) - ρ‖ ≤ 1/5 := by
        rw [norm_sub_rev]
        exact hρball
      calc ‖s - ρ‖ = ‖(s - (((1+g : ℝ) : ℂ) + s.im * Complex.I))
            + ((((1+g : ℝ) : ℂ) + s.im * Complex.I) - ρ)‖ := by ring_nf
        _ ≤ ‖s - (((1+g : ℝ) : ℂ) + s.im * Complex.I)‖
            + ‖(((1+g : ℝ) : ℂ) + s.im * Complex.I) - ρ‖ := norm_add_le _ _
        _ ≤ 3/80 + 1/5 := by linarith [hsc20, h1b]
        _ ≤ 1 := by norm_num
    have h2 := hc₀ N χ hχ1 T hT0 s hsim hsre1' ρ hρzero h1
    rw [← hLTdef] at h2
    have h3 : c * ((N:ℝ))^(-ε) / LT ≤ c₀ * ((N:ℝ))^(-ε) / LT := by
      rw [div_le_div_iff₀ (by linarith : (0:ℝ) < LT) (by linarith : (0:ℝ) < LT)]
      have h4 := mul_le_mul_of_nonneg_right hcc₀ hNe0.le
      nlinarith [h4, hLT20]
    rw [hgdef]
    linarith [h2, h3]
  have hzS : ∀ ρ ∈ S, s ≠ ρ := by
    intro ρ hρ heq
    have h5 := hdist ρ hρ
    rw [heq, sub_self, norm_zero] at h5
    linarith [hg0]
  have hb := hbound s hsball hzS

  have hsum : ‖∑ ρ ∈ S, ((m ρ : ℂ)) / (s - ρ)‖ ≤ (∑ ρ ∈ S, (m ρ : ℝ)) * (2/g) := by
    calc ‖∑ ρ ∈ S, ((m ρ : ℂ)) / (s - ρ)‖ ≤ ∑ ρ ∈ S, ‖((m ρ : ℂ)) / (s - ρ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, (m ρ : ℝ) * (2/g) := by
          apply Finset.sum_le_sum
          intro ρ hρ
          rw [norm_div, Complex.norm_natCast]
          have h5 := hdist ρ hρ
          have h6 : (0:ℝ) < ‖s - ρ‖ := by linarith [hg0]
          rw [div_le_iff₀ h6]
          have h7 := mul_le_mul_of_nonneg_left h5
            (by positivity : (0:ℝ) ≤ (m ρ : ℝ) * (2/g))
          have h8 : (m ρ : ℝ) * (2/g) * (g/2) = (m ρ : ℝ) := by
            field_simp
          linarith [h7, h8.le, h8.ge]
      _ = (∑ ρ ∈ S, (m ρ : ℝ)) * (2/g) := by
          rw [← Finset.sum_mul]

  have hg1 : (1:ℝ)/g = LT * ((N:ℝ))^ε / c := by
    have h9 : g * (LT * ((N:ℝ))^ε / c) = 1 := by
      rw [hgdef]
      calc c * ((N:ℝ))^(-ε) / LT * (LT * ((N:ℝ))^ε / c)
          = (((N:ℝ))^(-ε) * ((N:ℝ))^ε) * ((c/c) * (LT/LT)) := by ring
        _ = 1 := by
            rw [hNcancel, div_self (ne_of_gt hc0),
              div_self (by linarith : LT ≠ 0)]
            norm_num
    rw [div_eq_iff (ne_of_gt hg0)]
    linarith [h9]
  have hlog1g : Real.log (1/g) ≤ (1+ε)*LT + Real.log (1/c) := by
    rw [hg1]
    have hNlog : Real.log ((N:ℝ)) ≤ LT - 20 := by
      rw [hLTdef]
      have h11 : (N:ℝ) ≤ (N:ℝ)*(4*(T+1)+7) := by nlinarith
      have h12 := Real.log_le_log (by linarith : (0:ℝ) < (N:ℝ)) h11
      linarith
    have hLTlog : Real.log LT ≤ LT - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    calc Real.log (LT * ((N:ℝ))^ε / c)
        = Real.log (LT * ((N:ℝ))^ε) - Real.log c := by
          rw [Real.log_div (by positivity) (ne_of_gt hc0)]
      _ = Real.log LT + ε * Real.log ((N:ℝ)) - Real.log c := by
          rw [Real.log_mul (by linarith : LT ≠ 0) (by positivity),
            Real.log_rpow (by linarith : (0:ℝ) < (N:ℝ))]
      _ ≤ (LT - 1) + ε * (LT - 20) - Real.log c := by
          have h13 := mul_le_mul_of_nonneg_left hNlog (le_of_lt hε0)
          linarith [hLTlog, h13]
      _ ≤ (1+ε)*LT + Real.log (1/c) := by
          have h14 : Real.log (1/c) = - Real.log c := by
            rw [one_div, Real.log_inv]
          nlinarith [hε0, h14.le, h14.ge, hLT20]
  have hA : Real.log ((N:ℝ)*(2*|s.im|+7)*(1+g)/g) ≤ Kc * LT := by
    have h15 : (N:ℝ)*(2*|s.im|+7)*(1+g)/g ≤ (2*((N:ℝ)*(4*(T+1)+7))) * (1/g) := by
      rw [div_le_iff₀ hg0]
      have h16 : (2*|s.im|+7)*(1+g) ≤ 2*(4*(T+1)+7) := by
        nlinarith [hsim, hg40, hg0, abs_nonneg s.im, hT0]
      have h17 : (N:ℝ)*(2*|s.im|+7)*(1+g) ≤ 2*((N:ℝ)*(4*(T+1)+7)) := by
        nlinarith [h16, hN1r, abs_nonneg s.im, hg0]
      have h18 : (1:ℝ)/g * g = 1 := by field_simp
      nlinarith [h17, h18, hg0]
    calc Real.log ((N:ℝ)*(2*|s.im|+7)*(1+g)/g)
        ≤ Real.log ((2*((N:ℝ)*(4*(T+1)+7))) * (1/g)) := by
          apply Real.log_le_log _ h15
          apply div_pos _ hg0
          exact mul_pos (mul_pos (by linarith : (0:ℝ) < (N:ℝ))
            (by nlinarith [abs_nonneg s.im] : (0:ℝ) < 2*|s.im|+7))
            (by linarith [hg0] : (0:ℝ) < 1+g)
      _ = Real.log 2 + Real.log ((N:ℝ)*(4*(T+1)+7)) + Real.log (1/g) := by
          rw [Real.log_mul (by nlinarith) (by positivity),
            Real.log_mul (by norm_num) (by nlinarith)]
      _ ≤ 1 + (LT - 20) + ((1+ε)*LT + Real.log (1/c)) := by
          have hlog2le : Real.log 2 ≤ 1 := by
            rw [show (1:ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
            apply Real.log_le_log (by norm_num)
            have := Real.exp_one_gt_d9
            linarith
          have h19 : Real.log ((N:ℝ)*(4*(T+1)+7)) = LT - 20 := by
            rw [hLTdef]
            ring
          linarith [hlog2le, h19.le, h19.ge, hlog1g]
      _ ≤ Kc * LT := by
          rw [hKcdef]
          have h20 : Real.log (1/c) * 1 ≤ Real.log (1/c) * LT :=
            mul_le_mul_of_nonneg_left (by linarith) hlogc0
          nlinarith [hLT20, hε0, h20]
  have hA0 : (0:ℝ) ≤ Real.log ((N:ℝ)*(2*|s.im|+7)*(1+g)/g) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hg0]
    have p1 : (7:ℝ) ≤ (2*|s.im|+7) := by linarith [abs_nonneg s.im]
    have p2 : (1:ℝ) ≤ 1+g := by linarith
    have p3 : (7:ℝ) ≤ (N:ℝ)*(2*|s.im|+7) := by nlinarith [hN1r, p1]
    have p4 : (7:ℝ) ≤ (N:ℝ)*(2*|s.im|+7)*(1+g) := by nlinarith [p3, p2]
    linarith [p4, hg40, hg0]

  have htri : ‖logDeriv (DirichletCharacter.LFunction χ) s‖
      ≤ (∑ ρ ∈ S, (m ρ : ℝ)) * (2/g)
        + 40 * (Real.log ((N:ℝ)*(2*|s.im|+7)*(1+g)/g) + 1) := by
    calc ‖logDeriv (DirichletCharacter.LFunction χ) s‖
        = ‖(logDeriv (DirichletCharacter.LFunction χ) s
            - ∑ ρ ∈ S, ((m ρ : ℂ)) / (s - ρ)) + ∑ ρ ∈ S, ((m ρ : ℂ)) / (s - ρ)‖ := by
          congr 1
          ring
      _ ≤ ‖logDeriv (DirichletCharacter.LFunction χ) s
            - ∑ ρ ∈ S, ((m ρ : ℂ)) / (s - ρ)‖ + ‖∑ ρ ∈ S, ((m ρ : ℂ)) / (s - ρ)‖ :=
          norm_add_le _ _
      _ ≤ (∑ ρ ∈ S, (m ρ : ℝ)) * (2/g)
            + 40 * (Real.log ((N:ℝ)*(2*|s.im|+7)*(1+g)/g) + 1) := by
          linarith [hb, hsum]
  have hsumA : (∑ ρ ∈ S, (m ρ : ℝ)) * (2/g)
      ≤ (4*Kc/c) * ((N:ℝ))^ε * LT^2 := by
    have h21 : (∑ ρ ∈ S, (m ρ : ℝ)) * (2/g)
        ≤ (2 * Real.log ((N:ℝ)*(2*|s.im|+7)*(1+g)/g)) * (2/g) := by
      apply mul_le_mul_of_nonneg_right hcount (by positivity)
    have h22 : (2 * Real.log ((N:ℝ)*(2*|s.im|+7)*(1+g)/g)) * (2/g)
        ≤ (2 * (Kc * LT)) * (2/g) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [hA]
    have h23 : (2 * (Kc * LT)) * (2/g) = 4*Kc*LT*(1/g) := by ring
    have h24 : 4*Kc*LT*(1/g) = (4*Kc/c) * ((N:ℝ))^ε * LT^2 := by
      rw [hg1]
      ring
    linarith [h21, h22, h23.le, h23.ge, h24.le, h24.ge]
  have h40A : 40 * (Real.log ((N:ℝ)*(2*|s.im|+7)*(1+g)/g) + 1)
      ≤ 80*Kc * ((N:ℝ))^ε * LT^2 := by
    have h25 : 40 * (Real.log ((N:ℝ)*(2*|s.im|+7)*(1+g)/g) + 1)
        ≤ 40 * (Kc*LT) + 40 := by linarith [hA]
    have h26 : (40:ℝ) ≤ 40 * (Kc*LT) := by nlinarith [hKc3, hLT20]
    have h27 : 80 * (Kc*LT) ≤ 80*Kc*LT^2 := by nlinarith [hKc3, hLT20]
    have h28 : 80*Kc*LT^2 ≤ 80*Kc*LT^2 * ((N:ℝ))^ε := by
      nlinarith [hNp1, hKc3, hLT20]
    have h29 : 80*Kc*LT^2 * ((N:ℝ))^ε = 80*Kc * ((N:ℝ))^ε * LT^2 := by ring
    linarith [h25, h26, h27, h28, h29.le, h29.ge]
  have hCexp : C * ((N:ℝ))^ε * LT^2
      = (4*Kc/c) * ((N:ℝ))^ε * LT^2 + 80*Kc * ((N:ℝ))^ε * LT^2 := by
    rw [hCdef]
    ring
  linarith [htri, hsumA, h40A, hCexp.le, hCexp.ge]
set_option maxHeartbeats 1000000 in
open Finset in
open scoped ArithmeticFunction in
theorem psi_ap_orthogonality (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (X : ℕ) :
    (q.totient : ℂ) * (∑ n ∈ Finset.range X,
        if a = ((n : ZMod q)) then ((Λ n : ℝ) : ℂ) else 0)
      = ∑ χ : DirichletCharacter ℂ q, (χ a⁻¹) *
          (∑ n ∈ Finset.range X, χ ((n : ZMod q)) * ((Λ n : ℝ) : ℂ)) := by
  symm
  calc ∑ χ : DirichletCharacter ℂ q, (χ a⁻¹) *
      (∑ n ∈ Finset.range X, χ ((n : ZMod q)) * ((Λ n : ℝ) : ℂ))
      = ∑ χ : DirichletCharacter ℂ q, ∑ n ∈ Finset.range X,
          (χ a⁻¹ * χ ((n : ZMod q))) * ((Λ n : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro χ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring
    _ = ∑ n ∈ Finset.range X, ∑ χ : DirichletCharacter ℂ q,
          (χ a⁻¹ * χ ((n : ZMod q))) * ((Λ n : ℝ) : ℂ) := Finset.sum_comm
    _ = ∑ n ∈ Finset.range X,
          (if a = ((n : ZMod q)) then (q.totient : ℂ) else 0) * ((Λ n : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro n _
        rw [← Finset.sum_mul,
          DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ha ((n : ZMod q))]
    _ = (q.totient : ℂ) * (∑ n ∈ Finset.range X,
          if a = ((n : ZMod q)) then ((Λ n : ℝ) : ℂ) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        split_ifs
        · ring
        · ring
set_option maxHeartbeats 1000000 in
lemma neg_logDeriv_LFunction_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s
      = LSeries (fun n : ℕ => χ (n : ZMod N) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) s := by
  rw [deriv_LFunction_eq_deriv_LSeries χ hs, LFunction_eq_LSeries χ hs]
  exact (LSeries_twist_vonMangoldt_eq χ hs).symm
set_option maxHeartbeats 1000000 in
lemma LFunction_ne_zero_re_ge_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 ≤ s.re) : DirichletCharacter.LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs
set_option maxHeartbeats 1000000 in
lemma perron_integrand_reshape {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (X σ : ℝ) :
    (∫ t : ℝ, (-deriv (DirichletCharacter.LFunction χ) ((σ:ℂ) + t * I) / DirichletCharacter.LFunction χ ((σ:ℂ) + t * I))
        * (X:ℂ) ^ ((σ:ℂ) + t * I) / (((σ:ℂ) + t * I) * ((σ:ℂ) + t * I + 1)))
      = ∫ t : ℝ, (-deriv (DirichletCharacter.LFunction χ) ((σ:ℂ) + t * I) / DirichletCharacter.LFunction χ ((σ:ℂ) + t * I))
        * ((X:ℂ) ^ ((σ:ℂ) + t * I) / (((σ:ℂ) + t * I) * ((σ:ℂ) + t * I + 1))) := by
  congr 1
  funext t
  rw [mul_div_assoc]
open DirichletCharacter Complex Metric MeasureTheory
set_option maxHeartbeats 1000000 in
noncomputable def G' {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (X : ℝ) : ℂ → ℂ :=
  fun s => (-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)
    * ((X : ℂ) ^ s / (s * (s + 1)))
set_option maxHeartbeats 1000000 in
lemma cpow_ratio (X n : ℝ) (hX : 0 < X) (hn : 0 < n) (s : ℂ) :
    (X : ℂ) ^ s / (n : ℂ) ^ s = (((X / n : ℝ)) : ℂ) ^ s := by
  have hXn : X = (X / n) * n := by field_simp
  have h1 : ((X : ℝ) : ℂ) ^ s = (((X / n : ℝ)) : ℂ) ^ s * ((n : ℝ) : ℂ) ^ s := by
    calc ((X : ℝ) : ℂ) ^ s = ((((X / n : ℝ)) : ℂ) * ((n : ℝ) : ℂ)) ^ s := by
          rw [← Complex.ofReal_mul, ← hXn]
      _ = (((X / n : ℝ)) : ℂ) ^ s * ((n : ℝ) : ℂ) ^ s :=
          Complex.mul_cpow_ofReal_nonneg (by positivity) hn.le s
  have hn0 : ((n : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn.ne')]
    exact Complex.exp_ne_zero _
  rw [h1]
  field_simp
set_option maxHeartbeats 1000000 in
open ArithmeticFunction in
lemma G_tsum_form {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (X : ℝ) (hX : 0 < X)
    {s : ℂ} (hs : 1 < s.re) :
    G' χ X s = ∑' n : ℕ,
      (χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ)) * ((((X / n : ℝ)) : ℂ) ^ s / (s * (s + 1))) := by
  rw [G', neg_logDeriv_LFunction_eq χ hs, LSeries, ← tsum_mul_right]
  apply tsum_congr
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term_zero]
  · have hn0 : ((n:ℕ):ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [LSeries.term_of_ne_zero hn.ne']
    have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
    have hratio := cpow_ratio X (n:ℝ) hX hnR s
    push_cast at hratio ⊢
    rw [← hratio]
    ring
set_option maxHeartbeats 1000000 in
open ArithmeticFunction in
lemma integral_G_tsum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (X σ : ℝ)
    (hX : 0 < X) (hσ : 1 < σ) :
    (∫ t : ℝ, G' χ X ((σ:ℂ) + t * I))
      = ∑' n : ℕ, ∫ t : ℝ,
        (χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ))
          * ((((X / n : ℝ)) : ℂ) ^ ((σ:ℂ) + t * I) / (((σ:ℂ) + t * I) * ((σ:ℂ) + t * I + 1))) := by
  have hre : ∀ t : ℝ, ((σ:ℂ) + (t:ℂ) * I).re = σ := fun t => by simp
  have hs1 : ∀ t : ℝ, 1 < ((σ:ℂ) + (t:ℂ) * I).re := fun t => by rw [hre]; exact hσ
  set h : ℕ → ℝ → ℂ := fun n t =>
    (χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ))
      * ((((X / n : ℝ)) : ℂ) ^ ((σ:ℂ) + (t:ℂ) * I) / (((σ:ℂ) + (t:ℂ) * I) * ((σ:ℂ) + (t:ℂ) * I + 1)))
    with hdef
  have hden : ∀ t : ℝ, (1:ℝ) + t^2 ≤ ‖(σ:ℂ) + (t:ℂ) * I‖ * ‖(σ:ℂ) + (t:ℂ) * I + 1‖ := by
    intro t
    have e1 : ‖(σ:ℂ) + (t:ℂ) * I‖ = Real.sqrt (σ^2 + t^2) := Complex.norm_add_mul_I σ t
    have e2 : (σ:ℂ) + (t:ℂ) * I + 1 = ((σ + 1 : ℝ) : ℂ) + (t:ℂ) * I := by push_cast; ring
    have e3 : ‖(σ:ℂ) + (t:ℂ) * I + 1‖ = Real.sqrt ((σ+1)^2 + t^2) := by
      rw [e2]; exact Complex.norm_add_mul_I _ _
    rw [e1, e3]
    have h1 : Real.sqrt (σ^2 + t^2) * Real.sqrt (σ^2 + t^2)
        ≤ Real.sqrt (σ^2 + t^2) * Real.sqrt ((σ+1)^2 + t^2) := by
      apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (by positivity)] at h1
    nlinarith [h1, sq_nonneg t]
  have hdenpos : ∀ t : ℝ, (0:ℝ) < ‖(σ:ℂ) + (t:ℂ) * I‖ * ‖(σ:ℂ) + (t:ℂ) * I + 1‖ := by
    intro t
    have := hden t
    nlinarith [sq_nonneg t]
  have hdenne : ∀ t : ℝ, ((σ:ℂ) + (t:ℂ) * I) * ((σ:ℂ) + (t:ℂ) * I + 1) ≠ 0 := by
    intro t hzero
    have h2 : ‖((σ:ℂ) + (t:ℂ) * I) * ((σ:ℂ) + (t:ℂ) * I + 1)‖ = 0 := by rw [hzero, norm_zero]
    rw [norm_mul] at h2
    nlinarith [hdenpos t]
  have hzero0 : h 0 = fun _ => 0 := by
    funext t
    simp [hdef, ArithmeticFunction.map_zero]
  have hnorm : ∀ n : ℕ, 0 < n → ∀ t : ℝ,
      ‖h n t‖ ≤ (vonMangoldt n * (X/n) ^ (σ:ℝ)) * (1 + t^2)⁻¹ := by
    intro n hn t
    have hy0 : (0:ℝ) < X / n := by positivity
    have h1 : ‖(((X / n : ℝ)) : ℂ) ^ ((σ:ℂ) + (t:ℂ) * I)‖ = (X/n) ^ (σ:ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0, hre]
    have h2 : ‖χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ)‖ ≤ vonMangoldt n := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
      calc ‖χ (n : ZMod N)‖ * vonMangoldt n ≤ 1 * vonMangoldt n :=
            mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) vonMangoldt_nonneg
        _ = vonMangoldt n := one_mul _
    have h4 : (0:ℝ) < 1 + t^2 := by positivity
    rw [hdef]
    simp only []
    rw [norm_mul, norm_mul, norm_div, h1]
    have h3 : (1:ℝ) + t^2 ≤ ‖((σ:ℂ) + (t:ℂ) * I) * ((σ:ℂ) + (t:ℂ) * I + 1)‖ := by
      rw [norm_mul]; exact hden t
    have hΛ : ‖((vonMangoldt n : ℝ) : ℂ)‖ = vonMangoldt n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    calc ‖χ (n : ZMod N)‖ * ‖((vonMangoldt n : ℝ) : ℂ)‖
          * ((X/n) ^ (σ:ℝ) / ‖((σ:ℂ) + (t:ℂ) * I) * ((σ:ℂ) + (t:ℂ) * I + 1)‖)
        ≤ 1 * vonMangoldt n * ((X/n) ^ (σ:ℝ) / (1 + t^2)) := by
          apply mul_le_mul
          · exact mul_le_mul (DirichletCharacter.norm_le_one χ _) (le_of_eq hΛ)
              (norm_nonneg _) zero_le_one
          · exact div_le_div_of_nonneg_left (by positivity) h4 h3
          · positivity
          · exact mul_nonneg zero_le_one vonMangoldt_nonneg
      _ = (vonMangoldt n * (X/n) ^ (σ:ℝ)) * (1 + t^2)⁻¹ := by
          rw [div_eq_mul_inv]; ring
  have hInt : ∀ n : ℕ, Integrable (h n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hzero0]
      exact integrable_zero _ _ _
    · have hy0 : (0:ℝ) < X / n := by positivity
      have hyC : (((X / n : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
      have hcpow : Continuous (fun t : ℝ => (((X / n : ℝ)) : ℂ) ^ ((σ:ℂ) + (t:ℂ) * I)) := by
        have he : (fun t : ℝ => (((X / n : ℝ)) : ℂ) ^ ((σ:ℂ) + (t:ℂ) * I))
            = fun t : ℝ => Complex.exp (Complex.log (((X / n : ℝ)) : ℂ) * ((σ:ℂ) + (t:ℂ) * I)) := by
          funext t
          rw [Complex.cpow_def_of_ne_zero hyC]
        rw [he]
        fun_prop
      have hcont : Continuous (h n) := by
        rw [hdef]
        simp only []
        apply Continuous.mul continuous_const
        exact Continuous.div hcpow (by fun_prop) hdenne
      apply Integrable.mono' (g := fun t : ℝ => (vonMangoldt n * (X/n) ^ (σ:ℝ)) * (1 + t^2)⁻¹)
        (integrable_inv_one_add_sq.const_mul _) hcont.aestronglyMeasurable
      exact Filter.Eventually.of_forall (hnorm n hn)
  have hIntNorm : ∀ n : ℕ, 0 < n →
      (∫ t : ℝ, ‖h n t‖) ≤ (vonMangoldt n * (X/n) ^ (σ:ℝ)) * Real.pi := by
    intro n hn
    calc (∫ t : ℝ, ‖h n t‖)
        ≤ ∫ t : ℝ, (vonMangoldt n * (X/n) ^ (σ:ℝ)) * (1 + t^2)⁻¹ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => norm_nonneg _)
            (integrable_inv_one_add_sq.const_mul _)
            (Filter.Eventually.of_forall (hnorm n hn))
      _ = (vonMangoldt n * (X/n) ^ (σ:ℝ)) * ∫ t : ℝ, (1 + t^2)⁻¹ :=
          integral_const_mul _ _
      _ = (vonMangoldt n * (X/n) ^ (σ:ℝ)) * Real.pi := by
          rw [integral_univ_inv_one_add_sq]
  have hSummable : Summable (fun n : ℕ => ∫ t : ℝ, ‖h n t‖) := by
    have hmaj : Summable (fun n : ℕ =>
        (Real.pi * X ^ (σ:ℝ)) * ‖LSeries.term (fun m : ℕ => ((vonMangoldt m : ℝ) : ℂ)) (σ:ℂ) n‖) := by
      apply Summable.mul_left
      apply summable_norm_iff.mpr
      exact LSeriesSummable_vonMangoldt (s := (σ:ℂ)) (by simpa using hσ)
    apply Summable.of_nonneg_of_le
      (fun n => integral_nonneg fun t => norm_nonneg _)
      _ hmaj
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hzero0]
      simp
    · have hy0 : (0:ℝ) < X / n := by positivity
      have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
      calc (∫ t : ℝ, ‖h n t‖) ≤ (vonMangoldt n * (X/n) ^ (σ:ℝ)) * Real.pi := hIntNorm n hn
        _ = (Real.pi * X ^ (σ:ℝ)) * (vonMangoldt n / (n:ℝ) ^ (σ:ℝ)) := by
            rw [Real.div_rpow hX.le hnR.le]
            field_simp
        _ = (Real.pi * X ^ (σ:ℝ)) * ‖LSeries.term (fun m : ℕ => ((vonMangoldt m : ℝ) : ℂ)) (σ:ℂ) n‖ := by
            rw [LSeries.norm_term_eq]
            rw [if_neg hn.ne']
            congr 1
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg,
              Complex.ofReal_re]
  calc (∫ t : ℝ, G' χ X ((σ:ℂ) + t * I))
      = ∫ t : ℝ, ∑' n : ℕ, h n t := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro t
        exact G_tsum_form χ X hX (hs1 t)
    _ = ∑' n : ℕ, ∫ t : ℝ, h n t :=
        (integral_tsum_of_summable_integral_norm hInt hSummable).symm
set_option maxHeartbeats 1000000 in
open Filter Topology in
lemma perron_kernel_one (hOMAStop3 : _root_.OMAStop3) (σ : ℝ) (hσ : 0 < σ) :
    (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
        (((1:ℝ) : ℂ) ^ ((σ : ℂ) + t * I)) / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))
      = 0 := by

  have hre : ∀ t : ℝ, ((σ:ℂ) + (t:ℂ) * I).re = σ := fun t => by simp
  have hden : ∀ t : ℝ, min 1 (σ^2) + t^2 ≤ ‖(σ:ℂ) + (t:ℂ) * I‖ * ‖(σ:ℂ) + (t:ℂ) * I + 1‖ := by
    intro t
    have e1 : ‖(σ:ℂ) + (t:ℂ) * I‖ = Real.sqrt (σ^2 + t^2) := Complex.norm_add_mul_I σ t
    have e2 : (σ:ℂ) + (t:ℂ) * I + 1 = ((σ + 1 : ℝ) : ℂ) + (t:ℂ) * I := by push_cast; ring
    have e3 : ‖(σ:ℂ) + (t:ℂ) * I + 1‖ = Real.sqrt ((σ+1)^2 + t^2) := by
      rw [e2]; exact Complex.norm_add_mul_I _ _
    rw [e1, e3]
    have h1 : Real.sqrt (σ^2 + t^2) * Real.sqrt (σ^2 + t^2)
        ≤ Real.sqrt (σ^2 + t^2) * Real.sqrt ((σ+1)^2 + t^2) := by
      apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (by positivity)] at h1
    have h2 : min 1 (σ^2) ≤ σ^2 := min_le_right _ _
    nlinarith [h1]
  have hm0 : (0:ℝ) < min 1 (σ^2) := lt_min one_pos (pow_pos hσ 2)
  have hdenpos : ∀ t : ℝ, (0:ℝ) < ‖(σ:ℂ) + (t:ℂ) * I‖ * ‖(σ:ℂ) + (t:ℂ) * I + 1‖ := by
    intro t
    have := hden t
    nlinarith [sq_nonneg t]

  set F : ℕ → ℝ → ℂ := fun k t =>
    (((1 + 1/((k:ℝ)+1) : ℝ)) : ℂ) ^ ((σ:ℂ) + (t:ℂ) * I)
      / (((σ:ℂ) + (t:ℂ) * I) * ((σ:ℂ) + (t:ℂ) * I + 1)) with hFdef
  set f : ℝ → ℂ := fun t =>
    (((1:ℝ) : ℂ)) ^ ((σ:ℂ) + (t:ℂ) * I)
      / (((σ:ℂ) + (t:ℂ) * I) * ((σ:ℂ) + (t:ℂ) * I + 1)) with hfdef
  have hyk : ∀ k : ℕ, (1:ℝ) < 1 + 1/((k:ℝ)+1) := by
    intro k
    have : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
    linarith
  have hyk2 : ∀ k : ℕ, (1:ℝ) + 1/((k:ℝ)+1) ≤ 2 := by
    intro k
    have h1 : (1:ℝ) ≤ (k:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have : 1/((k:ℝ)+1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact h1
    linarith
  have hbound : ∀ k : ℕ, ∀ t : ℝ,
      ‖F k t‖ ≤ (2 ^ (σ:ℝ)) * ((min 1 (σ^2) + t^2)⁻¹) := by
    intro k t
    rw [hFdef]
    simp only []
    rw [norm_div, norm_mul]
    have h1 : ‖(((1 + 1/((k:ℝ)+1) : ℝ)) : ℂ) ^ ((σ:ℂ) + (t:ℂ) * I)‖
        = (1 + 1/((k:ℝ)+1)) ^ (σ:ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hyk k]), hre]
    rw [h1]
    have h2 : (1 + 1/((k:ℝ)+1)) ^ (σ:ℝ) ≤ 2 ^ (σ:ℝ) :=
      Real.rpow_le_rpow (by linarith [hyk k]) (hyk2 k) hσ.le
    have h3 := hden t
    have h4 : (0:ℝ) < min 1 (σ^2) + t^2 := by nlinarith [sq_nonneg t]
    calc (1 + 1/((k:ℝ)+1)) ^ (σ:ℝ) / (‖(σ:ℂ) + (t:ℂ) * I‖ * ‖(σ:ℂ) + (t:ℂ) * I + 1‖)
        ≤ 2 ^ (σ:ℝ) / (min 1 (σ^2) + t^2) := by
          have ha := div_le_div_of_nonneg_right h2 (hdenpos t).le
          have hb : (2:ℝ) ^ (σ:ℝ) / (‖(σ:ℂ) + (t:ℂ) * I‖ * ‖(σ:ℂ) + (t:ℂ) * I + 1‖)
              ≤ 2 ^ (σ:ℝ) / (min 1 (σ^2) + t^2) :=
            div_le_div_of_nonneg_left (by positivity) h4 h3
          linarith
      _ = (2 ^ (σ:ℝ)) * ((min 1 (σ^2) + t^2)⁻¹) := by rw [div_eq_mul_inv]

  have hbound_int : Integrable (fun t : ℝ => (2 ^ (σ:ℝ)) * ((min 1 (σ^2) + t^2)⁻¹)) := by
    apply Integrable.const_mul
    apply Integrable.mono' (g := fun t : ℝ => (min 1 (σ^2))⁻¹ * (1 + t^2)⁻¹)
      (integrable_inv_one_add_sq.const_mul _)
    · apply Continuous.aestronglyMeasurable
      apply Continuous.inv₀ (by fun_prop)
      intro t
      nlinarith [sq_nonneg t]
    · apply Filter.Eventually.of_forall
      intro t
      have h4 : (0:ℝ) < min 1 (σ^2) + t^2 := by nlinarith [sq_nonneg t]
      rw [Real.norm_of_nonneg (by positivity)]
      rw [inv_le_iff_one_le_mul₀ h4]
      have hmin1 : min 1 (σ^2) ≤ 1 := min_le_left _ _
      have h5 : (min 1 (σ^2))⁻¹ * (1 + t^2)⁻¹ * (min 1 (σ^2) + t^2)
          = ((min 1 (σ^2) + t^2) / (min 1 (σ^2) * (1 + t^2))) := by
        field_simp
      rw [h5, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg t, hm0]

  have hdenne : ∀ t : ℝ, ((σ:ℂ) + (t:ℂ) * I) * ((σ:ℂ) + (t:ℂ) * I + 1) ≠ 0 := by
    intro t hzero
    have h2 : ‖((σ:ℂ) + (t:ℂ) * I) * ((σ:ℂ) + (t:ℂ) * I + 1)‖ = 0 := by rw [hzero, norm_zero]
    rw [norm_mul] at h2
    nlinarith [hdenpos t]
  have hFmeas : ∀ k : ℕ, AEStronglyMeasurable (F k) (volume : Measure ℝ) := by
    intro k
    have hyC : (((1 + 1/((k:ℝ)+1) : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [hyk k])
    have hcont : Continuous (F k) := by
      rw [hFdef]
      simp only []
      apply Continuous.div _ (by fun_prop) hdenne
      have he : (fun t : ℝ => (((1 + 1/((k:ℝ)+1) : ℝ)) : ℂ) ^ ((σ:ℂ) + (t:ℂ) * I))
          = fun t : ℝ => Complex.exp (Complex.log (((1 + 1/((k:ℝ)+1) : ℝ)) : ℂ) * ((σ:ℂ) + (t:ℂ) * I)) := by
        funext t
        rw [Complex.cpow_def_of_ne_zero hyC]
      rw [he]
      fun_prop
    exact hcont.aestronglyMeasurable

  have hlim : ∀ t : ℝ, Tendsto (fun k : ℕ => F k t) atTop (𝓝 (f t)) := by
    intro t
    have hbase : Tendsto (fun k : ℕ => (((1 + 1/((k:ℝ)+1) : ℝ)) : ℂ)) atTop (𝓝 (((1:ℝ):ℂ))) := by
      apply Tendsto.comp (Complex.continuous_ofReal.tendsto _)
      have h1 : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have := h1.const_add 1
      simpa using this
    have hcpowC : ContinuousAt (fun z : ℂ => z ^ ((σ:ℂ) + (t:ℂ) * I)) (((1:ℝ):ℂ)) := by
      apply continuousAt_cpow_const
      norm_num [Complex.mem_slitPlane_iff]
    have hnum : Tendsto (fun k : ℕ => (((1 + 1/((k:ℝ)+1) : ℝ)) : ℂ) ^ ((σ:ℂ) + (t:ℂ) * I))
        atTop (𝓝 ((((1:ℝ):ℂ)) ^ ((σ:ℂ) + (t:ℂ) * I))) :=
      (hcpowC.tendsto).comp hbase
    rw [hFdef, hfdef]
    simp only []
    exact hnum.div_const _

  have hDCT := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun t : ℝ => (2 ^ (σ:ℝ)) * ((min 1 (σ^2) + t^2)⁻¹)) hFmeas hbound_int
    (fun k => Filter.Eventually.of_forall (hbound k))
    (Filter.Eventually.of_forall hlim)

  have h2πne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    simp [Complex.ofReal_ne_zero, Real.pi_ne_zero]
  have hvals : ∀ k : ℕ, (∫ t : ℝ, F k t)
      = (2 * (Real.pi : ℂ)) * (1 - 1 / (((1 + 1/((k:ℝ)+1) : ℝ)) : ℂ)) := by
    intro k
    have hax := hOMAStop3 (1 + 1/((k:ℝ)+1)) (hyk k) σ hσ
    rw [hFdef]
    simp only []
    calc (∫ t : ℝ, (((1 + 1/((k:ℝ)+1) : ℝ)) : ℂ) ^ ((σ:ℂ) + (t:ℂ) * I)
            / (((σ:ℂ) + (t:ℂ) * I) * ((σ:ℂ) + (t:ℂ) * I + 1)))
        = (2 * (Real.pi : ℂ)) * ((1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
            (((1 + 1/((k:ℝ)+1) : ℝ)) : ℂ) ^ ((σ:ℂ) + (t:ℂ) * I)
              / (((σ:ℂ) + (t:ℂ) * I) * ((σ:ℂ) + (t:ℂ) * I + 1))) := by
          rw [← mul_assoc, mul_one_div, div_self h2πne, one_mul]
      _ = (2 * (Real.pi : ℂ)) * (1 - 1 / (((1 + 1/((k:ℝ)+1) : ℝ)) : ℂ)) := by rw [hax]
  have hvals_lim : Tendsto (fun k : ℕ => (2 * (Real.pi : ℂ)) * (1 - 1 / (((1 + 1/((k:ℝ)+1) : ℝ)) : ℂ)))
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun k : ℕ => (((1 + 1/((k:ℝ)+1) : ℝ)) : ℂ)) atTop (𝓝 1) := by
      apply Tendsto.comp (Complex.continuous_ofReal.tendsto _)
      have h1 : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := h1.const_add 1
      simpa using h2
    have hinv : Tendsto (fun k : ℕ => 1 / (((1 + 1/((k:ℝ)+1) : ℝ)) : ℂ)) atTop (𝓝 1) := by
      have := hbase.inv₀ (by norm_num : (1:ℂ) ≠ 0)
      simpa using this
    have h3 : Tendsto (fun k : ℕ => (1:ℂ) - 1 / (((1 + 1/((k:ℝ)+1) : ℝ)) : ℂ)) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := (1:ℂ))).sub hinv
      simpa using this
    have h4 := h3.const_mul (2 * (Real.pi : ℂ))
    simpa using h4

  have hint_f : (∫ t : ℝ, f t) = 0 := by
    apply tendsto_nhds_unique hDCT
    have : (fun k : ℕ => ∫ t : ℝ, F k t)
        = fun k : ℕ => (2 * (Real.pi : ℂ)) * (1 - 1 / (((1 + 1/((k:ℝ)+1) : ℝ)) : ℂ)) := by
      funext k
      exact hvals k
    rw [this]
    exact hvals_lim
  rw [hfdef] at hint_f
  simp only [] at hint_f
  rw [hint_f, mul_zero]
set_option maxHeartbeats 1000000 in
open ArithmeticFunction in
lemma perron_summand_eval (hOMAStop3 : _root_.OMAStop3) (hOMAStop4 : _root_.OMAStop4) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (X σ : ℝ) (hX : 1 < X) (hσ : 0 < σ) (n : ℕ) :
    (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
        (χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ))
          * ((((X / n : ℝ)) : ℂ) ^ ((σ:ℂ) + t * I) / (((σ:ℂ) + t * I) * ((σ:ℂ) + t * I + 1)))
      = (χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ))
          * (if (n:ℝ) ≤ X then 1 - ((n:ℝ) : ℂ) / ((X:ℝ) : ℂ) else 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  · have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
    have hXne : (X:ℝ) ≠ 0 := by linarith

    rw [MeasureTheory.integral_const_mul, show
      (1 / (2 * (Real.pi : ℂ))) * ((χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ)) * ∫ t : ℝ,
        (((X / n : ℝ)) : ℂ) ^ ((σ:ℂ) + t * I) / (((σ:ℂ) + t * I) * ((σ:ℂ) + t * I + 1)))
      = (χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ)) * ((1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
        (((X / n : ℝ)) : ℂ) ^ ((σ:ℂ) + t * I) / (((σ:ℂ) + t * I) * ((σ:ℂ) + t * I + 1)))
      from by ring]
    congr 1
    rcases lt_trichotomy ((n:ℝ)) X with hlt | heq | hgt
    ·
      have hy : 1 < X / (n:ℝ) := by
        rw [lt_div_iff₀ hnR]
        linarith
      rw [hOMAStop3 (X / (n:ℝ)) hy σ hσ, if_pos hlt.le]
      congr 1
      rw [show ((X / (n:ℝ) : ℝ) : ℂ) = ((X:ℝ):ℂ) / ((n:ℝ):ℂ) from by push_cast; ring]
      rw [one_div_div]
    ·
      have hy1 : (X / (n:ℝ) : ℝ) = 1 := by
        rw [heq]
        field_simp
      rw [hy1, (perron_kernel_one (hOMAStop3 := hOMAStop3)) σ hσ, if_pos heq.le]
      have hcast : ((n:ℝ) : ℂ) = ((X:ℝ) : ℂ) := by
        exact_mod_cast congrArg Complex.ofReal heq
      rw [hcast, div_self (Complex.ofReal_ne_zero.mpr hXne)]
      ring
    ·
      have hy0 : (0:ℝ) < X / (n:ℝ) := by positivity
      have hy1 : X / (n:ℝ) < 1 := by
        rw [div_lt_one hnR]
        exact hgt
      rw [hOMAStop4 (X / (n:ℝ)) hy0 hy1 σ hσ, if_neg (by linarith)]
set_option maxHeartbeats 1000000 in
open ArithmeticFunction in
theorem smoothed_perron_LFunction (hOMAStop3 : _root_.OMAStop3) (hOMAStop4 : _root_.OMAStop4) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (X : ℝ) (hX : 1 < X) (σ : ℝ) (hσ : 1 < σ) :
    ∑ n ∈ Finset.range (⌊X⌋₊ + 1),
        χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (1 - (n : ℝ) / X)
      = (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
          (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + t * I)
              / DirichletCharacter.LFunction χ ((σ : ℂ) + t * I))
            * (X : ℂ) ^ ((σ : ℂ) + t * I)
            / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) := by
  have hX0 : (0:ℝ) < X := by linarith

  have h1 : (∫ t : ℝ, (-deriv (DirichletCharacter.LFunction χ) ((σ:ℂ) + t * I)
          / DirichletCharacter.LFunction χ ((σ:ℂ) + t * I))
        * (X:ℂ) ^ ((σ:ℂ) + t * I) / (((σ:ℂ) + t * I) * ((σ:ℂ) + t * I + 1)))
      = ∑' n : ℕ, ∫ t : ℝ,
        (χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ))
          * ((((X / n : ℝ)) : ℂ) ^ ((σ:ℂ) + t * I) / (((σ:ℂ) + t * I) * ((σ:ℂ) + t * I + 1))) := by
    rw [perron_integrand_reshape]
    exact integral_G_tsum χ X σ hX0 hσ
  rw [h1, ← tsum_mul_left]

  have h2 : ∀ n : ℕ, (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
      (χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ))
        * ((((X / n : ℝ)) : ℂ) ^ ((σ:ℂ) + t * I) / (((σ:ℂ) + t * I) * ((σ:ℂ) + t * I + 1)))
      = (χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ))
        * (if (n:ℝ) ≤ X then 1 - ((n:ℝ) : ℂ) / ((X:ℝ) : ℂ) else 0) :=
    (perron_summand_eval (hOMAStop3 := hOMAStop3) (hOMAStop4 := hOMAStop4)) χ X σ hX (by linarith)
  rw [tsum_congr h2]

  have hvanish : ∀ n ∉ Finset.range (⌊X⌋₊ + 1),
      (χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ))
        * (if (n:ℝ) ≤ X then 1 - ((n:ℝ) : ℂ) / ((X:ℝ) : ℂ) else 0) = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hnX : X < (n:ℝ) := by
      have h3 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
      have h4 : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      push_cast at h4
      linarith
    rw [if_neg (by linarith)]
    ring
  rw [tsum_eq_sum hvanish]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.mem_range] at hn
  have hnX : (n:ℝ) ≤ X := by
    have h3 : n ≤ ⌊X⌋₊ := by omega
    have h4 : ((n:ℕ):ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast h3
    have h5 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0.le
    linarith
  rw [if_pos hnX]
set_option maxHeartbeats 1000000 in
lemma perron_kernel_differentiableOn (X : ℝ) (hX : 0 < X) :
    DifferentiableOn ℂ (fun s : ℂ => (X : ℂ) ^ s / (s * (s + 1))) {s : ℂ | 0 < s.re} := by
  have hXne : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  apply DifferentiableOn.div
  · have hcpow : Differentiable ℂ (fun s : ℂ => (X : ℂ) ^ s) :=
      fun s => (hasStrictDerivAt_const_cpow (Or.inl hXne)).hasDerivAt.differentiableAt
    exact hcpow.differentiableOn
  · fun_prop
  · intro s hs
    simp only [Set.mem_setOf_eq] at hs
    have h1 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
    have h2 : s + 1 ≠ 0 := by
      intro h
      have : s = -1 := by linear_combination h
      rw [this] at hs; norm_num at hs
    exact mul_ne_zero h1 h2
set_option maxHeartbeats 1000000 in
lemma perron_kernel_norm (X : ℝ) (hX : 0 < X) (s : ℂ) :
    ‖(X : ℂ) ^ s / (s * (s + 1))‖ = X ^ s.re / (‖s‖ * ‖s + 1‖) := by
  rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hX]
set_option maxHeartbeats 1000000 in
lemma perron_kernel_decay (X : ℝ) (hX : 0 < X) (s : ℂ) (hs : s.im ≠ 0) :
    ‖(X : ℂ) ^ s / (s * (s + 1))‖ ≤ X ^ s.re / s.im ^ 2 := by
  rw [perron_kernel_norm X hX s]
  have him1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have him2 : |s.im| ≤ ‖s + 1‖ := by
    have h : (s + 1).im = s.im := by simp
    calc |s.im| = |(s + 1).im| := by rw [h]
      _ ≤ ‖s + 1‖ := Complex.abs_im_le_norm _
  have hsq : s.im ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    rw [← sq_abs, sq]
    exact mul_le_mul him1 him2 (abs_nonneg _) (norm_nonneg _)
  have hX0 : (0 : ℝ) ≤ X ^ s.re := Real.rpow_nonneg hX.le _
  have him0 : (0 : ℝ) < s.im ^ 2 := (sq_nonneg s.im).lt_of_ne (Ne.symm (pow_ne_zero 2 hs))
  exact div_le_div_of_nonneg_left hX0 him0 hsq
set_option maxHeartbeats 1000000 in
lemma deriv_LFunction_differentiable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Differentiable ℂ (deriv (DirichletCharacter.LFunction χ)) := by
  have hana : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ :=
    (differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
  have hderiv : AnalyticOnNhd ℂ (deriv (DirichletCharacter.LFunction χ)) Set.univ := hana.deriv
  intro s
  exact (hderiv s (Set.mem_univ s)).differentiableAt
set_option maxHeartbeats 1000000 in
lemma smoothed_integrand_differentiableOn {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (X : ℝ) (hX : 0 < X) :
    DifferentiableOn ℂ
      (fun s : ℂ => (-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)
        * ((X : ℂ) ^ s / (s * (s + 1))))
      {s : ℂ | 0 < s.re ∧ DirichletCharacter.LFunction χ s ≠ 0} := by
  have hSsub : {s : ℂ | 0 < s.re ∧ DirichletCharacter.LFunction χ s ≠ 0} ⊆ {s : ℂ | 0 < s.re} :=
    fun s hs => hs.1
  apply DifferentiableOn.mul
  · apply DifferentiableOn.div
    · exact ((deriv_LFunction_differentiable χ hχ).neg).differentiableOn
    · exact (differentiable_LFunction hχ).differentiableOn
    · intro s hs; exact hs.2
  · exact (perron_kernel_differentiableOn X hX).mono hSsub
set_option maxHeartbeats 1000000 in
lemma smoothed_integrand_rect_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (X : ℝ) (hX : 0 < X) (z w : ℂ)
    (hrect : Complex.reProdIm (Set.uIcc z.re w.re) (Set.uIcc z.im w.im)
      ⊆ {s : ℂ | 0 < s.re ∧ DirichletCharacter.LFunction χ s ≠ 0}) :
    (∫ x : ℝ in z.re..w.re,
        (-deriv (DirichletCharacter.LFunction χ) (x + z.im * I) / DirichletCharacter.LFunction χ (x + z.im * I))
          * ((X : ℂ) ^ ((x : ℂ) + z.im * I) / (((x : ℂ) + z.im * I) * ((x : ℂ) + z.im * I + 1))))
      - (∫ x : ℝ in z.re..w.re,
        (-deriv (DirichletCharacter.LFunction χ) (x + w.im * I) / DirichletCharacter.LFunction χ (x + w.im * I))
          * ((X : ℂ) ^ ((x : ℂ) + w.im * I) / (((x : ℂ) + w.im * I) * ((x : ℂ) + w.im * I + 1))))
      + I • (∫ y : ℝ in z.im..w.im,
        (-deriv (DirichletCharacter.LFunction χ) (w.re + y * I) / DirichletCharacter.LFunction χ (w.re + y * I))
          * ((X : ℂ) ^ ((w.re : ℂ) + y * I) / (((w.re : ℂ) + y * I) * ((w.re : ℂ) + y * I + 1))))
      - I • (∫ y : ℝ in z.im..w.im,
        (-deriv (DirichletCharacter.LFunction χ) (z.re + y * I) / DirichletCharacter.LFunction χ (z.re + y * I))
          * ((X : ℂ) ^ ((z.re : ℂ) + y * I) / (((z.re : ℂ) + y * I) * ((z.re : ℂ) + y * I + 1))))
      = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn _ z w
    ((smoothed_integrand_differentiableOn χ hχ X hX).mono hrect)
set_option maxHeartbeats 1000000 in
lemma integrand_continuous_on_line {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (X : ℝ) (hX : 0 < X) (σ : ℝ) (hσ : 1 < σ) :
    Continuous (fun t : ℝ =>
      (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + t * I) / DirichletCharacter.LFunction χ ((σ : ℂ) + t * I))
        * ((X : ℂ) ^ ((σ : ℂ) + t * I) / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))) := by
  apply (smoothed_integrand_differentiableOn χ hχ X hX).continuousOn.comp_continuous
    (by fun_prop)
  intro t
  refine ⟨?_, ?_⟩
  · simp
    linarith
  · exact LFunction_ne_zero_re_ge_one χ hχ (by simp; linarith)
set_option maxHeartbeats 1000000 in
lemma neg_logDeriv_bounded_on_line {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (σ : ℝ) (hσ : 1 < σ) :
    ∃ B : ℝ, ∀ t : ℝ,
      ‖-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + t * I) / DirichletCharacter.LFunction χ ((σ : ℂ) + t * I)‖ ≤ B := by
  refine ⟨∑' n : ℕ, ‖LSeries.term (fun n : ℕ => χ (n : ZMod N) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (σ : ℂ) n‖, fun t => ?_⟩
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  have hs : 1 < ((σ : ℂ) + t * I).re := by rw [hre]; exact hσ
  rw [neg_logDeriv_LFunction_eq χ hs]
  have hsummable : Summable (fun n : ℕ =>
      ‖LSeries.term (fun n : ℕ => χ (n : ZMod N) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((σ : ℂ) + t * I) n‖) :=
    summable_norm_iff.mpr (LSeriesSummable_twist_vonMangoldt χ hs)
  calc ‖LSeries (fun n : ℕ => χ (n : ZMod N) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((σ : ℂ) + t * I)‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => χ (n : ZMod N) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((σ : ℂ) + t * I) n‖ :=
        norm_tsum_le_tsum_norm hsummable
    _ = ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => χ (n : ZMod N) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (σ : ℂ) n‖ := by
        apply tsum_congr; intro n
        rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hre, Complex.ofReal_re]
set_option maxHeartbeats 1000000 in
open MeasureTheory in
lemma integrand_integrable_on_line {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (X : ℝ) (hX : 0 < X) (σ : ℝ) (hσ : 1 < σ) :
    Integrable (fun t : ℝ =>
      (-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + t * I) / DirichletCharacter.LFunction χ ((σ : ℂ) + t * I))
        * ((X : ℂ) ^ ((σ : ℂ) + t * I) / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)))) := by
  obtain ⟨B, hB⟩ := neg_logDeriv_bounded_on_line χ σ hσ
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  have hXσ0 : 0 ≤ X ^ σ := Real.rpow_nonneg hX.le _
  refine Integrable.mono' (g := fun t : ℝ => B * X ^ σ * (1 + t ^ 2)⁻¹) ?_
    (integrand_continuous_on_line χ hχ X hX σ hσ).aestronglyMeasurable ?_
  · exact integrable_inv_one_add_sq.const_mul (B * X ^ σ)
  · apply Filter.Eventually.of_forall
    intro t
    have hknorm : ‖(X : ℂ) ^ ((σ : ℂ) + t * I) / (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))‖
        = X ^ σ / (‖(σ : ℂ) + t * I‖ * ‖(σ : ℂ) + t * I + 1‖) := by
      rw [perron_kernel_norm X hX]; congr 1; simp
    have hden : σ ^ 2 + t ^ 2 ≤ ‖(σ : ℂ) + ↑t * I‖ * ‖(σ : ℂ) + ↑t * I + 1‖ := by
      have e1 : ‖(σ : ℂ) + ↑t * I‖ = Real.sqrt (σ ^ 2 + t ^ 2) := Complex.norm_add_mul_I σ t
      have e2 : (σ : ℂ) + ↑t * I + 1 = ((σ + 1 : ℝ) : ℂ) + ↑t * I := by push_cast; ring
      have e3 : ‖(σ : ℂ) + ↑t * I + 1‖ = Real.sqrt ((σ + 1) ^ 2 + t ^ 2) := by
        rw [e2]; exact Complex.norm_add_mul_I _ _
      rw [e1, e3]
      have h4 : Real.sqrt (σ ^ 2 + t ^ 2) ≤ Real.sqrt ((σ + 1) ^ 2 + t ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      calc σ ^ 2 + t ^ 2 = Real.sqrt (σ ^ 2 + t ^ 2) * Real.sqrt (σ ^ 2 + t ^ 2) :=
            (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ Real.sqrt (σ ^ 2 + t ^ 2) * Real.sqrt ((σ + 1) ^ 2 + t ^ 2) :=
            mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)
    have hσ2 : (0 : ℝ) < σ ^ 2 + t ^ 2 := by nlinarith [hσ, sq_nonneg t]
    have hle1 : (1 : ℝ) + t ^ 2 ≤ σ ^ 2 + t ^ 2 := by nlinarith
    calc ‖(-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + ↑t * I) / DirichletCharacter.LFunction χ ((σ : ℂ) + ↑t * I))
            * ((X : ℂ) ^ ((σ : ℂ) + ↑t * I) / (((σ : ℂ) + ↑t * I) * ((σ : ℂ) + ↑t * I + 1)))‖
        = ‖(-deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + ↑t * I) / DirichletCharacter.LFunction χ ((σ : ℂ) + ↑t * I))‖
            * ‖(X : ℂ) ^ ((σ : ℂ) + ↑t * I) / (((σ : ℂ) + ↑t * I) * ((σ : ℂ) + ↑t * I + 1))‖ := norm_mul _ _
      _ ≤ B * (X ^ σ / (σ ^ 2 + t ^ 2)) := by
          rw [hknorm]
          refine mul_le_mul (hB t) ?_ (by positivity) hB0
          exact div_le_div_of_nonneg_left hXσ0 hσ2 hden
      _ ≤ B * X ^ σ * (1 + t ^ 2)⁻¹ := by
          rw [← mul_div_assoc, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left (mul_nonneg hB0 hXσ0) (by positivity) hle1
set_option maxHeartbeats 1000000 in
open MeasureTheory intervalIntegral in
lemma horizontal_connector_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (X : ℝ) (hX1 : 1 ≤ X) (σ' σ T M : ℝ) (hσ'σ : σ' ≤ σ) (hT : T ≠ 0) (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Set.uIcc σ' σ,
      ‖-deriv (DirichletCharacter.LFunction χ) ((x : ℂ) + T * I) / DirichletCharacter.LFunction χ ((x : ℂ) + T * I)‖ ≤ M) :
    ‖∫ x : ℝ in σ'..σ,
        (-deriv (DirichletCharacter.LFunction χ) ((x : ℂ) + T * I) / DirichletCharacter.LFunction χ ((x : ℂ) + T * I))
          * ((X : ℂ) ^ ((x : ℂ) + T * I) / (((x : ℂ) + T * I) * ((x : ℂ) + T * I + 1)))‖
      ≤ (σ - σ') * (M * X ^ σ / T ^ 2) := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hT2 : (0 : ℝ) < T ^ 2 := (sq_nonneg T).lt_of_ne (Ne.symm (pow_ne_zero 2 hT))
  have hkey : ∀ x ∈ Set.uIcc σ' σ,
      ‖(-deriv (DirichletCharacter.LFunction χ) ((x : ℂ) + T * I) / DirichletCharacter.LFunction χ ((x : ℂ) + T * I))
          * ((X : ℂ) ^ ((x : ℂ) + T * I) / (((x : ℂ) + T * I) * ((x : ℂ) + T * I + 1)))‖
        ≤ M * X ^ σ / T ^ 2 := by
    intro x hx
    have hxσ : x ≤ σ := (Set.uIcc_of_le hσ'σ ▸ hx : x ∈ Set.Icc σ' σ).2
    have him : ((x : ℂ) + T * I).im = T := by simp
    have hre : ((x : ℂ) + T * I).re = x := by simp
    have hkd := perron_kernel_decay X hX0 ((x : ℂ) + T * I) (by rw [him]; exact hT)
    rw [hre, him] at hkd
    have h3 : X ^ x ≤ X ^ σ := Real.rpow_le_rpow_of_exponent_le hX1 hxσ
    have hdiv : X ^ x / T ^ 2 ≤ X ^ σ / T ^ 2 := by gcongr
    rw [norm_mul]
    calc ‖-deriv (DirichletCharacter.LFunction χ) ((x : ℂ) + T * I) / DirichletCharacter.LFunction χ ((x : ℂ) + T * I)‖
            * ‖(X : ℂ) ^ ((x : ℂ) + T * I) / (((x : ℂ) + T * I) * ((x : ℂ) + T * I + 1))‖
        ≤ M * (X ^ x / T ^ 2) := mul_le_mul (hM x hx) hkd (norm_nonneg _) hM0
      _ ≤ M * (X ^ σ / T ^ 2) := mul_le_mul_of_nonneg_left hdiv hM0
      _ = M * X ^ σ / T ^ 2 := by ring
  calc ‖∫ x : ℝ in σ'..σ,
          (-deriv (DirichletCharacter.LFunction χ) ((x : ℂ) + T * I) / DirichletCharacter.LFunction χ ((x : ℂ) + T * I))
            * ((X : ℂ) ^ ((x : ℂ) + T * I) / (((x : ℂ) + T * I) * ((x : ℂ) + T * I + 1)))‖
      ≤ (M * X ^ σ / T ^ 2) * |σ - σ'| :=
        intervalIntegral.norm_integral_le_of_norm_le_const
          (fun x hx => hkey x (Set.uIoc_subset_uIcc hx))
    _ = (σ - σ') * (M * X ^ σ / T ^ 2) := by
        rw [abs_of_nonneg (by linarith)]; ring
set_option maxHeartbeats 1000000 in
open MeasureTheory in
lemma truncation_tail_bound (g : ℝ → ℂ) (hg : Integrable g) (C T : ℝ) (hT : 0 < T)
    (hbound : ∀ t : ℝ, t ≠ 0 → ‖g t‖ ≤ C / t ^ 2) :
    ‖(∫ t, g t) - ∫ t in (-T)..T, g t‖ ≤ 2 * C / T := by
  have hC : 0 ≤ C := by
    have h1 := hbound 1 one_ne_zero
    have h2 : (0:ℝ) ≤ ‖g 1‖ := norm_nonneg _
    have h3 : C / (1:ℝ) ^ 2 = C := by norm_num
    linarith [h3 ▸ h1]
  have tailR : ∀ h : ℝ → ℂ, (∀ x ∈ Set.Ioi T, ‖h x‖ ≤ C / x ^ 2) →
      ‖∫ x in Set.Ioi T, h x‖ ≤ C / T := by
    intro h hh
    have h1 := MeasureTheory.norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioi T)) h
    have hgi : Integrable (fun x : ℝ => C * x ^ (-2:ℝ)) (volume.restrict (Set.Ioi T)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul C
    have h2 : (∫ x in Set.Ioi T, ‖h x‖) ≤ ∫ x in Set.Ioi T, C * x ^ (-2:ℝ) := by
      apply MeasureTheory.integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun x => norm_nonneg _
      · exact hgi
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := lt_trans hT hx
        have e : x ^ (-2:ℝ) = ((x : ℝ) ^ (2:ℕ))⁻¹ := by
          rw [Real.rpow_neg hx0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
        rw [e, ← div_eq_mul_inv]
        exact hh x hx
    have h3 : ∫ x in Set.Ioi T, C * x ^ (-2:ℝ) = C / T := by
      rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT,
        show (-2:ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      ring
    linarith
  have hadd := MeasureTheory.integral_add_compl
    (measurableSet_Ioc : MeasurableSet (Set.Ioc (-T) T)) hg
  have hdiff : (∫ t, g t) - (∫ t in Set.Ioc (-T) T, g t) = ∫ t in (Set.Ioc (-T) T)ᶜ, g t := by
    rw [← hadd]; ring
  have hcompl : (Set.Ioc (-T) T)ᶜ = Set.Iic (-T) ∪ Set.Ioi T := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    push_neg
    constructor
    · intro hx
      by_cases h : -T < x
      · exact Or.inr (hx h)
      · exact Or.inl (by linarith [not_lt.mp h])
    · intro hx h1
      rcases hx with h | h
      · linarith
      · linarith
  have hdisj : Disjoint (Set.Iic (-T)) (Set.Ioi T) := Set.Iic_disjoint_Ioi (by linarith)
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), hdiff, hcompl,
    MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hg.integrableOn hg.integrableOn]
  have hleft : ‖∫ t in Set.Iic (-T), g t‖ ≤ C / T := by
    rw [← integral_comp_neg_Ioi]
    apply tailR
    intro x hx
    have hx0 : 0 < x := lt_trans hT hx
    have hb := hbound (-x) (by simpa using hx0.ne')
    rwa [show (-x) ^ 2 = x ^ 2 by ring] at hb
  have hright : ‖∫ t in Set.Ioi T, g t‖ ≤ C / T := by
    apply tailR
    intro x hx
    exact hbound x (ne_of_gt (lt_trans hT hx))
  calc ‖(∫ t in Set.Iic (-T), g t) + ∫ t in Set.Ioi T, g t‖
      ≤ ‖∫ t in Set.Iic (-T), g t‖ + ‖∫ t in Set.Ioi T, g t‖ := norm_add_le _ _
    _ ≤ C / T + C / T := add_le_add hleft hright
    _ = 2 * C / T := by ring
set_option maxHeartbeats 1000000 in
open MeasureTheory in
lemma shifted_line_integral_bound (F : ℝ → ℂ) (M Xσ σ' T : ℝ)
    (hM : 0 ≤ M) (hXσ : 0 ≤ Xσ) (hσ' : 3/4 ≤ σ') (hT : 0 ≤ T)
    (hpt : ∀ t : ℝ, t ∈ Set.Ioc (-T) T → ‖F t‖ ≤ M * Xσ / (σ' ^ 2 + t ^ 2)) :
    ‖∫ t in (-T)..T, F t‖ ≤ 6 * M * Xσ := by
  have hd1 : ∀ t : ℝ, (0:ℝ) < σ' ^ 2 + t ^ 2 := fun t => by nlinarith [sq_nonneg t]
  have hd2 : ∀ t : ℝ, (0:ℝ) < 1 + t ^ 2 := fun t => by nlinarith [sq_nonneg t]
  have hgcont : Continuous (fun t : ℝ => M * Xσ / (σ' ^ 2 + t ^ 2)) :=
    continuous_const.div (by fun_prop) (fun t => (hd1 t).ne')
  have hhcont : Continuous (fun t : ℝ => 16/9 * (M * Xσ) * (1 + t ^ 2)⁻¹) :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun t => (hd2 t).ne'))
  have step1 := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ T)
    (Filter.Eventually.of_forall hpt) (hgcont.intervalIntegrable (μ := volume) (-T) T)
  have step2 : (∫ t in (-T)..T, M * Xσ / (σ' ^ 2 + t ^ 2))
      ≤ ∫ t in (-T)..T, 16/9 * (M * Xσ) * (1 + t ^ 2)⁻¹ := by
    apply intervalIntegral.integral_mono_on (by linarith)
      (hgcont.intervalIntegrable (μ := volume) (-T) T) (hhcont.intervalIntegrable (μ := volume) (-T) T)
    intro t _
    have h9 : 9/16 * (1 + t ^ 2) ≤ σ' ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
    calc M * Xσ / (σ' ^ 2 + t ^ 2) ≤ M * Xσ / (9/16 * (1 + t ^ 2)) :=
          div_le_div_of_nonneg_left (mul_nonneg hM hXσ) (by nlinarith [hd2 t]) h9
      _ = 16/9 * (M * Xσ) * (1 + t ^ 2)⁻¹ := by
          field_simp
  have step3 : (∫ t in (-T)..T, 16/9 * (M * Xσ) * (1 + t ^ 2)⁻¹)
      = 16/9 * (M * Xσ) * ∫ t in (-T)..T, (1 + t ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
  have step4 : (∫ t in (-T)..T, (1 + t ^ 2)⁻¹) ≤ Real.pi := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    calc (∫ t in Set.Ioc (-T) T, (1 + t ^ 2)⁻¹)
        ≤ ∫ t : ℝ, (1 + t ^ 2)⁻¹ := by
          apply MeasureTheory.setIntegral_le_integral integrable_inv_one_add_sq
          exact Filter.Eventually.of_forall (fun t => by positivity)
      _ = Real.pi := integral_univ_inv_one_add_sq
  have h0 : 0 ≤ M * Xσ := mul_nonneg hM hXσ
  have hInn : (0:ℝ) ≤ ∫ t in (-T)..T, (1 + t ^ 2)⁻¹ := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t _
    positivity
  have step5 : 16/9 * (M * Xσ) * (∫ t in (-T)..T, (1 + t ^ 2)⁻¹) ≤ 6 * M * Xσ := by
    have hπ : Real.pi < 3.15 := Real.pi_lt_d2
    calc 16/9 * (M * Xσ) * (∫ t in (-T)..T, (1 + t ^ 2)⁻¹)
        ≤ 16/9 * (M * Xσ) * Real.pi := by
          apply mul_le_mul_of_nonneg_left step4 (by positivity)
      _ ≤ 6 * M * Xσ := by nlinarith [Real.pi_pos]
  linarith [step1, step2, step3.le, step3.ge, step5]
set_option maxHeartbeats 1000000 in
lemma integrand_pointwise_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (X σ' t M : ℝ) (hX : 0 < X) (hσ'0 : 0 < σ') (hM : 0 ≤ M)
    (hLL : ‖-deriv (DirichletCharacter.LFunction χ) ((σ' : ℂ) + t * I) / DirichletCharacter.LFunction χ ((σ' : ℂ) + t * I)‖ ≤ M) :
    ‖(-deriv (DirichletCharacter.LFunction χ) ((σ' : ℂ) + t * I) / DirichletCharacter.LFunction χ ((σ' : ℂ) + t * I))
        * ((X : ℂ) ^ ((σ' : ℂ) + t * I) / (((σ' : ℂ) + t * I) * ((σ' : ℂ) + t * I + 1)))‖
      ≤ M * X ^ σ' / (σ' ^ 2 + t ^ 2) := by
  have hknorm : ‖(X : ℂ) ^ ((σ' : ℂ) + t * I) / (((σ' : ℂ) + t * I) * ((σ' : ℂ) + t * I + 1))‖
      = X ^ σ' / (‖(σ' : ℂ) + t * I‖ * ‖(σ' : ℂ) + t * I + 1‖) := by
    rw [perron_kernel_norm X hX]; congr 1; simp
  have hden : σ' ^ 2 + t ^ 2 ≤ ‖(σ' : ℂ) + ↑t * I‖ * ‖(σ' : ℂ) + ↑t * I + 1‖ := by
    have e1 : ‖(σ' : ℂ) + ↑t * I‖ = Real.sqrt (σ' ^ 2 + t ^ 2) := Complex.norm_add_mul_I σ' t
    have e2 : (σ' : ℂ) + ↑t * I + 1 = ((σ' + 1 : ℝ) : ℂ) + ↑t * I := by push_cast; ring
    have e3 : ‖(σ' : ℂ) + ↑t * I + 1‖ = Real.sqrt ((σ' + 1) ^ 2 + t ^ 2) := by
      rw [e2]; exact Complex.norm_add_mul_I _ _
    rw [e1, e3]
    have h4 : Real.sqrt (σ' ^ 2 + t ^ 2) ≤ Real.sqrt ((σ' + 1) ^ 2 + t ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    calc σ' ^ 2 + t ^ 2 = Real.sqrt (σ' ^ 2 + t ^ 2) * Real.sqrt (σ' ^ 2 + t ^ 2) :=
          (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ Real.sqrt (σ' ^ 2 + t ^ 2) * Real.sqrt ((σ' + 1) ^ 2 + t ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)
  have hσt : (0:ℝ) < σ' ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
  rw [norm_mul, hknorm]
  calc ‖-deriv (DirichletCharacter.LFunction χ) ((σ' : ℂ) + ↑t * I) / DirichletCharacter.LFunction χ ((σ' : ℂ) + ↑t * I)‖
        * (X ^ σ' / (‖(σ' : ℂ) + ↑t * I‖ * ‖(σ' : ℂ) + ↑t * I + 1‖))
      ≤ M * (X ^ σ' / (σ' ^ 2 + t ^ 2)) := by
        apply mul_le_mul hLL ?_ (by positivity) hM
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hX.le _) hσt hden
    _ = M * X ^ σ' / (σ' ^ 2 + t ^ 2) := by ring
set_option maxHeartbeats 1000000 in
open MeasureTheory in
lemma rectangle_assembly (S : ℂ) (G : ℂ → ℂ) (σ' σ T Ct Cc Cs : ℝ)
    (h1 : S = (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, G ((σ : ℂ) + t * Complex.I))
    (h2 : ‖(∫ t : ℝ, G ((σ : ℂ) + t * Complex.I))
        - ∫ t in (-T)..T, G ((σ : ℂ) + t * Complex.I)‖ ≤ Ct)
    (h3 : (∫ x in σ'..σ, G ((x:ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        - (∫ x in σ'..σ, G ((x:ℂ) + ((T:ℝ) : ℂ) * Complex.I))
        + Complex.I • (∫ y in (-T)..T, G ((σ:ℂ) + (y:ℂ) * Complex.I))
        - Complex.I • (∫ y in (-T)..T, G ((σ':ℂ) + (y:ℂ) * Complex.I)) = 0)
    (h4 : ‖∫ x in σ'..σ, G ((x:ℂ) + ((T:ℝ) : ℂ) * Complex.I)‖ ≤ Cc)
    (h5 : ‖∫ x in σ'..σ, G ((x:ℂ) + ((-T:ℝ) : ℂ) * Complex.I)‖ ≤ Cc)
    (h6 : ‖∫ y in (-T)..T, G ((σ':ℂ) + (y:ℂ) * Complex.I)‖ ≤ Cs) :
    ‖S‖ ≤ (Cs + 2 * Cc + Ct) / (2 * Real.pi) := by
  set Full := ∫ t : ℝ, G ((σ : ℂ) + t * Complex.I) with hFull
  set R := ∫ y in (-T)..T, G ((σ:ℂ) + (y:ℂ) * Complex.I) with hRdef
  set L := ∫ y in (-T)..T, G ((σ':ℂ) + (y:ℂ) * Complex.I) with hLdef
  set Btm := ∫ x in σ'..σ, G ((x:ℂ) + ((-T:ℝ) : ℂ) * Complex.I) with hBdef
  set Top := ∫ x in σ'..σ, G ((x:ℂ) + ((T:ℝ) : ℂ) * Complex.I) with hTdef
  rw [smul_eq_mul, smul_eq_mul] at h3
  have h7 : Complex.I * R = Complex.I * L + (Top - Btm) := by linear_combination h3
  have hR : ‖R‖ ≤ Cs + 2 * Cc := by
    have h8 : ‖Complex.I * R‖ = ‖R‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    have h9 : ‖Complex.I * L‖ = ‖L‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖R‖ = ‖Complex.I * R‖ := h8.symm
      _ = ‖Complex.I * L + (Top - Btm)‖ := by rw [h7]
      _ ≤ ‖Complex.I * L‖ + ‖Top - Btm‖ := norm_add_le (Complex.I * L) (Top - Btm)
      _ ≤ ‖L‖ + (‖Top‖ + ‖Btm‖) := by
          rw [h9]
          exact add_le_add le_rfl (norm_sub_le Top Btm)
      _ ≤ Cs + (Cc + Cc) := add_le_add h6 (add_le_add h4 h5)
      _ = Cs + 2 * Cc := by ring
  have hfull : ‖Full‖ ≤ Cs + 2 * Cc + Ct := by
    have hsplit : Full = (Full - R) + R := by ring
    calc ‖Full‖ = ‖(Full - R) + R‖ := by rw [← hsplit]
      _ ≤ ‖Full - R‖ + ‖R‖ := norm_add_le (Full - R) R
      _ ≤ Ct + (Cs + 2 * Cc) := add_le_add h2 hR
      _ = Cs + 2 * Cc + Ct := by ring
  have hnrm : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  have h2π : (0:ℝ) < 2 * Real.pi := by positivity
  rw [h1, norm_mul, hnrm]
  calc 1 / (2 * Real.pi) * ‖Full‖ = ‖Full‖ / (2 * Real.pi) := by ring
    _ ≤ (Cs + 2 * Cc + Ct) / (2 * Real.pi) := by gcongr
set_option maxHeartbeats 1000000 in
lemma LFunction_ne_zero_in_strip (hOMAStop1 : _root_.OMAStop1) (ε : ℝ) (hε0 : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
    ∀ T : ℝ, 0 ≤ T → ∀ s : ℂ, |s.im| ≤ T →
    1 - c * ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20) / 2 ≤ s.re →
    DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨c, hc0, hc⟩ := (contour_zero_distance (hOMAStop1 := hOMAStop1)) ε hε0
  refine ⟨c, hc0, ?_⟩
  intro N _ χ hχ1 T hT0 s hsim hsre hzero
  have hN1r : (1:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hkey := hc N χ hχ1 T hT0 s hsim hsre s hzero (by simp)
  have hLT : (0:ℝ) < Real.log ((N:ℝ)*(4*(T+1)+7)) + 20 := by
    have : (0:ℝ) ≤ Real.log ((N:ℝ)*(4*(T+1)+7)) := Real.log_nonneg (by nlinarith)
    linarith
  have hg0 : (0:ℝ) < c * ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20) / 2 := by
    have hNe : (0:ℝ) < ((N:ℝ))^(-ε) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  simp only [sub_self, norm_zero] at hkey
  linarith
set_option maxHeartbeats 1000000 in
lemma contour_combined (hOMAStop1 : _root_.OMAStop1) (ε : ℝ) (hε0 : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 1 ≤ C ∧
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
    ∀ T : ℝ, 0 ≤ T → ∀ s : ℂ, |s.im| ≤ T →
    1 - c * ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20) / 2 ≤ s.re →
    DirichletCharacter.LFunction χ s ≠ 0 ∧
    (s.re ≤ 1 + c * ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20) →
      ‖logDeriv (DirichletCharacter.LFunction χ) s‖
        ≤ C * ((N:ℝ))^ε * (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20)^2) := by
  obtain ⟨c₁, hc₁0, hzf⟩ := (LFunction_ne_zero_in_strip (hOMAStop1 := hOMAStop1)) ε hε0
  obtain ⟨c₂, C, hc₂0, hc₂12, hC1, hLL⟩ := (contour_logDeriv_bound (hOMAStop1 := hOMAStop1)) ε hε0
  refine ⟨min c₁ c₂, C, lt_min hc₁0 hc₂0, le_trans (min_le_right _ _) hc₂12, hC1, ?_⟩
  intro N _ χ hχ1 T hT0 s hsim hsre
  have hN1r : (1:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hNe : (0:ℝ) < ((N:ℝ))^(-ε) := Real.rpow_pos_of_pos (by linarith) _
  have hLT : (0:ℝ) < Real.log ((N:ℝ)*(4*(T+1)+7)) + 20 := by
    have : (0:ℝ) ≤ Real.log ((N:ℝ)*(4*(T+1)+7)) := Real.log_nonneg (by nlinarith)
    linarith
  have hfac : (0:ℝ) < ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20) := by positivity
  have hmono1 : min c₁ c₂ * ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20)
      ≤ c₁ * ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20) := by
    apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hNe.le) hLT.le
  have hmono2 : min c₁ c₂ * ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20)
      ≤ c₂ * ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20) := by
    apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hNe.le) hLT.le
  constructor
  · exact hzf N χ hχ1 T hT0 s hsim (by linarith)
  · intro hsre2
    exact hLL N χ hχ1 T hT0 s hsim (by linarith) (by linarith)
set_option maxHeartbeats 1000000 in
lemma neg_logDeriv_norm_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
    ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
      = ‖logDeriv (DirichletCharacter.LFunction χ) s‖ := by
  rw [logDeriv_apply, neg_div, norm_neg]
set_option maxHeartbeats 1000000 in
lemma strip_numerics (c Ne LT : ℝ) (hc0 : 0 < c) (hc12 : c ≤ 1/2)
    (hNe0 : 0 < Ne) (hNe1 : Ne ≤ 1) (hLT : 20 ≤ LT) :
    0 < c * Ne / LT ∧ c * Ne / LT ≤ 1/40 ∧ 3/4 ≤ 1 - c * Ne / LT / 2 ∧
      1 < 1 + c * Ne / LT ∧ 1 - c * Ne / LT / 2 ≤ 1 + c * Ne / LT ∧ 1 + c * Ne / LT ≤ 2 := by
  have hLT0 : (0:ℝ) < LT := by linarith
  have hg0 : 0 < c * Ne / LT := by positivity
  have hgle : c * Ne / LT ≤ 1/40 := by
    rw [div_le_iff₀ hLT0]
    nlinarith
  refine ⟨hg0, hgle, by linarith, by linarith, by linarith, by linarith⟩
set_option maxHeartbeats 1000000 in
lemma strip_point_M_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (M T rlo rhi : ℝ)
    (hcc : ∀ s : ℂ, |s.im| ≤ T → rlo ≤ s.re → s.re ≤ rhi →
      ‖logDeriv (DirichletCharacter.LFunction χ) s‖ ≤ M)
    (x t : ℝ) (hx1 : rlo ≤ x) (hx2 : x ≤ rhi) (ht : |t| ≤ T) :
    ‖-deriv (DirichletCharacter.LFunction χ) ((x:ℂ) + t * I) / DirichletCharacter.LFunction χ ((x:ℂ) + t * I)‖
      ≤ M := by
  rw [neg_logDeriv_norm_eq]
  apply hcc
  · simpa using ht
  · simpa using hx1
  · simpa using hx2
set_option maxHeartbeats 1000000 in
lemma rpow_shift_as_exp (X g : ℝ) (hX : 0 < X) :
    X ^ (1 - g / 2 : ℝ) = X * Real.exp (-(g / 2) * Real.log X) := by
  rw [Real.rpow_sub hX, Real.rpow_one, Real.rpow_def_of_pos hX, div_eq_mul_inv, ← Real.exp_neg]
  congr 1
  ring
set_option maxHeartbeats 1000000 in
theorem psi_smooth_bound_skeleton {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (S : ℂ) (X : ℝ) (hX : 1 < X) (σ' σ T M B : ℝ)
    (hσ'34 : 3/4 ≤ σ') (hσ'σ : σ' ≤ σ) (hT : 0 < T) (hM : 0 ≤ M)
    (hrep : S = (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, G' χ X ((σ : ℂ) + t * I))
    (htail : ‖(∫ t : ℝ, G' χ X ((σ : ℂ) + t * I))
        - ∫ t in (-T)..T, G' χ X ((σ : ℂ) + t * I)‖ ≤ 2 * (B * X ^ σ) / T)
    (hconnT : ‖∫ x in σ'..σ, G' χ X ((x:ℂ) + ((T : ℝ) : ℂ) * I)‖
      ≤ (σ - σ') * (M * X ^ σ / T ^ 2))
    (hconnB : ‖∫ x in σ'..σ, G' χ X ((x:ℂ) + ((-T : ℝ) : ℂ) * I)‖
      ≤ (σ - σ') * (M * X ^ σ / T ^ 2))
    (hline : ‖∫ y in (-T)..T, G' χ X ((σ':ℂ) + (y:ℂ) * I)‖ ≤ 6 * M * X ^ σ')
    (hzf : ∀ s : ℂ, |s.im| ≤ T → σ' ≤ s.re → DirichletCharacter.LFunction χ s ≠ 0) :
    ‖S‖ ≤ (6 * M * X ^ σ' + 2 * ((σ - σ') * (M * X ^ σ / T ^ 2)) + 2 * (B * X ^ σ) / T)
      / (2 * Real.pi) := by
  have hX0 : (0:ℝ) < X := by linarith

  have hzre : ((σ' : ℂ) + ((-T : ℝ) : ℂ) * I).re = σ' := by simp
  have hzim : ((σ' : ℂ) + ((-T : ℝ) : ℂ) * I).im = -T := by simp
  have hwre : ((σ : ℂ) + ((T : ℝ) : ℂ) * I).re = σ := by simp
  have hwim : ((σ : ℂ) + ((T : ℝ) : ℂ) * I).im = T := by simp
  have hrect : Complex.reProdIm (Set.uIcc σ' σ) (Set.uIcc (-T) T)
      ⊆ {s : ℂ | 0 < s.re ∧ DirichletCharacter.LFunction χ s ≠ 0} := by
    intro s hs
    rw [Complex.mem_reProdIm] at hs
    obtain ⟨hre, him⟩ := hs
    rw [Set.uIcc_of_le hσ'σ] at hre
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at him
    have h1 : σ' ≤ s.re := hre.1
    have h2 : |s.im| ≤ T := abs_le.mpr ⟨him.1, him.2⟩
    exact ⟨by linarith, hzf s h2 h1⟩
  have h3' := smoothed_integrand_rect_zero χ hχ X hX0
    ((σ' : ℂ) + ((-T : ℝ) : ℂ) * I) ((σ : ℂ) + ((T : ℝ) : ℂ) * I)
    (by rw [hzre, hzim, hwre, hwim]; exact hrect)
  rw [hzre, hzim, hwre, hwim] at h3'
  exact rectangle_assembly S (G' χ X) σ' σ T (2 * (B * X ^ σ) / T)
    ((σ - σ') * (M * X ^ σ / T ^ 2)) (6 * M * X ^ σ') hrep htail h3'
    hconnT hconnB
    hline
open DirichletCharacter Complex Metric MeasureTheory
set_option maxHeartbeats 1000000 in
open ArithmeticFunction in
lemma neg_logDeriv_quantitative {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (t : ℝ) :
    ‖-deriv (DirichletCharacter.LFunction χ) ((σ:ℂ) + t * I) / DirichletCharacter.LFunction χ ((σ:ℂ) + t * I)‖
      ≤ 6 / (σ - 1) ^ 2 := by
  have hre : ((σ:ℂ) + t * I).re = σ := by simp
  have hs : 1 < ((σ:ℂ) + t * I).re := by rw [hre]; exact hσ1
  rw [neg_logDeriv_LFunction_eq χ hs]
  have hsummable : Summable (fun n : ℕ =>
      ‖LSeries.term (fun n : ℕ => χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ)) ((σ:ℂ) + t * I) n‖) :=
    summable_norm_iff.mpr (LSeriesSummable_twist_vonMangoldt χ hs)
  have hmaj : Summable (fun n : ℕ => (2 / (σ - 1)) * (1 / (n : ℝ) ^ ((σ + 1) / 2))) :=
    (Real.summable_one_div_nat_rpow.mpr (by linarith)).mul_left _
  have hterm : ∀ n : ℕ,
      ‖LSeries.term (fun n : ℕ => χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ)) ((σ:ℂ) + t * I) n‖
        ≤ (2 / (σ - 1)) * (1 / (n : ℝ) ^ ((σ + 1) / 2)) := by
    intro n
    rw [LSeries.norm_term_eq, hre]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [if_pos rfl]
      positivity
    · have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      have hn0 : (0:ℝ) < (n:ℝ) := by linarith
      rw [if_neg hn.ne']
      have h1 : ‖χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ)‖ ≤ vonMangoldt n := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg vonMangoldt_nonneg]
        calc ‖χ (n : ZMod N)‖ * vonMangoldt n ≤ 1 * vonMangoldt n :=
              mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) vonMangoldt_nonneg
          _ = vonMangoldt n := one_mul _
      have h2 : vonMangoldt n ≤ Real.log n := vonMangoldt_le_log
      have h3 : Real.log n ≤ (2 / (σ - 1)) * (n:ℝ) ^ ((σ - 1) / 2) := by
        have := Real.log_le_rpow_div hn0.le (by linarith : (0:ℝ) < (σ - 1) / 2)
        calc Real.log n ≤ (n:ℝ) ^ ((σ - 1) / 2) / ((σ - 1) / 2) := this
          _ = (2 / (σ - 1)) * (n:ℝ) ^ ((σ - 1) / 2) := by
              field_simp
      have h4 : (n:ℝ) ^ ((σ - 1) / 2) / (n:ℝ) ^ σ = 1 / (n:ℝ) ^ ((σ + 1) / 2) := by
        rw [← Real.rpow_sub hn0, one_div, ← Real.rpow_neg hn0.le]
        congr 1
        ring
      calc ‖χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ)‖ / (n : ℝ) ^ σ
          ≤ Real.log n / (n : ℝ) ^ σ := by
            apply div_le_div_of_nonneg_right (le_trans h1 h2) (Real.rpow_pos_of_pos hn0 σ).le
        _ ≤ ((2 / (σ - 1)) * (n:ℝ) ^ ((σ - 1) / 2)) / (n : ℝ) ^ σ := by
            apply div_le_div_of_nonneg_right h3 (Real.rpow_pos_of_pos hn0 σ).le
        _ = (2 / (σ - 1)) * ((n:ℝ) ^ ((σ - 1) / 2) / (n:ℝ) ^ σ) := by ring
        _ = (2 / (σ - 1)) * (1 / (n : ℝ) ^ ((σ + 1) / 2)) := by rw [h4]
  calc ‖LSeries (fun n : ℕ => χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ)) ((σ:ℂ) + t * I)‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ)) ((σ:ℂ) + t * I) n‖ :=
        norm_tsum_le_tsum_norm hsummable
    _ ≤ ∑' n : ℕ, (2 / (σ - 1)) * (1 / (n : ℝ) ^ ((σ + 1) / 2)) :=
        hsummable.tsum_le_tsum hterm hmaj
    _ = (2 / (σ - 1)) * ∑' n : ℕ, 1 / (n : ℝ) ^ ((σ + 1) / 2) := tsum_mul_left
    _ ≤ (2 / (σ - 1)) * (((σ + 1) / 2) / (((σ + 1) / 2) - 1)) := by
        apply mul_le_mul_of_nonneg_left (tsum_one_div_nat_rpow_le _ (by linarith)) (by positivity)
    _ ≤ 6 / (σ - 1) ^ 2 := by
        have hσ1' : (0:ℝ) < σ - 1 := by linarith
        have heq : (2 / (σ - 1)) * (((σ + 1) / 2) / (((σ + 1) / 2) - 1))
            = (2 * (σ + 1)) / (σ - 1) ^ 2 := by
          rw [show ((σ + 1) / 2) - 1 = (σ - 1) / 2 by ring]
          field_simp
        rw [heq]
        gcongr
        linarith
set_option maxHeartbeats 1000000 in
lemma sigma_line_tail_quantitative {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (X σ : ℝ) (hX : 0 < X) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    ∀ t : ℝ, t ≠ 0 →
      ‖G' χ X ((σ:ℂ) + t * I)‖ ≤ ((6 / (σ - 1) ^ 2) * X ^ σ) / t ^ 2 := by
  intro t ht
  have him : ((σ:ℂ) + t * I).im = t := by simp
  have hre : ((σ:ℂ) + t * I).re = σ := by simp
  have hkd := perron_kernel_decay X hX ((σ:ℂ) + t * I) (by rw [him]; exact ht)
  rw [hre, him] at hkd
  have hq := neg_logDeriv_quantitative χ σ hσ1 hσ2 t
  have hq0 : (0:ℝ) ≤ 6 / (σ - 1) ^ 2 := by positivity
  rw [G', norm_mul]
  calc ‖-deriv (DirichletCharacter.LFunction χ) ((σ:ℂ) + t * I) / DirichletCharacter.LFunction χ ((σ:ℂ) + t * I)‖
        * ‖(X:ℂ) ^ ((σ:ℂ) + t * I) / (((σ:ℂ) + t * I) * ((σ:ℂ) + t * I + 1))‖
      ≤ (6 / (σ - 1) ^ 2) * (X ^ σ / t ^ 2) := mul_le_mul hq hkd (norm_nonneg _) hq0
    _ = ((6 / (σ - 1) ^ 2) * X ^ σ) / t ^ 2 := by ring
set_option maxHeartbeats 1000000 in
theorem psi_smooth_bound_quantitative (hOMAStop1 : _root_.OMAStop1) (hOMAStop3 : _root_.OMAStop3) (hOMAStop4 : _root_.OMAStop4) (ε : ℝ) (hε0 : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 1 ≤ C ∧
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
    ∀ X : ℝ, 1 < X → ∀ T : ℝ, 0 < T →
    ‖∑ n ∈ Finset.range (⌊X⌋₊ + 1),
        χ (n : ZMod N) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (1 - (n : ℝ) / X)‖
      ≤ (6 * (C * ((N:ℝ))^ε * (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20)^2)
            * X ^ (1 - c * ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20) / 2)
          + 2 * (((1 + c * ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20))
                - (1 - c * ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20) / 2))
              * ((C * ((N:ℝ))^ε * (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20)^2)
                * X ^ (1 + c * ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20)) / T ^ 2))
          + 2 * ((6 / (c * ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20)) ^ 2)
              * X ^ (1 + c * ((N:ℝ))^(-ε) / (Real.log ((N:ℝ)*(4*(T+1)+7)) + 20))) / T)
        / (2 * Real.pi) := by
  obtain ⟨c, C, hc0, hc12, hC1, hcc⟩ := (contour_combined (hOMAStop1 := hOMAStop1)) ε hε0
  refine ⟨c, C, hc0, hc12, hC1, ?_⟩
  intro N _ χ hχ X hX T hT
  have hX0 : (0:ℝ) < X := by linarith
  have hN1r : (1:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hNe0 : (0:ℝ) < ((N:ℝ))^(-ε) := Real.rpow_pos_of_pos (by linarith) _
  have hNe1 : ((N:ℝ))^(-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1r (by linarith)
  set LT := Real.log ((N:ℝ)*(4*(T+1)+7)) + 20 with hLTdef
  have hLT20 : (20:ℝ) ≤ LT := by
    rw [hLTdef]
    have : (0:ℝ) ≤ Real.log ((N:ℝ)*(4*(T+1)+7)) := Real.log_nonneg (by nlinarith)
    linarith
  obtain ⟨hg0, hg40, hσ'34, hσ1, hσ'σ, hσ2⟩ :=
    strip_numerics c (((N:ℝ))^(-ε)) LT hc0 hc12 hNe0 hNe1 hLT20
  set g := c * ((N:ℝ))^(-ε) / LT with hgdef
  set σ' := 1 - g / 2 with hσ'def
  set σ := 1 + g with hσdef
  set M := C * ((N:ℝ))^ε * LT^2 with hMdef
  have hM0 : (0:ℝ) ≤ M := by rw [hMdef]; positivity
  have hccM : ∀ s : ℂ, |s.im| ≤ T → σ' ≤ s.re → s.re ≤ σ →
      ‖logDeriv (DirichletCharacter.LFunction χ) s‖ ≤ M := by
    intro s him hre1 hre2
    exact ((hcc N χ hχ T hT.le s him hre1).2 hre2)
  have hzf : ∀ s : ℂ, |s.im| ≤ T → σ' ≤ s.re → DirichletCharacter.LFunction χ s ≠ 0 := by
    intro s him hre
    exact (hcc N χ hχ T hT.le s him hre).1
  have hσm1 : σ - 1 = g := by rw [hσdef]; ring
  have hrep : (∑ n ∈ Finset.range (⌊X⌋₊ + 1),
      χ (n : ZMod N) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (1 - (n : ℝ) / X))
      = (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, G' χ X ((σ : ℂ) + t * I) := by
    rw [(smoothed_perron_LFunction (hOMAStop3 := hOMAStop3) (hOMAStop4 := hOMAStop4)) χ X hX σ hσ1, perron_integrand_reshape]
    rfl
  have htail : ‖(∫ t : ℝ, G' χ X ((σ : ℂ) + t * I))
      - ∫ t in (-T)..T, G' χ X ((σ : ℂ) + t * I)‖ ≤ 2 * ((6 / g ^ 2) * X ^ σ) / T := by
    have hq := sigma_line_tail_quantitative χ X σ hX0 hσ1 hσ2
    have := truncation_tail_bound _ (integrand_integrable_on_line χ hχ X hX0 σ hσ1)
      ((6 / (σ - 1) ^ 2) * X ^ σ) T hT (fun t ht => hq t ht)
    rwa [hσm1] at this
  have hMseg : ∀ tt : ℝ, |tt| ≤ T → ∀ x ∈ Set.uIcc σ' σ,
      ‖-deriv (DirichletCharacter.LFunction χ) ((x:ℂ) + tt * I) / DirichletCharacter.LFunction χ ((x:ℂ) + tt * I)‖ ≤ M := by
    intro tt httT x hx
    rw [Set.uIcc_of_le hσ'σ] at hx
    exact strip_point_M_bound χ M T σ' σ hccM x tt hx.1 hx.2 httT
  have hconnT : ‖∫ x in σ'..σ, G' χ X ((x:ℂ) + ((T : ℝ) : ℂ) * I)‖
      ≤ (σ - σ') * (M * X ^ σ / T ^ 2) :=
    horizontal_connector_bound χ X hX.le σ' σ T M hσ'σ hT.ne' hM0
      (hMseg T (by rw [abs_of_pos hT]))
  have hconnB : ‖∫ x in σ'..σ, G' χ X ((x:ℂ) + ((-T : ℝ) : ℂ) * I)‖
      ≤ (σ - σ') * (M * X ^ σ / T ^ 2) := by
    have hb := horizontal_connector_bound χ X hX.le σ' σ (-T) M hσ'σ
      (by simpa using hT.ne') hM0 (hMseg (-T) (by rw [abs_neg, abs_of_pos hT]))
    rwa [neg_sq] at hb
  have hline : ‖∫ y in (-T)..T, G' χ X ((σ':ℂ) + (y:ℂ) * I)‖ ≤ 6 * M * X ^ σ' := by
    apply shifted_line_integral_bound _ M (X ^ σ') σ' T hM0 (Real.rpow_nonneg hX0.le _) hσ'34 hT.le
    intro t ht
    have htT : |t| ≤ T := by
      rw [abs_le]
      exact ⟨ht.1.le, ht.2⟩
    exact integrand_pointwise_bound χ X σ' t M hX0 (by linarith) hM0
      (strip_point_M_bound χ M T σ' σ hccM σ' t le_rfl hσ'σ htT)
  exact psi_smooth_bound_skeleton χ hχ _ X hX σ' σ T M (6 / g ^ 2) hσ'34 hσ'σ hT hM0
    hrep htail hconnT hconnB hline hzf
set_option maxHeartbeats 1000000 in
lemma LT_bounds_at_exp (B : ℝ) (hB : 1 ≤ B) :
    ∀ u : ℝ, (4*B + 23)^2 ≤ u → ∀ Nr : ℝ, 1 ≤ Nr → Nr ≤ u ^ (2*B : ℝ) →
    u ≤ Real.log (Nr * (4*(Real.exp u + 1) + 7)) + 20 ∧
    Real.log (Nr * (4*(Real.exp u + 1) + 7)) + 20 ≤ 2*u := by
  intro u hu Nr hNr1 hNru
  have hB0 : (0:ℝ) < B := by linarith
  have hu0 : (0:ℝ) < u := lt_of_lt_of_le (by nlinarith) hu
  have hu1 : (1:ℝ) ≤ u := le_trans (by nlinarith) hu
  have hexp0 : (0:ℝ) < Real.exp u := Real.exp_pos u
  have harg0 : (0:ℝ) < Nr * (4*(Real.exp u + 1) + 7) := by positivity
  constructor
  ·
    have h1 : Real.exp u ≤ Nr * (4*(Real.exp u + 1) + 7) := by nlinarith
    have h2 := Real.log_le_log hexp0 h1
    rw [Real.log_exp] at h2
    linarith
  ·
    have hsplit : Real.log (Nr * (4*(Real.exp u + 1) + 7))
        = Real.log Nr + Real.log (4*(Real.exp u + 1) + 7) := by
      rw [Real.log_mul (by linarith) (by positivity)]
    have hlogNr : Real.log Nr ≤ 4 * B * u ^ ((1:ℝ)/2) := by
      have h3 : Real.log Nr ≤ Real.log (u ^ (2*B : ℝ)) := Real.log_le_log (by linarith) hNru
      rw [Real.log_rpow hu0] at h3
      have h4 : Real.log u ≤ u ^ ((1:ℝ)/2) / ((1:ℝ)/2) :=
        Real.log_le_rpow_div hu0.le (by norm_num)
      have h5 : u ^ ((1:ℝ)/2) / ((1:ℝ)/2) = 2 * u ^ ((1:ℝ)/2) := by ring
      rw [h5] at h4
      have hlogu0 : (0:ℝ) ≤ Real.log u := Real.log_nonneg hu1
      calc Real.log Nr ≤ 2*B * Real.log u := h3
        _ ≤ 2*B * (2 * u ^ ((1:ℝ)/2)) := by
            apply mul_le_mul_of_nonneg_left h4 (by linarith)
        _ = 4 * B * u ^ ((1:ℝ)/2) := by ring
    have hlogT : Real.log (4*(Real.exp u + 1) + 7) ≤ 3 + u := by
      have h6 : 4*(Real.exp u + 1) + 7 ≤ 15 * Real.exp u := by
        nlinarith [Real.one_le_exp (le_of_lt hu0)]
      have h7 := Real.log_le_log (by positivity) h6
      rw [Real.log_mul (by norm_num) hexp0.ne', Real.log_exp] at h7
      have h8 : Real.log 15 ≤ 3 := by
        have h9 : (15:ℝ) ≤ Real.exp 3 := by
          have h10 : (2.7:ℝ) ≤ Real.exp 1 := by
            have := Real.exp_one_gt_d9
            linarith
          calc (15:ℝ) ≤ 2.7^3 := by norm_num
            _ ≤ (Real.exp 1)^3 := pow_le_pow_left₀ (by norm_num) h10 3
            _ = Real.exp 3 := by
                rw [← Real.exp_one_rpow 3]
                norm_num
        calc Real.log 15 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h9
          _ = 3 := Real.log_exp 3
      linarith
    have hsq : (4*B + 23) ≤ u ^ ((1:ℝ)/2) := by
      have h11 : ((4*B + 23)^2) ^ ((1:ℝ)/2) ≤ u ^ ((1:ℝ)/2) :=
        Real.rpow_le_rpow (by positivity) hu (by norm_num)
      rwa [show ((4*B + 23):ℝ)^2 = (4*B+23)*(4*B+23) by ring,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul_self (by linarith)] at h11
    have hsqu : u ^ ((1:ℝ)/2) * u ^ ((1:ℝ)/2) = u := by
      rw [← Real.rpow_add hu0]
      norm_num
    have hsqnn : (0:ℝ) ≤ u ^ ((1:ℝ)/2) := Real.rpow_nonneg hu0.le _
    have hsq1 : (1:ℝ) ≤ u ^ ((1:ℝ)/2) := by nlinarith

    have hmain : 4 * B * u ^ ((1:ℝ)/2) + 23 ≤ u := by
      have h12 : (4*B + 23) * u ^ ((1:ℝ)/2) ≤ u := by
        calc (4*B + 23) * u ^ ((1:ℝ)/2) ≤ u ^ ((1:ℝ)/2) * u ^ ((1:ℝ)/2) := by
              apply mul_le_mul_of_nonneg_right hsq hsqnn
          _ = u := hsqu
      nlinarith
    rw [hsplit]
    linarith
set_option maxHeartbeats 1000000 in
lemma rate_g_bounds (c u LT Ne : ℝ) (hc0 : 0 < c) (hc12 : c ≤ 1/2)
    (hu1 : 1 ≤ u) (hLTlo : u ≤ LT) (hLThi : LT ≤ 2*u)
    (hNe_lo : u ^ (-(1:ℝ)/2) ≤ Ne) (hNe_hi : Ne ≤ 1) :
    (c/2) * u ^ ((1:ℝ)/2) ≤ (c * Ne / LT) * (u * u) ∧ (c * Ne / LT) * (u * u) ≤ u/2 := by
  have hu0 : (0:ℝ) < u := by linarith
  have hLT0 : (0:ℝ) < LT := by linarith
  have hNe0 : (0:ℝ) < Ne := lt_of_lt_of_le (Real.rpow_pos_of_pos hu0 _) hNe_lo
  have hu2 : u * u = u ^ ((2:ℕ):ℝ) := by
    rw [Real.rpow_natCast]
    ring
  have e1 : u ^ ((1:ℝ)/2) * u = u ^ ((3:ℝ)/2) := by
    nth_rewrite 2 [show u = u ^ (1:ℝ) from (Real.rpow_one u).symm]
    rw [← Real.rpow_add hu0]
    norm_num
  have e2 : u ^ (-(1:ℝ)/2) * (u * u) = u ^ ((3:ℝ)/2) := by
    rw [hu2, ← Real.rpow_add hu0]
    norm_num
  constructor
  ·
    rw [show (c * Ne / LT) * (u * u) = (c * Ne * (u * u)) / LT from by ring,
        le_div_iff₀ hLT0]
    have h1 : (c/2) * u ^ ((1:ℝ)/2) * LT ≤ (c/2) * u ^ ((1:ℝ)/2) * (2*u) := by
      apply mul_le_mul_of_nonneg_left hLThi (by positivity)
    have h2 : (c/2) * u ^ ((1:ℝ)/2) * (2*u) = c * (u ^ ((1:ℝ)/2) * u) := by ring
    have h3 : u ^ ((3:ℝ)/2) ≤ Ne * (u * u) := by
      calc u ^ ((3:ℝ)/2) = u ^ (-(1:ℝ)/2) * (u * u) := e2.symm
        _ ≤ Ne * (u * u) := by
            apply mul_le_mul_of_nonneg_right hNe_lo (by positivity)
    have h4 : c * (u ^ ((1:ℝ)/2) * u) ≤ c * (Ne * (u * u)) := by
      apply mul_le_mul_of_nonneg_left _ hc0.le
      rw [e1]
      exact h3
    calc (c/2) * u ^ ((1:ℝ)/2) * LT ≤ c * (u ^ ((1:ℝ)/2) * u) := by linarith
      _ ≤ c * (Ne * (u * u)) := h4
      _ = c * Ne * (u * u) := by ring
  ·
    have h5 : c * Ne / LT ≤ c / u := by
      have h5a : c * Ne / LT ≤ c / LT := by
        apply div_le_div_of_nonneg_right _ hLT0.le
        nlinarith
      have h5b : c / LT ≤ c / u := div_le_div_of_nonneg_left hc0.le hu0 hLTlo
      linarith
    have h6 : (c / u) * (u * u) = c * u := by
      field_simp
    calc (c * Ne / LT) * (u * u) ≤ (c / u) * (u * u) := by
          apply mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = c * u := h6
      _ ≤ u/2 := by nlinarith
set_option maxHeartbeats 1000000 in
lemma poly_exp_absorption (c C K : ℝ) (hc0 : 0 < c) (hc12 : c ≤ 1/2)
    (hC0 : 0 ≤ C) (hK0 : 0 ≤ K) :
    ∀ u : ℝ, max ((80/c)^4) 256 ≤ u →
      C * u ^ ((5:ℝ)/2) * Real.exp (-((c/4) * u ^ ((1:ℝ)/2)))
        + K * u ^ (3:ℝ) * Real.exp (-(u/2))
      ≤ (C + K) * Real.exp (-((c/8) * u ^ ((1:ℝ)/2))) := by
  intro u hu
  have hu256 : (256:ℝ) ≤ u := le_trans (le_max_right _ _) hu
  have hu80c : (80/c)^4 ≤ u := le_trans (le_max_left _ _) hu
  have hu0 : (0:ℝ) < u := by linarith
  have hu1 : (1:ℝ) ≤ u := by linarith
  have hs0 : (0:ℝ) < u ^ ((1:ℝ)/2) := Real.rpow_pos_of_pos hu0 _
  have hq0 : (0:ℝ) < u ^ ((1:ℝ)/4) := Real.rpow_pos_of_pos hu0 _

  have hlogu : Real.log u ≤ 4 * u ^ ((1:ℝ)/4) := by
    have := Real.log_le_rpow_div hu0.le (by norm_num : (0:ℝ) < 1/4)
    calc Real.log u ≤ u ^ ((1:ℝ)/4) / (1/4) := this
      _ = 4 * u ^ ((1:ℝ)/4) := by ring

  have hqq : u ^ ((1:ℝ)/4) * u ^ ((1:ℝ)/4) = u ^ ((1:ℝ)/2) := by
    rw [← Real.rpow_add hu0]; norm_num
  have hss : u ^ ((1:ℝ)/2) * u ^ ((1:ℝ)/2) = u := by
    rw [← Real.rpow_add hu0]; norm_num

  have h80 : 80/c ≤ u ^ ((1:ℝ)/4) := by
    have h1 : ((80/c)^4 : ℝ) ^ ((1:ℝ)/4) ≤ u ^ ((1:ℝ)/4) :=
      Real.rpow_le_rpow (by positivity) hu80c (by norm_num)
    rwa [show ((80/c):ℝ)^4 = ((80/c):ℝ)^((4:ℕ):ℝ) from by rw [Real.rpow_natCast],
      ← Real.rpow_mul (by positivity), show ((4:ℕ):ℝ) * ((1:ℝ)/4) = 1 by norm_num,
      Real.rpow_one] at h1

  have h4q : (4:ℝ) ≤ u ^ ((1:ℝ)/4) := by
    have h1 : ((256:ℝ)) ^ ((1:ℝ)/4) ≤ u ^ ((1:ℝ)/4) :=
      Real.rpow_le_rpow (by norm_num) hu256 (by norm_num)
    rwa [show (256:ℝ) = (4:ℝ)^((4:ℕ):ℝ) from by rw [Real.rpow_natCast]; norm_num,
      ← Real.rpow_mul (by norm_num), show ((4:ℕ):ℝ) * ((1:ℝ)/4) = 1 by norm_num,
      Real.rpow_one] at h1

  have haux : ∀ a x y : ℝ, 0 < a → Real.log a ≤ x - y →
      a * Real.exp (-x) ≤ Real.exp (-y) := by
    intro a x y ha hlog
    have h1 : a ≤ Real.exp (x - y) := (Real.log_le_iff_le_exp ha).mp hlog
    calc a * Real.exp (-x) ≤ Real.exp (x - y) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-y) := by rw [← Real.exp_add]; ring_nf

  have hterm1 : u ^ ((5:ℝ)/2) * Real.exp (-((c/4) * u ^ ((1:ℝ)/2)))
      ≤ Real.exp (-((c/8) * u ^ ((1:ℝ)/2))) := by
    apply haux _ _ _ (Real.rpow_pos_of_pos hu0 _)
    rw [Real.log_rpow hu0]
    have h1 : (5:ℝ)/2 * Real.log u ≤ 10 * u ^ ((1:ℝ)/4) := by
      have hlogu0 : (0:ℝ) ≤ Real.log u := Real.log_nonneg hu1
      nlinarith
    have h2 : 10 * u ^ ((1:ℝ)/4) ≤ (c/8) * u ^ ((1:ℝ)/2) := by
      have h3 : (80:ℝ) ≤ c * u ^ ((1:ℝ)/4) := by
        have := mul_le_mul_of_nonneg_left h80 hc0.le
        calc (80:ℝ) = c * (80/c) := by field_simp
          _ ≤ c * u ^ ((1:ℝ)/4) := this
      calc 10 * u ^ ((1:ℝ)/4) = (80 * (u ^ ((1:ℝ)/4) * u ^ ((1:ℝ)/4))) / (8 * u ^ ((1:ℝ)/4)) := by
            field_simp
            ring
        _ ≤ ((c * u ^ ((1:ℝ)/4)) * (u ^ ((1:ℝ)/4) * u ^ ((1:ℝ)/4))) / (8 * u ^ ((1:ℝ)/4)) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (c/8) * (u ^ ((1:ℝ)/4) * u ^ ((1:ℝ)/4)) := by
            field_simp
        _ = (c/8) * u ^ ((1:ℝ)/2) := by rw [hqq]
    have hgoal : (c/4) * u ^ ((1:ℝ)/2) - (c/8) * u ^ ((1:ℝ)/2) = (c/8) * u ^ ((1:ℝ)/2) := by ring
    linarith

  have hterm2 : u ^ (3:ℝ) * Real.exp (-(u/2))
      ≤ Real.exp (-((c/8) * u ^ ((1:ℝ)/2))) := by
    apply haux _ _ _ (Real.rpow_pos_of_pos hu0 _)
    rw [Real.log_rpow hu0]
    have h1 : (3:ℝ) * Real.log u ≤ 12 * u ^ ((1:ℝ)/4) := by
      have hlogu0 : (0:ℝ) ≤ Real.log u := Real.log_nonneg hu1
      nlinarith

    have h16 : (16:ℝ) ≤ u ^ ((1:ℝ)/2) := by
      have h := mul_le_mul h4q h4q (by norm_num) hq0.le
      rw [hqq] at h
      linarith
    have h2 : 12 * u ^ ((1:ℝ)/4) ≤ u/4 := by
      have h3 : 48 * u ^ ((1:ℝ)/4) ≤ u ^ ((1:ℝ)/2) * u ^ ((1:ℝ)/2) := by
        calc 48 * u ^ ((1:ℝ)/4) ≤ (16 * u ^ ((1:ℝ)/4)) * 4 := by ring_nf; nlinarith [hq0]
          _ ≤ (u ^ ((1:ℝ)/2) * u ^ ((1:ℝ)/4)) * u ^ ((1:ℝ)/4) := by
              apply mul_le_mul _ h4q (by norm_num) (by positivity)
              apply mul_le_mul_of_nonneg_right h16 hq0.le
          _ = u ^ ((1:ℝ)/2) * (u ^ ((1:ℝ)/4) * u ^ ((1:ℝ)/4)) := by ring
          _ = u ^ ((1:ℝ)/2) * u ^ ((1:ℝ)/2) := by rw [hqq]
      rw [hss] at h3
      linarith

    have h5 : (c/8) * u ^ ((1:ℝ)/2) ≤ u/4 := by
      have h6 : (c/8) * u ^ ((1:ℝ)/2) ≤ (1/16) * u ^ ((1:ℝ)/2) := by
        apply mul_le_mul_of_nonneg_right (by linarith) hs0.le
      have h7 : u ^ ((1:ℝ)/2) ≤ u := by
        calc u ^ ((1:ℝ)/2) = 1 * u ^ ((1:ℝ)/2) := (one_mul _).symm
          _ ≤ u ^ ((1:ℝ)/2) * u ^ ((1:ℝ)/2) := by
              apply mul_le_mul_of_nonneg_right _ hs0.le
              nlinarith [h16]
          _ = u := hss
      linarith
    linarith

  calc C * u ^ ((5:ℝ)/2) * Real.exp (-((c/4) * u ^ ((1:ℝ)/2)))
        + K * u ^ (3:ℝ) * Real.exp (-(u/2))
      = C * (u ^ ((5:ℝ)/2) * Real.exp (-((c/4) * u ^ ((1:ℝ)/2))))
        + K * (u ^ (3:ℝ) * Real.exp (-(u/2))) := by ring
    _ ≤ C * Real.exp (-((c/8) * u ^ ((1:ℝ)/2))) + K * Real.exp (-((c/8) * u ^ ((1:ℝ)/2))) :=
        add_le_add (mul_le_mul_of_nonneg_left hterm1 hC0) (mul_le_mul_of_nonneg_left hterm2 hK0)
    _ = (C + K) * Real.exp (-((c/8) * u ^ ((1:ℝ)/2))) := by ring
set_option maxHeartbeats 1000000 in
lemma N_eps_bounds (B : ℝ) (hB : 1 ≤ B) (u Nr : ℝ) (hu1 : 1 ≤ u) (hNr1 : 1 ≤ Nr)
    (hNru : Nr ≤ u ^ (2*B : ℝ)) :
    Nr ^ ((1:ℝ)/(4*B)) ≤ u ^ ((1:ℝ)/2) ∧
    u ^ (-(1:ℝ)/2) ≤ Nr ^ (-((1:ℝ)/(4*B))) ∧ Nr ^ (-((1:ℝ)/(4*B))) ≤ 1 := by
  have hu0 : (0:ℝ) < u := by linarith
  have hNr0 : (0:ℝ) < Nr := by linarith
  have hB0 : (0:ℝ) < B := by linarith
  have hε0 : (0:ℝ) < (1:ℝ)/(4*B) := by positivity
  have hup : Nr ^ ((1:ℝ)/(4*B)) ≤ u ^ ((1:ℝ)/2) := by
    have h1 : Nr ^ ((1:ℝ)/(4*B)) ≤ (u ^ (2*B : ℝ)) ^ ((1:ℝ)/(4*B)) :=
      Real.rpow_le_rpow hNr0.le hNru hε0.le
    rwa [← Real.rpow_mul hu0.le, show (2*B) * ((1:ℝ)/(4*B)) = 1/2 from by
      field_simp
      ring] at h1
  have hpos : (0:ℝ) < Nr ^ ((1:ℝ)/(4*B)) := Real.rpow_pos_of_pos hNr0 _
  refine ⟨hup, ?_, ?_⟩
  · rw [show (-(1:ℝ)/2) = -((1:ℝ)/2) by ring, Real.rpow_neg hu0.le,
      Real.rpow_neg hNr0.le]
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le hpos hup
  · exact Real.rpow_le_one_of_one_le_of_nonpos hNr1 (neg_nonpos.mpr hε0.le)
set_option maxHeartbeats 4000000 in
open ArithmeticFunction in
theorem psi_smooth_SW_rate (hOMAStop1 : _root_.OMAStop1) (hOMAStop3 : _root_.OMAStop3) (hOMAStop4 : _root_.OMAStop4) (B : ℝ) (hB : 1 ≤ B) :
    ∃ c₂ C₂ X₀ : ℝ, 0 < c₂ ∧ 0 < C₂ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
    (N:ℝ) ≤ Real.log X ^ (B : ℝ) →
    ‖∑ n ∈ Finset.range (⌊X⌋₊ + 1),
        χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (1 - (n : ℝ) / X)‖
      ≤ C₂ * X * Real.exp (-(c₂ * Real.log X ^ ((1:ℝ)/10))) := by
  obtain ⟨c, C, hc0, hc12, hC1, hmain⟩ := (psi_smooth_bound_quantitative (hOMAStop1 := hOMAStop1) (hOMAStop3 := hOMAStop3) (hOMAStop4 := hOMAStop4)) (1/(4*B)) (by positivity)
  set M₀ := max ((4*B+23)^2) (max ((80/c)^4) 256) with hM₀def
  have hM₀256 : (256:ℝ) ≤ M₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM₀1 : (1:ℝ) ≤ M₀ := by linarith
  have hM₀0 : (0:ℝ) ≤ M₀ := by linarith
  refine ⟨c/8, 30*C + 48/c^2, Real.exp (M₀^2), by positivity, by positivity, ?_⟩
  intro X hX N _ χ hχ hNB

  have hL : M₀^2 ≤ Real.log X := by
    have h1 : Real.log (Real.exp (M₀^2)) ≤ Real.log X :=
      Real.log_le_log (Real.exp_pos _) hX
    rwa [Real.log_exp] at h1
  have hL1 : (1:ℝ) ≤ Real.log X := by nlinarith
  have hL0 : (0:ℝ) < Real.log X := by linarith
  have hX1 : (1:ℝ) < X := by
    have h1 : Real.exp 1 ≤ Real.exp (M₀^2) := Real.exp_le_exp.mpr (by nlinarith)
    have h2 := Real.add_one_le_exp 1
    linarith
  have hX0 : (0:ℝ) < X := by linarith
  set L := Real.log X with hLdef
  set u := L ^ ((1:ℝ)/2) with hudef
  have hu0 : (0:ℝ) < u := Real.rpow_pos_of_pos hL0 _
  have huM : M₀ ≤ u := by
    have h1 : (M₀^2) ^ ((1:ℝ)/2) ≤ L ^ ((1:ℝ)/2) :=
      Real.rpow_le_rpow (by positivity) hL (by norm_num)
    rwa [show (M₀:ℝ)^2 = M₀ * M₀ by ring, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul_self hM₀0] at h1
  have hu1 : (1:ℝ) ≤ u := le_trans hM₀1 huM
  have hLuu : u * u = L := by
    rw [hudef, ← Real.rpow_add hL0]
    norm_num
  set T := Real.exp u with hTdef
  have hT0 : (0:ℝ) < T := Real.exp_pos _
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)

  have hNru : (N:ℝ) ≤ u ^ (2*B : ℝ) := by
    have h1 : L ^ (B:ℝ) = u ^ (2*B : ℝ) := by
      rw [← hLuu, show u * u = u ^ ((2:ℕ):ℝ) from by rw [Real.rpow_natCast]; ring,
        ← Real.rpow_mul hu0.le]
      norm_num
    rwa [h1] at hNB

  obtain ⟨hLTlo, hLThi⟩ := LT_bounds_at_exp B hB u
    (le_trans (le_max_left _ _) huM) (N:ℝ) hN1 hNru
  set LTv := Real.log ((N:ℝ) * (4*(T+1)+7)) + 20 with hLTvdef

  obtain ⟨hNup, hNe_lo, hNe_hi⟩ := N_eps_bounds B hB u (N:ℝ) hu1 hN1 hNru
  set Ne := (N:ℝ) ^ (-((1:ℝ)/(4*B))) with hNedef
  set g := c * Ne / LTv with hgdef
  have hLT0 : (0:ℝ) < LTv := by linarith
  have hNe0 : (0:ℝ) < Ne := Real.rpow_pos_of_pos (by linarith) _
  have hg0 : (0:ℝ) < g := by rw [hgdef]; positivity

  obtain ⟨hR2, hR3⟩ := rate_g_bounds c u LTv Ne hc0 hc12 hu1 hLTlo hLThi hNe_lo hNe_hi
  set M := C * (N:ℝ) ^ ((1:ℝ)/(4*B)) * LTv^2 with hMdef
  have hM0 : (0:ℝ) ≤ M := by rw [hMdef]; positivity

  have hMle : M ≤ 4*C * u ^ ((5:ℝ)/2) := by
    have h1 : LTv^2 ≤ 4 * (u*u) := by nlinarith
    have h2 : (N:ℝ) ^ ((1:ℝ)/(4*B)) * LTv^2 ≤ u ^ ((1:ℝ)/2) * (4*(u*u)) := by
      apply mul_le_mul hNup h1 (by positivity) (by positivity)
    have h3 : u ^ ((1:ℝ)/2) * (4*(u*u)) = 4 * u ^ ((5:ℝ)/2) := by
      rw [show u * u = u ^ ((2:ℕ):ℝ) from by rw [Real.rpow_natCast]; ring,
        show u ^ ((1:ℝ)/2) * (4 * u ^ (((2:ℕ):ℝ))) = 4 * (u ^ ((1:ℝ)/2) * u ^ (((2:ℕ):ℝ))) from by ring,
        ← Real.rpow_add hu0]
      norm_num
    calc M = C * ((N:ℝ) ^ ((1:ℝ)/(4*B)) * LTv^2) := by rw [hMdef]; ring
      _ ≤ C * (u ^ ((1:ℝ)/2) * (4*(u*u))) := by
          apply mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = 4*C * u ^ ((5:ℝ)/2) := by rw [h3]; ring

  have hbound := hmain N χ hχ X hX1 T hT0

  have hXg : X ^ (g : ℝ) = Real.exp (g * L) := by
    rw [Real.rpow_def_of_pos hX0, mul_comm]
  have hgL2 : (c/4) * u ^ ((1:ℝ)/2) ≤ (g/2) * L := by
    have := hR2
    rw [← hLuu]
    nlinarith
  have hgLu : g * L ≤ u/2 := by rw [← hLuu]; exact hR3

  rw [← hLTvdef] at hbound
  rw [← hNedef] at hbound
  rw [← hgdef] at hbound
  rw [← hMdef] at hbound

  have hexpX : ∀ a : ℝ, X ^ (1 + a : ℝ) = X * Real.exp (a * L) := by
    intro a
    rw [Real.rpow_add hX0, Real.rpow_one, Real.rpow_def_of_pos hX0, mul_comm L a]
  have hT2 : T^2 = Real.exp (2*u) := by
    rw [hTdef, sq, ← Real.exp_add]
    ring_nf

  have ht1 : 6 * M * X ^ (1 - g/2 : ℝ)
      ≤ 24*C * u ^ ((5:ℝ)/2) * (X * Real.exp (-((c/4) * u ^ ((1:ℝ)/2)))) := by
    rw [rpow_shift_as_exp X g hX0]
    have h1 : Real.exp (-(g/2) * L) ≤ Real.exp (-((c/4) * u ^ ((1:ℝ)/2))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hgL2]
    calc 6 * M * (X * Real.exp (-(g/2) * L))
        ≤ 6 * (4*C * u ^ ((5:ℝ)/2)) * (X * Real.exp (-(g/2) * L)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left hMle (by norm_num)
      _ ≤ 6 * (4*C * u ^ ((5:ℝ)/2)) * (X * Real.exp (-((c/4) * u ^ ((1:ℝ)/2)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left h1 hX0.le
      _ = 24*C * u ^ ((5:ℝ)/2) * (X * Real.exp (-((c/4) * u ^ ((1:ℝ)/2)))) := by ring
  have hgle : g ≤ 1/2 := by
    rw [hgdef]
    have h1 : c * Ne ≤ 1/2 := by nlinarith
    have h2 : c * Ne / LTv ≤ c * Ne / 1 := by
      apply div_le_div_of_nonneg_left (by positivity) one_pos (by linarith)
    simpa using le_trans h2 (by linarith)
  have hXgT2 : X ^ (1 + g : ℝ) / T^2 ≤ X * Real.exp (-(u/2)) := by
    rw [hexpX g, hT2, mul_div_assoc, ← Real.exp_sub]
    apply mul_le_mul_of_nonneg_left _ hX0.le
    apply Real.exp_le_exp.mpr
    nlinarith [hgLu, hu0]
  have hXgT : X ^ (1 + g : ℝ) / T ≤ X * Real.exp (-(u/2)) := by
    rw [hexpX g, hTdef, mul_div_assoc, ← Real.exp_sub]
    apply mul_le_mul_of_nonneg_left _ hX0.le
    apply Real.exp_le_exp.mpr
    nlinarith [hgLu, hu0]
  have hu53 : u ^ ((5:ℝ)/2) ≤ u ^ (3:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)

  have ht2 : 2 * (((1 + g) - (1 - g/2)) * (M * X ^ (1 + g : ℝ) / T^2))
      ≤ 6*C * u ^ (3:ℝ) * (X * Real.exp (-(u/2))) := by
    have hd : (1 + g) - (1 - g/2) = (3/2)*g := by ring
    rw [hd]
    have h1 : M * X ^ (1 + g : ℝ) / T^2 ≤ (4*C * u ^ (3:ℝ)) * (X * Real.exp (-(u/2))) := by
      rw [mul_div_assoc]
      apply mul_le_mul (le_trans hMle (by nlinarith [Real.rpow_nonneg hu0.le ((5:ℝ)/2)]))
        hXgT2 (by positivity) (by positivity)
    calc 2 * ((3/2)*g * (M * X ^ (1 + g : ℝ) / T^2)) = 3*g * (M * X ^ (1 + g : ℝ) / T^2) := by ring
      _ ≤ 3*(1/2) * ((4*C * u ^ (3:ℝ)) * (X * Real.exp (-(u/2)))) := by
          apply mul_le_mul (by linarith) h1 (by positivity) (by norm_num)
      _ = 6*C * u ^ (3:ℝ) * (X * Real.exp (-(u/2))) := by ring

  have hginv : 6 / g^2 ≤ 6 * ((4/c^2) * u ^ (3:ℝ)) := by
    have h1 : 1/g ≤ (2/c) * u ^ ((3:ℝ)/2) := by
      rw [hgdef]
      have h2 : (1:ℝ)/(c * Ne / LTv) = LTv / (c * Ne) := by
        field_simp
      rw [h2]
      have h3 : c * u ^ (-(1:ℝ)/2) ≤ c * Ne := by
        apply mul_le_mul_of_nonneg_left hNe_lo hc0.le
      have h4 : LTv / (c * Ne) ≤ (2*u) / (c * u ^ (-(1:ℝ)/2)) := by
        have h4a : LTv / (c * Ne) ≤ (2*u) / (c * Ne) :=
          div_le_div_of_nonneg_right hLThi (by positivity)
        have h4b : (2*u) / (c * Ne) ≤ (2*u) / (c * u ^ (-(1:ℝ)/2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h3
        linarith
      refine le_trans h4 (le_of_eq ?_)
      rw [show u ^ (-(1:ℝ)/2) = (u ^ ((1:ℝ)/2))⁻¹ from by
        rw [show (-(1:ℝ)/2) = -((1:ℝ)/2) by ring, Real.rpow_neg hu0.le]]
      rw [div_eq_mul_inv, mul_inv, inv_inv]
      rw [show u ^ ((3:ℝ)/2) = u * u ^ ((1:ℝ)/2) from by
        rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hu0, Real.rpow_one]]
      ring
    have h5 : (1/g)^2 ≤ ((2/c) * u ^ ((3:ℝ)/2))^2 := by
      apply pow_le_pow_left₀ (by positivity) h1
    have h6 : ((2/c) * u ^ ((3:ℝ)/2))^2 = (4/c^2) * u ^ (3:ℝ) := by
      rw [mul_pow, div_pow, show (u ^ ((3:ℝ)/2))^2 = u ^ ((3:ℝ)/2) * u ^ ((3:ℝ)/2) by ring,
        ← Real.rpow_add hu0]
      norm_num
    have h7 : (1/g)^2 = 1/g^2 := by
      rw [div_pow, one_pow]
    rw [h7, h6] at h5
    have h8 : 6/g^2 = 6*(1/g^2) := by ring
    rw [h8]
    linarith

  have ht3 : 2 * ((6 / g^2) * X ^ (1 + g : ℝ)) / T
      ≤ (48/c^2) * u ^ (3:ℝ) * (X * Real.exp (-(u/2))) := by
    have h1 : 2 * ((6 / g^2) * X ^ (1 + g : ℝ)) / T
        = 2 * (6 / g^2) * (X ^ (1 + g : ℝ) / T) := by ring
    rw [h1]
    calc 2 * (6 / g^2) * (X ^ (1 + g : ℝ) / T)
        ≤ 2 * (6 * ((4/c^2) * u ^ (3:ℝ))) * (X * Real.exp (-(u/2))) := by
          apply mul_le_mul (by linarith) hXgT (by positivity) (by positivity)
      _ = (48/c^2) * u ^ (3:ℝ) * (X * Real.exp (-(u/2))) := by ring
  have hR4a := poly_exp_absorption c (24*C) (6*C + 48/c^2) hc0 hc12 (by positivity) (by positivity)
    u (le_trans (le_max_right _ _) huM)
  have hsum : 6 * M * X ^ (1 - g/2 : ℝ)
      + 2 * (((1 + g) - (1 - g/2)) * (M * X ^ (1 + g : ℝ) / T^2))
      + 2 * ((6 / g^2) * X ^ (1 + g : ℝ)) / T
      ≤ (30*C + 48/c^2) * X * Real.exp (-((c/8) * u ^ ((1:ℝ)/2))) := by
    have h2 : X * (24*C * u ^ ((5:ℝ)/2) * Real.exp (-((c/4) * u ^ ((1:ℝ)/2)))
          + (6*C + 48/c^2) * u ^ (3:ℝ) * Real.exp (-(u/2)))
        ≤ X * ((24*C + (6*C + 48/c^2)) * Real.exp (-((c/8) * u ^ ((1:ℝ)/2)))) := by
      apply mul_le_mul_of_nonneg_left hR4a hX0.le
    calc 6 * M * X ^ (1 - g/2 : ℝ)
        + 2 * (((1 + g) - (1 - g/2)) * (M * X ^ (1 + g : ℝ) / T^2))
        + 2 * ((6 / g^2) * X ^ (1 + g : ℝ)) / T
        ≤ 24*C * u ^ ((5:ℝ)/2) * (X * Real.exp (-((c/4) * u ^ ((1:ℝ)/2))))
          + 6*C * u ^ (3:ℝ) * (X * Real.exp (-(u/2)))
          + (48/c^2) * u ^ (3:ℝ) * (X * Real.exp (-(u/2))) := by
          exact add_le_add (add_le_add ht1 ht2) ht3
      _ = X * (24*C * u ^ ((5:ℝ)/2) * Real.exp (-((c/4) * u ^ ((1:ℝ)/2)))
          + (6*C + 48/c^2) * u ^ (3:ℝ) * Real.exp (-(u/2))) := by ring
      _ ≤ X * ((24*C + (6*C + 48/c^2)) * Real.exp (-((c/8) * u ^ ((1:ℝ)/2)))) := h2
      _ = (30*C + 48/c^2) * X * Real.exp (-((c/8) * u ^ ((1:ℝ)/2))) := by ring
  have hfin : Real.exp (-((c/8) * u ^ ((1:ℝ)/2))) ≤ Real.exp (-(c/8 * L ^ ((1:ℝ)/10))) := by
    apply Real.exp_le_exp.mpr
    have h1 : u ^ ((1:ℝ)/2) = L ^ ((1:ℝ)/4) := by
      rw [hudef, ← Real.rpow_mul hL0.le]
      norm_num
    have h2 : L ^ ((1:ℝ)/10) ≤ L ^ ((1:ℝ)/4) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    rw [h1]
    nlinarith
  have h2pi : (1:ℝ) ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  calc ‖∑ n ∈ Finset.range (⌊X⌋₊ + 1),
        χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (1 - (n : ℝ) / X)‖
      ≤ (6 * M * X ^ (1 - g/2 : ℝ)
        + 2 * (((1 + g) - (1 - g/2)) * (M * X ^ (1 + g : ℝ) / T^2))
        + 2 * ((6 / g^2) * X ^ (1 + g : ℝ)) / T) / (2 * Real.pi) := hbound
    _ ≤ ((30*C + 48/c^2) * X * Real.exp (-((c/8) * u ^ ((1:ℝ)/2)))) / (2 * Real.pi) := by
        apply div_le_div_of_nonneg_right hsum (by positivity)
    _ ≤ (30*C + 48/c^2) * X * Real.exp (-((c/8) * u ^ ((1:ℝ)/2))) := by
        apply div_le_self (by positivity) h2pi
    _ ≤ (30*C + 48/c^2) * X * Real.exp (-(c/8 * L ^ ((1:ℝ)/10))) := by
        apply mul_le_mul_of_nonneg_left hfin (by positivity)
set_option maxHeartbeats 1000000 in
open scoped Classical in
open ArithmeticFunction in
lemma vonMangoldt_prime_powers_le (p : ℕ) (hp : p.Prime) (X : ℕ) (hX : 2 ≤ X) :
    ∑ n ∈ (Finset.range (X+1)).filter (fun n => ∃ k, 1 ≤ k ∧ p ^ k = n),
      vonMangoldt n
    ≤ (Real.log X / Real.log 2 + 1) * Real.log p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : (0:ℝ) ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hlogp : (0:ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  set K : ℕ := ⌊Real.log X / Real.log 2⌋₊ with hKdef

  have hsub : (Finset.range (X+1)).filter (fun n => ∃ k, 1 ≤ k ∧ p ^ k = n)
      ⊆ (Finset.Icc 1 K).image (fun k => p ^ k) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnX, k, hk1, hkn⟩ := hn
    rw [Finset.mem_image]
    refine ⟨k, ?_, hkn⟩
    rw [Finset.mem_Icc]
    refine ⟨hk1, ?_⟩

    have h1 : p ^ k ≤ X := by omega
    have h2 : 2 ^ k ≤ X := le_trans (Nat.pow_le_pow_left hp2 k) h1
    have h3 : (k:ℝ) * Real.log 2 ≤ Real.log X := by
      have h4 : ((2:ℕ):ℝ) ^ k ≤ (X:ℝ) := by exact_mod_cast h2
      have h5 := Real.log_le_log (by positivity) h4
      rwa [Real.log_pow, Nat.cast_ofNat] at h5
    apply Nat.le_floor
    rw [le_div_iff₀ hlog2]
    exact h3
  have hnonneg : ∀ n ∈ (Finset.Icc 1 K).image (fun k => p ^ k), 0 ≤ vonMangoldt n :=
    fun n _ => vonMangoldt_nonneg
  calc ∑ n ∈ (Finset.range (X+1)).filter (fun n => ∃ k, 1 ≤ k ∧ p ^ k = n), vonMangoldt n
      ≤ ∑ n ∈ (Finset.Icc 1 K).image (fun k => p ^ k), vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => vonMangoldt_nonneg)
    _ = ∑ k ∈ Finset.Icc 1 K, vonMangoldt (p ^ k) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact Nat.pow_right_injective hp2 hab
    _ = ∑ k ∈ Finset.Icc 1 K, Real.log p := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
          ArithmeticFunction.vonMangoldt_apply_prime hp]
    _ = (K : ℝ) * Real.log p := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp [nsmul_eq_mul]
    _ ≤ (Real.log X / Real.log 2 + 1) * Real.log p := by
        apply mul_le_mul_of_nonneg_right _ hlogp
        have := Nat.floor_le (by positivity : (0:ℝ) ≤ Real.log X / Real.log 2)
        rw [hKdef]
        linarith
set_option maxHeartbeats 1000000 in
open scoped Classical in
open ArithmeticFunction in
lemma vonMangoldt_nonunit_sum_le (q : ℕ) [NeZero q] (X : ℕ) (hX : 2 ≤ X) :
    ∑ n ∈ (Finset.range (X+1)).filter (fun n => ¬ IsUnit ((n : ℕ) : ZMod q)), vonMangoldt n
    ≤ (Real.log X / Real.log 2 + 1) * Real.log q := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : (0:ℝ) ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hcoef : (0:ℝ) ≤ Real.log X / Real.log 2 + 1 := by positivity

  rw [← Finset.sum_filter_ne_zero]

  set T := ((Finset.range (X+1)).filter (fun n => ¬ IsUnit ((n : ℕ) : ZMod q))).filter
    (fun n => vonMangoldt n ≠ 0) with hTdef
  have hsub : T ⊆ q.primeFactors.biUnion
      (fun p => (Finset.range (X+1)).filter (fun n => ∃ k, 1 ≤ k ∧ p ^ k = n)) := by
    intro n hn
    rw [hTdef, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨⟨hnX, hnu⟩, hΛ⟩ := hn
    have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ
    obtain ⟨p, k, hp, hk, hpk⟩ := hpp
    have hpN : p.Prime := Nat.prime_iff.mpr hp

    have hpq : p ∣ q := by
      by_contra hnd
      apply hnu
      rw [ZMod.isUnit_iff_coprime]
      have h1 : Nat.Coprime p q := (Nat.Prime.coprime_iff_not_dvd hpN).mpr hnd
      have h2 : Nat.Coprime n q := by
        rw [← hpk]
        exact Nat.Coprime.pow_left k h1
      exact h2
    rw [Finset.mem_biUnion]
    refine ⟨p, ?_, ?_⟩
    · rw [Nat.mem_primeFactors]
      exact ⟨hpN, hpq, hq0⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hnX, k, hk, hpk⟩

  have hdisj : ∀ p ∈ q.primeFactors, ∀ p' ∈ q.primeFactors, p ≠ p' →
      Disjoint ((Finset.range (X+1)).filter (fun n => ∃ k, 1 ≤ k ∧ p ^ k = n))
        ((Finset.range (X+1)).filter (fun n => ∃ k, 1 ≤ k ∧ p' ^ k = n)) := by
    intro p hp p' hp' hne
    rw [Finset.disjoint_left]
    intro n hn hn'
    rw [Finset.mem_filter] at hn hn'
    obtain ⟨-, k, hk1, hkn⟩ := hn
    obtain ⟨-, k', hk1', hkn'⟩ := hn'
    have hpN : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hpN' : p'.Prime := (Nat.mem_primeFactors.mp hp').1
    apply hne
    have h1 : p ∣ p' ^ k' := by
      rw [hkn', ← hkn]
      exact dvd_pow_self p (by omega)
    have h2 : p ∣ p' := hpN.dvd_of_dvd_pow h1
    exact (Nat.prime_dvd_prime_iff_eq hpN hpN').mp h2
  calc ∑ n ∈ T, vonMangoldt n
      ≤ ∑ n ∈ q.primeFactors.biUnion
          (fun p => (Finset.range (X+1)).filter (fun n => ∃ k, 1 ≤ k ∧ p ^ k = n)),
          vonMangoldt n := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro n _ _
        exact vonMangoldt_nonneg
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ (Finset.range (X+1)).filter
          (fun n => ∃ k, 1 ≤ k ∧ p ^ k = n), vonMangoldt n :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ p ∈ q.primeFactors, (Real.log X / Real.log 2 + 1) * Real.log p := by
        apply Finset.sum_le_sum
        intro p hp
        exact vonMangoldt_prime_powers_le p (Nat.mem_primeFactors.mp hp).1 X hX
    _ = (Real.log X / Real.log 2 + 1) * ∑ p ∈ q.primeFactors, Real.log p := by
        rw [Finset.mul_sum]
    _ ≤ (Real.log X / Real.log 2 + 1) * Real.log q := by
        apply mul_le_mul_of_nonneg_left _ hcoef
        have h1 : ∑ p ∈ q.primeFactors, Real.log p
            = Real.log (∏ p ∈ q.primeFactors, (p:ℝ)) := by
          rw [Real.log_prod]
          intro p hp
          exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos.ne'
        rw [h1]
        have h2 : (∏ p ∈ q.primeFactors, p) ∣ q := Nat.prod_primeFactors_dvd q
        have h5 : 0 < ∏ p ∈ q.primeFactors, p :=
          Finset.prod_pos (fun p hp => (Nat.mem_primeFactors.mp hp).1.pos)
        have h3 : (∏ p ∈ q.primeFactors, p) ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) h2
        have h4 : (∏ p ∈ q.primeFactors, (p:ℝ)) = ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by
          push_cast
          rfl
        rw [h4]
        apply Real.log_le_log
        · exact_mod_cast h5
        · exact_mod_cast h3
set_option maxHeartbeats 1000000 in
open scoped Classical in
open ArithmeticFunction in
theorem psi_unit_sum_bound (hOMAStop2 : _root_.OMAStop2) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (q : ℕ) [NeZero q], ∀ X : ℝ, 2 ≤ X →
    |(∑ n ∈ Finset.range (⌊X⌋₊ + 1),
        if IsUnit ((n : ℕ) : ZMod q) then vonMangoldt n else 0) - X|
      ≤ C * X * Real.exp (-c * Real.log X ^ ((1:ℝ)/10))
        + (Real.log X / Real.log 2 + 1) * Real.log q := by
  obtain ⟨c, C, hc, hC, hpnt⟩ := hOMAStop2
  refine ⟨c, C, hc, hC, ?_⟩
  intro q _ X hX
  have hX0 : (0:ℝ) < X := by linarith
  have hXn : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have hfloor0 : (0:ℝ) < (⌊X⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊X⌋₊)
  have hfloorle : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le hX0.le
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq : (0:ℝ) ≤ Real.log q := by
    apply Real.log_nonneg
    have : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    exact_mod_cast this

  have hsplit : (∑ n ∈ Finset.range (⌊X⌋₊ + 1), vonMangoldt n)
      = (∑ n ∈ Finset.range (⌊X⌋₊ + 1),
          if IsUnit ((n : ℕ) : ZMod q) then vonMangoldt n else 0)
        + ∑ n ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun n => ¬ IsUnit ((n : ℕ) : ZMod q)),
            vonMangoldt n := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : IsUnit ((n : ℕ) : ZMod q) <;> simp [h]
  set U := ∑ n ∈ Finset.range (⌊X⌋₊ + 1),
    if IsUnit ((n : ℕ) : ZMod q) then vonMangoldt n else 0 with hUdef
  set V := ∑ n ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun n => ¬ IsUnit ((n : ℕ) : ZMod q)),
    vonMangoldt n with hVdef
  have hV0 : 0 ≤ V := Finset.sum_nonneg (fun n _ => vonMangoldt_nonneg)

  have hVle : V ≤ (Real.log X / Real.log 2 + 1) * Real.log q := by
    have h1 := vonMangoldt_nonunit_sum_le q (X := ⌊X⌋₊) hXn
    have h2 : Real.log (⌊X⌋₊ : ℝ) ≤ Real.log X := Real.log_le_log hfloor0 hfloorle
    have h3 : (Real.log (⌊X⌋₊ : ℝ) / Real.log 2 + 1) * Real.log q
        ≤ (Real.log X / Real.log 2 + 1) * Real.log q := by
      apply mul_le_mul_of_nonneg_right _ hlogq
      have := div_le_div_of_nonneg_right h2 hlog2.le
      linarith
    exact le_trans h1 h3
  have hpntX := hpnt X hX

  have habs : |U - X| ≤ |(∑ n ∈ Finset.range (⌊X⌋₊ + 1), vonMangoldt n) - X| + V := by
    have h4 : U - X = ((∑ n ∈ Finset.range (⌊X⌋₊ + 1), vonMangoldt n) - X) - V := by
      rw [hsplit]
      ring
    rw [h4]
    calc |((∑ n ∈ Finset.range (⌊X⌋₊ + 1), vonMangoldt n) - X) - V|
        ≤ |(∑ n ∈ Finset.range (⌊X⌋₊ + 1), vonMangoldt n) - X| + |V| := abs_sub _ _
      _ = |(∑ n ∈ Finset.range (⌊X⌋₊ + 1), vonMangoldt n) - X| + V := by
          rw [abs_of_nonneg hV0]
  calc |U - X| ≤ |(∑ n ∈ Finset.range (⌊X⌋₊ + 1), vonMangoldt n) - X| + V := habs
    _ ≤ C * X * Real.exp (-c * Real.log X ^ ((1:ℝ)/10))
        + (Real.log X / Real.log 2 + 1) * Real.log q := add_le_add hpntX hVle
set_option maxHeartbeats 1000000 in
open ArithmeticFunction in
lemma two_scale_identity {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (X Y : ℝ)
    (hX : 0 < X) (hXY : X ≤ Y) :
    ((Y:ℝ) : ℂ) * (∑ n ∈ Finset.range (⌊Y⌋₊+1),
        χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (1 - (n : ℝ) / Y))
      - ((X:ℝ) : ℂ) * (∑ n ∈ Finset.range (⌊X⌋₊+1),
        χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (1 - (n : ℝ) / X))
    = (((Y:ℝ) : ℂ) - ((X:ℝ) : ℂ)) * (∑ n ∈ Finset.range (⌊X⌋₊+1),
        χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ))
      + ∑ n ∈ Finset.Ico (⌊X⌋₊+1) (⌊Y⌋₊+1),
        χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (((Y:ℝ) : ℂ) - ((n:ℝ) : ℂ)) := by
  have hY0 : (0:ℝ) < Y := lt_of_lt_of_le hX hXY
  have hXC : ((X:ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hYC : ((Y:ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY0.ne'
  have hfloor : ⌊X⌋₊ + 1 ≤ ⌊Y⌋₊ + 1 := by
    have := Nat.floor_le_floor hXY
    omega

  have hterm : ∀ (Z : ℝ) (hZ : ((Z:ℝ) : ℂ) ≠ 0) (n : ℕ),
      ((Z:ℝ) : ℂ) * (χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (1 - (n : ℝ) / Z))
      = χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (((Z:ℝ) : ℂ) - ((n:ℝ) : ℂ)) := by
    intro Z hZ n
    have h1 : ((Z:ℝ) : ℂ) * (1 - ((n:ℝ) : ℂ) / ((Z:ℝ) : ℂ)) = ((Z:ℝ) : ℂ) - ((n:ℝ) : ℂ) := by
      field_simp
    calc ((Z:ℝ) : ℂ) * (χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (1 - (n : ℝ) / Z))
        = χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ)
            * (((Z:ℝ) : ℂ) * (1 - ((n:ℝ) : ℂ) / ((Z:ℝ) : ℂ))) := by
          push_cast
          ring
      _ = χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (((Z:ℝ) : ℂ) - ((n:ℝ) : ℂ)) := by
          rw [h1]

  rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [hterm Y hYC, hterm X hXC]

  have hsplit : ∑ n ∈ Finset.range (⌊Y⌋₊+1),
      χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (((Y:ℝ) : ℂ) - ((n:ℝ) : ℂ))
      = (∑ n ∈ Finset.range (⌊X⌋₊+1),
          χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (((Y:ℝ) : ℂ) - ((n:ℝ) : ℂ)))
        + ∑ n ∈ Finset.Ico (⌊X⌋₊+1) (⌊Y⌋₊+1),
          χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (((Y:ℝ) : ℂ) - ((n:ℝ) : ℂ)) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le _) hfloor]
  rw [hsplit]
  have hAC : (∑ n ∈ Finset.range (⌊X⌋₊+1),
        χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (((Y:ℝ) : ℂ) - ((n:ℝ) : ℂ)))
      - (∑ n ∈ Finset.range (⌊X⌋₊+1),
        χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (((X:ℝ) : ℂ) - ((n:ℝ) : ℂ)))
      = (((Y:ℝ) : ℂ) - ((X:ℝ) : ℂ)) * ∑ n ∈ Finset.range (⌊X⌋₊+1),
          χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  linear_combination hAC
set_option maxHeartbeats 1000000 in
open ArithmeticFunction in
lemma boundary_sum_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (X Y : ℝ)
    (hX : 2 ≤ X) (hXY : X ≤ Y) :
    ‖∑ n ∈ Finset.Ico (⌊X⌋₊+1) (⌊Y⌋₊+1),
        χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (((Y:ℝ) : ℂ) - ((n:ℝ) : ℂ))‖
      ≤ (Y - X + 1) * ((Y - X) * Real.log Y) := by
  have hY2 : (2:ℝ) ≤ Y := le_trans hX hXY
  have hYX0 : (0:ℝ) ≤ Y - X := by linarith
  have hlogY : (0:ℝ) ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hfloorle : ⌊X⌋₊ ≤ ⌊Y⌋₊ := Nat.floor_le_floor hXY

  have hterm : ∀ n ∈ Finset.Ico (⌊X⌋₊+1) (⌊Y⌋₊+1),
      ‖χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (((Y:ℝ) : ℂ) - ((n:ℝ) : ℂ))‖
        ≤ (Y - X) * Real.log Y := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hnX : X < (n:ℝ) := by
      have h1 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
      have h2 : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ (n:ℝ) := by exact_mod_cast hn.1
      push_cast at h2
      linarith
    have hnY : (n:ℝ) ≤ Y := by
      have h1 : n ≤ ⌊Y⌋₊ := by omega
      have h2 : ((n:ℕ):ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast h1
      have h3 : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (by linarith)
      linarith
    have hn1 : (1:ℝ) ≤ (n:ℝ) := by linarith
    rw [norm_mul, norm_mul]
    have h4 : ‖((vonMangoldt n : ℝ) : ℂ)‖ ≤ Real.log Y := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
      calc vonMangoldt n ≤ Real.log n := vonMangoldt_le_log
        _ ≤ Real.log Y := Real.log_le_log (by linarith) hnY
    have h5 : ‖((Y:ℝ) : ℂ) - ((n:ℝ) : ℂ)‖ ≤ Y - X := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
      linarith
    calc ‖χ (n : ZMod N)‖ * ‖((vonMangoldt n : ℝ) : ℂ)‖ * ‖((Y:ℝ) : ℂ) - ((n:ℝ) : ℂ)‖
        ≤ 1 * Real.log Y * (Y - X) := by
          apply mul_le_mul _ h5 (norm_nonneg _) (by positivity)
          apply mul_le_mul (DirichletCharacter.norm_le_one χ _) h4 (norm_nonneg _) zero_le_one
      _ = (Y - X) * Real.log Y := by ring

  have hcard : ((Finset.Ico (⌊X⌋₊+1) (⌊Y⌋₊+1)).card : ℝ) ≤ Y - X + 1 := by
    rw [Nat.card_Ico]
    have h1 : (⌊Y⌋₊ + 1) - (⌊X⌋₊ + 1) = ⌊Y⌋₊ - ⌊X⌋₊ := by omega
    rw [h1, Nat.cast_sub hfloorle]
    have h2 : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (by linarith)
    have h3 : X - 1 ≤ (⌊X⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one X
      linarith
    linarith
  calc ‖∑ n ∈ Finset.Ico (⌊X⌋₊+1) (⌊Y⌋₊+1),
        χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (((Y:ℝ) : ℂ) - ((n:ℝ) : ℂ))‖
      ≤ ∑ n ∈ Finset.Ico (⌊X⌋₊+1) (⌊Y⌋₊+1),
          ‖χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (((Y:ℝ) : ℂ) - ((n:ℝ) : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ico (⌊X⌋₊+1) (⌊Y⌋₊+1), (Y - X) * Real.log Y :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Ico (⌊X⌋₊+1) (⌊Y⌋₊+1)).card : ℝ) * ((Y - X) * Real.log Y) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Y - X + 1) * ((Y - X) * Real.log Y) := by
        apply mul_le_mul_of_nonneg_right hcard (by positivity)
set_option maxHeartbeats 1000000 in
lemma sharp_recovery_norm (ψc SY SX R : ℂ) (X Y BY BX Bnd : ℝ)
    (hX : 0 < X) (hXY : X < Y)
    (hid : ((Y:ℝ) : ℂ) * SY - ((X:ℝ) : ℂ) * SX = (((Y:ℝ) : ℂ) - ((X:ℝ) : ℂ)) * ψc + R)
    (hSY : ‖SY‖ ≤ BY) (hSX : ‖SX‖ ≤ BX) (hR : ‖R‖ ≤ Bnd) :
    ‖ψc‖ ≤ (Y * BY + X * BX + Bnd) / (Y - X) := by
  have hYX0 : (0:ℝ) < Y - X := by linarith
  have h1 : (((Y:ℝ) : ℂ) - ((X:ℝ) : ℂ)) * ψc = ((Y:ℝ) : ℂ) * SY - ((X:ℝ) : ℂ) * SX - R := by
    rw [hid]
    ring
  have h2 : ‖(((Y:ℝ) : ℂ) - ((X:ℝ) : ℂ)) * ψc‖ = (Y - X) * ‖ψc‖ := by
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hYX0]
  have h3 : ‖((Y:ℝ) : ℂ) * SY - ((X:ℝ) : ℂ) * SX - R‖ ≤ Y * BY + X * BX + Bnd := by
    have hnY : ‖((Y:ℝ) : ℂ) * SY‖ ≤ Y * BY := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact mul_le_mul_of_nonneg_left hSY (by linarith)
    have hnX : ‖((X:ℝ) : ℂ) * SX‖ ≤ X * BX := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]
      exact mul_le_mul_of_nonneg_left hSX hX.le
    calc ‖((Y:ℝ) : ℂ) * SY - ((X:ℝ) : ℂ) * SX - R‖
        ≤ ‖((Y:ℝ) : ℂ) * SY - ((X:ℝ) : ℂ) * SX‖ + ‖R‖ := norm_sub_le _ _
      _ ≤ (‖((Y:ℝ) : ℂ) * SY‖ + ‖((X:ℝ) : ℂ) * SX‖) + ‖R‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ Y * BY + X * BX + Bnd := by
          have := add_le_add (add_le_add hnY hnX) hR
          linarith
  rw [le_div_iff₀ hYX0]
  calc ‖ψc‖ * (Y - X) = (Y - X) * ‖ψc‖ := by ring
    _ = ‖(((Y:ℝ) : ℂ) - ((X:ℝ) : ℂ)) * ψc‖ := h2.symm
    _ = ‖((Y:ℝ) : ℂ) * SY - ((X:ℝ) : ℂ) * SX - R‖ := by rw [h1]
    _ ≤ Y * BY + X * BX + Bnd := h3
set_option maxHeartbeats 1000000 in
lemma rpow_exp_absorb (a m : ℝ) (ha : 0 < a) (hm : 0 ≤ m) :
    ∀ u : ℝ, max 1 ((4*m/a)^2) ≤ u →
    u ^ (m : ℝ) * Real.exp (-(a * u)) ≤ Real.exp (-((a/2) * u)) := by
  intro u hu
  have hu1 : (1:ℝ) ≤ u := le_trans (le_max_left _ _) hu
  have hu0 : (0:ℝ) < u := by linarith
  have hum : (4*m/a)^2 ≤ u := le_trans (le_max_right _ _) hu
  have hsq : 4*m/a ≤ u ^ ((1:ℝ)/2) := by
    have h1 : ((4*m/a)^2) ^ ((1:ℝ)/2) ≤ u ^ ((1:ℝ)/2) :=
      Real.rpow_le_rpow (by positivity) hum (by norm_num)
    rwa [show ((4*m/a):ℝ)^2 = (4*m/a) * (4*m/a) by ring, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul_self (by positivity)] at h1
  have hss : u ^ ((1:ℝ)/2) * u ^ ((1:ℝ)/2) = u := by
    rw [← Real.rpow_add hu0]
    norm_num
  have hs0 : (0:ℝ) ≤ u ^ ((1:ℝ)/2) := Real.rpow_nonneg hu0.le _

  have hlog : Real.log (u ^ (m:ℝ)) ≤ (a/2) * u := by
    rw [Real.log_rpow hu0]
    have h2 : Real.log u ≤ 2 * u ^ ((1:ℝ)/2) := by
      have := Real.log_le_rpow_div hu0.le (by norm_num : (0:ℝ) < 1/2)
      calc Real.log u ≤ u ^ ((1:ℝ)/2) / (1/2) := this
        _ = 2 * u ^ ((1:ℝ)/2) := by ring
    have h3 : m * Real.log u ≤ 2*m * u ^ ((1:ℝ)/2) := by nlinarith [Real.log_nonneg hu1]
    have h4 : 2*m * u ^ ((1:ℝ)/2) ≤ (a/2) * u := by
      have h5 : (4*m/a) * u ^ ((1:ℝ)/2) ≤ u ^ ((1:ℝ)/2) * u ^ ((1:ℝ)/2) :=
        mul_le_mul_of_nonneg_right hsq hs0
      rw [hss] at h5
      have h6 : a * ((4*m/a) * u ^ ((1:ℝ)/2)) = 4*m*u ^ ((1:ℝ)/2) := by
        field_simp
      nlinarith [h5, ha]
    linarith
  have h7 : u ^ (m:ℝ) ≤ Real.exp ((a/2) * u) :=
    (Real.log_le_iff_le_exp (Real.rpow_pos_of_pos hu0 _)).mp hlog
  calc u ^ (m:ℝ) * Real.exp (-(a * u))
      ≤ Real.exp ((a/2) * u) * Real.exp (-(a * u)) :=
        mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
    _ = Real.exp (-((a/2) * u)) := by
        rw [← Real.exp_add]
        ring_nf
set_option maxHeartbeats 1000000 in
lemma delta_facts (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∀ u : ℝ, max 2 ((80/a)^2) ≤ u →
    Real.exp (-(a * u)) / Real.exp (-((a/2) * u)) = Real.exp (-((a/2) * u)) ∧
    u ^ (10:ℝ) * Real.exp (-((a/2) * u)) ≤ Real.exp (-((a/4) * u)) ∧
    2 * u ^ (10:ℝ) ≤ Real.exp (u ^ (10:ℝ)) * Real.exp (-((a/4) * u)) := by
  intro u hu
  have hu2 : (2:ℝ) ≤ u := le_trans (le_max_left _ _) hu
  have hu1 : (1:ℝ) ≤ u := by linarith
  have hu0 : (0:ℝ) < u := by linarith
  refine ⟨?_, ?_, ?_⟩
  ·
    rw [← Real.exp_sub]
    congr 1
    ring
  ·
    have h1 := rpow_exp_absorb (a/2) 10 (by linarith) (by norm_num) u ?_
    · have h2 : (a/2)/2 = a/4 := by ring
      rw [h2] at h1
      exact h1
    · apply max_le
      · linarith
      · have h3 : (4*10/(a/2)) = 80/a := by
          field_simp
          ring
        rw [h3]
        exact le_trans (le_max_right _ _) hu
  ·
    have hu10pos : (0:ℝ) < u ^ (10:ℝ) := Real.rpow_pos_of_pos hu0 _
    have hlog : Real.log (2 * u ^ (10:ℝ)) ≤ u ^ (10:ℝ) - (a/4) * u := by
      rw [Real.log_mul (by norm_num) hu10pos.ne', Real.log_rpow hu0]
      have h4 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      have h5 : Real.log u ≤ 2 * u ^ ((1:ℝ)/2) := by
        have := Real.log_le_rpow_div hu0.le (by norm_num : (0:ℝ) < 1/2)
        calc Real.log u ≤ u ^ ((1:ℝ)/2) / (1/2) := this
          _ = 2 * u ^ ((1:ℝ)/2) := by ring
      have h6 : u ^ ((1:ℝ)/2) ≤ u := by
        calc u ^ ((1:ℝ)/2) ≤ u ^ (1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
          _ = u := Real.rpow_one u
      have h7 : u ^ (9:ℝ) ≥ 512 := by
        calc (512:ℝ) = 2 ^ (9:ℝ) := by
              rw [show (9:ℝ) = ((9:ℕ):ℝ) by norm_num, Real.rpow_natCast]
              norm_num
          _ ≤ u ^ (9:ℝ) := Real.rpow_le_rpow (by norm_num) hu2 (by norm_num)
      have h8 : u ^ (10:ℝ) = u ^ (9:ℝ) * u := by
        rw [show (10:ℝ) = 9 + 1 by norm_num, Real.rpow_add hu0, Real.rpow_one]
      have h9 : (a/4) * u ≤ u := by nlinarith
      have h56 : Real.log u ≤ 2*u := by nlinarith [h5, h6, Real.log_nonneg hu1]
      have hkey : u ^ (9:ℝ) * u ≥ 512 * u := by nlinarith [h7, hu0]
      have hA : u ^ (10:ℝ) ≥ 512 * u := by
        rw [h8]
        linarith
      have hC : Real.log 2 + 10 * Real.log u ≤ 1 + 20 * u := by linarith [h4, h56]
      calc Real.log 2 + 10 * Real.log u ≤ 1 + 20 * u := hC
        _ ≤ 511 * u := by linarith
        _ = 512 * u - u := by ring
        _ ≤ u ^ (10:ℝ) - u := sub_le_sub_right hA u
        _ ≤ u ^ (10:ℝ) - (a/4) * u := sub_le_sub_left h9 _
    have h10 : (0:ℝ) < 2 * u ^ (10:ℝ) := by positivity
    have h11 := (Real.log_le_iff_le_exp h10).mp hlog
    calc 2 * u ^ (10:ℝ) ≤ Real.exp (u ^ (10:ℝ) - (a/4) * u) := h11
      _ = Real.exp (u ^ (10:ℝ)) * Real.exp (-((a/4) * u)) := by
          rw [← Real.exp_add]
          ring_nf
set_option maxHeartbeats 1000000 in
open ArithmeticFunction in
theorem psi_sharp_SW_rate (hOMAStop1 : _root_.OMAStop1) (hOMAStop3 : _root_.OMAStop3) (hOMAStop4 : _root_.OMAStop4) (B : ℝ) (hB : 1 ≤ B) :
    ∃ c₅ C₅ X₀ : ℝ, 0 < c₅ ∧ 0 < C₅ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
    (N:ℝ) ≤ Real.log X ^ (B : ℝ) →
    ‖∑ n ∈ Finset.range (⌊X⌋₊ + 1), χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ)‖
      ≤ C₅ * X * Real.exp (-(c₅ * Real.log X ^ ((1:ℝ)/10))) := by
  obtain ⟨c₂, C₂, X₀', hc₂0, hC₂0, hrate⟩ := (psi_smooth_SW_rate (hOMAStop1 := hOMAStop1) (hOMAStop3 := hOMAStop3) (hOMAStop4 := hOMAStop4)) B hB
  set a := min c₂ 1 with hadef
  have ha0 : 0 < a := lt_min hc₂0 one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  have hac₂ : a ≤ c₂ := min_le_left _ _
  set M := max 2 ((80/a)^2) with hMdef
  have hM2 : (2:ℝ) ≤ M := le_max_left _ _
  have hM0 : (0:ℝ) ≤ M := by linarith
  refine ⟨a/4, 5*C₂ + 3, max X₀' (Real.exp (M^10)), by positivity, by positivity, ?_⟩
  intro X hX N _ χ hχ hNB
  have hXX₀ : X₀' ≤ X := le_trans (le_max_left _ _) hX

  have hLM : M^10 ≤ Real.log X := by
    have h1 : Real.exp (M^10) ≤ X := le_trans (le_max_right _ _) hX
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hM10 : (1024:ℝ) ≤ M^10 := by
    calc (1024:ℝ) = 2^10 := by norm_num
      _ ≤ M^10 := by
          apply pow_le_pow_left₀ (by norm_num) hM2
  have hL1 : (1:ℝ) ≤ Real.log X := by linarith
  have hL0 : (0:ℝ) < Real.log X := by linarith
  have hX2 : (2:ℝ) ≤ X := by
    have h1 : Real.exp (M^10) ≤ X := le_trans (le_max_right _ _) hX
    have h2 : (2:ℝ) ≤ Real.exp (M^10) := by
      have h3 := Real.add_one_le_exp (M^10)
      linarith
    linarith
  have hX1 : (1:ℝ) < X := by linarith
  have hX0 : (0:ℝ) < X := by linarith
  set u := Real.log X ^ ((1:ℝ)/10) with hudef
  have hu0 : (0:ℝ) < u := Real.rpow_pos_of_pos hL0 _
  have huM : M ≤ u := by
    have h1 : (M^10) ^ ((1:ℝ)/10) ≤ (Real.log X) ^ ((1:ℝ)/10) :=
      Real.rpow_le_rpow (by positivity) hLM (by norm_num)
    rwa [show (M:ℝ)^10 = M^((10:ℕ):ℝ) from by rw [Real.rpow_natCast],
      ← Real.rpow_mul hM0, show ((10:ℕ):ℝ) * ((1:ℝ)/10) = 1 by norm_num,
      Real.rpow_one] at h1
  have hu1 : (1:ℝ) ≤ u := by linarith
  have hu10 : u ^ (10:ℝ) = Real.log X := by
    rw [hudef, ← Real.rpow_mul hL0.le]
    norm_num

  set δ := Real.exp (-((a/2) * u)) with hδdef
  have hδ0 : (0:ℝ) < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 := by
    rw [hδdef]
    apply Real.exp_le_one_iff.mpr
    nlinarith
  set Y := X * (1 + δ) with hYdef
  have hXY : X < Y := by
    rw [hYdef]
    nlinarith
  have hY2X : Y ≤ 2*X := by
    rw [hYdef]
    nlinarith
  have hYX₀ : X₀' ≤ Y := by linarith
  have hlogXY : Real.log X ≤ Real.log Y := Real.log_le_log hX0 hXY.le
  have hNB_Y : (N:ℝ) ≤ Real.log Y ^ (B : ℝ) := by
    calc (N:ℝ) ≤ Real.log X ^ (B:ℝ) := hNB
      _ ≤ Real.log Y ^ (B:ℝ) := Real.rpow_le_rpow hL0.le hlogXY (by linarith)

  have hrX : Real.exp (-(c₂ * Real.log Y ^ ((1:ℝ)/10))) ≤ Real.exp (-(a * u)) := by
    apply Real.exp_le_exp.mpr
    have h1 : u ≤ Real.log Y ^ ((1:ℝ)/10) :=
      Real.rpow_le_rpow hL0.le hlogXY (by norm_num)
    nlinarith [Real.rpow_nonneg (Real.log_nonneg (by linarith : (1:ℝ) ≤ Y)) ((1:ℝ)/10), hu0]
  have hrXX : Real.exp (-(c₂ * Real.log X ^ ((1:ℝ)/10))) ≤ Real.exp (-(a * u)) := by
    apply Real.exp_le_exp.mpr
    rw [← hudef]
    nlinarith [hu0]
  have hSX := hrate X hXX₀ N χ hχ hNB
  have hSY := hrate Y hYX₀ N χ hχ hNB_Y
  have hSX' : ‖∑ n ∈ Finset.range (⌊X⌋₊ + 1),
      χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (1 - (n : ℝ) / X)‖
      ≤ C₂ * X * Real.exp (-(a * u)) := by
    calc ‖_‖ ≤ C₂ * X * Real.exp (-(c₂ * Real.log X ^ ((1:ℝ)/10))) := hSX
      _ ≤ C₂ * X * Real.exp (-(a * u)) := by
          apply mul_le_mul_of_nonneg_left hrXX (by positivity)
  have hSY' : ‖∑ n ∈ Finset.range (⌊Y⌋₊ + 1),
      χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (1 - (n : ℝ) / Y)‖
      ≤ C₂ * (2*X) * Real.exp (-(a * u)) := by
    calc ‖_‖ ≤ C₂ * Y * Real.exp (-(c₂ * Real.log Y ^ ((1:ℝ)/10))) := hSY
      _ ≤ C₂ * (2*X) * Real.exp (-(a * u)) := by
          apply mul_le_mul (by nlinarith) hrX (Real.exp_pos _).le (by positivity)

  have hid := two_scale_identity χ X Y hX0 hXY.le
  have hR := boundary_sum_bound χ X Y hX2 hXY.le
  have hrec := sharp_recovery_norm
    (∑ n ∈ Finset.range (⌊X⌋₊ + 1), χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ))
    (∑ n ∈ Finset.range (⌊Y⌋₊ + 1), χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (1 - (n : ℝ) / Y))
    (∑ n ∈ Finset.range (⌊X⌋₊ + 1), χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (1 - (n : ℝ) / X))
    (∑ n ∈ Finset.Ico (⌊X⌋₊+1) (⌊Y⌋₊+1),
      χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ) * (((Y:ℝ) : ℂ) - ((n:ℝ) : ℂ)))
    X Y (C₂ * (2*X) * Real.exp (-(a * u))) (C₂ * X * Real.exp (-(a * u)))
    ((Y - X + 1) * ((Y - X) * Real.log Y))
    hX0 hXY hid hSY' hSX' hR

  obtain ⟨hdf1, hdf2, hdf3⟩ := delta_facts a ha0 ha1 u (hMdef ▸ huM)

  have hYX : Y - X = δ * X := by rw [hYdef]; ring
  have hlog2X : Real.log Y ≤ 2 * u ^ (10:ℝ) := by
    have h1 : Real.log Y ≤ Real.log (2*X) := Real.log_le_log (by linarith) hY2X
    have h2 : Real.log (2*X) = Real.log 2 + Real.log X := Real.log_mul (by norm_num) hX0.ne'
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    rw [hu10]
    linarith [hL1]

  set E := Real.exp (-(a * u)) with hEdef
  set F := Real.exp (-((a/4) * u)) with hFdef
  have hE0 : (0:ℝ) < E := Real.exp_pos _
  have hF0 : (0:ℝ) < F := Real.exp_pos _
  have hδF : δ ≤ F := by
    rw [hδdef, hFdef]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hEδ : E / δ = δ := hdf1
  have hu10F : u ^ (10:ℝ) * δ ≤ F := hdf2
  have h2u10 : 2 * u ^ (10:ℝ) ≤ X * F := by
    have h1 : Real.exp (u ^ (10:ℝ)) = X := by
      rw [hu10, Real.exp_log hX0]
    calc 2 * u ^ (10:ℝ) ≤ Real.exp (u ^ (10:ℝ)) * F := hdf3
      _ = X * F := by rw [h1]

  have hδX0 : (0:ℝ) < δ * X := by positivity
  have hnum1 : Y * (C₂ * (2*X) * E) + X * (C₂ * X * E) ≤ 5 * C₂ * X^2 * E := by
    have h1 : Y * (C₂ * (2*X) * E) ≤ (2*X) * (C₂ * (2*X) * E) := by
      apply mul_le_mul_of_nonneg_right hY2X (by positivity)
    nlinarith [hE0, hX0, hC₂0]
  have hdiv1 : (5 * C₂ * X^2 * E) / (δ * X) = 5 * C₂ * X * δ := by
    rw [show (5 * C₂ * X^2 * E) / (δ * X) = 5 * C₂ * X * (E / δ) from by
      field_simp]
    rw [hEδ]
  have hdiv2 : ((δ * X + 1) * ((δ * X) * Real.log Y)) / (δ * X)
      = (δ * X + 1) * Real.log Y := by
    field_simp

  have hfinal : (Y * (C₂ * (2*X) * E) + X * (C₂ * X * E)
      + (Y - X + 1) * ((Y - X) * Real.log Y)) / (Y - X)
      ≤ (5*C₂ + 3) * X * F := by
    rw [hYX]
    rw [add_div]
    have hp1 : (Y * (C₂ * (2*X) * E) + X * (C₂ * X * E)) / (δ * X)
        ≤ (5 * C₂ * X^2 * E) / (δ * X) :=
      div_le_div_of_nonneg_right hnum1 hδX0.le
    rw [hdiv1] at hp1
    rw [hdiv2]
    have hp2 : 5 * C₂ * X * δ ≤ 5 * C₂ * X * F := by
      apply mul_le_mul_of_nonneg_left hδF (by positivity)
    have hp3 : (δ * X + 1) * Real.log Y ≤ (δ * X + 1) * (2 * u ^ (10:ℝ)) := by
      apply mul_le_mul_of_nonneg_left hlog2X (by positivity)
    have hp4 : (δ * X + 1) * (2 * u ^ (10:ℝ))
        = (2 * u ^ (10:ℝ) * δ) * X + 2 * u ^ (10:ℝ) := by ring
    have hp5 : (2 * u ^ (10:ℝ) * δ) * X ≤ 2 * F * X := by
      apply mul_le_mul_of_nonneg_right _ hX0.le
      calc 2 * u ^ (10:ℝ) * δ = 2 * (u ^ (10:ℝ) * δ) := by ring
        _ ≤ 2 * F := by linarith [hu10F]
    calc (Y * (C₂ * (2*X) * E) + X * (C₂ * X * E)) / (δ * X)
          + (δ * X + 1) * Real.log Y
        ≤ 5 * C₂ * X * δ + (δ * X + 1) * (2 * u ^ (10:ℝ)) := by
          linarith [hp1, hp3]
      _ ≤ 5 * C₂ * X * F + (2 * F * X + X * F) := by
          rw [hp4]
          have := add_le_add hp5 h2u10
          linarith [hp2, this]
      _ = (5*C₂ + 3) * X * F := by ring
  calc ‖∑ n ∈ Finset.range (⌊X⌋₊ + 1), χ (n : ZMod N) * ((vonMangoldt n : ℝ) : ℂ)‖
      ≤ (Y * (C₂ * (2*X) * E) + X * (C₂ * X * E)
          + (Y - X + 1) * ((Y - X) * Real.log Y)) / (Y - X) := hrec
    _ ≤ (5*C₂ + 3) * X * F := hfinal
set_option maxHeartbeats 4000000 in
open DirichletCharacter Complex ArithmeticFunction Finset in
theorem siegel_walfisz_proven (hOMAStop1 : _root_.OMAStop1) (hOMAStop2 : _root_.OMAStop2) (hOMAStop3 : _root_.OMAStop3) (hOMAStop4 : _root_.OMAStop4) (B : ℝ) (hB : 1 ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log X ^ (B : ℝ) →
    ∀ a : ZMod q, IsUnit a →
    |(∑ n ∈ Finset.range (⌊X⌋₊ + 1), if a = ((n : ZMod q)) then vonMangoldt n else 0)
      - X / q.totient| ≤ C * X * Real.exp (-c * Real.log X ^ ((1:ℝ)/10)) := by
  obtain ⟨c₃, C₃, hc₃0, hC₃0, hχ₀⟩ := (psi_unit_sum_bound (hOMAStop2 := hOMAStop2))
  obtain ⟨c₅, C₅, X₅, hc₅0, hC₅0, hsharp⟩ := (psi_sharp_SW_rate (hOMAStop1 := hOMAStop1) (hOMAStop3 := hOMAStop3) (hOMAStop4 := hOMAStop4)) B hB
  set c := min (min c₃ (c₅/2)) (1/2) with hcdef
  have hc0 : 0 < c := by
    apply lt_min (lt_min hc₃0 (by linarith)) (by norm_num)
  set M := max 2 (max ((40*B/c₅)^2) (Real.log (60*B))) with hMdef
  have hM2 : (2:ℝ) ≤ M := le_max_left _ _
  refine ⟨c, C₃ + C₅ + 1, by positivity, by positivity,
    max X₅ (Real.exp (M^10)), ?_⟩
  intro X hX q _ hqB a ha
  have hXX₅ : X₅ ≤ X := le_trans (le_max_left _ _) hX
  have hLM : M^10 ≤ Real.log X := by
    have h1 : Real.exp (M^10) ≤ X := le_trans (le_max_right _ _) hX
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hM10 : (1024:ℝ) ≤ M^10 := by
    calc (1024:ℝ) = 2^10 := by norm_num
      _ ≤ M^10 := pow_le_pow_left₀ (by norm_num) hM2 10
  have hL1 : (1:ℝ) ≤ Real.log X := by linarith
  have hL0 : (0:ℝ) < Real.log X := by linarith
  have hX2 : (2:ℝ) ≤ X := by
    have h1 : Real.exp (M^10) ≤ X := le_trans (le_max_right _ _) hX
    have h2 := Real.add_one_le_exp (M^10)
    linarith
  have hX0 : (0:ℝ) < X := by linarith
  set u := Real.log X ^ ((1:ℝ)/10) with hudef
  have hu0 : (0:ℝ) < u := Real.rpow_pos_of_pos hL0 _
  have huM : M ≤ u := by
    have h1 : (M^10) ^ ((1:ℝ)/10) ≤ (Real.log X) ^ ((1:ℝ)/10) :=
      Real.rpow_le_rpow (by positivity) hLM (by norm_num)
    rwa [show (M:ℝ)^10 = M^((10:ℕ):ℝ) from by rw [Real.rpow_natCast],
      ← Real.rpow_mul (by linarith : (0:ℝ) ≤ M),
      show ((10:ℕ):ℝ) * ((1:ℝ)/10) = 1 by norm_num, Real.rpow_one] at h1
  have hu2 : (2:ℝ) ≤ u := le_trans hM2 huM
  have hu10 : u ^ (10:ℝ) = Real.log X := by
    rw [hudef, ← Real.rpow_mul hL0.le]
    norm_num

  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hφ1 : 1 ≤ q.totient := Nat.totient_pos.mpr (by omega)
  have hφq : q.totient ≤ q := Nat.totient_le q

  have hAP := psi_ap_orthogonality q a ha (⌊X⌋₊ + 1)
  have ha_inv : IsUnit (a⁻¹ : ZMod q) :=
    IsUnit.of_mul_eq_one a (ZMod.inv_mul_of_unit a ha)
  have hone : (1 : DirichletCharacter ℂ q) a⁻¹ = 1 := MulChar.one_apply ha_inv

  have hψ₀ : (∑ n ∈ Finset.range (⌊X⌋₊ + 1),
      (1 : DirichletCharacter ℂ q) ((n : ZMod q)) * ((vonMangoldt n : ℝ) : ℂ))
      = (((∑ n ∈ Finset.range (⌊X⌋₊ + 1),
          if IsUnit ((n : ℕ) : ZMod q) then vonMangoldt n else 0 : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : IsUnit ((n : ℕ) : ZMod q)
    · rw [MulChar.one_apply h, if_pos h, one_mul]
    · rw [MulChar.map_nonunit _ h, if_neg h, zero_mul, Complex.ofReal_zero]

  have hSreal : (∑ n ∈ Finset.range (⌊X⌋₊ + 1),
      if a = ((n : ZMod q)) then ((vonMangoldt n : ℝ) : ℂ) else 0)
      = (((∑ n ∈ Finset.range (⌊X⌋₊ + 1),
          if a = ((n : ZMod q)) then vonMangoldt n else 0 : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : a = ((n : ZMod q))
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, Complex.ofReal_zero]

  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)),
    hone, one_mul, hψ₀] at hAP

  have hqB' : (q:ℝ) ≤ Real.log X ^ (B:ℝ) := hqB
  have hsharp' : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      ‖χ a⁻¹ * (∑ n ∈ Finset.range (⌊X⌋₊ + 1),
        χ ((n : ZMod q)) * ((vonMangoldt n : ℝ) : ℂ))‖
      ≤ C₅ * X * Real.exp (-(c₅ * u)) := by
    intro χ hχ
    have hne := Finset.ne_of_mem_erase hχ
    rw [norm_mul]
    calc ‖χ a⁻¹‖ * ‖∑ n ∈ Finset.range (⌊X⌋₊ + 1),
          χ ((n : ZMod q)) * ((vonMangoldt n : ℝ) : ℂ)‖
        ≤ 1 * (C₅ * X * Real.exp (-(c₅ * u))) := by
          apply mul_le_mul (DirichletCharacter.norm_le_one χ _) _ (norm_nonneg _) zero_le_one
          rw [hudef]
          exact hsharp X hXX₅ q χ hne hqB'
      _ = C₅ * X * Real.exp (-(c₅ * u)) := one_mul _

  have hcard : (Finset.univ.erase (1 : DirichletCharacter ℂ q)).card
      = q.totient - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  have hsum_erase : ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      χ a⁻¹ * (∑ n ∈ Finset.range (⌊X⌋₊ + 1),
        χ ((n : ZMod q)) * ((vonMangoldt n : ℝ) : ℂ))‖
      ≤ ((q.totient - 1 : ℕ) : ℝ) * (C₅ * X * Real.exp (-(c₅ * u))) := by
    calc ‖_‖ ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          ‖χ a⁻¹ * (∑ n ∈ Finset.range (⌊X⌋₊ + 1),
            χ ((n : ZMod q)) * ((vonMangoldt n : ℝ) : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          (C₅ * X * Real.exp (-(c₅ * u))) := Finset.sum_le_sum hsharp'
      _ = ((q.totient - 1 : ℕ) : ℝ) * (C₅ * X * Real.exp (-(c₅ * u))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]

  have hq_u : (q:ℝ) ≤ u ^ (10*B : ℝ) := by
    calc (q:ℝ) ≤ Real.log X ^ (B:ℝ) := hqB
      _ = u ^ (10*B : ℝ) := by
          rw [← hu10, ← Real.rpow_mul (Real.rpow_nonneg hL0.le _)]
  have habsorb : u ^ (10*B : ℝ) * Real.exp (-(c₅ * u)) ≤ Real.exp (-((c₅/2) * u)) := by
    apply rpow_exp_absorb c₅ (10*B) hc₅0 (by linarith) u
    apply max_le (by linarith)
    calc (4*(10*B)/c₅)^2 = (40*B/c₅)^2 := by ring_nf
      _ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      _ ≤ u := huM
  have hcount : ((q.totient - 1 : ℕ) : ℝ) * (C₅ * X * Real.exp (-(c₅ * u)))
      ≤ C₅ * X * Real.exp (-((c₅/2) * u)) := by
    have h1 : ((q.totient - 1 : ℕ) : ℝ) ≤ (q:ℝ) := by
      have h2 : q.totient - 1 ≤ q := by omega
      exact_mod_cast h2
    calc ((q.totient - 1 : ℕ) : ℝ) * (C₅ * X * Real.exp (-(c₅ * u)))
        ≤ u ^ (10*B : ℝ) * (C₅ * X * Real.exp (-(c₅ * u))) := by
          apply mul_le_mul_of_nonneg_right (le_trans h1 hq_u) (by positivity)
      _ = C₅ * X * (u ^ (10*B : ℝ) * Real.exp (-(c₅ * u))) := by ring
      _ ≤ C₅ * X * Real.exp (-((c₅/2) * u)) := by
          apply mul_le_mul_of_nonneg_left habsorb (by positivity)

  have hχ₀X := hχ₀ q X hX2
  have hpolylog : (Real.log X / Real.log 2 + 1) * Real.log q ≤ X * Real.exp (-((1:ℝ)/2 * u)) := by
    have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have h1 : Real.log X / Real.log 2 + 1 ≤ 3 * u ^ (10:ℝ) := by
      have h2 : Real.log X / Real.log 2 ≤ 2 * Real.log X := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [hL0]
      have h3 : (1:ℝ) ≤ u ^ (10:ℝ) := by
        rw [hu10]
        exact hL1
      have h3b : u ^ (10:ℝ) = Real.log X := hu10
      linarith
    have h4 : Real.log q ≤ 20 * B * u := by
      rcases eq_or_lt_of_le hq1 with heq | hgt
      · rw [← heq]
        simp
        positivity
      · have h5 : Real.log q ≤ Real.log (Real.log X ^ (B:ℝ)) :=
          Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)) hqB
        rw [Real.log_rpow hL0, ← hu10, Real.log_rpow hu0] at h5
        have h6 : Real.log u ≤ 2 * u ^ ((1:ℝ)/2) := by
          have := Real.log_le_rpow_div hu0.le (by norm_num : (0:ℝ) < 1/2)
          calc Real.log u ≤ u ^ ((1:ℝ)/2) / (1/2) := this
            _ = 2 * u ^ ((1:ℝ)/2) := by ring
        have h7 : u ^ ((1:ℝ)/2) ≤ u := by
          calc u ^ ((1:ℝ)/2) ≤ u ^ (1:ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = u := Real.rpow_one u
        calc Real.log q ≤ B * (10 * Real.log u) := h5
          _ ≤ B * (10 * (2 * u)) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith)
              nlinarith [h6, h7]
          _ = 20 * B * u := by ring
    have h8 : (Real.log X / Real.log 2 + 1) * Real.log q ≤ 60 * B * u ^ (11:ℝ) := by
      have h9 : (0:ℝ) ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq1)
      have h10 : u ^ (10:ℝ) * u = u ^ (11:ℝ) := by
        rw [show (11:ℝ) = 10 + 1 by norm_num, Real.rpow_add hu0, Real.rpow_one]
      calc (Real.log X / Real.log 2 + 1) * Real.log q
          ≤ (3 * u ^ (10:ℝ)) * (20 * B * u) := by
            apply mul_le_mul h1 h4 h9 (by positivity)
        _ = 60 * B * (u ^ (10:ℝ) * u) := by ring
        _ = 60 * B * u ^ (11:ℝ) := by rw [h10]

    have hB60 : (0:ℝ) < 60 * B := by linarith
    have hu11pos : (0:ℝ) < u ^ (11:ℝ) := Real.rpow_pos_of_pos hu0 _
    have h11 : Real.log (60 * B * u ^ (11:ℝ)) ≤ Real.log X - (1:ℝ)/2 * u := by
      rw [Real.log_mul hB60.ne' hu11pos.ne', Real.log_rpow hu0]
      have hlogB : Real.log (60 * B) ≤ u :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) huM
      have h6 : Real.log u ≤ 2 * u ^ ((1:ℝ)/2) := by
        have := Real.log_le_rpow_div hu0.le (by norm_num : (0:ℝ) < 1/2)
        calc Real.log u ≤ u ^ ((1:ℝ)/2) / (1/2) := this
          _ = 2 * u ^ ((1:ℝ)/2) := by ring
      have h7 : u ^ ((1:ℝ)/2) ≤ u := by
        calc u ^ ((1:ℝ)/2) ≤ u ^ (1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = u := Real.rpow_one u
      have h6b : Real.log u ≤ 2 * u := by linarith
      have h9 : (512:ℝ) ≤ u ^ (9:ℝ) := by
        calc (512:ℝ) = 2 ^ (9:ℝ) := by
              rw [show (9:ℝ) = ((9:ℕ):ℝ) by norm_num, Real.rpow_natCast]
              norm_num
          _ ≤ u ^ (9:ℝ) := Real.rpow_le_rpow (by norm_num) hu2 (by norm_num)
      have h10' : u ^ (10:ℝ) = u ^ (9:ℝ) * u := by
        rw [show (10:ℝ) = 9 + 1 by norm_num, Real.rpow_add hu0, Real.rpow_one]
      have h512 : 512 * u ≤ u ^ (10:ℝ) := by
        rw [h10']
        nlinarith [hu0]
      have hLX : u ^ (10:ℝ) = Real.log X := hu10
      linarith
    have h12 : 60 * B * u ^ (11:ℝ) ≤ X * Real.exp (-((1:ℝ)/2 * u)) := by
      have h13 := (Real.log_le_iff_le_exp (mul_pos hB60 hu11pos)).mp h11
      calc 60 * B * u ^ (11:ℝ) ≤ Real.exp (Real.log X - (1:ℝ)/2 * u) := h13
        _ = X * Real.exp (-((1:ℝ)/2 * u)) := by
            rw [show Real.log X - (1:ℝ)/2 * u = Real.log X + -((1:ℝ)/2 * u) by ring,
              Real.exp_add, Real.exp_log hX0]
    exact le_trans h8 h12

  have hψ₀dev : ‖((((∑ n ∈ Finset.range (⌊X⌋₊ + 1),
        if IsUnit ((n : ℕ) : ZMod q) then vonMangoldt n else 0) : ℝ)) : ℂ) - ((X:ℝ) : ℂ)‖
      ≤ C₃ * X * Real.exp (-(c₃ * u)) + X * Real.exp (-((1:ℝ)/2 * u)) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc |(∑ n ∈ Finset.range (⌊X⌋₊ + 1),
          if IsUnit ((n : ℕ) : ZMod q) then vonMangoldt n else 0) - X|
        ≤ C₃ * X * Real.exp (-c₃ * Real.log X ^ ((1:ℝ)/10))
          + (Real.log X / Real.log 2 + 1) * Real.log q := hχ₀X
      _ ≤ C₃ * X * Real.exp (-(c₃ * u)) + X * Real.exp (-((1:ℝ)/2 * u)) := by
          apply add_le_add _ hpolylog
          rw [← hudef, neg_mul]

  have hec₃ : Real.exp (-(c₃ * u)) ≤ Real.exp (-(c * u)) := by
    apply Real.exp_le_exp.mpr
    have hcc : c ≤ c₃ := le_trans (min_le_left _ _) (min_le_left _ _)
    have := mul_le_mul_of_nonneg_right hcc hu0.le
    linarith
  have hec₅ : Real.exp (-((c₅/2) * u)) ≤ Real.exp (-(c * u)) := by
    apply Real.exp_le_exp.mpr
    have hcc : c ≤ c₅/2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have := mul_le_mul_of_nonneg_right hcc hu0.le
    linarith
  have heh : Real.exp (-((1:ℝ)/2 * u)) ≤ Real.exp (-(c * u)) := by
    apply Real.exp_le_exp.mpr
    have hcc : c ≤ 1/2 := min_le_right _ _
    have := mul_le_mul_of_nonneg_right hcc hu0.le
    linarith

  have hdev : ((q.totient : ℕ) : ℂ) * (∑ n ∈ Finset.range (⌊X⌋₊ + 1),
        if a = ((n : ZMod q)) then ((vonMangoldt n : ℝ) : ℂ) else 0) - ((X:ℝ) : ℂ)
      = (((((∑ n ∈ Finset.range (⌊X⌋₊ + 1),
          if IsUnit ((n : ℕ) : ZMod q) then vonMangoldt n else 0) : ℝ)) : ℂ) - ((X:ℝ) : ℂ))
        + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            χ a⁻¹ * (∑ n ∈ Finset.range (⌊X⌋₊ + 1),
              χ ((n : ZMod q)) * ((vonMangoldt n : ℝ) : ℂ)) := by
    linear_combination hAP

  have hnorm : ‖((q.totient : ℕ) : ℂ) * (∑ n ∈ Finset.range (⌊X⌋₊ + 1),
        if a = ((n : ZMod q)) then ((vonMangoldt n : ℝ) : ℂ) else 0) - ((X:ℝ) : ℂ)‖
      ≤ (C₃ + C₅ + 1) * (X * Real.exp (-(c * u))) := by
    rw [hdev]
    have hstep : ‖(((((∑ n ∈ Finset.range (⌊X⌋₊ + 1),
          if IsUnit ((n : ℕ) : ZMod q) then vonMangoldt n else 0) : ℝ)) : ℂ) - ((X:ℝ) : ℂ))
        + ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            χ a⁻¹ * (∑ n ∈ Finset.range (⌊X⌋₊ + 1),
              χ ((n : ZMod q)) * ((vonMangoldt n : ℝ) : ℂ))‖
        ≤ (C₃ * X * Real.exp (-(c₃ * u)) + X * Real.exp (-((1:ℝ)/2 * u)))
          + C₅ * X * Real.exp (-((c₅/2) * u)) :=
      le_trans (norm_add_le _ _) (add_le_add hψ₀dev (le_trans hsum_erase hcount))
    have b₁ : C₃ * X * Real.exp (-(c₃ * u)) ≤ C₃ * X * Real.exp (-(c * u)) :=
      mul_le_mul_of_nonneg_left hec₃ (mul_nonneg hC₃0.le hX0.le)
    have b₂ : X * Real.exp (-((1:ℝ)/2 * u)) ≤ X * Real.exp (-(c * u)) :=
      mul_le_mul_of_nonneg_left heh hX0.le
    have b₃ : C₅ * X * Real.exp (-((c₅/2) * u)) ≤ C₅ * X * Real.exp (-(c * u)) :=
      mul_le_mul_of_nonneg_left hec₅ (mul_nonneg hC₅0.le hX0.le)
    have hfold : C₃ * X * Real.exp (-(c * u)) + X * Real.exp (-(c * u))
        + C₅ * X * Real.exp (-(c * u)) = (C₃ + C₅ + 1) * (X * Real.exp (-(c * u))) := by
      ring
    linarith

  have hreal : |(q.totient : ℝ) * (∑ n ∈ Finset.range (⌊X⌋₊ + 1),
        if a = ((n : ZMod q)) then vonMangoldt n else 0) - X|
      ≤ (C₃ + C₅ + 1) * (X * Real.exp (-(c * u))) := by
    have hcast : ((q.totient : ℕ) : ℂ) * (∑ n ∈ Finset.range (⌊X⌋₊ + 1),
          if a = ((n : ZMod q)) then ((vonMangoldt n : ℝ) : ℂ) else 0) - ((X:ℝ) : ℂ)
        = ((((q.totient : ℝ) * (∑ n ∈ Finset.range (⌊X⌋₊ + 1),
            if a = ((n : ZMod q)) then vonMangoldt n else 0) - X) : ℝ) : ℂ) := by
      rw [hSreal]
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm

  have hφ0 : (0:ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hφ1
  have hφ1' : (1:ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast hφ1
  have hfinal : |(∑ n ∈ Finset.range (⌊X⌋₊ + 1),
        if a = ((n : ZMod q)) then vonMangoldt n else 0) - X / q.totient|
      ≤ (C₃ + C₅ + 1) * (X * Real.exp (-(c * u))) := by
    have hdiv : (∑ n ∈ Finset.range (⌊X⌋₊ + 1),
          if a = ((n : ZMod q)) then vonMangoldt n else 0) - X / q.totient
        = ((q.totient : ℝ) * (∑ n ∈ Finset.range (⌊X⌋₊ + 1),
            if a = ((n : ZMod q)) then vonMangoldt n else 0) - X) / q.totient := by
      field_simp
    rw [hdiv, abs_div, abs_of_pos hφ0]
    exact le_trans (div_le_self (abs_nonneg _) hφ1') hreal
  have hassoc : (C₃ + C₅ + 1) * (X * Real.exp (-(c * u)))
      = (C₃ + C₅ + 1) * X * Real.exp (-(c * u)) := by ring
  rw [neg_mul]
  linarith [hfinal, hassoc]
namespace GoldbachChain
open Finset
namespace MinSum
open Finset
section VaughanDecomposition
open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
end VaughanDecomposition
end MinSum
open MinSum
open Finset
namespace MinorArc
end MinorArc
namespace MinorArc
open Finset
section VonMangoldtParseval
open ArithmeticFunction
open scoped ArithmeticFunction
end VonMangoldtParseval
section ArcDecomposition
open ArithmeticFunction
open scoped ArithmeticFunction
end ArcDecomposition
end MinorArc
open MinorArc
open scoped ArithmeticFunction
section CrossFileInputs
set_option maxHeartbeats 1000000 in
theorem siegel_walfisz (hOMAStop1 : _root_.OMAStop1) (hOMAStop2 : _root_.OMAStop2) (hOMAStop3 : _root_.OMAStop3) (hOMAStop4 : _root_.OMAStop4) (B : ℝ) (hB : 1 ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log X ^ (B : ℝ) →
    ∀ a : ZMod q, IsUnit a →
    |(∑ n ∈ Finset.range (⌊X⌋₊ + 1), if a = ((n : ZMod q)) then Λ n else 0)
      - X / q.totient| ≤ C * X * Real.exp (-c * Real.log X ^ ((1:ℝ)/10)) :=
  (siegel_walfisz_proven (hOMAStop1 := hOMAStop1) (hOMAStop2 := hOMAStop2) (hOMAStop3 := hOMAStop3) (hOMAStop4 := hOMAStop4)) B hB
end CrossFileInputs
set_option maxHeartbeats 1000000 in
lemma self_le_exp_eighth {x : ℝ} (hx : 256 ≤ x) : x ≤ Real.exp (x / 8) := by
  have h2 := Real.add_one_le_exp (x/16)
  have h1 : Real.exp (x/8) = Real.exp (x/16) * Real.exp (x/16) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : (x/16 + 1) * (x/16 + 1) ≤ Real.exp (x/16) * Real.exp (x/16) := by
    have h4 : (0:ℝ) ≤ x/16 + 1 := by linarith
    exact mul_le_mul h2 h2 h4 (Real.exp_pos _).le
  rw [h1]
  nlinarith [h3, mul_nonneg (show (0:ℝ) ≤ x from by linarith)
    (show (0:ℝ) ≤ x - 256 from by linarith)]
set_option maxHeartbeats 1000000 in
open Finset in
set_option maxHeartbeats 4000000 in
theorem rated_progression_bound (hOMAStop1 : _root_.OMAStop1) (hOMAStop2 : _root_.OMAStop2) (hOMAStop3 : _root_.OMAStop3) (hOMAStop4 : _root_.OMAStop4) (B : ℝ) (hB : 1 ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log N ^ (B : ℝ) →
    ∀ r : ℕ, r < q → Nat.gcd r q = 1 →
    ∀ t : ℕ, t ≤ N →
    ‖(∑ n ∈ (Finset.range t).filter (fun n => n % q = r), ((Λ n : ℝ) : ℂ))
      - (t : ℂ) * (1 / (q.totient : ℂ))‖
      ≤ C * N * Real.exp (-c * Real.log N ^ ((1:ℝ)/10)) := by
  obtain ⟨c, C, hc0, hC0, X₀, hSW⟩ := (siegel_walfisz (hOMAStop1 := hOMAStop1) (hOMAStop2 := hOMAStop2) (hOMAStop3 := hOMAStop3) (hOMAStop4 := hOMAStop4)) (2*B) (by linarith)
  refine ⟨c/2, C + 6, by positivity, by positivity, ?_⟩
  obtain ⟨Λ₂, hΛ₂def⟩ : ∃ x : ℝ, x = 256 + (4*c+1)^(10:ℕ) + 4 := ⟨_, rfl⟩
  have hΛ₂256 : 256 ≤ Λ₂ := by
    rw [hΛ₂def]
    have h1 : (0:ℝ) ≤ (4*c+1)^(10:ℕ) := by positivity
    linarith
  refine ⟨max (⌈Real.exp Λ₂⌉₊ + 2) (⌈(max X₀ 0 + 2)^(2:ℕ)⌉₊ + 2), ?_⟩
  intro N hN₀ q hq0 hqB r hrq hgcd t htN
  haveI : NeZero q := ⟨hq0.ne'⟩

  have hNexp : ⌈Real.exp Λ₂⌉₊ + 2 ≤ N := le_trans (le_max_left _ _) hN₀
  have hNX₀ : ⌈(max X₀ 0 + 2)^(2:ℕ)⌉₊ + 2 ≤ N := le_trans (le_max_right _ _) hN₀
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    have h1 : 1 ≤ N := by omega
    exact_mod_cast h1
  have hNR : Real.exp Λ₂ ≤ (N:ℝ) := by
    have h1 : (⌈Real.exp Λ₂⌉₊ : ℝ) ≤ (N:ℝ) := by
      have h2 : ⌈Real.exp Λ₂⌉₊ ≤ N := by omega
      exact_mod_cast h2
    linarith [Nat.le_ceil (Real.exp Λ₂)]
  have hlogN : Λ₂ ≤ Real.log N := by
    calc Λ₂ = Real.log (Real.exp Λ₂) := (Real.log_exp _).symm
      _ ≤ Real.log N := Real.log_le_log (Real.exp_pos _) hNR
  have hlogN4 : (4:ℝ) ≤ Real.log N := by linarith
  have hlogN0 : (0:ℝ) < Real.log N := by linarith
  obtain ⟨L, hLdef⟩ : ∃ x : ℝ, x = Real.log N ^ ((1:ℝ)/10) := ⟨_, rfl⟩
  have hL0 : 0 < L := by
    rw [hLdef]
    exact Real.rpow_pos_of_pos hlogN0 _
  have hLpow : L ^ (10:ℕ) = Real.log N := by
    rw [hLdef, ← Real.rpow_natCast (Real.log N ^ ((1:ℝ)/10)) 10,
      ← Real.rpow_mul hlogN0.le]
    norm_num
  have hL256 : 256 ≤ L ^ (10:ℕ) := by rw [hLpow]; linarith
  have hL4c : 4*c + 1 ≤ L := by
    by_contra hcon
    push_neg at hcon
    have h1 : L ^ (10:ℕ) < (4*c+1) ^ (10:ℕ) :=
      pow_lt_pow_left₀ hcon hL0.le (by norm_num)
    have h2 : (0:ℝ) ≤ (4*c+1)^(10:ℕ) := by positivity
    rw [hLpow] at h1
    rw [hΛ₂def] at hlogN
    linarith
  have hL1 : 1 ≤ L := by
    have h1 : (0:ℝ) ≤ 4*c := by positivity
    linarith
  have hsqrt1 : (1:ℝ) ≤ Real.sqrt N := by
    rw [show (1:ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
    exact Real.sqrt_le_sqrt hN1
  have hsqrtX₀ : max X₀ 0 + 1 ≤ Real.sqrt N := by
    have h1 : ((max X₀ 0 + 2)^(2:ℕ) : ℝ) ≤ (N:ℝ) := by
      have h2 : (⌈(max X₀ 0 + 2)^(2:ℕ)⌉₊ : ℝ) ≤ (N:ℝ) := by
        have h3 : ⌈(max X₀ 0 + 2)^(2:ℕ)⌉₊ ≤ N := by omega
        exact_mod_cast h3
      linarith [Nat.le_ceil ((max X₀ 0 + 2)^(2:ℕ))]
    have h4 : (0:ℝ) ≤ max X₀ 0 + 2 := by
      have h5 := le_max_right X₀ (0:ℝ)
      linarith
    have h6 : max X₀ 0 + 2 ≤ Real.sqrt N := by
      rw [show max X₀ 0 + 2 = Real.sqrt ((max X₀ 0 + 2)^(2:ℕ)) from
        (Real.sqrt_sq h4).symm]
      exact Real.sqrt_le_sqrt h1
    linarith
  have hlogsqrt : Real.log (Real.sqrt N) = Real.log N / 2 :=
    Real.log_sqrt (by positivity)
  have hE0 : (0:ℝ) < Real.exp (-(c/2) * L) := Real.exp_pos _
  have hEbig : 1 ≤ (N:ℝ) * Real.exp (-(c/2) * L) := by
    have h1 : Real.exp ((c/2) * L) ≤ (N:ℝ) := by
      have h2 : (c/2) * L ≤ L ^ (10:ℕ) := by
        have h4 : c/2 ≤ L ^ (9:ℕ) := by
          have h5 : L ≤ L ^ (9:ℕ) := le_self_pow₀ hL1 (by norm_num)
          linarith
        have h3 : (c/2) * L ≤ (L^(9:ℕ)) * L :=
          mul_le_mul_of_nonneg_right h4 hL0.le
        have h6 : (L^(9:ℕ)) * L = L ^ (10:ℕ) := by ring
        linarith
      calc Real.exp ((c/2) * L) ≤ Real.exp (L ^ (10:ℕ)) := Real.exp_le_exp.mpr h2
        _ = (N:ℝ) := by rw [hLpow]; exact Real.exp_log (by linarith)
    calc (1:ℝ) = Real.exp ((c/2) * L) * Real.exp (-(c/2) * L) := by
          rw [← Real.exp_add]
          simp
      _ ≤ (N:ℝ) * Real.exp (-(c/2) * L) :=
          mul_le_mul_of_nonneg_right h1 hE0.le

  rcases lt_or_ge ((t:ℝ) - 1) (Real.sqrt N) with hhead | htail
  ·
    have hsum_le : ∑ n ∈ (Finset.range t).filter (fun n => n % q = r), Λ n
        ≤ (t:ℝ) * Real.log N := by
      calc ∑ n ∈ (Finset.range t).filter (fun n => n % q = r), Λ n
          ≤ ∑ n ∈ Finset.range t, Λ n := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro n _ _
            exact ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ ∑ _n ∈ Finset.range t, Real.log N := by
            apply Finset.sum_le_sum
            intro n hn
            rcases Nat.eq_zero_or_pos n with rfl | hn0
            · rw [show Λ 0 = 0 from ArithmeticFunction.map_zero]
              linarith
            · calc Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
                _ ≤ Real.log N := by
                    apply Real.log_le_log (by exact_mod_cast hn0)
                    rw [Finset.mem_range] at hn
                    have h1 : n ≤ N := by omega
                    exact_mod_cast h1
        _ = (t:ℝ) * Real.log N := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    have hsum_nn : (0:ℝ) ≤ ∑ n ∈ (Finset.range t).filter (fun n => n % q = r), Λ n :=
      Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hφ1 : (1:ℝ) ≤ (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hq0
    have hcast : ‖(∑ n ∈ (Finset.range t).filter (fun n => n % q = r), ((Λ n : ℝ) : ℂ))
        - (t : ℂ) * (1 / (q.totient : ℂ))‖
        = |(∑ n ∈ (Finset.range t).filter (fun n => n % q = r), Λ n)
            - (t:ℝ) * (1 / (q.totient : ℝ))| := by
      rw [show (∑ n ∈ (Finset.range t).filter (fun n => n % q = r), ((Λ n : ℝ) : ℂ))
          - (t : ℂ) * (1 / (q.totient : ℂ))
          = ((((∑ n ∈ (Finset.range t).filter (fun n => n % q = r), Λ n)
              - (t:ℝ) * (1 / (q.totient : ℝ)) : ℝ)) : ℂ) from by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hcast]
    have htR : (t:ℝ) ≤ Real.sqrt N + 1 := by linarith
    have habs : |(∑ n ∈ (Finset.range t).filter (fun n => n % q = r), Λ n)
        - (t:ℝ) * (1 / (q.totient : ℝ))| ≤ 4 * Real.sqrt N * Real.log N := by
      rw [abs_le]
      have h2 : (t:ℝ) ≤ 2 * Real.sqrt N := by linarith [hsqrt1]
      constructor
      · have h1 : (t:ℝ) * (1 / (q.totient : ℝ)) ≤ (t:ℝ) := by
          rw [mul_one_div]
          apply div_le_self (by positivity) hφ1
        nlinarith [hsqrt1, hlogN4]
      · have h3 : (t:ℝ) * Real.log N ≤ 2 * Real.sqrt N * Real.log N :=
          mul_le_mul_of_nonneg_right h2 (by linarith)
        have h4 : (0:ℝ) ≤ (t:ℝ) * (1 / (q.totient : ℝ)) := by positivity
        linarith [hsum_le]
    refine habs.trans ?_
    have hkey : 4 * Real.log N * Real.exp ((c/2) * L) ≤ Real.sqrt N := by
      have h1 : Real.sqrt N = Real.exp (L ^ (10:ℕ) / 2) := by
        rw [hLpow, ← hlogsqrt]
        exact (Real.exp_log (by positivity)).symm
      have h4exp : (4:ℝ) ≤ Real.exp (L ^ (10:ℕ) / 8) := by
        have h2 : (4:ℝ) ≤ L ^ (10:ℕ) / 8 := by linarith
        have h3 := Real.add_one_le_exp (L ^ (10:ℕ) / 8)
        linarith
      have hlogexp : Real.log N ≤ Real.exp (L ^ (10:ℕ) / 8) := by
        rw [← hLpow]
        exact self_le_exp_eighth hL256
      have hcLexp : Real.exp ((c/2) * L) ≤ Real.exp (L ^ (10:ℕ) / 8) := by
        apply Real.exp_le_exp.mpr
        have h6 : L ≤ L ^ (9:ℕ) := le_self_pow₀ hL1 (by norm_num)
        have h5 : (c/2) * L ≤ (L^(9:ℕ)/8) * L := by
          apply mul_le_mul_of_nonneg_right ?_ hL0.le
          linarith [hL4c]
        have h7 : (L^(9:ℕ)/8) * L = L ^ (10:ℕ) / 8 := by ring
        linarith
      calc 4 * Real.log N * Real.exp ((c/2) * L)
          ≤ Real.exp (L ^ (10:ℕ) / 8) * Real.exp (L ^ (10:ℕ) / 8)
            * Real.exp (L ^ (10:ℕ) / 8) := by
            apply mul_le_mul ?_ hcLexp (Real.exp_pos _).le (by positivity)
            exact mul_le_mul h4exp hlogexp (by linarith) (Real.exp_pos _).le
        _ = Real.exp (3 * (L ^ (10:ℕ) / 8)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
        _ ≤ Real.exp (L ^ (10:ℕ) / 2) := by
            apply Real.exp_le_exp.mpr
            have h8 : (0:ℝ) ≤ L ^ (10:ℕ) := by positivity
            linarith
        _ = Real.sqrt N := h1.symm
    have hNsq : Real.sqrt N * Real.sqrt N = (N:ℝ) :=
      Real.mul_self_sqrt (by positivity)
    calc 4 * Real.sqrt N * Real.log N
        = (4 * Real.log N * Real.exp ((c/2) * L)) * Real.sqrt N
          * Real.exp (-(c/2) * L) := by
          rw [show (4 * Real.log N * Real.exp ((c/2) * L)) * Real.sqrt N
              * Real.exp (-(c/2) * L)
              = 4 * Real.log N * Real.sqrt N
                * (Real.exp ((c/2) * L) * Real.exp (-(c/2) * L)) from by ring,
            ← Real.exp_add]
          simp
          ring
      _ ≤ Real.sqrt N * Real.sqrt N * Real.exp (-(c/2) * L) := by
          apply mul_le_mul_of_nonneg_right ?_ hE0.le
          apply mul_le_mul_of_nonneg_right hkey (by positivity)
      _ = (N:ℝ) * Real.exp (-(c/2) * L) := by rw [hNsq]
      _ ≤ (C + 6) * (N:ℝ) * Real.exp (-(c/2) * L) := by
          have h9 : (0:ℝ) ≤ (N:ℝ) * Real.exp (-(c/2) * L) := by positivity
          nlinarith
      _ = (C + 6) * (N:ℝ) * Real.exp (-(c/2) * Real.log N ^ ((1:ℝ)/10)) := by
          rw [hLdef]
  ·
    have ht1 : 1 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have h1 : t = 0 := by omega
      rw [h1] at htail
      simp only [Nat.cast_zero, zero_sub] at htail
      linarith [hsqrt1]
    have hXX₀ : X₀ ≤ (t:ℝ) - 1 := by
      have h1 := le_max_left X₀ (0:ℝ)
      linarith [hsqrtX₀, htail]
    have hlogt : Real.log N / 2 ≤ Real.log ((t:ℝ) - 1) := by
      rw [← hlogsqrt]
      apply Real.log_le_log (by linarith [hsqrt1]) htail
    have hqB2 : (q:ℝ) ≤ Real.log ((t:ℝ) - 1) ^ ((2*B : ℝ)) := by
      have h2 : (Real.log N / 2) ^ ((2*B : ℝ))
          = Real.log N ^ ((2*B:ℝ)) / 2 ^ ((2*B:ℝ)) :=
        Real.div_rpow (by linarith) (by norm_num) _
      have h1 : Real.log N ^ (B:ℝ) ≤ (Real.log N / 2) ^ ((2*B : ℝ)) := by
        rw [h2, le_div_iff₀ (by positivity)]
        have h3 : (2:ℝ) ^ ((2*B:ℝ)) ≤ Real.log N ^ (B:ℝ) := by
          have h31 : (2:ℝ) ^ ((2*B:ℝ)) = ((2:ℝ)^(2:ℕ)) ^ (B:ℝ) := by
            rw [← Real.rpow_natCast (2:ℝ) 2, ← Real.rpow_mul (by norm_num)]
            norm_num
          rw [h31, show ((2:ℝ)^(2:ℕ)) = (4:ℝ) from by norm_num]
          exact Real.rpow_le_rpow (by norm_num) hlogN4 (by linarith)
        have h4 : Real.log N ^ (B:ℝ) * Real.log N ^ (B:ℝ)
            = Real.log N ^ ((2*B:ℝ)) := by
          rw [← Real.rpow_add hlogN0]
          congr 1
          ring
        calc Real.log N ^ (B:ℝ) * 2 ^ ((2*B:ℝ))
            ≤ Real.log N ^ (B:ℝ) * Real.log N ^ (B:ℝ) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = Real.log N ^ ((2*B:ℝ)) := h4
      have h5 : (Real.log N / 2) ^ ((2*B : ℝ)) ≤ Real.log ((t:ℝ) - 1) ^ ((2*B : ℝ)) :=
        Real.rpow_le_rpow (by linarith) hlogt (by linarith)
      linarith [hqB]
    have hunit : IsUnit ((r : ZMod q)) := (ZMod.isUnit_iff_coprime r q).mpr hgcd
    have hSW' := hSW ((t:ℝ) - 1) hXX₀ q hqB2 ((r : ZMod q)) hunit
    have hXdef : ((t:ℝ) - 1) = (((t - 1 : ℕ)):ℝ) := by
      have h1 := Nat.cast_sub ht1 (R := ℝ)
      rw [h1]
      norm_num
    have hfloor : ⌊(t:ℝ) - 1⌋₊ + 1 = t := by
      rw [hXdef, Nat.floor_natCast]
      omega
    rw [hfloor] at hSW'
    have hbridge : (∑ n ∈ Finset.range t,
        if ((r : ZMod q)) = ((n : ZMod q)) then Λ n else 0)
        = ∑ n ∈ (Finset.range t).filter (fun n => n % q = r), Λ n := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      congr 1
      have h1 : (((r : ZMod q)) = ((n : ZMod q))) ↔ (n % q = r) := by
        rw [ZMod.natCast_eq_natCast_iff]
        constructor
        · intro h2
          have h3 : n % q = r % q := (Nat.ModEq.symm h2)
          rwa [Nat.mod_eq_of_lt hrq] at h3
        · intro h2
          have h3 : n % q = r % q := by rw [Nat.mod_eq_of_lt hrq]; exact h2
          exact Nat.ModEq.symm h3
      simp only [h1]
    rw [hbridge] at hSW'
    have hcast : ‖(∑ n ∈ (Finset.range t).filter (fun n => n % q = r), ((Λ n : ℝ) : ℂ))
        - (t : ℂ) * (1 / (q.totient : ℂ))‖
        = |(∑ n ∈ (Finset.range t).filter (fun n => n % q = r), Λ n)
            - (t:ℝ) * (1 / (q.totient : ℝ))| := by
      rw [show (∑ n ∈ (Finset.range t).filter (fun n => n % q = r), ((Λ n : ℝ) : ℂ))
          - (t : ℂ) * (1 / (q.totient : ℂ))
          = ((((∑ n ∈ (Finset.range t).filter (fun n => n % q = r), Λ n)
              - (t:ℝ) * (1 / (q.totient : ℝ)) : ℝ)) : ℂ) from by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hcast]
    have hφ1 : (1:ℝ) ≤ (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hq0
    have hoffby : |(∑ n ∈ (Finset.range t).filter (fun n => n % q = r), Λ n)
        - (t:ℝ) * (1 / (q.totient : ℝ))|
        ≤ |(∑ n ∈ (Finset.range t).filter (fun n => n % q = r), Λ n)
            - ((t:ℝ) - 1) / (q.totient : ℝ)| + 1 := by
      have h1 : |((t:ℝ) - 1) / (q.totient : ℝ) - (t:ℝ) * (1 / (q.totient : ℝ))|
          ≤ 1 := by
        have hφ0 : (q.totient : ℝ) ≠ 0 := by linarith
        rw [show ((t:ℝ) - 1) / (q.totient : ℝ) - (t:ℝ) * (1 / (q.totient : ℝ))
            = -(1 / (q.totient : ℝ)) from by field_simp; ring,
          abs_neg, abs_of_pos (by positivity), div_le_one (by linarith)]
        exact hφ1
      calc |(∑ n ∈ (Finset.range t).filter (fun n => n % q = r), Λ n)
          - (t:ℝ) * (1 / (q.totient : ℝ))|
          = |((∑ n ∈ (Finset.range t).filter (fun n => n % q = r), Λ n)
              - ((t:ℝ) - 1) / (q.totient : ℝ))
            + (((t:ℝ) - 1) / (q.totient : ℝ)
              - (t:ℝ) * (1 / (q.totient : ℝ)))| := by
            congr 1
            ring
        _ ≤ |(∑ n ∈ (Finset.range t).filter (fun n => n % q = r), Λ n)
              - ((t:ℝ) - 1) / (q.totient : ℝ)|
            + |((t:ℝ) - 1) / (q.totient : ℝ) - (t:ℝ) * (1 / (q.totient : ℝ))| :=
            abs_add_le _ _
        _ ≤ |(∑ n ∈ (Finset.range t).filter (fun n => n % q = r), Λ n)
              - ((t:ℝ) - 1) / (q.totient : ℝ)| + 1 := by linarith
    have hrate : Real.exp (-c * Real.log ((t:ℝ) - 1) ^ ((1:ℝ)/10))
        ≤ Real.exp (-(c/2) * L) := by
      apply Real.exp_le_exp.mpr
      have h1 : (Real.log N / 2) ^ ((1:ℝ)/10) ≤ Real.log ((t:ℝ) - 1) ^ ((1:ℝ)/10) :=
        Real.rpow_le_rpow (by linarith) hlogt (by norm_num)
      have h3 : (Real.log N / 2) ^ ((1:ℝ)/10)
          = Real.log N ^ ((1:ℝ)/10) * ((1:ℝ)/2) ^ ((1:ℝ)/10) := by
        rw [show Real.log N / 2 = Real.log N * ((1:ℝ)/2) from by ring,
          Real.mul_rpow (by linarith) (by norm_num)]
      have h5 : ((1:ℝ)/2) ≤ ((1:ℝ)/2) ^ ((1:ℝ)/10) := by
        nth_rewrite 1 [show ((1:ℝ)/2) = ((1:ℝ)/2) ^ ((1:ℝ)) from
          (Real.rpow_one _).symm]
        apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        norm_num
      have h2 : ((1:ℝ)/2) * Real.log N ^ ((1:ℝ)/10)
          ≤ (Real.log N / 2) ^ ((1:ℝ)/10) := by
        rw [h3]
        calc ((1:ℝ)/2) * Real.log N ^ ((1:ℝ)/10)
            ≤ ((1:ℝ)/2) ^ ((1:ℝ)/10) * Real.log N ^ ((1:ℝ)/10) :=
              mul_le_mul_of_nonneg_right h5 (by positivity)
          _ = Real.log N ^ ((1:ℝ)/10) * ((1:ℝ)/2) ^ ((1:ℝ)/10) := by ring
      have h6 : c * (((1:ℝ)/2) * Real.log N ^ ((1:ℝ)/10))
          ≤ c * Real.log ((t:ℝ) - 1) ^ ((1:ℝ)/10) := by
        apply mul_le_mul_of_nonneg_left ?_ hc0.le
        linarith
      rw [hLdef]
      nlinarith [h6]
    have hfin : C * ((t:ℝ) - 1) * Real.exp (-c * Real.log ((t:ℝ) - 1) ^ ((1:ℝ)/10))
        ≤ C * (N:ℝ) * Real.exp (-(c/2) * L) := by
      have h1 : (t:ℝ) - 1 ≤ (N:ℝ) := by
        have h2 : (t:ℝ) ≤ (N:ℝ) := by exact_mod_cast htN
        linarith
      calc C * ((t:ℝ) - 1) * Real.exp (-c * Real.log ((t:ℝ) - 1) ^ ((1:ℝ)/10))
          ≤ C * ((t:ℝ) - 1) * Real.exp (-(c/2) * L) := by
            apply mul_le_mul_of_nonneg_left hrate ?_
            have h4 : (0:ℝ) ≤ (t:ℝ) - 1 := by linarith [hsqrt1, htail]
            positivity
        _ ≤ C * (N:ℝ) * Real.exp (-(c/2) * L) := by
            apply mul_le_mul_of_nonneg_right ?_ hE0.le
            apply mul_le_mul_of_nonneg_left h1 hC0.le
    calc |(∑ n ∈ (Finset.range t).filter (fun n => n % q = r), Λ n)
        - (t:ℝ) * (1 / (q.totient : ℝ))|
        ≤ |(∑ n ∈ (Finset.range t).filter (fun n => n % q = r), Λ n)
            - ((t:ℝ) - 1) / (q.totient : ℝ)| + 1 := hoffby
      _ ≤ C * ((t:ℝ) - 1) * Real.exp (-c * Real.log ((t:ℝ) - 1) ^ ((1:ℝ)/10)) + 1 := by
          linarith [hSW']
      _ ≤ C * (N:ℝ) * Real.exp (-(c/2) * L) + (N:ℝ) * Real.exp (-(c/2) * L) := by
          linarith [hfin, hEbig]
      _ ≤ (C + 6) * (N:ℝ) * Real.exp (-(c/2) * L) := by
          have h9 : (0:ℝ) ≤ (N:ℝ) * Real.exp (-(c/2) * L) := by positivity
          nlinarith
      _ = (C + 6) * (N:ℝ) * Real.exp (-(c/2) * Real.log N ^ ((1:ℝ)/10)) := by
          rw [hLdef]
section CrossFileInputsD
end CrossFileInputsD
section CrossFileInputsE
end CrossFileInputsE
section CrossFileInputsMinor
end CrossFileInputsMinor
open scoped ArithmeticFunction
open Finset
section CrossFileInputs
end CrossFileInputs
namespace MajorArcMainTerm
end MajorArcMainTerm
open MajorArcMainTerm
open Finset
section B1
open MeasureTheory
end B1
section B2
open MeasureTheory
end B2
section B3
end B3
section B4
open MeasureTheory
end B4
open MeasureTheory
section Inputs
end Inputs
open Finset
section Inputs
end Inputs
section TruncationMinkowski
end TruncationMinkowski
section EpsSmall
open Filter Topology
end EpsSmall
section TruncFinal
open Filter Topology
end TruncFinal
section SingSeriesBridge
end SingSeriesBridge
section HabB
open MeasureTheory Finset
end HabB
open Finset
namespace GoldbachReduction
variable (Bad : ℕ → Prop) [DecidablePred Bad]
open ArithmeticFunction
open scoped ArithmeticFunction
section PhaseF
open scoped ArithmeticFunction
open ArithmeticFunction
end PhaseF
end GoldbachReduction
namespace GoldbachReduction
end GoldbachReduction
end GoldbachChain
end CrossFileInputs
end

/-- Step H1 of reductions/erdos-689.R1.H3.R1.H2.R1.lean: the rated Siegel–Walfisz bound
(Palomar 54f2725, GoldbachChainMaster.lean:23103 `GoldbachChain.rated_progression_bound`), with the zero-free
region, the PNT with error and the two Perron kernels threaded through as the hypotheses `hOMAStop1..4`. -/
theorem OMA.solution : OMA.R_erdos_689_R1_H3_R1_H2_R1.H1 := by
  intro h2 h3 h4 B hB
  exact GoldbachChain.rated_progression_bound (hOMAStop1 := h2) (hOMAStop2 := h3)
    (hOMAStop3 := fun y hy σ hσ => h4.1 y hy σ hσ) (hOMAStop4 := fun y hy0 hy σ hσ => h4.2 y hy0 hy σ hσ) B hB
