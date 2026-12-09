import OMAStatements.S_mo_444337

/-! A finite grid approximates the integral counterexample and violates the proposed norm bound. -/

open OMA.S_mo_444337 in
open MeasureTheory Set Filter in
open scoped Topology in
open Fin (cases succ_ne_zero succ val sum_univ_succ cases_succ val_last) in
open Nat (cast_nonneg cast_one cast_add cast_le) in
open Real (sqrt norm_eq_abs mul_self_sqrt cosh sinh sinh_pos_iff norm_of_nonneg add_one_le_exp exp_pos tendsto_exp_atBot log_inv exp_neg log_exp exp_le_exp dist_eq pi_pos) in
open Complex (norm_real ofReal_zero conj_ofReal mul_im ofReal_re ofReal_im cot ofReal_ne_zero I_sq imCLM imCLM_apply neg_im I_im neg_re I_re add_im add_re mul_re reCLM reCLM_apply exp_mul_I ofReal_cos ofReal_sin norm_exp) in
open Finset (mul_sum sum_congr sum_range sum_sub_distrib abs_sum_le_sum_abs sum_le_sum) in
open Set (mem_Ioi mem_Ici uIcc) in
open Function (uncurry) in
set_option maxHeartbeats 6000000 in
open scoped Real in
open Complex (I exp sin im cos re exp_add conj_I I_mul_im norm_pow exp_zero) in
open Finset (range) in
open Measurable renaming aestronglyMeasurable → aeMeas in
open Eventually (of_forall) in
open Measurable (ite) in
open Continuous (log prodMk) in
open ContinuousLinearMap (map_tsum) in
open Summable renaming of_nonneg_of_le → bounded in
open ContinuousOn (mul) in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444337.main) := by
  let gridX (M : ℕ) (ε : ℝ) : Fin (M + 2) → ℝ :=
    cases (-1) (fun j : Fin (M + 1) => (j.1 : ℝ) * ε)

  have gridX_zero (M : ℕ) (ε : ℝ) : gridX M ε 0 = -1 := rfl

  have gridX_succ (M : ℕ) (ε : ℝ) (j : Fin (M + 1)) : gridX M ε j.succ = (j.1 : ℝ) * ε := by
    simp [gridX]

  have gridX_mono {M : ℕ} {ε : ℝ} (hε : 0 < ε) : StrictMono (gridX M ε) := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨ja, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨jb, rfl⟩
    · exact absurd rfl (ne_of_lt hab)
    · simp only [gridX_zero, gridX_succ]
      have : (0 : ℝ) ≤ (jb.1 : ℝ) * ε := mul_nonneg (cast_nonneg _) hε.le
      linarith
    · exact absurd hab (not_lt_of_ge (Fin.zero_le _))
    · simp only [gridX_succ]
      have hlt : ja.1 < jb.1 := Fin.succ_lt_succ_iff.mp hab
      exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) hε

  have gridX_inj {M : ℕ} {ε : ℝ} (hε : 0 < ε) : Function.Injective (gridX M ε) :=
    (gridX_mono hε).injective

  have delta_gridX_zero {M : ℕ} {ε : ℝ} (hε : 0 < ε) :
      delta (gridX M ε) 0 = 1 := by
    unfold delta
    have hne : ((fun n => |gridX M ε 0 - gridX M ε n|) '' {n | n ≠ 0}).Nonempty :=
      ⟨_, ⟨(0 : Fin (M + 1)).succ, succ_ne_zero _, rfl⟩⟩
    apply le_antisymm
    · refine csInf_le ⟨0, fun y hy => by rcases hy with ⟨n, _, rfl⟩; exact abs_nonneg _⟩ ?_
      refine ⟨(0 : Fin (M + 1)).succ, succ_ne_zero _, ?_⟩
      dsimp only
      rw [gridX_zero, gridX_succ]
      simp
    · refine le_csInf hne ?_
      rintro y ⟨n, hn, rfl⟩
      rcases Fin.eq_zero_or_eq_succ n with rfl | ⟨j, rfl⟩
      · exact absurd rfl hn
      · simp only [gridX_zero, gridX_succ]
        have hj : (0 : ℝ) ≤ (j.1 : ℝ) * ε := mul_nonneg (cast_nonneg _) hε.le
        rw [abs_of_nonpos (by linarith)]
        linarith

  have delta_gridX_succ {M : ℕ} {ε : ℝ} (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
      (j : Fin (M + 1)) : delta (gridX M ε) j.succ = ε := by
    unfold delta
    have hne : ((fun n => |gridX M ε j.succ - gridX M ε n|) '' {n | n ≠ j.succ}).Nonempty :=
      ⟨_, ⟨0, (succ_ne_zero j).symm, rfl⟩⟩
    apply le_antisymm
    · refine csInf_le ⟨0, fun y hy => by rcases hy with ⟨n, _, rfl⟩; exact abs_nonneg _⟩ ?_
      by_cases hj : j.1 = 0
      · refine ⟨succ ⟨1, by omega⟩, ?_, ?_⟩
        · intro heq
          have hval := congrArg val (Fin.succ_injective _ heq)
          simp [hj] at hval
        · dsimp only
          rw [gridX_succ, gridX_succ]
          simp [hj, abs_of_pos hε0]
      · refine ⟨succ ⟨j.1 - 1, by omega⟩, ?_, ?_⟩
        · intro heq
          have hval := congrArg val (Fin.succ_injective _ heq)
          simp only at hval
          omega
        · dsimp only
          rw [gridX_succ, gridX_succ]
          simp only
          have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj
          rw [Nat.cast_sub hj1, cast_one]
          have : (j.1 : ℝ) * ε - ((j.1 : ℝ) - 1) * ε = ε := by ring
          rw [this, abs_of_pos hε0]
    · refine le_csInf hne ?_
      rintro y ⟨n, hn, rfl⟩
      rcases Fin.eq_zero_or_eq_succ n with rfl | ⟨k, rfl⟩
      · simp only [gridX_zero, gridX_succ]
        have hj : (0 : ℝ) ≤ (j.1 : ℝ) * ε := mul_nonneg (cast_nonneg _) hε0.le
        rw [abs_of_nonneg (by linarith)]
        linarith
      · simp only [gridX_succ]
        have hkj : k.1 ≠ j.1 := fun h => hn (congrArg succ (Fin.ext h))
        have hsep : (1 : ℝ) ≤ |(j.1 : ℝ) - (k.1 : ℝ)| := by
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · have hle : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
            rw [abs_of_nonneg (by linarith)]
            linarith
          · have hle : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hgt
            rw [abs_of_nonpos (by linarith)]
            linarith
        calc
          ε = 1 * ε := (one_mul ε).symm
          _ ≤ |(j.1 : ℝ) - (k.1 : ℝ)| * ε := mul_le_mul_of_nonneg_right hsep hε0.le
          _ = |(j.1 : ℝ) - (k.1 : ℝ)| * |ε| := by rw [abs_of_pos hε0]
          _ = |((j.1 : ℝ) - (k.1 : ℝ)) * ε| := (abs_mul _ _).symm
          _ = |(j.1 : ℝ) * ε - (k.1 : ℝ) * ε| := by ring_nf

  let gridA (M : ℕ) (ε y : ℝ) (u : ℝ → ℂ) : Fin (M + 2) → ℂ :=
    cases (I * (y : ℂ)) (fun j : Fin (M + 1) => ((sqrt ε : ℝ) : ℂ) * u ((j.1 : ℝ) * ε))

  have gridA_normSq {M : ℕ} {ε : ℝ} (hε : 0 < ε) (y : ℝ) (u : ℝ → ℂ) :
      ∑ m : Fin (M + 2), ‖gridA M ε y u m‖ ^ 2 =
        y ^ 2 + ε * ∑ j : Fin (M + 1), ‖u ((j.1 : ℝ) * ε)‖ ^ 2 := by
    rw [sum_univ_succ]
    simp only [gridA, Fin.cases_zero, cases_succ, Complex.norm_mul, Complex.norm_I, one_mul,
      norm_real, norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hε), mul_pow,
      sq_sqrt hε.le, ← mul_sum]
    rw [sq_abs]

  let offdiagKer (u : ℝ → ℂ) (s t : ℝ) : ℝ :=
    if s = t then 0 else ((u t * starRingEnd ℂ (u s)).im) / (s - t)

  have grid_bilinear_im {M : ℕ} {ε : ℝ} (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
      (y : ℝ) (u : ℝ → ℂ) :
      (∑ m : Fin (M + 2), ∑ n : Fin (M + 2),
        (B (gridX M ε) m n : ℂ) * gridA M ε y u n * starRingEnd ℂ (gridA M ε y u m)).im =
        2 * y * ε * (∑ j : Fin (M + 1), (u ((j.1 : ℝ) * ε)).re / (1 + (j.1 : ℝ) * ε)) +
        ε ^ 2 * ∑ k : Fin (M + 1), ∑ j : Fin (M + 1),
          offdiagKer u ((k.1 : ℝ) * ε) ((j.1 : ℝ) * ε) := by
    have hB00 : B (gridX M ε) 0 0 = 0 := by simp [B]
    have hB0j : ∀ j : Fin (M + 1), B (gridX M ε) 0 j.succ = -sqrt ε / (1 + (j.1 : ℝ) * ε) := by
      intro j
      simp only [B, ↓reduceIte, (succ_ne_zero j).symm,
        delta_gridX_zero hε0, delta_gridX_succ hM hε0 hε1, gridX_zero, gridX_succ,
        sqrt_one, one_mul]
      rw [show (-1 : ℝ) - (j.1 : ℝ) * ε = -(1 + (j.1 : ℝ) * ε) by ring, div_neg, neg_div]
    have hBj0 : ∀ j : Fin (M + 1), B (gridX M ε) j.succ 0 = sqrt ε / (1 + (j.1 : ℝ) * ε) := by
      intro j
      simp only [B, succ_ne_zero, ↓reduceIte,
        delta_gridX_zero hε0, delta_gridX_succ hM hε0 hε1, gridX_zero, gridX_succ,
        sqrt_one, mul_one]
      ring
    have hBkj : ∀ k j : Fin (M + 1),
        B (gridX M ε) k.succ j.succ =
          if k = j then 0 else ε / ((k.1 : ℝ) * ε - (j.1 : ℝ) * ε) := by
      intro k j
      by_cases h : k = j
      · subst h; simp [B]
      · have hs : k.succ ≠ j.succ := fun h' => h (Fin.succ_injective _ h')
        simp only [B, hs, ↓reduceIte, h, delta_gridX_succ hM hε0 hε1, gridX_succ,
          mul_self_sqrt hε0.le]
    simp only [Complex.im_sum]
    rw [sum_univ_succ]
    rw [sum_univ_succ]
    rw [hB00]
    simp only [ofReal_zero, zero_mul, Complex.zero_im, zero_add]
    have hcross1 :
        (∑ j : Fin (M + 1),
          ((B (gridX M ε) 0 j.succ : ℂ) * gridA M ε y u j.succ * starRingEnd ℂ (gridA M ε y u 0)).im) =
        y * ε * ∑ j : Fin (M + 1), (u ((j.1 : ℝ) * ε)).re / (1 + (j.1 : ℝ) * ε) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [hB0j j]
      simp only [gridA, Fin.cases_zero, cases_succ, map_mul, conj_I, conj_ofReal]
      have him :
          ((-sqrt ε / (1 + (j.1 : ℝ) * ε) : ℝ) : ℂ) *
              ((sqrt ε : ℂ) * u ((j.1 : ℝ) * ε)) * (-I * (y : ℂ)) =
            ((y * (sqrt ε * sqrt ε) / (1 + (j.1 : ℝ) * ε) : ℝ) : ℂ) *
              (I * u ((j.1 : ℝ) * ε)) := by
        push_cast; ring
      rw [him, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        I_mul_im, mul_self_sqrt hε0.le]
      ring
    have hcross2 :
        (∑ k : Fin (M + 1),
          ((B (gridX M ε) k.succ 0 : ℂ) * gridA M ε y u 0 * starRingEnd ℂ (gridA M ε y u k.succ)).im) =
        y * ε * ∑ k : Fin (M + 1), (u ((k.1 : ℝ) * ε)).re / (1 + (k.1 : ℝ) * ε) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [hBj0 k]
      simp only [gridA, Fin.cases_zero, cases_succ, map_mul, conj_ofReal]
      have him :
          ((sqrt ε / (1 + (k.1 : ℝ) * ε) : ℝ) : ℂ) * (I * (y : ℂ)) *
              ((sqrt ε : ℂ) * starRingEnd ℂ (u ((k.1 : ℝ) * ε))) =
            ((y * (sqrt ε * sqrt ε) / (1 + (k.1 : ℝ) * ε) : ℝ) : ℂ) *
              (I * starRingEnd ℂ (u ((k.1 : ℝ) * ε))) := by
        push_cast; ring
      rw [him, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        I_mul_im, Complex.conj_re, mul_self_sqrt hε0.le]
      ring
    have hinner :
        (∑ k : Fin (M + 1),
          (∑ n : Fin (M + 2),
            ((B (gridX M ε) k.succ n : ℂ) * gridA M ε y u n * starRingEnd ℂ (gridA M ε y u k.succ)).im)) =
        (∑ k : Fin (M + 1),
          ((B (gridX M ε) k.succ 0 : ℂ) * gridA M ε y u 0 * starRingEnd ℂ (gridA M ε y u k.succ)).im) +
        ε ^ 2 * ∑ k : Fin (M + 1), ∑ j : Fin (M + 1),
          offdiagKer u ((k.1 : ℝ) * ε) ((j.1 : ℝ) * ε) := by
      have hstep : ∀ k : Fin (M + 1),
          (∑ n : Fin (M + 2),
            ((B (gridX M ε) k.succ n : ℂ) * gridA M ε y u n * starRingEnd ℂ (gridA M ε y u k.succ)).im) =
          ((B (gridX M ε) k.succ 0 : ℂ) * gridA M ε y u 0 * starRingEnd ℂ (gridA M ε y u k.succ)).im +
          ε ^ 2 * ∑ j : Fin (M + 1), offdiagKer u ((k.1 : ℝ) * ε) ((j.1 : ℝ) * ε) := by
        intro k
        rw [sum_univ_succ]
        congr 1
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [hBkj k j]
        by_cases hkj : k = j
        · subst hkj
          simp [offdiagKer]
        · have hne : (k.1 : ℝ) * ε ≠ (j.1 : ℝ) * ε := by
            intro heq
            have h1 : (k.1 : ℝ) = (j.1 : ℝ) := mul_right_cancel₀ hε0.ne' heq
            exact hkj (Fin.ext (Nat.cast_injective h1))
          simp only [hkj, ↓reduceIte, offdiagKer, hne, gridA, cases_succ, map_mul,
            conj_ofReal]
          have him :
              ((ε / ((k.1 : ℝ) * ε - (j.1 : ℝ) * ε) : ℝ) : ℂ) *
                  ((sqrt ε : ℂ) * u ((j.1 : ℝ) * ε)) *
                  ((sqrt ε : ℂ) * starRingEnd ℂ (u ((k.1 : ℝ) * ε))) =
                ((ε * (sqrt ε * sqrt ε) / ((k.1 : ℝ) * ε - (j.1 : ℝ) * ε) : ℝ) : ℂ) *
                  (u ((j.1 : ℝ) * ε) * starRingEnd ℂ (u ((k.1 : ℝ) * ε))) := by
            push_cast; ring
          rw [him, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
            mul_self_sqrt hε0.le]
          ring
      simp_rw [hstep, Finset.sum_add_distrib, ← mul_sum]
    rw [hcross1, hinner, hcross2]
    ring

  have grid_ineq (hmain : type_of% @main)
      {M : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
      (y : ℝ) (u : ℝ → ℂ) :
      |2 * y * ε * (∑ j : Fin (M + 1), (u ((j.1 : ℝ) * ε)).re / (1 + (j.1 : ℝ) * ε)) +
        ε ^ 2 * ∑ k : Fin (M + 1), ∑ j : Fin (M + 1),
          offdiagKer u ((k.1 : ℝ) * ε) ((j.1 : ℝ) * ε)| ≤
        π * (y ^ 2 + ε * ∑ j : Fin (M + 1), ‖u ((j.1 : ℝ) * ε)‖ ^ 2) := by
    have h1 := hmain (M + 2) (gridX M ε) (by omega) (gridX_inj hε0) (gridA M ε y u) (gridA M ε y u)
    rw [← grid_bilinear_im hM hε0 hε1 y u]
    have h2 := le_trans (Complex.abs_im_le_norm _) h1
    have hnn : 0 ≤ y ^ 2 + ε * ∑ j : Fin (M + 1), ‖u ((j.1 : ℝ) * ε)‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hε0.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rwa [gridA_normSq hε0 y u, mul_assoc, ← sq, sq_sqrt hnn] at h2

  have cot_mul_I (x : ℝ) : cot (I * x) = -I * (cosh x / sinh x) := by
    rw [cot, mul_comm I (x : ℂ), Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    by_cases hs : sinh x = 0
    · simp [hs]
    · have hs' : (sinh x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs
      field_simp
      rw [I_sq]
      ring

  have tsum_inv {α : ℝ} (hα : 0 < α) :
      Summable (fun n : ℕ => 1 / (((n : ℝ) + 1) ^ 2 + α ^ 2)) ∧
        ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 2 + α ^ 2) =
          (π * cosh (π * α) / sinh (π * α) - 1 / α) / (2 * α) := by
    let w : UpperHalfPlane := ⟨I * α, by simp [hα]⟩
    let z : ℂ := w
    have hzc : z ∈ Complex.integerComplement := UpperHalfPlane.coe_mem_integerComplement w
    have hcot := _root_.cot_series_rep hzc
    have hsum_cot : Summable (fun n : ℕ => _root_.cotTerm z n) := _root_.summable_cotTerm hzc
    have hterm : ∀ n : ℕ, _root_.cotTerm z n =
        -I * ((2 * α / (((n : ℝ) + 1) ^ 2 + α ^ 2) : ℝ) : ℂ) := by
      intro n
      simp only [_root_.cotTerm, z, w, UpperHalfPlane.coe_mk]
      have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 + α ^ 2 := by positivity
      have h1 : I * (α : ℂ) - ((n : ℂ) + 1) ≠ 0 := by
        intro h; have := congrArg im h; simp at this; linarith
      have h2 : I * (α : ℂ) + ((n : ℂ) + 1) ≠ 0 := by
        intro h; have := congrArg im h; simp at this; linarith
      have hden : (I * (α : ℂ) - ((n : ℂ) + 1)) * (I * (α : ℂ) + ((n : ℂ) + 1)) =
          -((((n : ℝ) + 1) ^ 2 + α ^ 2 : ℝ) : ℂ) := by
        push_cast
        linear_combination α ^ 2 * I_sq
      rw [one_div_add_one_div h1 h2, hden]
      have h3 : (((((n : ℝ) + 1) ^ 2 + α ^ 2 : ℝ) : ℂ)) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
      push_cast
      field_simp
      ring
    have hsum_real : Summable (fun n : ℕ => 1 / (((n : ℝ) + 1) ^ 2 + α ^ 2)) := by
      have h' : Summable (fun n : ℕ => -(2 * α) * (1 / (((n : ℝ) + 1) ^ 2 + α ^ 2))) := by
        refine (imCLM.summable hsum_cot).congr fun n => ?_
        rw [hterm n, imCLM_apply]
        simp only [mul_im, neg_im, I_im, neg_re, I_re,
          ofReal_re, ofReal_im]
        ring
      have heq : (fun n : ℕ => 1 / (((n : ℝ) + 1) ^ 2 + α ^ 2)) =
          fun n : ℕ => -(2 * α)⁻¹ * (-(2 * α) * (1 / (((n : ℝ) + 1) ^ 2 + α ^ 2))) := by
        ext n; field_simp
      rw [heq]
      exact h'.mul_left (-(2 * α)⁻¹)
    refine ⟨hsum_real, ?_⟩
    have hcot_l : ((π : ℂ) * cot (π * z)).im =
        -(π * (cosh (π * α) / sinh (π * α))) := by
      rw [show (π : ℂ) * z = I * (π * α : ℝ) by
        simp [z, w, Complex.ofReal_mul]; ring, cot_mul_I]
      rw [← Complex.ofReal_div]
      simp only [mul_im, neg_im, I_im, neg_re, I_re,
        ofReal_re, ofReal_im]
      ring
    have hcot_r : (1 / z + ∑' n : ℕ+, (1 / (z - n) + 1 / (z + n))).im =
        -1 / α - (2 * α) * ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 2 + α ^ 2) := by
      have hp : ∑' n : ℕ+, (1 / (z - n) + 1 / (z + n)) = ∑' n : ℕ, _root_.cotTerm z n := by
        simpa [_root_.cotTerm] using tsum_pnat_eq_tsum_succ (f := fun n : ℕ => 1 / (z - (n : ℂ)) + 1 / (z + (n : ℂ)))
      rw [hp]
      have h1z : (1 / z).im = -1 / α := by
        simp only [z, w, UpperHalfPlane.coe_mk, one_div, mul_inv_rev, Complex.inv_I, ← Complex.ofReal_inv]
        simp [neg_div]
      have hts : (∑' n : ℕ, _root_.cotTerm z n).im =
          -(2 * α) * ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 2 + α ^ 2) := by
        rw [← imCLM_apply, map_tsum imCLM hsum_cot]
        simp only [imCLM_apply]
        rw [← tsum_mul_left]
        refine tsum_congr fun n => ?_
        rw [hterm n]
        simp only [mul_im, neg_im, I_im, neg_re, I_re,
          ofReal_re, ofReal_im]
        ring
      rw [add_im, h1z, hts]
      ring
    have him := congrArg im hcot
    rw [hcot_l, hcot_r] at him
    rw [← mul_div_assoc, neg_div] at him
    rw [eq_div_iff (by positivity), mul_comm _ (2 * α)]
    linarith [him]

  have tsum_alt {α : ℝ} (hα : 0 < α) :
      Summable (fun k : ℕ => 1 / ((2 * (k : ℝ) + 1) ^ 2 + α ^ 2) -
          1 / ((2 * (k : ℝ) + 2) ^ 2 + α ^ 2)) ∧
        ∑' k : ℕ, (1 / ((2 * (k : ℝ) + 1) ^ 2 + α ^ 2) -
          1 / ((2 * (k : ℝ) + 2) ^ 2 + α ^ 2)) =
            (1 - π * α / sinh (π * α)) / (2 * α ^ 2) := by
    have h1 := tsum_inv hα
    have h2 := tsum_inv (by positivity : 0 < α / 2)
    let f : ℕ → ℝ := fun n => 1 / (((n : ℝ) + 1) ^ 2 + α ^ 2)
    have heven : Summable (fun k : ℕ => f (2 * k)) := h1.1.comp_injective (fun a b h => by omega)
    have hodd : Summable (fun k : ℕ => f (2 * k + 1)) := h1.1.comp_injective (fun a b h => by omega)
    have hs_pair : Summable (fun k : ℕ => f (2 * k) - f (2 * k + 1)) := heven.sub hodd
    have hs_eq : (fun k : ℕ => f (2 * k) - f (2 * k + 1)) =
        (fun k : ℕ => 1 / ((2 * (k : ℝ) + 1) ^ 2 + α ^ 2) - 1 / ((2 * (k : ℝ) + 2) ^ 2 + α ^ 2)) := by
      ext k; simp only [f]; push_cast; ring_nf
    rw [← hs_eq]
    refine ⟨hs_pair, ?_⟩
    rw [heven.tsum_sub hodd]
    have hsplit := tsum_even_add_odd heven hodd
    have heven_val : ∑' k : ℕ, f (2 * k + 1) = (1 / 4) * ∑' k : ℕ, 1 / (((k : ℝ) + 1) ^ 2 + (α / 2) ^ 2) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      simp only [f]
      push_cast
      field_simp
      ring
    have hsub_val : ∑' k : ℕ, f (2 * k) - ∑' k : ℕ, f (2 * k + 1) =
        (∑' n : ℕ, f n) - 2 * ∑' k : ℕ, f (2 * k + 1) := by
      linarith [hsplit]
    rw [hsub_val, heven_val, h1.2, h2.2]
    have hsinh : sinh (π * α) = 2 * sinh (π * (α / 2)) * cosh (π * (α / 2)) := by
      rw [show π * α = 2 * (π * (α / 2)) by ring, Real.sinh_two_mul]
    have hcosh : cosh (π * α) = cosh (π * (α / 2)) ^ 2 + sinh (π * (α / 2)) ^ 2 := by
      rw [show π * α = 2 * (π * (α / 2)) by ring, Real.cosh_two_mul]
    have hs0 : sinh (π * (α / 2)) ≠ 0 := (sinh_pos_iff.mpr (by positivity)).ne'
    have hc0 : cosh (π * (α / 2)) ≠ 0 := (Real.cosh_pos _).ne'
    have hcs := Real.cosh_sq_sub_sinh_sq (π * (α / 2))
    rw [hsinh, hcosh]
    field_simp
    ring_nf at hcs ⊢
    linear_combination -4 * π * α * hcs

  have cot_pi_mul {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
      HasDerivAt (fun x : ℂ => (π : ℂ) * cot ((π : ℂ) * x))
        (-((π : ℂ) ^ 2) / sin ((π : ℂ) * z) ^ 2) z := by
    let w : UpperHalfPlane := ⟨z, hz⟩
    have hsin : sin ((π : ℂ) * z) ≠ 0 :=
      _root_.sin_pi_mul_ne_zero (UpperHalfPlane.coe_mem_integerComplement w)
    have harg : HasDerivAt (fun x : ℂ => (π : ℂ) * x) (π : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (π : ℂ)
    have hnum : HasDerivAt (fun x : ℂ => cos ((π : ℂ) * x))
        (-sin ((π : ℂ) * z) * (π : ℂ)) z :=
      (Complex.hasDerivAt_cos _).comp z harg
    have hden : HasDerivAt (fun x : ℂ => sin ((π : ℂ) * x))
        (cos ((π : ℂ) * z) * (π : ℂ)) z :=
      (Complex.hasDerivAt_sin _).comp z harg
    have hq := (hnum.div hden hsin).const_mul (π : ℂ)
    refine hq.congr_of_eventuallyEq (of_forall fun x => ?_) |>.congr_deriv ?_
    · simp [cot]
    · have hcs := Complex.cos_sq_add_sin_sq ((π : ℂ) * z)
      rw [show -sin ((π : ℂ) * z) * (π : ℂ) * sin ((π : ℂ) * z) -
          cos ((π : ℂ) * z) * (cos ((π : ℂ) * z) * (π : ℂ)) =
          -(π : ℂ) * (cos ((π : ℂ) * z) ^ 2 + sin ((π : ℂ) * z) ^ 2) by ring,
        hcs]
      ring

  have tsum_sq {α : ℝ} (hα : 0 < α) :
      Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) ^ 2 + α ^ 2) ^ 2) ∧
        ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) ^ 2 + α ^ 2) ^ 2 =
          (π * cosh (π * α) / sinh (π * α) / α -
            π ^ 2 / sinh (π * α) ^ 2) / 4 := by
    let z : ℂ := I * α
    have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := by simp [z, hα]
    have hid := _root_.iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow (k := 1) le_rfl hz
    have hderiv : iteratedDerivWithin 1 (fun x : ℂ => (π : ℂ) * cot ((π : ℂ) * x))
        UpperHalfPlane.upperHalfPlaneSet z =
        -((π : ℂ) ^ 2) / sin ((π : ℂ) * z) ^ 2 := by
      rw [iteratedDerivWithin_one, derivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hz]
      exact (cot_pi_mul hz).deriv
    rw [hderiv] at hid
    have hsum_nat0 : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 2 + α ^ 2)) := by
      rw [← summable_nat_add_iff 1]
      simpa [cast_add, cast_one] using (tsum_inv hα).1
    have hsumZ : Summable (fun n : ℤ => (1 : ℂ) / (z + n) ^ 2) := by
      have hZ : Summable (fun n : ℤ => 1 / ((n : ℝ) ^ 2 + α ^ 2)) := by
        rw [summable_int_iff_summable_nat_and_neg]
        refine ⟨hsum_nat0, by simpa using hsum_nat0⟩
      refine Summable.of_norm_bounded hZ fun n => ?_
      rw [Complex.norm_div, norm_one, norm_pow, ← Complex.normSq_eq_norm_sq]
      simp only [z, Complex.normSq_apply, add_re, mul_re, I_re, zero_mul,
        I_im, ofReal_re, mul_zero, sub_self, ofReal_im, Complex.intCast_re,
        zero_add, add_im, mul_im, one_mul, Complex.intCast_im, add_zero]
      rw [show ((n : ℤ) : ℝ) * ((n : ℤ) : ℝ) + α * α = ((n : ℤ) : ℝ) ^ 2 + α ^ 2 by ring]
    let fZ : ℤ → ℂ := fun n => 1 / (z + n) ^ 2
    have hp : Summable (fun n : ℕ => fZ ((n : ℤ) + 1)) := by
      simpa [fZ, cast_add, cast_one] using
        (summable_nat_add_iff 1).mpr (hsumZ.comp_injective Nat.cast_injective)
    have hm : Summable (fun n : ℕ => fZ (-((n : ℤ) + 1))) := by
      refine Summable.of_norm_bounded (tsum_inv hα).1 fun n => ?_
      simp only [fZ, Complex.norm_div, norm_one, norm_pow, ← Complex.normSq_eq_norm_sq]
      simp only [z, Complex.normSq_apply, add_re, mul_re, I_re, zero_mul,
        I_im, ofReal_re, mul_zero, sub_self, ofReal_im, Complex.intCast_re,
        zero_add, add_im, mul_im, one_mul, Complex.intCast_im, add_zero]
      push_cast
      exact le_of_eq (by ring)
    have hsplitZ : ∑' n : ℤ, (1 : ℂ) / (z + n) ^ 2 =
        (1 : ℂ) / z ^ 2 + ∑' n : ℕ, ((1 : ℂ) / (z + ((n : ℝ) + 1)) ^ 2 + (1 : ℂ) / (z - ((n : ℝ) + 1)) ^ 2) := by
      change ∑' n : ℤ, fZ n = _
      rw [_root_.tsum_of_add_one_of_neg_add_one hp hm, add_right_comm, add_comm, ← hp.tsum_add hm]
      simp only [fZ, Int.cast_zero, add_zero]
      refine congrArg (_ + ·) (tsum_congr fun n => ?_)
      push_cast
      ring_nf
    have hpair_re : ∀ n : ℕ, ((1 : ℂ) / (z + ((n : ℝ) + 1)) ^ 2 + (1 : ℂ) / (z - ((n : ℝ) + 1)) ^ 2).re =
        2 * (((n : ℝ) + 1) ^ 2 - α ^ 2) / (((n : ℝ) + 1) ^ 2 + α ^ 2) ^ 2 := by
      intro n
      have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 + α ^ 2 := by positivity
      have h1 : z + ((n : ℝ) + 1 : ℂ) ≠ 0 := by
        intro h; have := congrArg im h; simp [z] at this; linarith
      have h2 : z - ((n : ℝ) + 1 : ℂ) ≠ 0 := by
        intro h; have := congrArg im h; simp [z] at this; linarith
      have hsum_eq : (1 : ℂ) / (z + ((n : ℝ) + 1)) ^ 2 + (1 : ℂ) / (z - ((n : ℝ) + 1)) ^ 2 =
          ((2 * (((n : ℝ) + 1) ^ 2 - α ^ 2) / (((n : ℝ) + 1) ^ 2 + α ^ 2) ^ 2 : ℝ) : ℂ) := by
        have hprod : (z + ((n : ℝ) + 1 : ℂ)) * (z - ((n : ℝ) + 1 : ℂ)) =
            -((((n : ℝ) + 1) ^ 2 + α ^ 2 : ℝ) : ℂ) := by
          simp only [z]
          push_cast
          linear_combination α ^ 2 * I_sq
        rw [one_div_add_one_div (pow_ne_zero 2 h1) (pow_ne_zero 2 h2), ← mul_pow, hprod, neg_sq]
        simp only [z]
        push_cast
        ring_nf
        rw [I_sq]
        ring
      rw [hsum_eq, ofReal_re]
    have hsum_real_pair : Summable (fun n : ℕ =>
        (((n : ℝ) + 1) ^ 2 - α ^ 2) / (((n : ℝ) + 1) ^ 2 + α ^ 2) ^ 2) := by
      have h' : Summable (fun n : ℕ => 2 * ((((n : ℝ) + 1) ^ 2 - α ^ 2) / (((n : ℝ) + 1) ^ 2 + α ^ 2) ^ 2)) := by
        refine (reCLM.summable (hp.add hm)).congr fun n => ?_
        have hre := hpair_re n
        simp only [reCLM_apply, fZ]
        push_cast at hre ⊢
        rw [show z + -((n : ℂ) + 1) = z - ((n : ℂ) + 1) by ring, hre]
        ring
      have heq : (fun n : ℕ => (((n : ℝ) + 1) ^ 2 - α ^ 2) / (((n : ℝ) + 1) ^ 2 + α ^ 2) ^ 2) =
          fun n : ℕ => 2⁻¹ * (2 * ((((n : ℝ) + 1) ^ 2 - α ^ 2) / (((n : ℝ) + 1) ^ 2 + α ^ 2) ^ 2)) := by
        ext n; ring
      rw [heq]
      exact h'.mul_left (2⁻¹ : ℝ)
    have hdiff_tsum : ∑' n : ℕ, (((n : ℝ) + 1) ^ 2 - α ^ 2) / (((n : ℝ) + 1) ^ 2 + α ^ 2) ^ 2 =
        (1 / α ^ 2 - π ^ 2 / sinh (π * α) ^ 2) / 2 := by
      have hre := congrArg re hid
      have hlhs : (-((π : ℂ) ^ 2) / sin ((π : ℂ) * z) ^ 2).re =
          π ^ 2 / sinh (π * α) ^ 2 := by
        have hs : sin ((π : ℂ) * z) = I * sinh (π * α) := by
          rw [show (π : ℂ) * z = (π * α : ℝ) * I by simp [z]; ring,
            Complex.sin_mul_I, ← Complex.ofReal_sinh]
          ring
        rw [hs]
        have hsinh0 : (sinh (π * α) : ℂ) ≠ 0 :=
          ofReal_ne_zero.mpr (sinh_pos_iff.mpr (by positivity)).ne'
        have heq : -((π : ℂ) ^ 2) / (I * sinh (π * α)) ^ 2 =
            ((π ^ 2 / sinh (π * α) ^ 2 : ℝ) : ℂ) := by
          rw [mul_pow, I_sq]
          push_cast
          field_simp
        rw [heq, ofReal_re]
      have hrhs : ((-1 : ℂ) ^ 1 * (Nat.factorial 1 : ℂ) * ∑' n : ℤ, (1 : ℂ) / (z + n) ^ (1 + 1)).re =
          1 / α ^ 2 - 2 * ∑' n : ℕ, (((n : ℝ) + 1) ^ 2 - α ^ 2) / (((n : ℝ) + 1) ^ 2 + α ^ 2) ^ 2 := by
        simp only [pow_one, Nat.factorial_one, cast_one, mul_one, one_add_one_eq_two, neg_mul,
          one_mul, hsplitZ, neg_re, add_re]
        have h0 : ((1 : ℂ) / z ^ 2).re = -(1 / α ^ 2) := by
          have hz2 : z ^ 2 = (-(α ^ 2) : ℝ) := by
            simp only [z, mul_pow, I_sq]
            push_cast; ring
          rw [hz2, ← Complex.ofReal_one, ← Complex.ofReal_div, ofReal_re]
          ring
        have hts : (∑' n : ℕ, ((1 : ℂ) / (z + ((n : ℝ) + 1)) ^ 2 + (1 : ℂ) / (z - ((n : ℝ) + 1)) ^ 2)).re =
            2 * ∑' n : ℕ, (((n : ℝ) + 1) ^ 2 - α ^ 2) / (((n : ℝ) + 1) ^ 2 + α ^ 2) ^ 2 := by
          have hs1 : Summable (fun n : ℕ =>
              (1 : ℂ) / (z + ((n : ℝ) + 1)) ^ 2 + (1 : ℂ) / (z - ((n : ℝ) + 1)) ^ 2) := by
            refine (hp.add hm).congr fun n => ?_
            simp only [fZ]; push_cast; ring_nf
          rw [← reCLM_apply, map_tsum reCLM hs1]
          simp only [reCLM_apply, ← tsum_mul_left]
          refine tsum_congr fun n => ?_
          rw [hpair_re n]; ring
        rw [h0, hts]; ring
      rw [hlhs, hrhs] at hre
      linarith
    have h1 := tsum_inv hα
    have hsum_target : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) ^ 2 + α ^ 2) ^ 2) := by
      have h' : Summable (fun n : ℕ => 2 * (((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) ^ 2 + α ^ 2) ^ 2)) := by
        refine (h1.1.add hsum_real_pair).congr fun n => ?_
        have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 + α ^ 2 := by positivity
        field_simp; ring
      have heq : (fun n : ℕ => ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) ^ 2 + α ^ 2) ^ 2) =
          fun n : ℕ => 2⁻¹ * (2 * (((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) ^ 2 + α ^ 2) ^ 2)) := by
        ext n; ring
      rw [heq]
      exact h'.mul_left (2⁻¹ : ℝ)
    refine ⟨hsum_target, ?_⟩
    have hsum_double :
        2 * ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) ^ 2 + α ^ 2) ^ 2 =
          ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 2 + α ^ 2) +
            ∑' n : ℕ, (((n : ℝ) + 1) ^ 2 - α ^ 2) / (((n : ℝ) + 1) ^ 2 + α ^ 2) ^ 2 := by
      rw [← tsum_mul_left, ← h1.1.tsum_add hsum_real_pair]
      refine tsum_congr fun n => ?_
      have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 + α ^ 2 := by positivity
      field_simp; ring
    have hval : 2 * ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) ^ 2 + α ^ 2) ^ 2 =
        (π * cosh (π * α) / sinh (π * α) / α -
          π ^ 2 / sinh (π * α) ^ 2) / 2 := by
      rw [hsum_double, h1.2, hdiff_tsum]
      field_simp
      ring
    linarith

  have neg_mul_sin {b : ℝ} (hb : 0 < b) (α : ℝ) :
      IntegrableOn (fun u : ℝ => exp (-b * u) * sin (α * u)) (Ioi 0) ∧
        ∫ u in Ioi 0, exp (-b * u) * sin (α * u) = α / (b ^ 2 + α ^ 2) := by
    let a : ℂ := -((b : ℂ) - I * (α : ℂ))
    have ha : a.re < 0 := by simp [a]; linarith
    have hint := integrableOn_exp_mul_complex_Ioi ha 0
    have heq : ∀ u : ℝ, (exp (a * u)).im = exp (-b * u) * sin (α * u) := by
      intro u
      rw [show a * (u : ℂ) = ((-b * u : ℝ) : ℂ) + ((α * u : ℝ) : ℂ) * I by
        simp [a]; ring, exp_add, exp_mul_I]
      rw [← Complex.ofReal_exp, ← ofReal_cos, ← ofReal_sin]
      simp only [mul_im, mul_re, add_im, add_re,
        I_im, I_re, ofReal_re, ofReal_im]
      ring
    have hint_im : IntegrableOn (fun u : ℝ => exp (-b * u) * sin (α * u)) (Ioi 0) := by
      have h := imCLM.integrable_comp hint
      simpa only [IntegrableOn, imCLM_apply, heq] using h
    refine ⟨hint_im, ?_⟩
    have hval := integral_exp_mul_complex_Ioi ha 0
    have him : (∫ u in Ioi (0 : ℝ), exp (a * u)).im =
        ∫ u in Ioi (0 : ℝ), exp (-b * u) * sin (α * u) := by
      rw [← imCLM_apply, ← imCLM.integral_comp_comm hint]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by simp [heq u]
    rw [← him, hval]
    have ha_ne : a ≠ 0 := fun h => ha.ne (by simp [h])
    have hpos : (0 : ℝ) < b ^ 2 + α ^ 2 := by positivity
    have hdiv : -exp (a * (0 : ℝ)) / a =
        ((b / (b ^ 2 + α ^ 2) : ℝ) : ℂ) + I * ((α / (b ^ 2 + α ^ 2) : ℝ) : ℂ) := by
      simp only [ofReal_zero, mul_zero, exp_zero]
      have hc : ((b : ℂ) ^ 2 + (α : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [div_eq_iff ha_ne]
      simp only [a]
      push_cast
      field_simp [hc]
      ring_nf
      simp only [I_sq]
      ring
    rw [hdiv]
    simp only [add_im, mul_im, I_im, I_re,
      ofReal_im, ofReal_re]
    ring

  have integral_u {b : ℝ} (hb : 0 < b) (α : ℝ) :
      IntegrableOn (fun u : ℝ => u * exp (-b * u) * sin (α * u)) (Ioi 0) ∧
        ∫ u in Ioi 0, u * exp (-b * u) * sin (α * u) = 2 * b * α / (b ^ 2 + α ^ 2) ^ 2 := by
    let c : ℂ := (b : ℂ) - I * (α : ℂ)
    have hc_ne : c ≠ 0 := by intro h; have := congrArg re h; simp [c] at this; linarith
    have heq : ∀ u : ℝ, ((u : ℂ) * exp (-c * u)).im =
        u * exp (-b * u) * sin (α * u) := by
      intro u
      rw [show -c * (u : ℂ) = ((-b * u : ℝ) : ℂ) + ((α * u : ℝ) : ℂ) * I by
        simp [c]; ring, exp_add, exp_mul_I]
      rw [← Complex.ofReal_exp, ← ofReal_cos, ← ofReal_sin]
      simp only [mul_im, mul_re, add_im, add_re,
        I_im, I_re, ofReal_re, ofReal_im]
      ring
    have hnorm : ∀ u ∈ Ioi (0 : ℝ), ‖(u : ℂ) * exp (-c * u)‖ ≤
        (2 / b) * exp (-(b / 2) * u) := by
      intro u hu
      rw [mem_Ioi] at hu
      have hre : (-c * (u : ℂ)).re = -b * u := by simp [c]
      rw [norm_mul, norm_real, norm_exp, hre, norm_of_nonneg hu.le]
      have hlexp : (b / 2) * u + 1 ≤ exp ((b / 2) * u) := by linarith [add_one_le_exp ((b / 2) * u)]
      have hu_le : u ≤ (2 / b) * exp ((b / 2) * u) := by
        refine (mul_le_mul_iff_right₀ (by positivity : 0 < b / 2)).mp ?_
        calc (b / 2) * u ≤ exp ((b / 2) * u) := by linarith
          _ = (b / 2) * ((2 / b) * exp ((b / 2) * u)) := by field_simp
      calc u * exp (-b * u)
          ≤ ((2 / b) * exp ((b / 2) * u)) * exp (-b * u) :=
            mul_le_mul_of_nonneg_right hu_le (exp_pos _).le
        _ = (2 / b) * (exp ((b / 2) * u) * exp (-b * u)) := mul_assoc _ _ _
        _ = (2 / b) * exp (-(b / 2) * u) := by
            rw [← exp_add]; congr 2; ring
    have hint_c : IntegrableOn (fun u : ℝ => (u : ℂ) * exp (-c * u)) (Ioi 0) := by
      have hdom := (integrableOn_exp_mul_Ioi (by linarith : -(b / 2) < 0) 0).const_mul (2 / b)
      refine hdom.mono' (by fun_prop) ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
      exact hnorm u hu
    have hint_im : IntegrableOn (fun u : ℝ => u * exp (-b * u) * sin (α * u)) (Ioi 0) := by
      have h := imCLM.integrable_comp hint_c
      simpa only [IntegrableOn, imCLM_apply, heq] using h
    refine ⟨hint_im, ?_⟩
    let F : ℝ → ℂ := fun u => -(((u : ℂ) / c + 1 / c ^ 2) * exp (-c * u))
    have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F ((u : ℂ) * exp (-c * u)) u := by
      intro u _
      have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) / c + 1 / c ^ 2) (1 / c) u := by
        simpa using ((hasDerivAt_id u).ofReal_comp.div_const c).add_const (1 / c ^ 2)
      have hexp : HasDerivAt (fun t : ℝ => exp (-c * t)) (-c * exp (-c * u)) u := by
        have hm : HasDerivAt (fun t : ℝ => -c * (t : ℂ)) (-c) u := by
          simpa using (hasDerivAt_id u).ofReal_comp.const_mul (-c)
        simpa [mul_comm] using hm.cexp
      have hprod := (hlin.mul hexp).neg
      refine hprod.congr_deriv ?_
      field_simp [hc_ne]
      ring
    have htend : Tendsto F atTop (𝓝 0) := by
      have hbound : Tendsto (fun u : ℝ => ((2 / b) / ‖c‖) * exp (-(b / 2) * u) +
          (1 / ‖c‖ ^ 2) * exp (-b * u)) atTop (𝓝 0) := by
        have ht1 : Tendsto (fun u : ℝ => exp (-(b / 2) * u)) atTop (𝓝 0) :=
          tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by linarith) tendsto_id)
        have ht2 : Tendsto (fun u : ℝ => exp (-b * u)) atTop (𝓝 0) :=
          tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by linarith) tendsto_id)
        simpa using (ht1.const_mul _).add (ht2.const_mul _)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hbound (of_forall fun _ => norm_nonneg _) ?_)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hre : (-c * (u : ℂ)).re = -b * u := by simp [c]
      rw [show F u = -(((u : ℂ) / c + 1 / c ^ 2) * exp (-c * u)) from rfl,
        norm_neg, norm_mul, norm_exp, hre]
      have h1 : ‖(u : ℂ) / c + 1 / c ^ 2‖ ≤ ‖(u : ℂ)‖ / ‖c‖ + 1 / ‖c‖ ^ 2 := by
        calc ‖(u : ℂ) / c + 1 / c ^ 2‖ ≤ ‖(u : ℂ) / c‖ + ‖1 / c ^ 2‖ := norm_add_le _ _
          _ = ‖(u : ℂ)‖ / ‖c‖ + 1 / ‖c‖ ^ 2 := by simp
      have hle := mul_le_mul_of_nonneg_right h1 (exp_pos (-b * u)).le
      have hnu := hnorm u hu
      rw [norm_mul, norm_real, norm_exp, hre, norm_of_nonneg hu.le] at hnu
      rw [norm_real, norm_of_nonneg hu.le] at hle
      calc ‖(u : ℂ) / c + 1 / c ^ 2‖ * exp (-b * u)
          ≤ (u / ‖c‖ + 1 / ‖c‖ ^ 2) * exp (-b * u) := hle
        _ = (u * exp (-b * u)) / ‖c‖ + (1 / ‖c‖ ^ 2) * exp (-b * u) := by ring
        _ ≤ ((2 / b) * exp (-(b / 2) * u)) / ‖c‖ + (1 / ‖c‖ ^ 2) * exp (-b * u) := by
            gcongr
        _ = ((2 / b) / ‖c‖) * exp (-(b / 2) * u) + (1 / ‖c‖ ^ 2) * exp (-b * u) := by ring
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_c htend
    have him : (∫ u in Ioi (0 : ℝ), (u : ℂ) * exp (-c * u)).im =
        ∫ u in Ioi (0 : ℝ), u * exp (-b * u) * sin (α * u) := by
      rw [← imCLM_apply, ← imCLM.integral_comp_comm hint_c]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [imCLM_apply, heq u]
    rw [← him, hval]
    have hpos : (0 : ℝ) < (b ^ 2 + α ^ 2) ^ 2 := by positivity
    have hF0 : (0 : ℂ) - F 0 =
        (((b ^ 2 - α ^ 2) / (b ^ 2 + α ^ 2) ^ 2 : ℝ) : ℂ) +
          I * ((2 * b * α / (b ^ 2 + α ^ 2) ^ 2 : ℝ) : ℂ) := by
      simp only [F, ofReal_zero, zero_div, zero_add, mul_zero, exp_zero, mul_one,
        zero_sub, neg_neg]
      have hc2 : (((b : ℂ) ^ 2 + (α : ℂ) ^ 2) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
      have hc2' : c ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
      have hsq : ((b : ℂ) + I * (α : ℂ)) ^ 2 =
          (b : ℂ) ^ 2 - (α : ℂ) ^ 2 + I * (2 * (b : ℂ) * (α : ℂ)) := by
        ring_nf; rw [I_sq]; ring
      have hprod : ((b : ℂ) + I * (α : ℂ)) * ((b : ℂ) - I * (α : ℂ)) =
          (b : ℂ) ^ 2 + (α : ℂ) ^ 2 := by
        ring_nf; rw [I_sq]; ring
      rw [div_eq_iff hc2']
      simp only [c]
      push_cast
      rw [show (((b : ℂ) ^ 2 - (α : ℂ) ^ 2) / ((b : ℂ) ^ 2 + (α : ℂ) ^ 2) ^ 2 +
          I * (2 * (b : ℂ) * (α : ℂ) / ((b : ℂ) ^ 2 + (α : ℂ) ^ 2) ^ 2)) *
          ((b : ℂ) - I * (α : ℂ)) ^ 2 =
          ((((b : ℂ) + I * (α : ℂ)) * ((b : ℂ) - I * (α : ℂ))) ^ 2) /
            ((b : ℂ) ^ 2 + (α : ℂ) ^ 2) ^ 2 by
        rw [mul_pow, hsq]; ring]
      rw [hprod, div_self hc2]
    rw [hF0]
    simp only [add_im, mul_im, I_im, I_re,
      ofReal_im, ofReal_re]
    ring

  let uAlpha (α t : ℝ) : ℂ :=
    if 0 < t then exp (I * (α : ℂ) * (log t : ℂ)) / (1 + (t : ℂ)) else 0

  have uAlpha_normSq {α t : ℝ} (ht : 0 < t) :
      ‖uAlpha α t‖ ^ 2 = 1 / (1 + t) ^ 2 := by
    simp only [uAlpha, ht, ↓reduceIte, norm_div]
    have h1 : ‖exp (I * (α : ℂ) * (log t : ℂ))‖ = 1 := by
      rw [show I * (α : ℂ) * (log t : ℂ) = ((α * log t : ℝ) : ℂ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖(1 : ℂ) + (t : ℂ)‖ = 1 + t := by
      rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; ring,
        norm_real, norm_of_nonneg (by linarith)]
    rw [h1, h2, one_div, inv_pow, one_div]

  have uAlpha_re {α t : ℝ} (ht : 0 < t) :
      (uAlpha α t).re = cos (α * log t) / (1 + t) := by
    simp only [uAlpha, ht, ↓reduceIte]
    rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
    rw [show I * (α : ℂ) * (log t : ℂ) = ((α * log t : ℝ) : ℂ) * I by
      push_cast; ring, exp_mul_I]
    rw [← ofReal_cos, ← ofReal_sin]
    simp only [add_re, mul_re, I_re, I_im, ofReal_re,
      ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]

  have offdiagKer_uAlpha {α s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t) :
      offdiagKer (uAlpha α) s t =
        -sin (α * log (s / t)) / ((1 + s) * (1 + t) * (s - t)) := by
    simp only [offdiagKer, hst, ↓reduceIte, uAlpha, hs, ht]
    have hprod :
        exp (I * (α : ℂ) * (log t : ℂ)) / (1 + (t : ℂ)) *
            starRingEnd ℂ (exp (I * (α : ℂ) * (log s : ℂ)) / (1 + (s : ℂ))) =
          exp (((-(α * log (s / t)) : ℝ) : ℂ) * I) /
            (((1 + s) * (1 + t) : ℝ) : ℂ) := by
      rw [map_div₀, ← Complex.exp_conj]
      have hconj1 : starRingEnd ℂ (I * (α : ℂ) * (log s : ℂ)) =
          -(I * (α : ℂ) * (log s : ℂ)) := by
        simp [map_mul, conj_I, conj_ofReal]
      have hconj2 : starRingEnd ℂ (1 + (s : ℂ)) = (1 + (s : ℂ)) := by
        simp [conj_ofReal]
      rw [hconj1, hconj2, div_mul_div_comm, ← exp_add]
      congr 1
      · congr 1
        rw [log_div hs.ne' ht.ne']
        push_cast
        ring
      · push_cast; ring
    rw [hprod, Complex.div_ofReal_im, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    simp only [add_im, mul_im, I_im, I_re, ofReal_re,
      ofReal_im, mul_zero, add_zero, zero_add]
    rw [sin_neg, mul_one, div_div]

  have one_add_sq :
      IntegrableOn (fun t : ℝ => 1 / (1 + t) ^ 2) (Ioi 0) ∧
        ∫ t in Ioi (0 : ℝ), 1 / (1 + t) ^ 2 = 1 := by
    let F : ℝ → ℝ := fun t => -1 / (1 + t)
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (1 / (1 + t) ^ 2) t := by
      intro t ht
      have hne : 1 + t ≠ 0 := by linarith [mem_Ici.mp ht]
      have hd := (((hasDerivAt_id t).const_add 1).inv hne).const_mul (-1 : ℝ)
      refine hd.congr_of_eventuallyEq (of_forall fun x => ?_) |>.congr_deriv ?_
      · simp [F, div_eq_mul_inv]
      · simp [div_eq_mul_inv]
    have hnonneg : ∀ t ∈ Ioi (0 : ℝ), (0 : ℝ) ≤ 1 / (1 + t) ^ 2 := fun _ _ => by positivity
    have htend : Tendsto F atTop (𝓝 0) := by
      have hadd : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
        tendsto_const_nhds.add_atTop tendsto_id
      simpa [F, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hadd).neg
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
    norm_num [F]

  have integral_u_normSq (α : ℝ) :
      IntegrableOn (fun t : ℝ => ‖uAlpha α t‖ ^ 2) (Ioi 0) ∧
        ∫ t in Ioi (0 : ℝ), ‖uAlpha α t‖ ^ 2 = 1 := by
    obtain ⟨hint, hval⟩ := one_add_sq
    refine ⟨hint.congr_fun (fun t ht => (uAlpha_normSq ht).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => uAlpha_normSq ht, hval]

  have integral_Ioi {f : ℝ → ℝ}
      (hsymm : ∀ t ∈ Ioi (1 : ℝ), t⁻¹ ^ 2 * f t⁻¹ = f t) :
      (IntegrableOn f (Ioi 0) ↔ IntegrableOn f (Ioi 1)) ∧
        (IntegrableOn f (Ioi 1) → ∫ t in Ioi (0 : ℝ), f t = 2 * ∫ t in Ioi (1 : ℝ), f t) := by
    have himg : (fun t : ℝ => t⁻¹) '' Ioi (1 : ℝ) = Ioo 0 1 := by
      ext y; simp only [mem_image, mem_Ioi, Set.mem_Ioo]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ ht⟩
      · rintro ⟨hy0, hy1⟩
        exact ⟨y⁻¹, one_lt_inv₀ hy0 |>.mpr hy1, inv_inv y⟩
    have hd : ∀ t ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun x : ℝ => x⁻¹) (-((t ^ 2)⁻¹)) (Ioi 1) t :=
      fun t ht => ((hasDerivAt_inv (by linarith [mem_Ioi.mp ht] : t ≠ 0)).hasDerivWithinAt)
    have hinj : InjOn (fun x : ℝ => x⁻¹) (Ioi (1 : ℝ)) := fun _ _ _ _ h => inv_injective h
    have hint_iff : IntegrableOn f (Ioo 0 1) ↔ IntegrableOn f (Ioi 1) := by
      rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj]
      refine integrableOn_congr_fun (fun t ht => ?_) measurableSet_Ioi
      have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
      rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity : 0 < (t ^ 2)⁻¹), ← inv_pow, hsymm t ht]
    have hint0 : IntegrableOn f (Ioi 0) ↔ IntegrableOn f (Ioi 1) := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union, integrableOn_Ioc_iff_integrableOn_Ioo,
        hint_iff, and_self]
    refine ⟨hint0, fun h1 => ?_⟩
    have hIoo_val : ∫ t in Ioo (0 : ℝ) 1, f t = ∫ t in Ioi (1 : ℝ), f t := by
      have heq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj f
      rw [himg] at heq
      rw [heq]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
      rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity : 0 < (t ^ 2)⁻¹), ← inv_pow, hsymm t ht]
    have hIoc_val : ∫ t in Ioc (0 : ℝ) 1, f t = ∫ t in Ioi (1 : ℝ), f t := by
      rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, hIoo_val]
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((hint_iff.mpr h1).congr_set_ae Ioo_ae_eq_Ioc.symm) h1,
      hIoc_val]
    ring

  have integral_u_cross {α : ℝ} (hα : 0 < α) :
      IntegrableOn (fun t : ℝ => (uAlpha α t).re / (1 + t)) (Ioi 0) ∧
        ∫ t in Ioi (0 : ℝ), (uAlpha α t).re / (1 + t) =
          π * α / sinh (π * α) := by
    let f : ℝ → ℝ := fun t => cos (α * log t) / (1 + t) ^ 2
    have hf_eq : ∀ t ∈ Ioi (0 : ℝ), (uAlpha α t).re / (1 + t) = f t := by
      intro t ht; rw [uAlpha_re ht]; simp [f, div_div, sq]
    have hf_int : IntegrableOn f (Ioi 0) := by
      refine one_add_sq.1.mono' (by fun_prop) ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t _ => ?_
      rw [norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (1 + t))]
      exact div_le_div_of_nonneg_right (abs_cos_le_one _) (sq_nonneg _)
    have hf_symm : ∀ t ∈ Ioi (1 : ℝ), t⁻¹ ^ 2 * f t⁻¹ = f t := by
      intro t ht
      have ht0 : (0 : ℝ) < t := by linarith [mem_Ioi.mp ht]
      simp only [f, log_inv, mul_neg, Real.cos_neg]
      field_simp [ht0.ne']
      ring
    have hf_int1 : IntegrableOn f (Ioi 1) := (integral_Ioi hf_symm).1.mp hf_int
    refine ⟨hf_int.congr_fun (fun t ht => (hf_eq t ht).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => hf_eq t ht]
    rw [(integral_Ioi hf_symm).2 hf_int1]
    have hcomp := integral_comp_exp_Ioi f 0
    simp only [exp_zero, smul_eq_mul] at hcomp
    rw [← hcomp]

    let g1 : ℝ → ℝ := fun u => α * sin (α * u) / (1 + exp u)
    let g2 : ℝ → ℝ := fun u => exp u * cos (α * u) / (1 + exp u) ^ 2
    have hg1_int : IntegrableOn g1 (Ioi 0) := by
      refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul |α|).mono'
        (by fun_prop) ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun u _ => ?_
      rw [norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 1 + exp u)]
      have hsin : |sin (α * u)| ≤ 1 := abs_sin_le_one _
      have hden : exp u ≤ 1 + exp u := by linarith
      calc |α| * |sin (α * u)| / (1 + exp u)
          ≤ |α| * 1 / exp u := by gcongr
        _ = |α| * exp (-1 * u) := by rw [mul_one, div_eq_mul_inv, ← exp_neg, neg_one_mul]
    have hg2_int : IntegrableOn g2 (Ioi 0) := by
      simpa [g2, f, log_exp, mul_div_assoc] using
        (integrableOn_comp_exp_Ioi f 0).mpr (by simpa [exp_zero] using hf_int1)
    let G : ℝ → ℝ := fun u => cos (α * u) / (1 + exp u)
    have hG_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt G (-g1 u - g2 u) u := by
      intro u _
      have hden : 1 + exp u ≠ 0 := by positivity
      have hnum : HasDerivAt (fun x : ℝ => cos (α * x)) (-sin (α * u) * α) u := by
        have ha : HasDerivAt (fun x : ℝ => α * x) α u := by simpa using (hasDerivAt_id u).const_mul α
        exact (Real.hasDerivAt_cos _).comp u ha
      have hden_d : HasDerivAt (fun x : ℝ => 1 + exp x) (exp u) u :=
        (hasDerivAt_exp u).const_add 1
      refine (hnum.div hden_d hden).congr_deriv ?_
      simp only [g1, g2]
      field_simp [hden]
    have hG_tend : Tendsto G atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
          (by norm_num : (-1 : ℝ) < 0) tendsto_id)) (of_forall fun _ => norm_nonneg _) ?_)
      filter_upwards with u
      rw [norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + exp u)]
      have h1 : |cos (α * u)| ≤ 1 := abs_cos_le_one _
      have h2 : exp u ≤ 1 + exp u := by linarith
      calc |cos (α * u)| / (1 + exp u) ≤ 1 / exp u := by gcongr
        _ = exp (-1 * u) := by rw [one_div, ← exp_neg, neg_one_mul]
    have hG_int := integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv
      (hg1_int.neg.sub hg2_int |>.congr_fun (fun u _ => by simp [sub_eq_add_neg]) measurableSet_Ioi)
      hG_tend
    have hG_sub : ∫ u in Ioi (0 : ℝ), (-g1 u - g2 u) = -(∫ u in Ioi (0 : ℝ), g1 u) - ∫ u in Ioi (0 : ℝ), g2 u := by
      change ∫ u in Ioi (0 : ℝ), ((-g1) u - g2 u) = _
      rw [integral_sub hg1_int.neg hg2_int]
      rw [show (∫ a in Ioi (0 : ℝ), (-g1) a) = -∫ u in Ioi (0 : ℝ), g1 u from integral_neg g1]
    rw [hG_sub] at hG_int
    have hG0 : (0 : ℝ) - G 0 = -1 / 2 := by simp [G]; ring
    rw [hG0] at hG_int
    have hg2_val : ∫ u in Ioi (0 : ℝ), g2 u = 1 / 2 - ∫ u in Ioi (0 : ℝ), g1 u := by linarith
    have hswap : ∫ u in Ioi (0 : ℝ), exp u * f (exp u) = ∫ u in Ioi (0 : ℝ), g2 u := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp only [f, g2, log_exp]; ring
    rw [hswap, hg2_val]

    let Fk : ℕ → ℝ → ℝ := fun k u =>
      (exp (-((2 * (k : ℝ) + 1)) * u) - exp (-((2 * (k : ℝ) + 2)) * u)) * sin (α * u)
    have hFk_int : ∀ k : ℕ, IntegrableOn (Fk k) (Ioi 0) := fun k => by
      have hi1 := (neg_mul_sin (by positivity : 0 < 2 * (k : ℝ) + 1) α).1
      have hi2 := (neg_mul_sin (by positivity : 0 < 2 * (k : ℝ) + 2) α).1
      exact (hi1.sub hi2).congr_fun (fun u _ => by simp [Fk, sub_mul]) measurableSet_Ioi
    have hFk_norm_le : ∀ k : ℕ, ∀ u ∈ Ioi (0 : ℝ),
        ‖Fk k u‖ ≤ exp (-((2 * (k : ℝ) + 1)) * u) - exp (-((2 * (k : ℝ) + 2)) * u) := by
      intro k u hu
      have hu0 : (0 : ℝ) < u := mem_Ioi.mp hu
      have hdiff_nn : 0 ≤ exp (-((2 * (k : ℝ) + 1)) * u) - exp (-((2 * (k : ℝ) + 2)) * u) := by
        rw [sub_nonneg]
        exact exp_le_exp.mpr (by linarith)
      rw [norm_eq_abs, abs_mul, abs_of_nonneg hdiff_nn]
      exact mul_le_of_le_one_right hdiff_nn (abs_sin_le_one _)
    have hFk_norm_sum : Summable (fun k : ℕ => ∫ u in Ioi (0 : ℝ), ‖Fk k u‖) := by
      have hdom_sum : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
        have h2 := (summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
        rw [← summable_nat_add_iff 1] at h2
        simpa [cast_add, cast_one] using h2
      refine bounded (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_) hdom_sum
      have hi1 := integrableOn_exp_mul_Ioi (by linarith : -(2 * (k : ℝ) + 1) < 0) 0
      have hi2 := integrableOn_exp_mul_Ioi (by linarith : -(2 * (k : ℝ) + 2) < 0) 0
      have hle := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi1.sub hi2)
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => hFk_norm_le k u hu)
      have hval1 : ∫ u in Ioi (0 : ℝ), exp (-((2 * (k : ℝ) + 1)) * u) = 1 / (2 * (k : ℝ) + 1) := by
        rw [integral_exp_mul_Ioi (by linarith : -(2 * (k : ℝ) + 1) < 0) 0]
        simp only [mul_zero, exp_zero]
        field_simp
      have hval2 : ∫ u in Ioi (0 : ℝ), exp (-((2 * (k : ℝ) + 2)) * u) = 1 / (2 * (k : ℝ) + 2) := by
        rw [integral_exp_mul_Ioi (by linarith : -(2 * (k : ℝ) + 2) < 0) 0]
        simp only [mul_zero, exp_zero]
        field_simp
      rw [show (∫ a in Ioi (0 : ℝ), ((fun x => exp (-((2 * (k : ℝ) + 1)) * x)) -
          fun x => exp (-((2 * (k : ℝ) + 2)) * x)) a) =
          (∫ a in Ioi (0 : ℝ), exp (-((2 * (k : ℝ) + 1)) * a)) -
            ∫ a in Ioi (0 : ℝ), exp (-((2 * (k : ℝ) + 2)) * a) from integral_sub hi1 hi2,
        hval1, hval2] at hle
      refine hle.trans ?_
      have hk : (0 : ℝ) ≤ k := cast_nonneg k
      rw [div_sub_div _ _ (by positivity) (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hFk_tsum := integral_tsum_of_summable_integral_norm hFk_int hFk_norm_sum
    have hFk_point : ∀ u ∈ Ioi (0 : ℝ), (∑' k : ℕ, Fk k u) = sin (α * u) / (1 + exp u) := by
      intro u hu
      have hu0 : (0 : ℝ) < u := mem_Ioi.mp hu
      let x : ℝ := exp (-u)
      have hx0 : 0 ≤ x := (exp_pos _).le
      have hx1 : x < 1 := exp_lt_one_iff.mpr (by linarith)
      have hx2 : x ^ 2 < 1 := by nlinarith
      have hgeom := hasSum_geometric_of_lt_one (by positivity : 0 ≤ x ^ 2) hx2
      have hgeom2 := hgeom.mul_left ((1 - x) * x * sin (α * u))
      have hsum_val : ((1 - x) * x * sin (α * u)) * (1 - x ^ 2)⁻¹ = sin (α * u) / (1 + exp u) := by
        have h1x : 1 - x ≠ 0 := by linarith
        have h1x2 : 1 - x ^ 2 ≠ 0 := by linarith
        have heu : 1 + exp u = (1 + x) * exp u := by
          simp [x, exp_neg]; field_simp; ring
        rw [heu]
        have hxinv : x = (exp u)⁻¹ := exp_neg u
        rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
        field_simp [h1x, exp_pos u |>.ne', show 1 + x ≠ 0 by linarith]
        rw [hxinv]; field_simp [(exp_pos u).ne']
      rw [← hsum_val, ← hgeom2.tsum_eq]
      refine tsum_congr fun k => ?_
      have hxpow : (x ^ 2) ^ k = exp (-(2 * (k : ℝ)) * u) := by
        simp only [x, ← exp_nat_mul]
        congr 1; push_cast; ring
      have hpow1 : exp (-(2 * (k : ℝ) + 1) * u) =
          x * exp (-(2 * (k : ℝ)) * u) := by
        simp only [x, ← exp_add]; congr 1; ring
      have hpow2 : exp (-(2 * (k : ℝ) + 2) * u) =
          x * x * exp (-(2 * (k : ℝ)) * u) := by
        simp only [x, ← exp_add]; congr 1; ring
      dsimp only [Fk]
      rw [hxpow, hpow1, hpow2]
      ring
    have hg1_eq : ∫ u in Ioi (0 : ℝ), g1 u = α * ∑' k : ℕ, ∫ u in Ioi (0 : ℝ), Fk k u := by
      rw [hFk_tsum, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      simp only [g1]
      rw [mul_div_assoc, ← hFk_point u hu]
    have hFk_eval : ∀ k : ℕ, ∫ u in Ioi (0 : ℝ), Fk k u =
        α * (1 / ((2 * (k : ℝ) + 1) ^ 2 + α ^ 2) - 1 / ((2 * (k : ℝ) + 2) ^ 2 + α ^ 2)) := by
      intro k
      have h1 := neg_mul_sin (by positivity : 0 < 2 * (k : ℝ) + 1) α
      have h2 := neg_mul_sin (by positivity : 0 < 2 * (k : ℝ) + 2) α
      have heq : ∫ u in Ioi (0 : ℝ), Fk k u =
          (∫ u in Ioi (0 : ℝ), exp (-((2 * (k : ℝ) + 1)) * u) * sin (α * u)) -
            ∫ u in Ioi (0 : ℝ), exp (-((2 * (k : ℝ) + 2)) * u) * sin (α * u) := by
        rw [← integral_sub h1.1 h2.1]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        simp [Fk, sub_mul]
      rw [heq, h1.2, h2.2]
      ring
    simp_rw [hFk_eval, tsum_mul_left] at hg1_eq
    rw [hg1_eq, (tsum_alt hα).2]
    field_simp [hα.ne']
    ring

  have mul_one_add {r : ℝ} (hr0 : 0 < r) (hr1 : r ≠ 1) :
      IntegrableOn (fun t : ℝ => 1 / ((1 + t) * (1 + r * t))) (Ioi 0) ∧
        ∫ t in Ioi (0 : ℝ), 1 / ((1 + t) * (1 + r * t)) = log r / (r - 1) := by
    let G : ℝ → ℝ := fun t => log ((1 + r * t) / (1 + t)) / (r - 1)
    have hr1' : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt G (1 / ((1 + t) * (1 + r * t))) t := by
      intro t ht
      have ht0 : 0 ≤ t := mem_Ici.mp ht
      have h1t : 1 + t ≠ 0 := by positivity
      have h1rt : 1 + r * t ≠ 0 := by positivity
      have hq_pos : (1 + r * t) / (1 + t) ≠ 0 := div_ne_zero h1rt h1t
      have hnum : HasDerivAt (fun x : ℝ => 1 + r * x) r t := by
        simpa using ((hasDerivAt_id t).const_mul r).const_add 1
      have hden : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      have hq := hnum.div hden h1t
      have hlog := (hasDerivAt_log hq_pos).comp t hq
      refine (hlog.div_const (r - 1)).congr_deriv ?_
      field_simp [h1t, h1rt, hr1']
      ring
    have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ 1 / ((1 + t) * (1 + r * t)) := fun t ht => by
      have : 0 < t := mem_Ioi.mp ht; positivity
    have htend : Tendsto G atTop (𝓝 (log r / (r - 1))) := by
      have hq_tend : Tendsto (fun t : ℝ => (1 + r * t) / (1 + t)) atTop (𝓝 r) := by
        have hev : ∀ᶠ t : ℝ in atTop, (t⁻¹ + r) / (t⁻¹ + 1) = (1 + r * t) / (1 + t) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          field_simp [ht.ne']
        have hlim : Tendsto (fun t : ℝ => (t⁻¹ + r) / (t⁻¹ + 1)) atTop (𝓝 ((0 + r) / (0 + 1))) :=
          (tendsto_inv_atTop_zero.add_const r).div (tendsto_inv_atTop_zero.add_const 1) (by norm_num)
        rw [show (0 + r) / (0 + 1) = r by ring] at hlim
        exact hlim.congr' hev
      exact ((Real.continuousAt_log hr0.ne').tendsto.comp hq_tend).div_const (r - 1)
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
    simp [G]

  have intgOn_u :
      IntegrableOn (fun u : ℝ => u ^ 2 * exp u / (exp u - 1) ^ 2) (Ioi 0) := by
    have hle_exp : ∀ x : ℝ, 0 ≤ x → 2 * x ≤ exp x - exp (-x) := by
      intro x hx
      let h : ℝ → ℝ := fun y => exp y - exp (-y) - 2 * y
      have hderiv : ∀ y ∈ Ici (0 : ℝ), HasDerivAt h (exp y + exp (-y) - 2) y := by
        intro y _
        have hd1 : HasDerivAt (fun t : ℝ => exp t) (exp y) y := hasDerivAt_exp y
        have hd2 : HasDerivAt (fun t : ℝ => exp (-t)) (exp (-y) * (-1)) y :=
          (hasDerivAt_exp (-y)).comp y (hasDerivAt_id y).neg
        have hd3 : HasDerivAt (fun t : ℝ => 2 * t) 2 y := by simpa using (hasDerivAt_id y).const_mul 2
        exact ((hd1.sub hd2).sub hd3).congr_deriv (by ring)
      have hnonneg : ∀ y ∈ Ici (0 : ℝ), 0 ≤ exp y + exp (-y) - 2 := by
        intro y _
        have he : 0 < exp y := exp_pos y
        rw [exp_neg]
        have hsq : 0 ≤ (exp y - 1) ^ 2 / exp y := by positivity
        calc 0 ≤ (exp y - 1) ^ 2 / exp y := hsq
          _ = exp y + (exp y)⁻¹ - 2 := by field_simp [he.ne']; ring
      have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
        (by fun_prop : ContinuousOn h (Ici 0))
        (fun y hy => by
          rw [interior_Ici] at hy
          exact (hderiv y (mem_Ici.mpr hy.le)).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [interior_Ici] at hy
          rw [(hderiv y (mem_Ici.mpr hy.le)).deriv]
          exact hnonneg y (mem_Ici.mpr hy.le))
      have h0x := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
      simp only [h, neg_zero, exp_zero, sub_self, mul_zero] at h0x
      linarith
    have hbound_Ioc : IntegrableOn (fun u : ℝ => u ^ 2 * exp u / (exp u - 1) ^ 2) (Ioc 0 1) := by
      refine (integrableOn_const (by exact measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
        (aeMeas (by measurability)) ?_
      refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
      have hu0 : 0 < u := hu.1
      have hne : exp u - 1 ≠ 0 := by linarith [one_lt_exp_iff.mpr hu0]
      have h2 : u ≤ exp (u / 2) - exp (-(u / 2)) := by
        simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), neg_div] using hle_exp (u / 2) (by linarith)
      have hsq : u ^ 2 ≤ (exp (u / 2) - exp (-(u / 2))) ^ 2 := by nlinarith
      have hid : (exp (u / 2) - exp (-(u / 2))) ^ 2 * exp u = (exp u - 1) ^ 2 := by
        have he1 : exp (u / 2) * exp (u / 2) = exp u := by rw [← exp_add]; congr 1; ring
        have he2 : exp (-(u / 2)) * exp (u / 2) = 1 := by rw [← exp_add]; simp
        have he3 : exp (-(u / 2)) ^ 2 * exp u = 1 := by
          rw [sq, ← exp_add, ← exp_add, show -(u / 2) + -(u / 2) + u = 0 by ring, exp_zero]
        calc (exp (u / 2) - exp (-(u / 2))) ^ 2 * exp u
            = (exp (u / 2) * exp (u / 2)) * exp u -
                2 * (exp (-(u / 2)) * exp (u / 2)) * exp u +
                exp (-(u / 2)) ^ 2 * exp u := by ring
          _ = exp u ^ 2 - 2 * exp u + 1 := by rw [he1, he2, he3]; ring
          _ = (exp u - 1) ^ 2 := by ring
      rw [norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [div_le_one (by positivity)]
      calc u ^ 2 * exp u ≤ (exp (u / 2) - exp (-(u / 2))) ^ 2 * exp u :=
            mul_le_mul_of_nonneg_right hsq (exp_pos u).le
        _ = (exp u - 1) ^ 2 := hid
    have hbound_Ioi : IntegrableOn (fun u : ℝ => u ^ 2 * exp u / (exp u - 1) ^ 2) (Ioi 1) := by
      refine ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 1).const_mul 64).mono'
        (aeMeas (by measurability)) ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
      have hu1 : 1 < u := mem_Ioi.mp hu
      have he1 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      have heu_ge : exp 1 ≤ exp u := exp_le_exp.mpr hu1.le
      have hsub : exp u / 2 ≤ exp u - 1 := by linarith
      have hsq_den : exp u ^ 2 / 4 ≤ (exp u - 1) ^ 2 := by nlinarith [exp_pos u]
      have hu4 : u / 4 ≤ exp (u / 4) := by linarith [add_one_le_exp (u / 4)]
      have hu2 : u ^ 2 ≤ 16 * exp (u / 2) := by
        have he2 : exp (u / 4) ^ 2 = exp (u / 2) := by
          rw [sq, ← exp_add]; congr 1; ring
        have := mul_self_le_mul_self (by linarith) hu4
        rw [← sq, ← sq, he2] at this
        linarith
      rw [norm_eq_abs, abs_of_nonneg (by positivity)]
      have hdiv : u ^ 2 * exp u / (exp u - 1) ^ 2 ≤
          (16 * exp (u / 2) * exp u) / (exp u ^ 2 / 4) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hu2 (exp_pos u).le)
          (by positivity) hsq_den
      refine hdiv.trans_eq ?_
      have hexp_eq : exp (u / 2) * exp u / exp u ^ 2 = exp (-(1 / 2 : ℝ) * u) := by
        have : exp (u / 2) = exp (-(1 / 2 : ℝ) * u) * exp u := by
          rw [← exp_add]; congr 1; ring
        rw [this]
        field_simp [(exp_pos u).ne']
      calc (16 * exp (u / 2) * exp u) / (exp u ^ 2 / 4)
          = 64 * (exp (u / 2) * exp u / exp u ^ 2) := by ring
        _ = 64 * exp (-(1 / 2 : ℝ) * u) := by rw [hexp_eq]
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    exact ⟨hbound_Ioc, hbound_Ioi⟩

  have sub_one_sq :
      IntegrableOn (fun r : ℝ => (log r) ^ 2 / (r - 1) ^ 2) (Ioi 0) := by
    let f : ℝ → ℝ := fun r => (log r) ^ 2 / (r - 1) ^ 2
    have hsymm : ∀ r ∈ Ioi (1 : ℝ), r⁻¹ ^ 2 * f r⁻¹ = f r := by
      intro r hr
      have hr0 : 0 < r := by linarith [mem_Ioi.mp hr]
      simp only [f, log_inv, neg_sq]
      field_simp [hr0.ne']
      ring
    rw [(integral_Ioi hsymm).1]
    rw [← exp_zero, ← integrableOn_comp_exp_Ioi f 0]
    refine intgOn_u.congr_fun (fun u _ => ?_) measurableSet_Ioi
    simp [f, log_exp]; ring

  have exp_neg_mul {b : ℝ} (hb : 0 < b) :
      IntegrableOn (fun u : ℝ => u ^ 2 * exp (-b * u)) (Ioi 0) ∧
        ∫ u in Ioi (0 : ℝ), u ^ 2 * exp (-b * u) = 2 / b ^ 3 := by
    let F : ℝ → ℝ := fun u => -((u ^ 2 / b + 2 * u / b ^ 2 + 2 / b ^ 3) * exp (-b * u))
    have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (u ^ 2 * exp (-b * u)) u := by
      intro u _
      have hp : HasDerivAt (fun x : ℝ => x ^ 2 / b + 2 * x / b ^ 2 + 2 / b ^ 3)
          (2 * u / b + 2 / b ^ 2) u := by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / b) ((2 * u) / b) u := by
          simpa using ((hasDerivAt_pow 2 u).div_const b)
        have h2 : HasDerivAt (fun x : ℝ => 2 * x / b ^ 2) (2 / b ^ 2) u := by
          simpa using (((hasDerivAt_id u).const_mul 2).div_const (b ^ 2))
        exact (h1.add h2).add_const (2 / b ^ 3)
      have he : HasDerivAt (fun x : ℝ => exp (-b * x)) (-b * exp (-b * u)) u := by
        have hm : HasDerivAt (fun x : ℝ => -b * x) (-b) u := by
          simpa using (hasDerivAt_id u).const_mul (-b)
        simpa [mul_comm] using hm.exp
      refine (hp.mul he).neg.congr_deriv ?_
      field_simp [hb.ne']
      ring
    have hnonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ u ^ 2 * exp (-b * u) := fun _ _ => by positivity
    have htend : Tendsto F atTop (𝓝 0) := by
      have hbound : Tendsto (fun u : ℝ =>
          ((4 / b) ^ 2 / b + (4 / b) * 2 / b ^ 2 + 2 / b ^ 3) * exp (-(b / 2) * u)) atTop (𝓝 0) := by
        have ht := tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
          (by linarith : -(b / 2) < 0) tendsto_id)
        simpa using ht.const_mul _
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hbound (of_forall fun _ => norm_nonneg _) ?_)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hu_le : u ≤ (2 / b) * exp ((b / 2) * u) := by
        have := add_one_le_exp ((b / 2) * u)
        exact (mul_le_mul_iff_right₀ (by positivity : 0 < b / 2)).mp (by
          calc (b / 2) * u ≤ exp ((b / 2) * u) := by linarith
            _ = (b / 2) * ((2 / b) * exp ((b / 2) * u)) := by field_simp)
      have hbu : b * u / 4 ≤ exp (b * u / 4) := by linarith [add_one_le_exp (b * u / 4)]
      have hu2 : u ^ 2 ≤ (4 / b) ^ 2 * exp (b * u / 2) := by
        have he2 : exp (b * u / 4) ^ 2 = exp (b * u / 2) := by
          rw [sq, ← exp_add]; congr 1; ring
        have hsq := mul_self_le_mul_self (by positivity) hbu
        rw [← sq, ← sq, he2] at hsq
        calc u ^ 2 = (4 / b) ^ 2 * (b * u / 4) ^ 2 := by field_simp
          _ ≤ (4 / b) ^ 2 * exp (b * u / 2) := by gcongr
      have hu1 : u ≤ (4 / b) * exp (b * u / 2) := by
        have hbu_pos : 0 < b * u := mul_pos hb hu
        calc u = (4 / b) * (b * u / 4) := by field_simp
          _ ≤ (4 / b) * exp (b * u / 4) := by gcongr
          _ ≤ (4 / b) * exp (b * u / 2) :=
              mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
      have h1le : (1 : ℝ) ≤ exp (b * u / 2) := Real.one_le_exp (by positivity)
      rw [show F u = -((u ^ 2 / b + 2 * u / b ^ 2 + 2 / b ^ 3) * exp (-b * u)) from rfl,
        norm_neg, norm_eq_abs, abs_of_nonneg (by positivity)]
      have hpow_mul : exp (b * u / 2) * exp (-b * u) = exp (-(b / 2) * u) := by
        rw [← exp_add]; congr 1; ring
      have hconst : (2 : ℝ) / b ^ 3 ≤ 2 * exp (b * u / 2) / b ^ 3 := by
        have : (2 : ℝ) ≤ 2 * exp (b * u / 2) := by linarith
        exact div_le_div_of_nonneg_right this (by positivity)
      calc (u ^ 2 / b + 2 * u / b ^ 2 + 2 / b ^ 3) * exp (-b * u)
          ≤ (((4 / b) ^ 2 * exp (b * u / 2)) / b +
              2 * ((4 / b) * exp (b * u / 2)) / b ^ 2 +
              2 * exp (b * u / 2) / b ^ 3) * exp (-b * u) := by
            refine mul_le_mul_of_nonneg_right (add_le_add (add_le_add ?_ ?_) hconst) (exp_pos _).le
            · exact div_le_div_of_nonneg_right hu2 hb.le
            · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu1 (by norm_num)) (by positivity)
        _ = ((4 / b) ^ 2 / b + (4 / b) * 2 / b ^ 2 + 2 / b ^ 3) *
              (exp (b * u / 2) * exp (-b * u)) := by ring
        _ = _ := by rw [hpow_mul]
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
    simp [F]

  have integral_u_double {α : ℝ} (hα : 0 < α) :
      IntegrableOn (fun p : ℝ × ℝ => offdiagKer (uAlpha α) p.1 p.2) (Ioi 0 ×ˢ Ioi 0) ∧
        ∫ p in (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)), offdiagKer (uAlpha α) p.1 p.2 =
          -(π * cosh (π * α) / sinh (π * α) -
            π ^ 2 * α / sinh (π * α) ^ 2) := by
    let H : ℝ → ℝ → ℝ := fun r t => α * |log r| / ((1 + t) * (1 + t * r) * |r - 1|)
    let J : ℝ → ℝ → ℝ := fun r t => -sin (α * log r) / ((1 + t) * (1 + r * t) * (r - 1))
    let μ : Measure ℝ := volume.restrict (Ioi 0)
    have hμ_prod : volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) = μ.prod μ :=
      (Measure.prod_restrict (Ioi (0 : ℝ)) (Ioi (0 : ℝ))).symm
    have hH_meas : AEStronglyMeasurable (uncurry H) (μ.prod μ) := by fun_prop
    have hJ_meas : AEStronglyMeasurable (uncurry J) (μ.prod μ) := by fun_prop
    have hH_ae : ∀ᵐ r ∂μ, Integrable (fun t => H r t) μ ∧
        ∫ t, H r t ∂μ = α * (log r) ^ 2 / (r - 1) ^ 2 := by
      have hdiff : ∀ᵐ r ∂μ, r ∈ Ioi (0 : ℝ) \ {1} := by
        have : ∀ᵐ r ∂μ, r ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
        have hne1 : ∀ᵐ r ∂μ, r ≠ (1 : ℝ) := by
          rw [ae_iff, show {r : ℝ | ¬r ≠ 1} = {1} by ext r; simp]
          simp only [μ, Measure.restrict_apply (measurableSet_singleton (1 : ℝ))]
          exact measure_mono_null inter_subset_left (measure_singleton 1)
        filter_upwards [this, hne1] with r hr hr1
        exact ⟨hr, hr1⟩
      refine hdiff.mono fun r ⟨hr0, hr1⟩ => ?_
      obtain ⟨hi, hval⟩ := mul_one_add hr0 hr1
      have hEq : ∀ t : ℝ, H r t = (α * |log r| / |r - 1|) * (1 / ((1 + t) * (1 + r * t))) := by
        intro t
        simp only [H]
        rw [div_mul_div_comm, mul_one, mul_comm |r - 1|, mul_comm r t]
      have hiH : Integrable (fun t => H r t) μ := by
        simpa only [hEq] using hi.const_mul (α * |log r| / |r - 1|)
      refine ⟨hiH, ?_⟩
      have hintH : ∫ t, H r t ∂μ = (α * |log r| / |r - 1|) * (log r / (r - 1)) := by
        rw [show (∫ t, H r t ∂μ) = (α * |log r| / |r - 1|) *
            ∫ t, 1 / ((1 + t) * (1 + r * t)) ∂μ by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ hEq), hval]
      rw [hintH]
      have hlog_sign : |log r| * log r / (|r - 1| * (r - 1)) = (log r) ^ 2 / (r - 1) ^ 2 := by
        rcases lt_trichotomy r 1 with hlt | heq | hgt
        · have hlr : log r < 0 := Real.log_neg hr0 hlt
          rw [abs_of_neg hlr, abs_of_neg (by linarith)]
          field_simp [sub_ne_zero.mpr (by linarith : r ≠ 1)]
        · exact absurd heq (Set.notMem_singleton_iff.mp hr1)
        · have hlr : 0 < log r := Real.log_pos hgt
          rw [abs_of_pos hlr, abs_of_pos (by linarith)]; ring
      rw [div_mul_div_comm, show α * |log r| * log r = α * (|log r| * log r) by ring,
        mul_div_assoc α, hlog_sign, mul_div_assoc]
    have hH_prod : Integrable (uncurry H) (μ.prod μ) := by
      rw [integrable_prod_iff hH_meas]
      refine ⟨hH_ae.mono fun r hr => hr.1, ?_⟩
      have hdom : Integrable (fun r : ℝ => α * (log r) ^ 2 / (r - 1) ^ 2) μ := by
        simpa [mul_div_assoc] using sub_one_sq.const_mul α
      refine hdom.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hH_ae] with r hr0 hr
      have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ H r t := fun t ht => by
        have : 0 < r := hr0; have : 0 < t := ht; simp only [H]; positivity
      rw [show (∫ y : ℝ, ‖uncurry H (r, y)‖ ∂μ) = ∫ y : ℝ, H r y ∂μ from
        integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
          norm_of_nonneg (hnn t ht)), hr.2]
    have hH_right_int : Integrable (fun t => ∫ r, H r t ∂μ) μ := hH_prod.integral_prod_right

    have hK_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => offdiagKer (uAlpha α) p.1 p.2) (μ.prod μ) := by
      refine aeMeas ?_
      simp only [offdiagKer, uAlpha]
      refine ite ((isClosed_eq continuous_fst continuous_snd).measurableSet) measurable_const ?_
      have h1 : Measurable (fun p : ℝ × ℝ =>
          if 0 < p.2 then exp (I * (α : ℂ) * (log p.2 : ℂ)) / (1 + (p.2 : ℂ)) else 0) :=
        ite (measurableSet_lt measurable_const measurable_snd) (by fun_prop) measurable_const
      have h2 : Measurable (fun p : ℝ × ℝ =>
          if 0 < p.1 then exp (I * (α : ℂ) * (log p.1 : ℂ)) / (1 + (p.1 : ℂ)) else 0) :=
        ite (measurableSet_lt measurable_const measurable_fst) (by fun_prop) measurable_const
      exact ((Complex.continuous_im.measurable.comp (h1.mul (continuous_star.measurable.comp h2))).div
        (measurable_fst.sub measurable_snd))
    have hmul_sub : ∀ (t : ℝ), 0 < t → ∀ (g : ℝ → ℝ),
        (IntegrableOn g (Ioi 0) ↔ IntegrableOn (fun r => t * g (t * r)) (Ioi 0)) ∧
          ∫ s in Ioi (0 : ℝ), g s = ∫ r in Ioi (0 : ℝ), t * g (t * r) := by
      intro t ht g
      have himg : (fun r : ℝ => t * r) '' Ioi (0 : ℝ) = Ioi 0 := by
        ext y; simp only [mem_image, mem_Ioi]
        constructor
        · rintro ⟨r, hr, rfl⟩; positivity
        · intro hy; exact ⟨y / t, by positivity, by field_simp [ht.ne']⟩
      have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => t * x) t (Ioi 0) r := fun r _ => by
        simpa using ((hasDerivAt_id r).const_mul t).hasDerivWithinAt
      have hinj : InjOn (fun x : ℝ => t * x) (Ioi (0 : ℝ)) := fun _ _ _ _ h => mul_left_cancel₀ ht.ne' h
      constructor
      · nth_rw 1 [← himg]
        rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj]
        simp only [smul_eq_mul, abs_of_pos ht]
      · have := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj g
        rw [himg] at this
        rw [this]
        simp only [smul_eq_mul, abs_of_pos ht]
    have hH_t_ae : ∀ᵐ t ∂μ, Integrable (fun r => H r t) μ :=
      ((integrable_prod_iff' hH_meas).mp hH_prod).1
    have hJ_le_H : ∀ r ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ), ‖J r t‖ ≤ H r t := by
      intro r hr t ht
      by_cases hr1 : r = 1
      · subst hr1; simp [J, H]
      · have hsin : |sin (α * log r)| ≤ α * |log r| := by
          calc |sin (α * log r)| ≤ |α * log r| := abs_sin_le_abs
            _ = α * |log r| := by rw [abs_mul, abs_of_pos hα]
        simp only [J, H, norm_eq_abs, abs_div, abs_neg, abs_mul]
        have h1t : 0 < 1 + t := by linarith [mem_Ioi.mp ht]
        have h1rt : 0 < 1 + r * t := by
          have := mem_Ioi.mp hr; have := mem_Ioi.mp ht; positivity
        have hden_nn : 0 ≤ (1 + t) * (1 + t * r) * |r - 1| :=
          mul_nonneg (mul_nonneg h1t.le (by linarith)) (abs_nonneg _)
        rw [abs_of_pos h1t, abs_of_pos h1rt, mul_comm r t]
        exact div_le_div_of_nonneg_right hsin hden_nn
    have hK_slice : ∀ᵐ t ∂μ,
        Integrable (fun s => offdiagKer (uAlpha α) s t) μ ∧
          (∫ s, ‖offdiagKer (uAlpha α) s t‖ ∂μ) ≤ (∫ r, H r t ∂μ) ∧
          (∫ s, offdiagKer (uAlpha α) s t ∂μ) = ∫ r, J r t ∂μ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hH_t_ae] with t ht hH_t
      have ht0 : 0 < t := mem_Ioi.mp ht
      have heq_r : ∀ r ∈ Ioi (0 : ℝ), t * offdiagKer (uAlpha α) (t * r) t = J r t := by
        intro r hr
        by_cases hr1 : r = 1
        · subst hr1; simp [offdiagKer, J]
        · have hr0 : 0 < r := mem_Ioi.mp hr
          have hne : t * r ≠ t := fun h => hr1 (by linarith [mul_left_cancel₀ ht0.ne' (h.trans (mul_one t).symm)])
          rw [offdiagKer_uAlpha (mul_pos ht0 hr0) ht0 hne]
          simp only [J]
          rw [show t * r / t = r by field_simp [ht0.ne']]
          field_simp [sub_ne_zero.mpr hr1]
      have hJ_t : Integrable (fun r => J r t) μ := by
        refine hH_t.mono' (aeMeas (by simp only [J]; fun_prop)) ?_
        refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => hJ_le_H r hr t ht
      have hint_r : Integrable (fun r => t * offdiagKer (uAlpha α) (t * r) t) μ :=
        hJ_t.congr ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => (heq_r r hr).symm)
      have hint_s : Integrable (fun s => offdiagKer (uAlpha α) s t) μ :=
        (hmul_sub t ht0 _).1.mpr hint_r
      have hnorm_s : ∫ s, ‖offdiagKer (uAlpha α) s t‖ ∂μ ≤ ∫ r, H r t ∂μ := by
        rw [show (∫ s, ‖offdiagKer (uAlpha α) s t‖ ∂μ) =
            ∫ r, t * ‖offdiagKer (uAlpha α) (t * r) t‖ ∂μ from (hmul_sub t ht0 _).2]
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) hH_t ?_
        refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
        have h1 : t * ‖offdiagKer (uAlpha α) (t * r) t‖ = ‖t * offdiagKer (uAlpha α) (t * r) t‖ := by
          rw [norm_eq_abs, norm_eq_abs, abs_mul, abs_of_pos ht0]
        dsimp only
        rw [h1, heq_r r hr]
        exact hJ_le_H r hr t ht
      have heval_s : ∫ s, offdiagKer (uAlpha α) s t ∂μ = ∫ r, J r t ∂μ := by
        rw [(hmul_sub t ht0 _).2]
        exact setIntegral_congr_fun measurableSet_Ioi heq_r
      exact ⟨hint_s, hnorm_s, heval_s⟩
    have hK_prod : Integrable (fun p : ℝ × ℝ => offdiagKer (uAlpha α) p.1 p.2) (μ.prod μ) := by
      rw [integrable_prod_iff' hK_meas]
      refine ⟨hK_slice.mono fun t ht => ht.1, ?_⟩
      refine hH_right_int.mono' (hK_meas.norm.prod_swap.integral_prod_right') ?_
      filter_upwards [hK_slice] with t ht
      rw [norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact ht.2.1
    have hK_int : IntegrableOn (fun p : ℝ × ℝ => offdiagKer (uAlpha α) p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
      rwa [IntegrableOn, hμ_prod]
    refine ⟨hK_int, ?_⟩
    have hJ_prod : Integrable (uncurry J) (μ.prod μ) := by
      refine hH_prod.mono' hJ_meas ?_
      have hmem : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ Ioi (0 : ℝ) ∧ p.2 ∈ Ioi (0 : ℝ) := by
        have : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))), p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
          ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
        rwa [hμ_prod] at this
      exact hmem.mono fun p ⟨hp1, hp2⟩ => hJ_le_H p.1 hp1 p.2 hp2

    rw [show (∫ p in (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)), offdiagKer (uAlpha α) p.1 p.2) =
        ∫ p, offdiagKer (uAlpha α) p.1 p.2 ∂(μ.prod μ) by rw [hμ_prod]]
    rw [integral_prod_symm _ hK_prod]
    have hstep1 : (∫ t, ∫ s, offdiagKer (uAlpha α) s t ∂μ ∂μ) = ∫ t, ∫ r, J r t ∂μ ∂μ :=
      integral_congr_ae (hK_slice.mono fun t ht => ht.2.2)
    rw [hstep1]
    change (∫ t, ∫ r, uncurry J (r, t) ∂μ ∂μ) = _
    rw [← integral_prod_symm (uncurry J) hJ_prod, integral_prod (uncurry J) hJ_prod]
    change (∫ r, ∫ t, J r t ∂μ ∂μ) = _
    have hJ_inner : ∀ᵐ r ∂μ, ∫ t, J r t ∂μ =
        -log r * sin (α * log r) / (r - 1) ^ 2 := by
      have hdiff : ∀ᵐ r ∂μ, r ∈ Ioi (0 : ℝ) \ {1} := by
        have : ∀ᵐ r ∂μ, r ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
        have hne1 : ∀ᵐ r ∂μ, r ≠ (1 : ℝ) := by
          rw [ae_iff, show {r : ℝ | ¬r ≠ 1} = {1} by ext r; simp]
          simp only [μ, Measure.restrict_apply (measurableSet_singleton (1 : ℝ))]
          exact measure_mono_null inter_subset_left (measure_singleton 1)
        filter_upwards [this, hne1] with r hr hr1
        exact ⟨hr, hr1⟩
      refine hdiff.mono fun r ⟨hr0, hr1⟩ => ?_
      obtain ⟨_, hval⟩ := mul_one_add hr0 hr1
      have hEq : ∀ t : ℝ, J r t =
          (-sin (α * log r) / (r - 1)) * (1 / ((1 + t) * (1 + r * t))) := by
        intro t
        simp only [J]
        rw [div_mul_div_comm, mul_one, mul_comm (r - 1)]
      rw [show (∫ t, J r t ∂μ) = (-sin (α * log r) / (r - 1)) *
          ∫ t, 1 / ((1 + t) * (1 + r * t)) ∂μ by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ hEq), hval]
      rw [div_mul_div_comm, ← sq]
      ring
    rw [integral_congr_ae hJ_inner]
    let fD : ℝ → ℝ := fun r => -log r * sin (α * log r) / (r - 1) ^ 2
    have hfD_symm : ∀ r ∈ Ioi (1 : ℝ), r⁻¹ ^ 2 * fD r⁻¹ = fD r := by
      intro r hr
      have hr0 : 0 < r := by linarith [mem_Ioi.mp hr]
      simp only [fD, log_inv, neg_mul, mul_neg, sin_neg, neg_neg]
      field_simp [hr0.ne']
      ring
    have hfD_int0' : IntegrableOn fD (Ioi 0) :=
      (hJ_prod.integral_prod_left).congr hJ_inner
    have hfD_int1 : IntegrableOn fD (Ioi 1) := (integral_Ioi hfD_symm).1.mp hfD_int0'
    rw [show (∫ r, fD r ∂μ) = ∫ r in Ioi (0 : ℝ), fD r from rfl,
      (integral_Ioi hfD_symm).2 hfD_int1]
    have hcompD := integral_comp_exp_Ioi fD 0
    simp only [exp_zero, smul_eq_mul] at hcompD
    rw [← hcompD]
    have hswapD : ∫ u in Ioi (0 : ℝ), exp u * fD (exp u) =
        -∫ u in Ioi (0 : ℝ), u * sin (α * u) * exp u / (exp u - 1) ^ 2 := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp only [fD, log_exp]; ring
    rw [hswapD]

    let Fn : ℕ → ℝ → ℝ := fun n u =>
      ((n : ℝ) + 1) * u * exp (-((n : ℝ) + 1) * u) * sin (α * u)
    have hFn_int : ∀ n : ℕ, IntegrableOn (Fn n) (Ioi 0) := fun n => by
      have h := (integral_u (by positivity : 0 < (n : ℝ) + 1) α).1
      exact IntegrableOn.congr_fun (h.const_mul ((n : ℝ) + 1)) (fun u _ => by simp only [Fn]; ring)
        measurableSet_Ioi
    have hFn_norm_sum : Summable (fun n : ℕ => ∫ u in Ioi (0 : ℝ), ‖Fn n u‖) := by
      have hdom_sum : Summable (fun n : ℕ => (2 * α) / ((n : ℝ) + 1) ^ 2) := by
        have h2 := ((summable_one_div_nat_pow (p := 2)).mpr (by norm_num)).mul_left (2 * α)
        rw [← summable_nat_add_iff 1] at h2
        simpa [cast_add, cast_one, ← div_eq_mul_inv] using h2
      refine bounded (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hdom_sum
      have hi := (exp_neg_mul (by positivity : 0 < (n : ℝ) + 1)).1
      have hv := (exp_neg_mul (by positivity : 0 < (n : ℝ) + 1)).2
      have hle := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (hi.const_mul (((n : ℝ) + 1) * α)) ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => by
          have hu0 : 0 < u := mem_Ioi.mp hu
          have hsin : |sin (α * u)| ≤ α * u := by
            calc |sin (α * u)| ≤ |α * u| := abs_sin_le_abs
              _ = α * u := abs_of_pos (mul_pos hα hu0)
          dsimp only
          rw [norm_eq_abs]
          calc |Fn n u| = ((n : ℝ) + 1) * u * exp (-((n : ℝ) + 1) * u) * |sin (α * u)| := by
                simp only [Fn, abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) + 1),
                  abs_of_pos hu0, abs_of_pos (exp_pos _)]
            _ ≤ ((n : ℝ) + 1) * u * exp (-((n : ℝ) + 1) * u) * (α * u) := by gcongr
            _ = (((n : ℝ) + 1) * α) * (u ^ 2 * exp (-((n : ℝ) + 1) * u)) := by ring)
      refine hle.trans_eq ?_
      rw [integral_const_mul, hv]
      field_simp
    have hFn_tsum := integral_tsum_of_summable_integral_norm hFn_int hFn_norm_sum
    have hFn_point : ∀ u ∈ Ioi (0 : ℝ),
        (∑' n : ℕ, Fn n u) = u * sin (α * u) * exp u / (exp u - 1) ^ 2 := by
      intro u hu
      have hu0 : 0 < u := mem_Ioi.mp hu
      let x : ℝ := exp (-u)
      have hx_norm : ‖x‖ < 1 := by
        rw [norm_eq_abs, abs_of_pos (exp_pos _), exp_lt_one_iff]
        linarith
      have hgeom := hasSum_coe_mul_geometric_of_norm_lt_one hx_norm
      have hshift : ∑' n : ℕ, ((n : ℝ) + 1) * x ^ (n + 1) = x / (1 - x) ^ 2 := by
        rw [← hgeom.tsum_eq, hgeom.summable.tsum_eq_zero_add]
        simp [cast_add, cast_one]
      have hval : (x / (1 - x) ^ 2) * (u * sin (α * u)) =
          u * sin (α * u) * exp u / (exp u - 1) ^ 2 := by
        have hxinv : x = (exp u)⁻¹ := exp_neg u
        have h1x : 1 - x ≠ 0 := by linarith [exp_lt_one_iff.mpr (by linarith : -u < 0)]
        have heu : exp u - 1 ≠ 0 := by linarith [one_lt_exp_iff.mpr hu0]
        rw [hxinv]
        field_simp [(exp_pos u).ne', heu]
      rw [← hval, ← hshift, ← tsum_mul_right]
      refine tsum_congr fun n => ?_
      have hexp_n : x ^ (n + 1) = exp (-((n : ℝ) + 1) * u) := by
        simp only [x, ← exp_nat_mul]
        congr 1; push_cast; ring
      dsimp only [Fn]
      rw [hexp_n]
      ring
    have hFn_eq : ∫ u in Ioi (0 : ℝ), u * sin (α * u) * exp u / (exp u - 1) ^ 2 =
        ∑' n : ℕ, ∫ u in Ioi (0 : ℝ), Fn n u := by
      rw [hFn_tsum]
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu => (hFn_point u hu).symm
    have hFn_eval : ∀ n : ℕ, ∫ u in Ioi (0 : ℝ), Fn n u =
        2 * α * (((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) ^ 2 + α ^ 2) ^ 2) := by
      intro n
      have h := integral_u (by positivity : 0 < (n : ℝ) + 1) α
      rw [show (∫ u in Ioi (0 : ℝ), Fn n u) = ((n : ℝ) + 1) *
          ∫ u in Ioi (0 : ℝ), u * exp (-((n : ℝ) + 1) * u) * sin (α * u) by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        dsimp only [Fn]; ring, h.2]
      ring
    rw [hFn_eq]
    simp_rw [hFn_eval, tsum_mul_left]
    rw [(tsum_sq hα).2]
    field_simp [hα.ne']
    ring

  let cutBump (n : ℕ) (t : ℝ) : ℝ :=
    let r : ℝ := 1 / ((n : ℝ) + 2)
    let R : ℝ := (n : ℝ) + 2
    max 0 (min 1 ((t - r) / r)) * max 0 (min 1 ((2 * R - t) / R))

  have cutBump_cont (n : ℕ) : Continuous (cutBump n) := by
    unfold cutBump
    fun_prop

  have cutBump_nonneg (n : ℕ) (t : ℝ) : 0 ≤ cutBump n t :=
    mul_nonneg (le_max_left _ _) (le_max_left _ _)

  have cutBump_le_one (n : ℕ) (t : ℝ) : cutBump n t ≤ 1 := by
    have h1 : max 0 (min 1 ((t - 1 / ((n : ℝ) + 2)) / (1 / ((n : ℝ) + 2)))) ≤ 1 :=
      max_le zero_le_one (min_le_left _ _)
    have h2 : max 0 (min 1 ((2 * ((n : ℝ) + 2) - t) / ((n : ℝ) + 2))) ≤ 1 :=
      max_le zero_le_one (min_le_left _ _)
    have h1_nn : 0 ≤ max 0 (min 1 ((t - 1 / ((n : ℝ) + 2)) / (1 / ((n : ℝ) + 2)))) := le_max_left _ _
    have h2_nn : 0 ≤ max 0 (min 1 ((2 * ((n : ℝ) + 2) - t) / ((n : ℝ) + 2))) := le_max_left _ _
    simpa only [cutBump] using mul_le_one₀ h1 h2_nn h2

  have zero_of_le {n : ℕ} {t : ℝ} (ht : t ≤ 1 / ((n : ℝ) + 2)) :
      cutBump n t = 0 := by
    have hle : (t - 1 / ((n : ℝ) + 2)) / (1 / ((n : ℝ) + 2)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hmin : min 1 ((t - 1 / ((n : ℝ) + 2)) / (1 / ((n : ℝ) + 2))) ≤ 0 :=
      min_le_of_right_le hle
    simp only [cutBump, max_eq_left hmin, zero_mul]

  have zero_of_ge {n : ℕ} {t : ℝ} (ht : 2 * ((n : ℝ) + 2) ≤ t) :
      cutBump n t = 0 := by
    have hle : (2 * ((n : ℝ) + 2) - t) / ((n : ℝ) + 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hmin : min 1 ((2 * ((n : ℝ) + 2) - t) / ((n : ℝ) + 2)) ≤ 0 :=
      min_le_of_right_le hle
    simp only [cutBump, max_eq_left hmin, mul_zero]

  have cutBump_tendsto {t : ℝ} (ht : 0 < t) :
      Tendsto (fun n : ℕ => cutBump n t) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / t) t)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : max (2 / t) t < (n : ℝ) + 2 := by
      have : (N : ℝ) ≤ n := cast_le.mpr hn
      linarith
    have h1 : 2 / t < (n : ℝ) + 2 := (le_max_left _ _).trans_lt hn'
    have h2 : t < (n : ℝ) + 2 := (le_max_right _ _).trans_lt hn'
    have h1' : 1 ≤ (t - 1 / ((n : ℝ) + 2)) / (1 / ((n : ℝ) + 2)) := by
      have hr : 2 * (1 / ((n : ℝ) + 2)) < t := by
        rw [div_lt_iff₀ (by positivity)] at h1
        rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
        linarith [mul_comm t ((n : ℝ) + 2)]
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h2' : 1 ≤ (2 * ((n : ℝ) + 2) - t) / ((n : ℝ) + 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    simp only [cutBump, min_eq_left h1', min_eq_left h2', max_eq_right zero_le_one, mul_one]

  let uCut (α : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
    (cutBump n t : ℂ) * uAlpha α t

  have uCut_normSq (α : ℝ) (n : ℕ) (t : ℝ) :
      ‖uCut α n t‖ ^ 2 = (cutBump n t) ^ 2 * ‖uAlpha α t‖ ^ 2 := by
    simp only [uCut, norm_mul, norm_real, norm_of_nonneg (cutBump_nonneg n t)]
    ring

  have uCut_re_div (α : ℝ) (n : ℕ) (t : ℝ) :
      (uCut α n t).re / (1 + t) = cutBump n t * ((uAlpha α t).re / (1 + t)) := by
    simp only [uCut, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    ring

  have offdiagKer_uCut (α : ℝ) (n : ℕ) (s t : ℝ) :
      offdiagKer (uCut α n) s t = cutBump n s * cutBump n t * offdiagKer (uAlpha α) s t := by
    by_cases h : s = t
    · simp [offdiagKer, h]
    · simp only [offdiagKer, h, ↓reduceIte, uCut, map_mul, conj_ofReal]
      have hmul : (cutBump n t : ℂ) * uAlpha α t * ((cutBump n s : ℂ) * starRingEnd ℂ (uAlpha α s)) =
          ((cutBump n s * cutBump n t : ℝ) : ℂ) * (uAlpha α t * starRingEnd ℂ (uAlpha α s)) := by
        push_cast; ring
      rw [hmul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      ring

  have uCut_cont (α : ℝ) (n : ℕ) : Continuous (uCut α n) := by
    let r : ℝ := 1 / ((n : ℝ) + 2)
    let g : ℝ → ℂ := fun t =>
      (cutBump n t : ℂ) *
        (exp (I * (α : ℂ) * (log (max t (r / 2)) : ℂ)) /
          (1 + ((max t (r / 2) : ℝ) : ℂ)))
    have hg_cont : Continuous g := by
      have hpos : ∀ t : ℝ, 0 < max t (r / 2) := fun t =>
        lt_of_lt_of_le (by positivity : 0 < r / 2) (le_max_right _ _)
      have hne_c : ∀ t : ℝ, (1 : ℂ) + ((max t (r / 2) : ℝ) : ℂ) ≠ 0 := by
        intro t h
        have := congrArg re h
        simp only [add_re, Complex.one_re, ofReal_re, Complex.zero_re] at this
        linarith [hpos t]
      have hm1 : Continuous (fun t : ℝ => (cutBump n t : ℂ)) :=
        Complex.continuous_ofReal.comp (cutBump_cont n)
      have hm2 : Continuous (fun t : ℝ =>
          exp (I * (α : ℂ) * (log (max t (r / 2)) : ℂ))) := by
        refine Complex.continuous_exp.comp (Continuous.mul continuous_const ?_)
        exact Complex.continuous_ofReal.comp (log (by fun_prop) fun t => (hpos t).ne')
      have hm3 : Continuous (fun t : ℝ => (1 : ℂ) + ((max t (r / 2) : ℝ) : ℂ)) := by fun_prop
      exact hm1.mul (hm2.div hm3 hne_c)
    refine hg_cont.congr fun t => ?_
    by_cases ht : t ≤ r
    · simp [g, uCut, zero_of_le ht]
    · have ht_gt : r < t := lt_of_not_ge ht
      have ht0 : 0 < t := lt_trans (by positivity : 0 < r) ht_gt
      have hmax : max t (r / 2) = t := max_eq_left (by linarith)
      simp [g, uCut, uAlpha, ht0, hmax]

  have tendsto_uCut_integrals {α : ℝ} (hα : 0 < α) :
      Tendsto (fun n : ℕ => ∫ t in Ioi (0 : ℝ), ‖uCut α n t‖ ^ 2) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => ∫ t in Ioi (0 : ℝ), (uCut α n t).re / (1 + t)) atTop
        (𝓝 (π * α / sinh (π * α))) ∧
      Tendsto (fun n : ℕ => ∫ p in (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)), offdiagKer (uCut α n) p.1 p.2)
        atTop (𝓝 (-(π * cosh (π * α) / sinh (π * α) -
          π ^ 2 * α / sinh (π * α) ^ 2))) := by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨h_int, h_val⟩ := integral_u_normSq α
      rw [← h_val]
      refine tendsto_integral_of_dominated_convergence (fun t => ‖uAlpha α t‖ ^ 2)
        (fun n => ((uCut_cont α n).norm.pow 2).aestronglyMeasurable)
        h_int (fun n => ae_of_all _ fun t => ?_) ?_
      · rw [uCut_normSq, norm_eq_abs, abs_of_nonneg (by positivity)]
        have hcb : cutBump n t ^ 2 ≤ 1 := by
          have h0 := cutBump_nonneg n t; have h1 := cutBump_le_one n t; nlinarith
        exact mul_le_of_le_one_left (sq_nonneg _) hcb
      · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
        have htend : Tendsto (fun n => cutBump n t ^ 2 * ‖uAlpha α t‖ ^ 2) atTop
            (𝓝 (1 ^ 2 * ‖uAlpha α t‖ ^ 2)) :=
          ((cutBump_tendsto ht).pow 2).mul_const _
        simpa only [uCut_normSq, one_pow, one_mul] using htend
    · obtain ⟨h_int, h_val⟩ := integral_u_cross hα
      rw [← h_val]
      refine tendsto_integral_of_dominated_convergence (fun t => ‖(uAlpha α t).re / (1 + t)‖)
        (fun n => by
          refine aeMeas ?_
          have hcont : Continuous (fun t => (uCut α n t).re) :=
            Complex.continuous_re.comp (uCut_cont α n)
          exact hcont.measurable.div (by fun_prop))
        h_int.norm (fun n => ae_of_all _ fun t => ?_) ?_
      · rw [uCut_re_div, norm_eq_abs, abs_mul, abs_of_nonneg (cutBump_nonneg n t)]
        exact mul_le_of_le_one_left (abs_nonneg _) (cutBump_le_one n t)
      · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
        have htend : Tendsto (fun n => cutBump n t * ((uAlpha α t).re / (1 + t))) atTop
            (𝓝 (1 * ((uAlpha α t).re / (1 + t)))) :=
          (cutBump_tendsto ht).mul_const _
        simpa only [uCut_re_div, one_mul] using htend
    · obtain ⟨h_int, h_val⟩ := integral_u_double hα
      rw [← h_val]
      refine tendsto_integral_of_dominated_convergence
        (fun p : ℝ × ℝ => ‖offdiagKer (uAlpha α) p.1 p.2‖) (fun n => by
          refine aeMeas ?_
          have hmeas : Measurable (fun p : ℝ × ℝ => offdiagKer (uCut α n) p.1 p.2) := by
            simp only [offdiagKer]
            refine ite ((isClosed_eq continuous_fst continuous_snd).measurableSet)
              measurable_const ?_
            have hu : Continuous (uCut α n) := uCut_cont α n
            exact ((Complex.continuous_im.comp ((hu.comp continuous_snd).mul
              (continuous_star.comp (hu.comp continuous_fst)))).measurable.div
              (measurable_fst.sub measurable_snd))
          exact hmeas)
        h_int.norm (fun n => ae_of_all _ fun p => ?_) ?_
      · rw [offdiagKer_uCut, norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (cutBump_nonneg n p.1) (cutBump_nonneg n p.2))]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (mul_le_one₀ (cutBump_le_one n p.1) (cutBump_nonneg n p.2) (cutBump_le_one n p.2))
      · refine (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun p hp => ?_
        have htend : Tendsto (fun n => cutBump n p.1 * cutBump n p.2 * offdiagKer (uAlpha α) p.1 p.2)
            atTop (𝓝 (1 * 1 * offdiagKer (uAlpha α) p.1 p.2)) :=
          ((cutBump_tendsto hp.1).mul (cutBump_tendsto hp.2)).mul_const _
        simpa only [offdiagKer_uCut, mul_one, one_mul] using htend

  let kSmooth (α : ℝ) (n : ℕ) (s t : ℝ) : ℝ :=
    -(cutBump n s * cutBump n t /
        ((1 + max s (1 / ((n : ℝ) + 2) / 2)) * (1 + max t (1 / ((n : ℝ) + 2) / 2)))) *
      ∫ θ in (0 : ℝ)..1,
        α * cos (α * (log ((1 - max 0 (min 1 θ)) * max t (1 / ((n : ℝ) + 2) / 2) +
            max 0 (min 1 θ) * max s (1 / ((n : ℝ) + 2) / 2)) -
            log (max t (1 / ((n : ℝ) + 2) / 2)))) /
          ((1 - max 0 (min 1 θ)) * max t (1 / ((n : ℝ) + 2) / 2) +
            max 0 (min 1 θ) * max s (1 / ((n : ℝ) + 2) / 2))

  have kSmooth_cont (α : ℝ) (n : ℕ) :
      Continuous (uncurry (kSmooth α n)) := by
    let r : ℝ := 1 / ((n : ℝ) + 2)
    let u₁ : ℝ × ℝ → ℝ := fun p => max p.1 (r / 2)
    let u₂ : ℝ × ℝ → ℝ := fun p => max p.2 (r / 2)
    have hr_pos : 0 < r / 2 := by positivity
    have hu1_pos : ∀ p : ℝ × ℝ, 0 < u₁ p := fun p => lt_of_lt_of_le hr_pos (le_max_right _ _)
    have hu2_pos : ∀ p : ℝ × ℝ, 0 < u₂ p := fun p => lt_of_lt_of_le hr_pos (le_max_right _ _)
    have hw_pos : ∀ (p : ℝ × ℝ) (θ : ℝ),
        0 < (1 - max 0 (min 1 θ)) * u₂ p + max 0 (min 1 θ) * u₁ p := by
      intro p θ
      let c := max 0 (min 1 θ)
      have hc0 : 0 ≤ c := le_max_left _ _
      have hc1 : c ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hmin : min (u₁ p) (u₂ p) > 0 := lt_min (hu1_pos p) (hu2_pos p)
      nlinarith [min_le_left (u₁ p) (u₂ p), min_le_right (u₁ p) (u₂ p)]
    let integrand : ℝ × ℝ → ℝ → ℝ := fun p θ =>
      α * cos (α * (log ((1 - max 0 (min 1 θ)) * u₂ p + max 0 (min 1 θ) * u₁ p) -
          log (u₂ p))) /
        ((1 - max 0 (min 1 θ)) * u₂ p + max 0 (min 1 θ) * u₁ p)
    have hint_cont : Continuous (fun p : ℝ × ℝ => ∫ θ in (0 : ℝ)..1, integrand p θ) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
      have h1 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
          (1 - max 0 (min 1 q.2)) * u₂ q.1 + max 0 (min 1 q.2) * u₁ q.1) := by
        simp only [u₁, u₂]; fun_prop
      have hlogw : Continuous (fun q : (ℝ × ℝ) × ℝ =>
          log ((1 - max 0 (min 1 q.2)) * u₂ q.1 + max 0 (min 1 q.2) * u₁ q.1)) :=
        log h1 fun q => (hw_pos q.1 q.2).ne'
      have hlogu2 : Continuous (fun q : (ℝ × ℝ) × ℝ => log (u₂ q.1)) :=
        log (by simp only [u₂]; fun_prop) fun q => (hu2_pos q.1).ne'
      have hcos : Continuous (fun q : (ℝ × ℝ) × ℝ =>
          α * cos (α * (log ((1 - max 0 (min 1 q.2)) * u₂ q.1 + max 0 (min 1 q.2) * u₁ q.1) -
            log (u₂ q.1)))) :=
        continuous_const.mul (continuous_cos.comp (continuous_const.mul (hlogw.sub hlogu2)))
      exact hcos.div h1 fun q => (hw_pos q.1 q.2).ne'
    have hpre : Continuous (fun p : ℝ × ℝ =>
        -(cutBump n p.1 * cutBump n p.2 / ((1 + u₁ p) * (1 + u₂ p)))) := by
      have hcb1 : Continuous (fun p : ℝ × ℝ => cutBump n p.1) := (cutBump_cont n).comp continuous_fst
      have hcb2 : Continuous (fun p : ℝ × ℝ => cutBump n p.2) := (cutBump_cont n).comp continuous_snd
      have hden : ∀ p : ℝ × ℝ, (1 + u₁ p) * (1 + u₂ p) ≠ 0 := fun p =>
        mul_ne_zero (by linarith [hu1_pos p]) (by linarith [hu2_pos p])
      refine ((hcb1.mul hcb2).div (by simp only [u₁, u₂]; fun_prop) hden).neg
    have hprod : Continuous (fun p : ℝ × ℝ =>
        -(cutBump n p.1 * cutBump n p.2 / ((1 + u₁ p) * (1 + u₂ p))) *
          ∫ θ in (0 : ℝ)..1, integrand p θ) := by
      fun_prop
    exact hprod.congr fun p => by dsimp only [kSmooth, integrand, u₁, u₂, r, uncurry]

  have kSmooth_eq_offdiagKer (α : ℝ) (n : ℕ) {s t : ℝ} (hst : s ≠ t) :
      kSmooth α n s t = offdiagKer (uCut α n) s t := by
    let r : ℝ := 1 / ((n : ℝ) + 2)
    by_cases hs : s ≤ r
    · simp [kSmooth, zero_of_le hs, offdiagKer_uCut]
    · by_cases ht : t ≤ r
      · simp [kSmooth, zero_of_le ht, offdiagKer_uCut]
      · have hs_gt : r < s := lt_of_not_ge hs
        have ht_gt : r < t := lt_of_not_ge ht
        have hs0 : 0 < s := lt_trans (by positivity : 0 < r) hs_gt
        have ht0 : 0 < t := lt_trans (by positivity : 0 < r) ht_gt
        have hu1 : max s (r / 2) = s := max_eq_left (by linarith)
        have hu2 : max t (r / 2) = t := max_eq_left (by linarith)
        have hcongr : ∫ θ in (0 : ℝ)..1,
            α * cos (α * (log ((1 - max 0 (min 1 θ)) * t + max 0 (min 1 θ) * s) -
                log t)) / ((1 - max 0 (min 1 θ)) * t + max 0 (min 1 θ) * s) =
            ∫ θ in (0 : ℝ)..1,
              α * cos (α * (log (t + θ * (s - t)) - log t)) / (t + θ * (s - t)) := by
          refine intervalIntegral.integral_congr fun θ hθ => ?_
          rw [uIcc_of_le zero_le_one] at hθ
          have hmax : max 0 (min 1 θ) = θ := by rw [min_eq_right hθ.2, max_eq_right hθ.1]
          rw [hmax, show (1 - θ) * t + θ * s = t + θ * (s - t) by ring]
        have hftc : ∫ θ in (0 : ℝ)..1,
            α * cos (α * (log (t + θ * (s - t)) - log t)) / (t + θ * (s - t)) =
            sin (α * log (s / t)) / (s - t) := by
          let G : ℝ → ℝ := fun θ => sin (α * (log (t + θ * (s - t)) - log t)) / (s - t)
          have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
              HasDerivAt G (α * cos (α * (log (t + θ * (s - t)) - log t)) /
                (t + θ * (s - t))) θ := by
            intro θ hθ
            rw [uIcc_of_le zero_le_one] at hθ
            have hw : 0 < t + θ * (s - t) := by
              rw [show t + θ * (s - t) = (1 - θ) * t + θ * s by ring]
              have := hθ.1; have := hθ.2
              nlinarith [min_le_left s t, min_le_right s t, lt_min hs0 ht0]
            have hd_w : HasDerivAt (fun x : ℝ => t + x * (s - t)) (s - t) θ := by
              simpa using ((hasDerivAt_id θ).mul_const (s - t)).const_add t
            have hd_log := (hasDerivAt_log hw.ne').comp θ hd_w
            have hd_arg : HasDerivAt (fun x : ℝ => α * (log (t + x * (s - t)) - log t))
                (α * ((s - t) / (t + θ * (s - t)))) θ := by
              simpa [div_eq_mul_inv, mul_comm] using (hd_log.sub_const (log t)).const_mul α
            have hd_sin := (Real.hasDerivAt_sin _).comp θ hd_arg
            refine (hd_sin.div_const (s - t)).congr_deriv ?_
            field_simp [sub_ne_zero.mpr hst]
          have hcont : ContinuousOn (fun θ =>
              α * cos (α * (log (t + θ * (s - t)) - log t)) / (t + θ * (s - t)))
              (uIcc 0 1) := by
            let hw_f : ℝ → ℝ := fun θ => t + θ * (s - t)
            have hw_cont : Continuous hw_f := by fun_prop
            have hw_nz : ∀ θ ∈ uIcc (0 : ℝ) 1, hw_f θ ≠ 0 := by
              intro θ hθ
              rw [uIcc_of_le zero_le_one] at hθ
              rw [show hw_f θ = (1 - θ) * t + θ * s by dsimp only [hw_f]; ring]
              have := hθ.1; have := hθ.2
              have hmin : 0 < min s t := lt_min hs0 ht0
              nlinarith [min_le_left s t, min_le_right s t]
            exact (mul continuousOn_const
              (continuous_cos.comp_continuousOn
                (mul continuousOn_const
                  ((ContinuousOn.log hw_cont.continuousOn hw_nz).sub continuousOn_const)))).div
              hw_cont.continuousOn hw_nz
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
          simp only [G, one_mul, zero_mul, add_zero, sub_self, mul_zero, Real.sin_zero, zero_div, sub_zero,
            add_sub_cancel, ← log_div hs0.ne' ht0.ne']
        rw [offdiagKer_uCut, offdiagKer_uAlpha hs0 ht0 hst]
        dsimp only [kSmooth]
        change -(cutBump n s * cutBump n t / ((1 + max s (r / 2)) * (1 + max t (r / 2)))) * _ = _
        rw [hu1, hu2, hcongr, hftc]
        have h1s : 1 + s ≠ 0 := by linarith
        have h1t : 1 + t ≠ 0 := by linarith
        have hst' : s - t ≠ 0 := sub_ne_zero.mpr hst
        field_simp [h1s, h1t, hst']

  have kSmooth_eq {α : ℝ} {n : ℕ} {s t : ℝ}
      (h : ¬ (s ∈ Ioo 0 (2 * ((n : ℝ) + 2)) ∧ t ∈ Ioo 0 (2 * ((n : ℝ) + 2)))) :
      kSmooth α n s t = 0 := by
    have hr_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hzero : cutBump n s * cutBump n t = 0 := by
      by_cases hs : s ∈ Ioo 0 (2 * ((n : ℝ) + 2))
      · have ht : ¬ t ∈ Ioo 0 (2 * ((n : ℝ) + 2)) := fun ht' => h ⟨hs, ht'⟩
        rcases le_or_gt t 0 with ht0 | ht0
        · rw [zero_of_le (t := t) (by linarith), mul_zero]
        · have hge : 2 * ((n : ℝ) + 2) ≤ t := by
            by_contra hlt; push Not at hlt; exact ht ⟨ht0, hlt⟩
          rw [zero_of_ge (t := t) hge, mul_zero]
      · rcases le_or_gt s 0 with hs0 | hs0
        · rw [zero_of_le (t := s) (by linarith), zero_mul]
        · have hge : 2 * ((n : ℝ) + 2) ≤ s := by
            by_contra hlt; push Not at hlt; exact hs ⟨hs0, hlt⟩
          rw [zero_of_ge (t := s) hge, zero_mul]
    simp [kSmooth, hzero]

  have kSmooth_integral_eq (α : ℝ) (n : ℕ) :
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), kSmooth α n p.1 p.2 =
        ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), offdiagKer (uCut α n) p.1 p.2 := by
    have hdiag : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      rw [Measure.volume_eq_prod,
        Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet,
        lintegral_eq_zero_iff (measurable_measure_prodMk_left
          (isClosed_eq continuous_fst continuous_snd).measurableSet)]
      filter_upwards with x
      have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
      simp [this]
    refine setIntegral_congr_ae (measurableSet_Ioi.prod measurableSet_Ioi) ?_
    have hne : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ p.2 := by
      rw [ae_iff]
      simpa [not_not] using hdiag
    filter_upwards [hne] with p hp _
    exact kSmooth_eq_offdiagKer α n hp

  have riemann_1d_tendsto {g : ℝ → ℝ} (hg : Continuous g) {B : ℝ} (hB : 0 < B)
      (hsupp : ∀ x : ℝ, x ∉ Ioo 0 B → g x = 0) :
      Tendsto (fun m : ℕ => (B / ((m : ℝ) + 1)) * ∑ j : Fin (m + 2), g ((j.1 : ℝ) * (B / ((m : ℝ) + 1))))
        atTop (𝓝 (∫ x in Ioi (0 : ℝ), g x)) := by
    have hint_eq : ∫ x in Ioi (0 : ℝ), g x = ∫ x in (0 : ℝ)..B, g x := by
      rw [intervalIntegral.integral_of_le hB.le,
        ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1; ext x
      by_cases hx : x ∈ Ioc 0 B
      · have hx' : x ∈ Ioi 0 := hx.1
        simp [hx, hx']
      · by_cases hx' : x ∈ Ioi 0
        · have : x ∉ Ioo 0 B := fun h => hx ⟨h.1, h.2.le⟩
          simp [hx, hx', hsupp x this]
        · simp [hx, hx']
    rw [hint_eq, Metric.tendsto_atTop]
    intro δ hδ
    have huc : UniformContinuousOn g (Icc 0 B) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη0, hη⟩ := huc (δ / (2 * B)) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (B / η)
    refine ⟨N, fun m hm => ?_⟩
    let k : ℕ := m + 1
    have hk_pos : (0 : ℝ) < k := by positivity
    let ε : ℝ := B / (k : ℝ)
    have hε0 : 0 < ε := div_pos hB hk_pos
    have hε_lt : ε < η := by
      have hNk : (N : ℝ) < k := by
        have : (N : ℝ) ≤ m := cast_le.mpr hm
        dsimp only [k]; push_cast; linarith
      rw [div_lt_iff₀ hk_pos]
      rw [div_lt_iff₀ hη0] at hN
      linarith [mul_lt_mul_of_pos_left hNk hη0]
    have hkε : (k : ℝ) * ε = B := by dsimp only [ε]; field_simp [hk_pos.ne']
    have hsplit : ∫ x in (0 : ℝ)..B, g x = ∑ j ∈ range k, ∫ x in ((j : ℝ) * ε)..(((j + 1 : ℕ) : ℝ) * ε), g x := by
      have hadj := intervalIntegral.sum_integral_adjacent_intervals
        (μ := volume) (a := fun j : ℕ => (j : ℝ) * ε) (n := k) (f := g)
        (fun j _ => hg.intervalIntegrable _ _)
      rw [hadj, Nat.cast_zero, zero_mul, hkε]
    have hsum_drop : ∑ j : Fin (k + 1), g ((j.1 : ℝ) * ε) =
        ∑ j ∈ range k, g ((j : ℝ) * ε) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, val_last]
      rw [← sum_range (fun j : ℕ => g ((j : ℝ) * ε))]
      have hlast : g ((k : ℝ) * ε) = 0 := by rw [hkε]; exact hsupp B (by simp)
      simp [hlast]
    have hdiff_bound : ∀ j ∈ range k,
        |(∫ x in ((j : ℝ) * ε)..(((j + 1 : ℕ) : ℝ) * ε), g x) - ε * g ((j : ℝ) * ε)| ≤
          ε * (δ / (2 * B)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hle : (j : ℝ) * ε ≤ ((j + 1 : ℕ) : ℝ) * ε := by
        push_cast; linarith [hε0]
      have hconst : ε * g ((j : ℝ) * ε) =
          ∫ _ in ((j : ℝ) * ε)..(((j + 1 : ℕ) : ℝ) * ε), g ((j : ℝ) * ε) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        congr 1; push_cast; ring
      rw [hconst, ← intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)]
      refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
      have hpt : ∀ x ∈ Set.Icc ((j : ℝ) * ε) (((j + 1 : ℕ) : ℝ) * ε),
          |g x - g ((j : ℝ) * ε)| ≤ δ / (2 * B) := by
        intro x hx
        have hj0 : (j : ℝ) * ε ∈ Icc 0 B := by
          refine ⟨by positivity, ?_⟩
          have hj_le : (j : ℝ) ≤ k := by exact_mod_cast hj.le
          calc (j : ℝ) * ε ≤ (k : ℝ) * ε := mul_le_mul_of_nonneg_right hj_le hε0.le
            _ = B := by dsimp only [ε]; field_simp [hk_pos.ne']
        have hx0 : x ∈ Icc 0 B := by
          refine ⟨by linarith [hx.1, show (0 : ℝ) ≤ (j : ℝ) * ε by positivity], ?_⟩
          have hj1 : ((j + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hj
          calc x ≤ ((j + 1 : ℕ) : ℝ) * ε := hx.2
            _ ≤ (k : ℝ) * ε := mul_le_mul_of_nonneg_right hj1 hε0.le
            _ = B := by dsimp only [ε]; field_simp [hk_pos.ne']
        have hdist : dist x ((j : ℝ) * ε) < η := by
          rw [dist_eq, abs_of_nonneg (by linarith [hx.1])]
          have hstep : ((j + 1 : ℕ) : ℝ) * ε - (j : ℝ) * ε = ε := by push_cast; ring
          linarith [hx.2, hε_lt]
        exact (hη x hx0 ((j : ℝ) * ε) hj0 hdist).le
      have hmono : ∫ x in ((j : ℝ) * ε)..(((j + 1 : ℕ) : ℝ) * ε), |g x - g ((j : ℝ) * ε)| ≤
          ∫ _ in ((j : ℝ) * ε)..(((j + 1 : ℕ) : ℝ) * ε), (δ / (2 * B)) :=
        intervalIntegral.integral_mono_on hle
          ((hg.sub continuous_const).abs.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) hpt
      refine hmono.trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      congr 1; push_cast; ring
    have hrew : (B / ((m : ℝ) + 1)) * ∑ j : Fin (m + 2), g ((j.1 : ℝ) * (B / ((m : ℝ) + 1))) =
        ε * ∑ j ∈ range k, g ((j : ℝ) * ε) := by
      have hε_eq : B / ((m : ℝ) + 1) = ε := by dsimp only [ε, k]; push_cast; rfl
      rw [hε_eq, hsum_drop]
    rw [dist_eq, hrew, abs_sub_comm, hsplit, mul_sum, ← sum_sub_distrib]
    calc |∑ j ∈ range k, ((∫ x in ((j : ℝ) * ε)..(((j + 1 : ℕ) : ℝ) * ε), g x) - ε * g ((j : ℝ) * ε))|
        ≤ ∑ j ∈ range k, |(∫ x in ((j : ℝ) * ε)..(((j + 1 : ℕ) : ℝ) * ε), g x) - ε * g ((j : ℝ) * ε)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ range k, (ε * (δ / (2 * B))) := sum_le_sum hdiff_bound
      _ = (k : ℝ) * (ε * (δ / (2 * B))) := by simp
      _ = δ / 2 := by dsimp only [ε]; field_simp [hk_pos.ne', hB.ne']
      _ < δ := by linarith

  have riemann_2d_tendsto {F : ℝ → ℝ → ℝ} (hF : Continuous (uncurry F)) {B : ℝ} (hB : 0 < B)
      (hsupp : ∀ s t : ℝ, ¬ (s ∈ Ioo 0 B ∧ t ∈ Ioo 0 B) → F s t = 0) :
      Tendsto (fun m : ℕ =>
          (B / ((m : ℝ) + 1)) ^ 2 *
            ∑ p : Fin (m + 2), ∑ q : Fin (m + 2),
              (if p = q then (0 : ℝ) else F ((p.1 : ℝ) * (B / ((m : ℝ) + 1))) ((q.1 : ℝ) * (B / ((m : ℝ) + 1)))))
        atTop (𝓝 (∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), F z.1 z.2)) := by
    have hint_prod : IntegrableOn (uncurry F) (Ioc 0 B ×ˢ Ioc 0 B) :=
      (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hint_eq : ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), F z.1 z.2 =
        ∫ s in (0 : ℝ)..B, ∫ t in (0 : ℝ)..B, F s t := by
      have heq_set : ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), F z.1 z.2 =
          ∫ z in Ioc (0 : ℝ) B ×ˢ Ioc (0 : ℝ) B, F z.1 z.2 := by
        rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioi),
          ← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
        congr 1; ext z
        by_cases hz : z ∈ Ioc 0 B ×ˢ Ioc 0 B
        · have hz' : z ∈ Ioi 0 ×ˢ Ioi 0 := ⟨hz.1.1, hz.2.1⟩
          simp [hz, hz']
        · by_cases hz' : z ∈ Ioi 0 ×ˢ Ioi 0
          · have hnot : ¬ (z.1 ∈ Ioo 0 B ∧ z.2 ∈ Ioo 0 B) := fun ⟨h1, h2⟩ =>
              hz ⟨⟨h1.1, h1.2.le⟩, ⟨h2.1, h2.2.le⟩⟩
            simp [hz, hz', hsupp z.1 z.2 hnot]
          · simp [hz, hz']
      rw [heq_set, Measure.volume_eq_prod]
      change (∫ z in Ioc (0 : ℝ) B ×ˢ Ioc (0 : ℝ) B, uncurry F z ∂(volume.prod volume)) = _
      rw [setIntegral_prod (uncurry F) hint_prod]
      rw [intervalIntegral.integral_of_le hB.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
      rw [intervalIntegral.integral_of_le hB.le]
      rfl
    rw [hint_eq, Metric.tendsto_atTop]
    intro δ hδ
    have hcomp : IsCompact (Icc (0 : ℝ) B ×ˢ Icc (0 : ℝ) B) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨MF, hMF⟩ := hcomp.exists_bound_of_continuousOn hF.continuousOn
    have hMF0 : 0 ≤ MF := le_trans (norm_nonneg _) (hMF (0, 0) ⟨⟨le_rfl, hB.le⟩, ⟨le_rfl, hB.le⟩⟩)
    have huc : UniformContinuousOn (uncurry F) (Icc 0 B ×ˢ Icc 0 B) :=
      hcomp.uniformContinuousOn_of_continuous hF.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη0, hη⟩ := huc (δ / (4 * B ^ 2)) (by positivity)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (B / η)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * B ^ 2 * (MF + 1) / δ)
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    let k : ℕ := m + 1
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk_ge_one : (1 : ℝ) ≤ k := by dsimp only [k]; push_cast; linarith
    let ε : ℝ := B / (k : ℝ)
    have hε0 : 0 < ε := div_pos hB hk_pos
    have hε_lt : ε < η := by
      have hNk : (N₁ : ℝ) < k := by
        have : (N₁ : ℝ) ≤ m := cast_le.mpr (le_trans (le_max_left _ _) hm)
        dsimp only [k]; push_cast; linarith
      rw [div_lt_iff₀ hk_pos]
      rw [div_lt_iff₀ hη0] at hN₁
      linarith [mul_lt_mul_of_pos_left hNk hη0]
    have hkε : (k : ℝ) * ε = B := by dsimp only [ε]; field_simp [hk_pos.ne']
    have hdiag_bound : ((k : ℝ) + 1) * ε ^ 2 * MF < δ / 2 := by
      have hN2_lt : 4 * B ^ 2 * (MF + 1) / δ < (k : ℝ) := by
        have : (N₂ : ℝ) ≤ m := cast_le.mpr (le_trans (le_max_right _ _) hm)
        dsimp only [k]; push_cast; linarith
      rw [div_lt_iff₀ hδ] at hN2_lt
      have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
      have h_eq : 2 * (k : ℝ) * ε ^ 2 * MF = 2 * B ^ 2 * MF / (k : ℝ) := by
        dsimp only [ε]; field_simp [hk_pos.ne']
      have hle1 : ((k : ℝ) + 1) * ε ^ 2 * MF ≤ 2 * (k : ℝ) * ε ^ 2 * MF := by
        gcongr
      have hlt2 : 2 * B ^ 2 * MF / (k : ℝ) < δ / 2 := by
        rw [div_lt_iff₀ hk_pos]
        have hmf_lt : 4 * B ^ 2 * MF < δ * (k : ℝ) := by nlinarith
        linarith
      linarith

    have hcont_outer : Continuous (fun s : ℝ => ∫ t in (0 : ℝ)..B, F s t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 B
    have hsplit_s : ∫ s in (0 : ℝ)..B, (∫ t in (0 : ℝ)..B, F s t) =
        ∑ p ∈ range k, ∫ s in ((p : ℝ) * ε)..(((p + 1 : ℕ) : ℝ) * ε), ∫ t in (0 : ℝ)..B, F s t := by
      have hadj := intervalIntegral.sum_integral_adjacent_intervals
        (μ := volume) (a := fun p : ℕ => (p : ℝ) * ε) (n := k) (f := fun s => ∫ t in (0 : ℝ)..B, F s t)
        (fun p _ => hcont_outer.intervalIntegrable _ _)
      rw [hadj, Nat.cast_zero, zero_mul, hkε]
    have hsplit_st : ∫ s in (0 : ℝ)..B, (∫ t in (0 : ℝ)..B, F s t) =
        ∑ p ∈ range k, ∑ q ∈ range k,
          ∫ s in ((p : ℝ) * ε)..(((p + 1 : ℕ) : ℝ) * ε),
            ∫ t in ((q : ℝ) * ε)..(((q + 1 : ℕ) : ℝ) * ε), F s t := by
      rw [hsplit_s]
      refine sum_congr rfl fun p _ => ?_
      have hadj_t : ∀ s : ℝ, ∫ t in (0 : ℝ)..B, F s t =
          ∑ q ∈ range k, ∫ t in ((q : ℝ) * ε)..(((q + 1 : ℕ) : ℝ) * ε), F s t := by
        intro s
        have hadj := intervalIntegral.sum_integral_adjacent_intervals
          (μ := volume) (a := fun q : ℕ => (q : ℝ) * ε) (n := k) (f := fun t => F s t)
          (fun q _ => (hF.comp (prodMk continuous_const continuous_id)).intervalIntegrable _ _)
        rw [hadj, Nat.cast_zero, zero_mul, hkε]
      simp_rw [hadj_t]
      rw [intervalIntegral.integral_finsetSum]
      intro q _
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _).intervalIntegrable _ _
    have hcell_bound : ∀ p ∈ range k, ∀ q ∈ range k,
        |(∫ s in ((p : ℝ) * ε)..(((p + 1 : ℕ) : ℝ) * ε),
            ∫ t in ((q : ℝ) * ε)..(((q + 1 : ℕ) : ℝ) * ε), F s t) -
          ε ^ 2 * F ((p : ℝ) * ε) ((q : ℝ) * ε)| ≤ ε ^ 2 * (δ / (4 * B ^ 2)) := by
      intro p hp q hq
      rw [Finset.mem_range] at hp hq
      have hps : (p : ℝ) * ε ≤ ((p + 1 : ℕ) : ℝ) * ε := by push_cast; linarith
      have hqt : (q : ℝ) * ε ≤ ((q + 1 : ℕ) : ℝ) * ε := by push_cast; linarith
      have hconst : ε ^ 2 * F ((p : ℝ) * ε) ((q : ℝ) * ε) =
          ∫ s in ((p : ℝ) * ε)..(((p + 1 : ℕ) : ℝ) * ε),
            ∫ t in ((q : ℝ) * ε)..(((q + 1 : ℕ) : ℝ) * ε), F ((p : ℝ) * ε) ((q : ℝ) * ε) := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        have hs : ((p + 1 : ℕ) : ℝ) * ε - (p : ℝ) * ε = ε := by push_cast; ring
        have ht : ((q + 1 : ℕ) : ℝ) * ε - (q : ℝ) * ε = ε := by push_cast; ring
        rw [hs, ht]
        ring
      rw [hconst]
      have hsub_s : (∫ s in ((p : ℝ) * ε)..(((p + 1 : ℕ) : ℝ) * ε),
            ∫ t in ((q : ℝ) * ε)..(((q + 1 : ℕ) : ℝ) * ε), F s t) -
          (∫ s in ((p : ℝ) * ε)..(((p + 1 : ℕ) : ℝ) * ε),
            ∫ t in ((q : ℝ) * ε)..(((q + 1 : ℕ) : ℝ) * ε), F ((p : ℝ) * ε) ((q : ℝ) * ε)) =
          ∫ s in ((p : ℝ) * ε)..(((p + 1 : ℕ) : ℝ) * ε),
            ∫ t in ((q : ℝ) * ε)..(((q + 1 : ℕ) : ℝ) * ε),
              (F s t - F ((p : ℝ) * ε) ((q : ℝ) * ε)) := by
        rw [← intervalIntegral.integral_sub
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF
            ((q : ℝ) * ε) (((q + 1 : ℕ) : ℝ) * ε)).intervalIntegrable ((p : ℝ) * ε) (((p + 1 : ℕ) : ℝ) * ε))
          (continuous_const.intervalIntegrable ((p : ℝ) * ε) (((p + 1 : ℕ) : ℝ) * ε))]
        refine intervalIntegral.integral_congr fun s _ => ?_
        have hslice : Continuous (fun t : ℝ => F s t) :=
          hF.comp (prodMk continuous_const continuous_id)
        exact (intervalIntegral.integral_sub
          (hslice.intervalIntegrable ((q : ℝ) * ε) (((q + 1 : ℕ) : ℝ) * ε))
          (continuous_const.intervalIntegrable ((q : ℝ) * ε) (((q + 1 : ℕ) : ℝ) * ε))).symm
      rw [hsub_s]
      refine (intervalIntegral.abs_integral_le_integral_abs hps).trans ?_
      have hpt : ∀ s ∈ Icc ((p : ℝ) * ε) (((p + 1 : ℕ) : ℝ) * ε),
          |∫ t in ((q : ℝ) * ε)..(((q + 1 : ℕ) : ℝ) * ε),
            (F s t - F ((p : ℝ) * ε) ((q : ℝ) * ε))| ≤ ε * (δ / (4 * B ^ 2)) := by
        intro s hs
        refine (intervalIntegral.abs_integral_le_integral_abs hqt).trans ?_
        have hs0 : s ∈ Icc 0 B := by
          refine ⟨by linarith [hs.1, show (0 : ℝ) ≤ (p : ℝ) * ε by positivity], ?_⟩
          have hp1 : ((p + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hp
          calc s ≤ ((p + 1 : ℕ) : ℝ) * ε := hs.2
            _ ≤ (k : ℝ) * ε := mul_le_mul_of_nonneg_right hp1 hε0.le
            _ = B := hkε
        have hp0 : (p : ℝ) * ε ∈ Icc 0 B := ⟨by positivity, by
          have hp_le : (p : ℝ) ≤ k := by exact_mod_cast hp.le
          calc (p : ℝ) * ε ≤ (k : ℝ) * ε := mul_le_mul_of_nonneg_right hp_le hε0.le
            _ = B := hkε⟩
        have hq0 : (q : ℝ) * ε ∈ Icc 0 B := ⟨by positivity, by
          have hq_le : (q : ℝ) ≤ k := by exact_mod_cast hq.le
          calc (q : ℝ) * ε ≤ (k : ℝ) * ε := mul_le_mul_of_nonneg_right hq_le hε0.le
            _ = B := hkε⟩
        have hint_sub : IntervalIntegrable (fun t => |F s t - F ((p : ℝ) * ε) ((q : ℝ) * ε)|) volume
            ((q : ℝ) * ε) (((q + 1 : ℕ) : ℝ) * ε) :=
          ((hF.comp (prodMk continuous_const continuous_id)).sub continuous_const).abs.intervalIntegrable _ _
        have hinner : ∫ t in ((q : ℝ) * ε)..(((q + 1 : ℕ) : ℝ) * ε), |F s t - F ((p : ℝ) * ε) ((q : ℝ) * ε)| ≤
            ∫ _ in ((q : ℝ) * ε)..(((q + 1 : ℕ) : ℝ) * ε), (δ / (4 * B ^ 2)) := by
          refine intervalIntegral.integral_mono_on hqt hint_sub
            (continuous_const.intervalIntegrable ((q : ℝ) * ε) (((q + 1 : ℕ) : ℝ) * ε)) fun t ht => ?_
          have ht0 : t ∈ Icc 0 B := by
            refine ⟨by linarith [ht.1, show (0 : ℝ) ≤ (q : ℝ) * ε by positivity], ?_⟩
            have hq1 : ((q + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hq
            calc t ≤ ((q + 1 : ℕ) : ℝ) * ε := ht.2
              _ ≤ (k : ℝ) * ε := mul_le_mul_of_nonneg_right hq1 hε0.le
              _ = B := hkε
          have hdist : dist (s, t) ((p : ℝ) * ε, (q : ℝ) * ε) < η := by
            rw [Prod.dist_eq, max_lt_iff]
            constructor
            · rw [dist_eq, abs_of_nonneg (by linarith [hs.1])]
              have : ((p + 1 : ℕ) : ℝ) * ε - (p : ℝ) * ε = ε := by push_cast; ring
              linarith [hs.2, hε_lt]
            · rw [dist_eq, abs_of_nonneg (by linarith [ht.1])]
              have : ((q + 1 : ℕ) : ℝ) * ε - (q : ℝ) * ε = ε := by push_cast; ring
              linarith [ht.2, hε_lt]
          exact (hη (s, t) ⟨hs0, ht0⟩ ((p : ℝ) * ε, (q : ℝ) * ε) ⟨hp0, hq0⟩ hdist).le
        refine hinner.trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul]
        congr 1; push_cast; ring
      have hcont_diff : Continuous (uncurry fun s t => F s t - F ((p : ℝ) * ε) ((q : ℝ) * ε)) :=
        hF.sub continuous_const
      have hint_outer : IntervalIntegrable (fun s => |∫ t in ((q : ℝ) * ε)..(((q + 1 : ℕ) : ℝ) * ε),
          (F s t - F ((p : ℝ) * ε) ((q : ℝ) * ε))|) volume ((p : ℝ) * ε) (((p + 1 : ℕ) : ℝ) * ε) :=
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hcont_diff ((q : ℝ) * ε) (((q + 1 : ℕ) : ℝ) * ε)).abs).intervalIntegrable _ _
      have hstep := intervalIntegral.integral_mono_on hps hint_outer
        (continuous_const.intervalIntegrable ((p : ℝ) * ε) (((p + 1 : ℕ) : ℝ) * ε)) hpt
      refine hstep.trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have : ((p + 1 : ℕ) : ℝ) * ε - (p : ℝ) * ε = ε := by push_cast; ring
      rw [this]; ring
    let S_off : ℝ := ε ^ 2 * ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
      (if p = q then (0 : ℝ) else F ((p.1 : ℝ) * ε) ((q.1 : ℝ) * ε))
    let S_full : ℝ := ε ^ 2 * ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
      F ((p.1 : ℝ) * ε) ((q.1 : ℝ) * ε)
    have hS_diff : |S_off - S_full| < δ / 2 := by
      have heq : S_full - S_off = ε ^ 2 * ∑ p : Fin (k + 1), F ((p.1 : ℝ) * ε) ((p.1 : ℝ) * ε) := by
        dsimp only [S_full, S_off]
        rw [← mul_sub, ← sum_sub_distrib]
        congr 1
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_sub_distrib]
        calc ∑ q : Fin (k + 1), (F ((p.1 : ℝ) * ε) ((q.1 : ℝ) * ε) -
              if p = q then (0 : ℝ) else F ((p.1 : ℝ) * ε) ((q.1 : ℝ) * ε))
            = ∑ q : Fin (k + 1), (if p = q then F ((p.1 : ℝ) * ε) ((q.1 : ℝ) * ε) else 0) :=
              sum_congr rfl fun q _ => by split_ifs <;> ring
          _ = F ((p.1 : ℝ) * ε) ((p.1 : ℝ) * ε) := by simp
      simp only [norm_eq_abs, uncurry] at hMF
      have hsum_le : |∑ p : Fin (k + 1), F ((p.1 : ℝ) * ε) ((p.1 : ℝ) * ε)| ≤ ((k : ℝ) + 1) * MF := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have hle_pt : ∀ p ∈ (Finset.univ : Finset (Fin (k + 1))),
            |F ((p.1 : ℝ) * ε) ((p.1 : ℝ) * ε)| ≤ MF := fun p _ => by
          refine hMF ((p.1 : ℝ) * ε, (p.1 : ℝ) * ε) ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
          all_goals
            have hp_le : (p.1 : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ p.2
            calc (p.1 : ℝ) * ε ≤ (k : ℝ) * ε := mul_le_mul_of_nonneg_right hp_le hε0.le
              _ = B := hkε
        calc ∑ p : Fin (k + 1), |F ((p.1 : ℝ) * ε) ((p.1 : ℝ) * ε)|
            ≤ ∑ _ : Fin (k + 1), MF := sum_le_sum hle_pt
          _ = ((k : ℝ) + 1) * MF := by simp [cast_add, cast_one]
      rw [abs_sub_comm, heq, abs_mul, abs_of_pos (sq_pos_of_pos hε0)]
      calc ε ^ 2 * |∑ p : Fin (k + 1), F ((p.1 : ℝ) * ε) ((p.1 : ℝ) * ε)|
          ≤ ε ^ 2 * (((k : ℝ) + 1) * MF) := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
        _ = ((k : ℝ) + 1) * ε ^ 2 * MF := by ring
        _ < δ / 2 := hdiag_bound
    have hS_full_drop : S_full = ε ^ 2 * ∑ p ∈ range k, ∑ q ∈ range k,
        F ((p : ℝ) * ε) ((q : ℝ) * ε) := by
      dsimp only [S_full]
      congr 1
      have hdrop_q : ∀ p : Fin (k + 1), ∑ q : Fin (k + 1), F ((p.1 : ℝ) * ε) ((q.1 : ℝ) * ε) =
          ∑ q ∈ range k, F ((p.1 : ℝ) * ε) ((q : ℝ) * ε) := by
        intro p
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, val_last]
        rw [← sum_range (fun q : ℕ => F ((p.1 : ℝ) * ε) ((q : ℝ) * ε))]
        have hlast : F ((p.1 : ℝ) * ε) ((k : ℝ) * ε) = 0 := by
          rw [hkε]; exact hsupp _ B (by simp)
        simp [hlast]
      simp_rw [hdrop_q]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, val_last]
      rw [← sum_range (fun p : ℕ => ∑ q ∈ range k, F ((p : ℝ) * ε) ((q : ℝ) * ε))]
      have hlast_p : ∑ q ∈ range k, F ((k : ℝ) * ε) ((q : ℝ) * ε) = 0 := by
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [hkε]; exact hsupp B _ (by simp)
      simp [hlast_p]
    have hfull_int : |S_full - ∫ s in (0 : ℝ)..B, ∫ t in (0 : ℝ)..B, F s t| ≤ δ / 4 := by
      rw [hS_full_drop, hsplit_st, mul_sum]
      simp_rw [mul_sum]
      rw [abs_sub_comm, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hrow : ∀ p ∈ range k,
          |(∑ q ∈ range k, ∫ s in ((p : ℝ) * ε)..(((p + 1 : ℕ) : ℝ) * ε),
              ∫ t in ((q : ℝ) * ε)..(((q + 1 : ℕ) : ℝ) * ε), F s t) -
            ∑ q ∈ range k, ε ^ 2 * F ((p : ℝ) * ε) ((q : ℝ) * ε)| ≤
            (k : ℝ) * (ε ^ 2 * (δ / (4 * B ^ 2))) := by
        intro p hp
        rw [← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ q ∈ range k, |(∫ s in ((p : ℝ) * ε)..(((p + 1 : ℕ) : ℝ) * ε),
              ∫ t in ((q : ℝ) * ε)..(((q + 1 : ℕ) : ℝ) * ε), F s t) -
              ε ^ 2 * F ((p : ℝ) * ε) ((q : ℝ) * ε)|
            ≤ ∑ _ ∈ range k, (ε ^ 2 * (δ / (4 * B ^ 2))) :=
              sum_le_sum fun q hq => hcell_bound p hp q hq
          _ = (k : ℝ) * (ε ^ 2 * (δ / (4 * B ^ 2))) := by simp
      calc ∑ p ∈ range k, |(∑ q ∈ range k,
            ∫ s in ((p : ℝ) * ε)..(((p + 1 : ℕ) : ℝ) * ε),
              ∫ t in ((q : ℝ) * ε)..(((q + 1 : ℕ) : ℝ) * ε), F s t) -
            ∑ q ∈ range k, ε ^ 2 * F ((p : ℝ) * ε) ((q : ℝ) * ε)|
          ≤ ∑ _ ∈ range k, ((k : ℝ) * (ε ^ 2 * (δ / (4 * B ^ 2)))) := sum_le_sum hrow
        _ = (k : ℝ) ^ 2 * ε ^ 2 * (δ / (4 * B ^ 2)) := by simp; ring
        _ = δ / 4 := by
            rw [show (k : ℝ) ^ 2 * ε ^ 2 = ((k : ℝ) * ε) ^ 2 by ring, hkε]
            field_simp [hB.ne']
    rw [dist_eq, show B / ((m : ℝ) + 1) = ε from by dsimp only [ε, k]; push_cast; rfl]
    change |S_off - ∫ s in (0 : ℝ)..B, ∫ t in (0 : ℝ)..B, F s t| < δ
    calc |S_off - ∫ s in (0 : ℝ)..B, ∫ t in (0 : ℝ)..B, F s t|
        ≤ |S_off - S_full| + |S_full - ∫ s in (0 : ℝ)..B, ∫ t in (0 : ℝ)..B, F s t| :=
          abs_sub_le _ _ _
      _ < δ / 2 + δ / 4 := add_lt_add_of_lt_of_le hS_diff hfull_int
      _ < δ := by linarith

  have liming_ineq (hmain : type_of% @main)
      {α : ℝ} (hα : 0 < α) (y : ℝ) :
      |2 * y * (π * α / sinh (π * α)) -
        (π * cosh (π * α) / sinh (π * α) -
          π ^ 2 * α / sinh (π * α) ^ 2)| ≤
        π * (y ^ 2 + 1) := by
    have hcutoff : ∀ n : ℕ,
        |2 * y * (∫ t in Ioi (0 : ℝ), (uCut α n t).re / (1 + t)) +
          ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), offdiagKer (uCut α n) p.1 p.2| ≤
          π * (y ^ 2 + ∫ t in Ioi (0 : ℝ), ‖uCut α n t‖ ^ 2) := by
      intro n
      let B : ℝ := 2 * ((n : ℝ) + 2)
      have hB : 0 < B := by positivity
      obtain ⟨NB, hNB⟩ := exists_nat_gt B
      let ε : ℕ → ℝ := fun m => B / ((m : ℝ) + 1)
      let lhsSeq : ℕ → ℝ := fun m =>
        |2 * y * ε m * (∑ j : Fin (m + 2), (uCut α n ((j.1 : ℝ) * ε m)).re / (1 + (j.1 : ℝ) * ε m)) +
          ε m ^ 2 * ∑ p : Fin (m + 2), ∑ q : Fin (m + 2),
            offdiagKer (uCut α n) ((p.1 : ℝ) * ε m) ((q.1 : ℝ) * ε m)|
      let rhsSeq : ℕ → ℝ := fun m =>
        π * (y ^ 2 + ε m * ∑ j : Fin (m + 2), ‖uCut α n ((j.1 : ℝ) * ε m)‖ ^ 2)
      have h_ev : ∀ m ≥ NB, lhsSeq m ≤ rhsSeq m := by
        intro m hm
        have hM : 1 ≤ m + 1 := by omega
        have hε0 : 0 < ε m := by dsimp only [ε]; positivity
        have hε1 : ε m ≤ 1 := by
          dsimp only [ε]
          rw [div_le_one (by positivity)]
          have : (NB : ℝ) ≤ m := cast_le.mpr hm
          linarith
        exact grid_ineq hmain hM hε0 hε1 y (uCut α n)
      have h1 : Tendsto (fun m : ℕ => ε m * ∑ j : Fin (m + 2), ‖uCut α n ((j.1 : ℝ) * ε m)‖ ^ 2)
          atTop (𝓝 (∫ t in Ioi (0 : ℝ), ‖uCut α n t‖ ^ 2)) := by
        refine riemann_1d_tendsto ((uCut_cont α n).norm.pow 2) hB ?_
        intro x hx
        have hr0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        rcases le_or_gt x 0 with hx0 | hx0
        · simp [uCut, zero_of_le (by linarith)]
        · have hge : B ≤ x := by by_contra hlt; push Not at hlt; exact hx ⟨hx0, hlt⟩
          simp [uCut, zero_of_ge hge]
      have h2 : Tendsto (fun m : ℕ => ε m * ∑ j : Fin (m + 2), (uCut α n ((j.1 : ℝ) * ε m)).re /
          (1 + (j.1 : ℝ) * ε m)) atTop (𝓝 (∫ t in Ioi (0 : ℝ), (uCut α n t).re / (1 + t))) := by
        let g : ℝ → ℝ := fun t => (uCut α n t).re / (1 + max t (1 / (2 * ((n : ℝ) + 2))))
        have hg_cont : Continuous g := by
          have hpos : ∀ t : ℝ, 0 < 1 + max t (1 / (2 * ((n : ℝ) + 2))) := fun t => by
            have : 0 < 1 / (2 * ((n : ℝ) + 2)) := by positivity
            linarith [le_max_right t (1 / (2 * ((n : ℝ) + 2)))]
          have hu : Continuous (fun t => (uCut α n t).re) := Complex.continuous_re.comp (uCut_cont α n)
          exact hu.div (by fun_prop) fun t => (hpos t).ne'
        have hg_eq : ∀ t : ℝ, g t = (uCut α n t).re / (1 + t) := by
          intro t
          by_cases ht : t ≤ 1 / ((n : ℝ) + 2)
          · simp [g, uCut, zero_of_le ht]
          · have ht_gt : 1 / ((n : ℝ) + 2) < t := lt_of_not_ge ht
            have hmax : max t (1 / (2 * ((n : ℝ) + 2))) = t := by
              apply max_eq_left
              have : (0 : ℝ) < ((n : ℝ) + 2) := by positivity
              linarith [show 1 / (2 * ((n : ℝ) + 2)) ≤ 1 / ((n : ℝ) + 2) by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith]
            dsimp only [g]
            rw [hmax]
        have ht := riemann_1d_tendsto hg_cont hB (fun x hx => by
          rw [hg_eq]
          have hr0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          rcases le_or_gt x 0 with hx0 | hx0
          · simp [uCut, zero_of_le (by linarith)]
          · have hge : B ≤ x := by by_contra hlt; push Not at hlt; exact hx ⟨hx0, hlt⟩
            simp [uCut, zero_of_ge hge])
        simpa only [hg_eq] using ht
      have h3 : Tendsto (fun m : ℕ => ε m ^ 2 * ∑ p : Fin (m + 2), ∑ q : Fin (m + 2),
            offdiagKer (uCut α n) ((p.1 : ℝ) * ε m) ((q.1 : ℝ) * ε m))
          atTop (𝓝 (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), offdiagKer (uCut α n) p.1 p.2)) := by
        have ht := riemann_2d_tendsto (kSmooth_cont α n) hB (fun s t hst => kSmooth_eq hst)
        rw [kSmooth_integral_eq α n] at ht
        refine ht.congr fun m => ?_
        dsimp only [ε]
        congr 1
        refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
        by_cases hpq : p = q
        · subst hpq; simp [offdiagKer]
        · have hne : (p.1 : ℝ) * (B / ((m : ℝ) + 1)) ≠ (q.1 : ℝ) * (B / ((m : ℝ) + 1)) := by
            intro heq
            have hε0 : B / ((m : ℝ) + 1) ≠ 0 := by positivity
            exact hpq (Fin.ext (Nat.cast_injective (mul_right_cancel₀ hε0 heq)))
          simp only [hpq, ↓reduceIte]
          exact kSmooth_eq_offdiagKer α n hne
      have h_lhs : Tendsto lhsSeq atTop
          (𝓝 |2 * y * (∫ t in Ioi (0 : ℝ), (uCut α n t).re / (1 + t)) +
            ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), offdiagKer (uCut α n) p.1 p.2|) := by
        have h_in : Tendsto (fun m : ℕ =>
            2 * y * (ε m * ∑ j : Fin (m + 2), (uCut α n ((j.1 : ℝ) * ε m)).re / (1 + (j.1 : ℝ) * ε m)) +
              ε m ^ 2 * ∑ p : Fin (m + 2), ∑ q : Fin (m + 2),
                offdiagKer (uCut α n) ((p.1 : ℝ) * ε m) ((q.1 : ℝ) * ε m))
            atTop (𝓝 (2 * y * (∫ t in Ioi (0 : ℝ), (uCut α n t).re / (1 + t)) +
              ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), offdiagKer (uCut α n) p.1 p.2)) :=
          (h2.const_mul (2 * y)).add h3
        simpa only [lhsSeq, mul_assoc] using h_in.abs
      have h_rhs : Tendsto rhsSeq atTop
          (𝓝 (π * (y ^ 2 + ∫ t in Ioi (0 : ℝ), ‖uCut α n t‖ ^ 2))) :=
        (tendsto_const_nhds.add h1).const_mul π
      exact le_of_tendsto_of_tendsto h_lhs h_rhs (eventually_atTop.mpr ⟨NB, h_ev⟩)
    obtain ⟨ht1, ht2, ht3⟩ := tendsto_uCut_integrals hα
    have h_lhs_lim : Tendsto (fun n : ℕ =>
        |2 * y * (∫ t in Ioi (0 : ℝ), (uCut α n t).re / (1 + t)) +
          ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), offdiagKer (uCut α n) p.1 p.2|)
        atTop (𝓝 |2 * y * (π * α / sinh (π * α)) -
          (π * cosh (π * α) / sinh (π * α) -
            π ^ 2 * α / sinh (π * α) ^ 2)|) := by
      have h_in := ((ht2.const_mul (2 * y)).add ht3).abs
      simpa only [← sub_eq_add_neg] using h_in
    have h_rhs_lim : Tendsto (fun n : ℕ => π * (y ^ 2 + ∫ t in Ioi (0 : ℝ), ‖uCut α n t‖ ^ 2))
        atTop (𝓝 (π * (y ^ 2 + 1))) :=
      (tendsto_const_nhds.add ht1).const_mul π
    exact le_of_tendsto_of_tendsto' h_lhs_lim h_rhs_lim hcutoff

  have exists_optimal_alpha :
      ∃ α ∈ Set.Ioo π 4, α = π * cosh (π * α) / sinh (π * α) := by
    let F : ℝ → ℝ := fun α => α - π * cosh (π * α) / sinh (π * α)
    have hpi_pos : 0 < π := pi_pos
    have hpi_le : π ≤ 4 := by linarith [pi_lt_d2]
    have hF_cont : ContinuousOn F (Set.Icc π 4) := by
      intro α hα
      have hα_pos : 0 < π * α := mul_pos hpi_pos (lt_of_lt_of_le hpi_pos hα.1)
      have hs_ne : sinh (π * α) ≠ 0 := (sinh_pos_iff.mpr hα_pos).ne'
      exact (continuousAt_id.sub ((continuousAt_const.mul
        (Real.continuous_cosh.continuousAt.comp (continuousAt_const.mul continuousAt_id))).div
        (Real.continuous_sinh.continuousAt.comp (continuousAt_const.mul continuousAt_id)) hs_ne)).continuousWithinAt
    have hF_pi_neg : F π < 0 := by
      have hs_pos : 0 < sinh (π * π) :=
        sinh_pos_iff.mpr (mul_pos hpi_pos hpi_pos)
      have hdiff : sinh (π * π) < cosh (π * π) := by
        have : cosh (π * π) - sinh (π * π) = exp (-(π * π)) := by
          rw [cosh_eq, sinh_eq]; ring
        linarith [exp_pos (-(π * π))]
      dsimp only [F]
      rw [sub_neg, lt_div_iff₀ hs_pos]
      exact mul_lt_mul_of_pos_left hdiff hpi_pos
    have hF_4_pos : 0 < F 4 := by
      have hs_pos : 0 < sinh (π * 4) := sinh_pos_iff.mpr (by linarith)
      dsimp only [F]
      rw [sub_pos, div_lt_iff₀ hs_pos]
      have hexp8 : 25 < exp (8 * π) := by
        have h1 : 8 * π + 1 ≤ exp (8 * π) := add_one_le_exp _
        linarith [pi_gt_three]
      have hpi_gt : 3 < π := pi_gt_three
      have hpi_lt : π < 3.15 := pi_lt_d2
      have hpow : exp (-(4 * π)) * exp (8 * π) = exp (π * 4) := by
        rw [← exp_add]; congr 1; ring
      have hid : 4 * sinh (π * 4) - π * cosh (π * 4) =
          exp (-(4 * π)) * ((4 - π) * exp (8 * π) - (4 + π)) / 2 := by
        rw [sinh_eq, cosh_eq, show -(π * 4) = -(4 * π) by ring, ← hpow]
        ring
      have hpos_in : 0 < (4 - π) * exp (8 * π) - (4 + π) := by
        nlinarith
      have hpos_prod : 0 < exp (-(4 * π)) * ((4 - π) * exp (8 * π) - (4 + π)) / 2 :=
        div_pos (mul_pos (exp_pos _) hpos_in) (by norm_num)
      linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (F π) (F 4) := ⟨hF_pi_neg.le, hF_4_pos.le⟩
    obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc hpi_le hF_cont h0_mem
    have hα_ne_pi : α ≠ π := fun h => hF_pi_neg.ne (h ▸ hα_eq)
    have hα_ne_4 : α ≠ 4 := fun h => hF_4_pos.ne' (h ▸ hα_eq)
    refine ⟨α, ⟨lt_of_le_of_ne hα_mem.1 hα_ne_pi.symm, lt_of_le_of_ne hα_mem.2 hα_ne_4⟩, ?_⟩
    exact sub_eq_zero.mp hα_eq

  intro hmain
  obtain ⟨α, hα_mem, hα_eq⟩ := exists_optimal_alpha
  have hα_pos : 0 < α := lt_trans pi_pos hα_mem.1
  let y : ℝ := -π / sinh (π * α)
  have hineq := liming_ineq hmain hα_pos y
  have hs_ne : sinh (π * α) ≠ 0 :=
    (sinh_pos_iff.mpr (mul_pos pi_pos hα_pos)).ne'
  have hlhs : 2 * y * (π * α / sinh (π * α)) -
      (π * cosh (π * α) / sinh (π * α) -
        π ^ 2 * α / sinh (π * α) ^ 2) = -(α * (y ^ 2 + 1)) := by
    rw [← hα_eq]
    dsimp only [y]
    field_simp [hs_ne]
    ring
  rw [hlhs, abs_neg, abs_mul, abs_of_pos hα_pos, abs_of_pos (by positivity : 0 < y ^ 2 + 1)] at hineq
  have hlt : π * (y ^ 2 + 1) < α * (y ^ 2 + 1) :=
    mul_lt_mul_of_pos_right hα_mem.1 (by positivity)
  linarith
