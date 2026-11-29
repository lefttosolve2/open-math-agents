import FormalConjectures.Wikipedia.LehmerMahlerMeasureProblem
import Mathlib

-- Reduction LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.R1 of Lehmer's Mahler measure problem
-- Credit: @leonidasbuechler
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Lehmer's problem = Smyth's theorem + the self-reciprocal case

The target is `1 < lehmerConstant`, i.e. there is a uniform `μ > 1` with `M(f) ≥ μ` for every
`f ∈ ℤ[X]` with `M(f) > 1`. This file splits it along the classical seam found by Smyth (1971):

* `H1` (**Smyth, Bull. London Math. Soc. 3 (1971) 169–175**, published): a monic irreducible
  non-reciprocal `p ∈ ℤ[X]` with `M(p) > 1` has `M(p) ≥ M(X^3 - X - 1) = 1.3247…`.
  (The catalogue's `lehmer_mahler_measure_problem.variants.not_reciprocal` is a stronger form of this
  statement, already proved in this repository.)
* `H2` (**the open core**): Lehmer's problem for self-reciprocal polynomials: a uniform `c > 1`
  bounds `M(p)` from below for every monic irreducible `p` with `p.reverse = p`, degree `≥ 2` and
  `M(p) > 1`. This is where the whole difficulty of Lehmer's question sits (Dobrowolski's bound
  `M(p) ≥ 1 + c (log log d / log d)^3` is the best known uniform result and does not suffice).

What `main` proves, unconditionally: the reduction from arbitrary integer polynomials to monic
irreducible factors (multiplicativity of `M`, `M ≥ 1` for nonzero integer polynomials, `M ≥ 2` when
the leading coefficient has absolute value `≥ 2`, linear factors have `M = 1` or `M ≥ 2`), the
numerical bound `M(X^3 - X - 1) ≥ 13/10`, and the infimum argument with `μ = min(c, 13/10)`.
The helper lemmas below are taken from the merged reduction
`LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.best.R1` (author sun-jiao).
-/

namespace OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1

open Polynomial

/-- Smyth's theorem (1971): monic irreducible non-reciprocal polynomials in `ℤ[X]` of degree at
least `2` with Mahler measure `> 1` have Mahler measure at least `M(X^3 - X - 1)`. -/
def H1 : Prop :=
  ∀ p : ℤ[X], p.Monic → Irreducible p → 2 ≤ p.natDegree →
    1 < LehmerMahlerMeasureProblem.mahlerMeasureZ p → p.reverse ≠ p →
    LehmerMahlerMeasureProblem.mahlerMeasureZ (X ^ 3 - X - 1) ≤
      LehmerMahlerMeasureProblem.mahlerMeasureZ p

/-- Lehmer's problem for self-reciprocal polynomials (open): there is a uniform `c > 1` such that
every monic irreducible self-reciprocal `p ∈ ℤ[X]` of degree at least `2` with `M(p) > 1` has
`M(p) ≥ c`. -/
def H2 : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ p : ℤ[X], p.Monic → Irreducible p → 2 ≤ p.natDegree →
    1 < LehmerMahlerMeasureProblem.mahlerMeasureZ p → p.reverse = p →
    c ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ p

section Proof

lemma bridge (f : ℤ[X]) :
    LehmerMahlerMeasureProblem.mahlerMeasureZ f = (f.map (Int.castRingHom ℂ)).mahlerMeasure := by
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  rfl

lemma mahlerMeasureZ_mul (f g : ℤ[X]) :
    LehmerMahlerMeasureProblem.mahlerMeasureZ (f * g) =
      LehmerMahlerMeasureProblem.mahlerMeasureZ f *
        LehmerMahlerMeasureProblem.mahlerMeasureZ g := by
  rw [bridge, bridge, bridge, Polynomial.map_mul, Polynomial.mahlerMeasure_mul]

lemma mahlerMeasureZ_neg (f : ℤ[X]) :
    LehmerMahlerMeasureProblem.mahlerMeasureZ (-f) =
      LehmerMahlerMeasureProblem.mahlerMeasureZ f := by
  rw [show (-f : ℤ[X]) = C (-1 : ℤ) * f by simp, mahlerMeasureZ_mul, bridge (C (-1 : ℤ)),
    Polynomial.map_C, Polynomial.mahlerMeasure_const]
  simp

lemma norm_leadingCoeff_map_int (f : ℤ[X]) :
    ‖(f.map (Int.castRingHom ℂ)).leadingCoeff‖ = (|f.leadingCoeff| : ℝ) := by
  rw [leadingCoeff_map_of_injective (RingHom.injective_int (Int.castRingHom ℂ)),
    Int.coe_castRingHom, Complex.norm_intCast]

private lemma monic_eq_one_of_natDegree_eq_zero {R : Type*} [Semiring R] {p : R[X]}
    (hp : p.Monic) (h0 : p.natDegree = 0) : p = 1 := by
  rw [eq_C_of_natDegree_eq_zero h0, ← h0, ← leadingCoeff, hp.leadingCoeff, map_one]

lemma one_le_mahlerMeasureZ_of_ne_zero {f : ℤ[X]} (hf : f ≠ 0) :
    1 ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ f := by
  rw [bridge]
  apply Polynomial.one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
  rw [norm_leadingCoeff_map_int]
  exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hf)

lemma two_le_mahlerMeasureZ_of_two_le_abs_leadingCoeff {f : ℤ[X]} (hlc : 2 ≤ |f.leadingCoeff|) :
    2 ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ f := by
  rw [bridge]
  refine le_trans ?_ (Polynomial.leadingCoeff_le_mahlerMeasure _)
  rw [norm_leadingCoeff_map_int]
  exact_mod_cast hlc

/-- Every monic `f : ℤ[X]` with `1 < M(f)` either satisfies `2 ≤ M(f)` or admits a monic
irreducible factor `p : ℤ[X]` of degree `≥ 2` with `1 < M(p) ≤ M(f)`. -/
lemma monic_irreducible_factor_of_gt_one :
    ∀ {f : ℤ[X]}, f.Monic → 1 < LehmerMahlerMeasureProblem.mahlerMeasureZ f →
      2 ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ f ∨
        ∃ p : ℤ[X], p.Monic ∧ Irreducible p ∧ 2 ≤ p.natDegree ∧
          1 < LehmerMahlerMeasureProblem.mahlerMeasureZ p ∧
          LehmerMahlerMeasureProblem.mahlerMeasureZ p ≤
            LehmerMahlerMeasureProblem.mahlerMeasureZ f := by
  suffices aux : ∀ d : ℕ, ∀ f : ℤ[X], f.natDegree = d → f.Monic →
      1 < LehmerMahlerMeasureProblem.mahlerMeasureZ f →
      2 ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ f ∨
        ∃ p : ℤ[X], p.Monic ∧ Irreducible p ∧ 2 ≤ p.natDegree ∧
          1 < LehmerMahlerMeasureProblem.mahlerMeasureZ p ∧
          LehmerMahlerMeasureProblem.mahlerMeasureZ p ≤
            LehmerMahlerMeasureProblem.mahlerMeasureZ f by
    intro f hf hm
    exact aux f.natDegree f rfl hf hm
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro f hdeg hf hm
    by_cases hd0 : d = 0
    · subst hd0
      have hf1 : f = 1 := monic_eq_one_of_natDegree_eq_zero hf hdeg
      subst hf1
      rw [bridge, Polynomial.map_one, show (1 : ℂ[X]) = C 1 by simp,
        Polynomial.mahlerMeasure_const, norm_one] at hm
      linarith
    by_cases hd1 : d = 1
    · subst hd1
      have hlin : f = X + C (f.coeff 0) := hf.eq_X_add_C hdeg
      have hm_eq : LehmerMahlerMeasureProblem.mahlerMeasureZ f = max 1 (|f.coeff 0| : ℝ) := by
        conv_lhs => rw [bridge, hlin]
        rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
          Int.coe_castRingHom, Polynomial.mahlerMeasure_X_add_C, Complex.norm_intCast]
      rw [hm_eq] at hm ⊢
      have habs : 2 ≤ |f.coeff 0| := by
        by_contra! hlt
        have hle1 : |f.coeff 0| ≤ 1 := by omega
        have hle1R : (|f.coeff 0| : ℝ) ≤ 1 := by exact_mod_cast hle1
        rw [max_eq_left hle1R] at hm
        linarith
      left
      exact le_trans (by exact_mod_cast habs : (2 : ℝ) ≤ (|f.coeff 0| : ℝ)) (le_max_right _ _)
    have hd2 : 2 ≤ f.natDegree := by omega
    by_cases hirr : Irreducible f
    · exact Or.inr ⟨f, hf, hirr, hd2, hm, le_rfl⟩
    · have hnotUnit : ¬ IsUnit f := by
        intro hu
        have := natDegree_eq_zero_of_isUnit hu
        omega
      rw [irreducible_iff, not_and_or, not_not] at hirr
      rcases hirr with hu | hnot_mul
      · exact (hnotUnit hu).elim
      push Not at hnot_mul
      obtain ⟨a, b, hab, hna, hnb⟩ := hnot_mul
      have hlc_prod : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hab, hf.leadingCoeff]
      obtain ⟨a', b', ha'm, hb'm, hab', hna', hnb'⟩ :
          ∃ a' b' : ℤ[X], a'.Monic ∧ b'.Monic ∧ f = a' * b' ∧ ¬ IsUnit a' ∧ ¬ IsUnit b' := by
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hlc_prod with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
        · exact ⟨a, b, ha1, hb1, hab, hna, hnb⟩
        · refine ⟨-a, -b, ?_, ?_, by rw [neg_mul_neg, hab],
            fun ⟨u, hu⟩ => hna ⟨-u, by simp [hu]⟩, fun ⟨u, hu⟩ => hnb ⟨-u, by simp [hu]⟩⟩
          · rw [Monic, leadingCoeff_neg, ha1, neg_neg]
          · rw [Monic, leadingCoeff_neg, hb1, neg_neg]
      have ha'deg_pos : 1 ≤ a'.natDegree := by
        by_contra! h0
        have eq0 : a'.natDegree = 0 := by omega
        exact hna' (monic_eq_one_of_natDegree_eq_zero ha'm eq0 ▸ isUnit_one)
      have hb'deg_pos : 1 ≤ b'.natDegree := by
        by_contra! h0
        have eq0 : b'.natDegree = 0 := by omega
        exact hnb' (monic_eq_one_of_natDegree_eq_zero hb'm eq0 ▸ isUnit_one)
      have hdeg_sum : f.natDegree = a'.natDegree + b'.natDegree := by
        rw [hab', ha'm.natDegree_mul hb'm]
      have ha'lt : a'.natDegree < d := by omega
      have hb'lt : b'.natDegree < d := by omega
      have hma1 : 1 ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ a' :=
        one_le_mahlerMeasureZ_of_ne_zero ha'm.ne_zero
      have hmb1 : 1 ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ b' :=
        one_le_mahlerMeasureZ_of_ne_zero hb'm.ne_zero
      have hm_prod : LehmerMahlerMeasureProblem.mahlerMeasureZ f =
          LehmerMahlerMeasureProblem.mahlerMeasureZ a' *
            LehmerMahlerMeasureProblem.mahlerMeasureZ b' := by
        rw [hab', mahlerMeasureZ_mul]
      have hgt : 1 < LehmerMahlerMeasureProblem.mahlerMeasureZ a' ∨
          1 < LehmerMahlerMeasureProblem.mahlerMeasureZ b' := by
        by_contra! hle
        have hle1 : LehmerMahlerMeasureProblem.mahlerMeasureZ a' *
            LehmerMahlerMeasureProblem.mahlerMeasureZ b' ≤ 1 :=
          mul_le_one₀ hle.1 (by linarith) hle.2
        linarith
      rcases hgt with hma_gt | hmb_gt
      · rcases ih a'.natDegree ha'lt a' rfl ha'm hma_gt with h2 | ⟨p, hp1, hp2, hp3, hp4, hp5⟩
        · left
          nlinarith
        · exact Or.inr ⟨p, hp1, hp2, hp3, hp4,
            by rw [hm_prod]; exact hp5.trans (le_mul_of_one_le_right (by linarith) hmb1)⟩
      · rcases ih b'.natDegree hb'lt b' rfl hb'm hmb_gt with h2 | ⟨p, hp1, hp2, hp3, hp4, hp5⟩
        · left
          nlinarith
        · exact Or.inr ⟨p, hp1, hp2, hp3, hp4,
            by rw [hm_prod]; exact hp5.trans (le_mul_of_one_le_left (by linarith) hma1)⟩


lemma thirteen_tenths_le_cubic :
    (13 / 10 : ℝ) ≤ LehmerMahlerMeasureProblem.mahlerMeasureZ (X ^ 3 - X - 1) := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 - x - 1) (Set.Icc (13 / 10) 2) := by fun_prop
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ := intermediate_value_Icc (by norm_num : (13 / 10 : ℝ) ≤ 2) hcont
    (show (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - x - 1) (13 / 10))
        ((fun x : ℝ => x ^ 3 - x - 1) 2) by norm_num)
  have hρ_lo : (13 / 10 : ℝ) ≤ ρ := hρ_mem.1
  let pC : ℂ[X] := (X ^ 3 - X - 1 : ℤ[X]).map (Int.castRingHom ℂ)
  have hpC_eq : pC = X ^ 3 - X - 1 := by simp [pC]
  have hpC_root : pC.IsRoot (ρ : ℂ) := by
    rw [IsRoot.def, hpC_eq]
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    exact_mod_cast hρ_eq
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hpC_root
  have hpC_monic : pC.Monic := by
    rw [hpC_eq]
    monicity!
  have hq_monic : q.Monic := (monic_X_sub_C (ρ : ℂ)).of_mul_monic_left (hq ▸ hpC_monic)
  have hq_ge1 : 1 ≤ q.mahlerMeasure :=
    Polynomial.one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
      (by rw [hq_monic.leadingCoeff, norm_one])
  rw [bridge]
  change (13 / 10 : ℝ) ≤ pC.mahlerMeasure
  rw [hq, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith), max_eq_right (by linarith)]
  nlinarith

private lemma mahlerMeasure_quad_unit {w : ℝ} (hw : |w| ≤ 2) :
    (X ^ 2 - C (w : ℂ) * X + 1 : ℂ[X]).mahlerMeasure = 1 := by
  let s : ℝ := Real.sqrt (4 - w ^ 2)
  have hs_nonneg : 0 ≤ 4 - w ^ 2 := by nlinarith [abs_le.mp hw]
  have hs_sq : s ^ 2 = 4 - w ^ 2 := Real.sq_sqrt hs_nonneg
  let α : ℂ := ((w / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I
  let β : ℂ := ((w / 2 : ℝ) : ℂ) - ((s / 2 : ℝ) : ℂ) * Complex.I
  have hsum : α + β = (w : ℂ) := by
    simp only [α, β]
    push_cast
    ring
  have hprod : α * β = 1 := by
    have h1 : α * β = (((w / 2) ^ 2 + (s / 2) ^ 2 : ℝ) : ℂ) := by
      simp only [α, β]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [h1]
    exact_mod_cast (show (w / 2) ^ 2 + (s / 2) ^ 2 = 1 by linarith [hs_sq])
  have hfac : (X ^ 2 - C (w : ℂ) * X + 1 : ℂ[X]) = (X - C α) * (X - C β) := by
    calc (X ^ 2 - C (w : ℂ) * X + 1 : ℂ[X])
        = X ^ 2 - C (α + β) * X + C (α * β) := by rw [hsum, hprod, map_one]
      _ = (X - C α) * (X - C β) := by simp only [map_add, map_mul]; ring
  have hnorm_α : ‖α‖ = 1 := by
    have hnsq : Complex.normSq α = 1 := by
      have hid : α = ⟨w / 2, s / 2⟩ := by
        apply Complex.ext <;> simp [α]
      rw [hid, Complex.normSq_mk]
      linarith [hs_sq]
    rw [Complex.norm_def, hnsq, Real.sqrt_one]
  have hnorm_β : ‖β‖ = 1 := by
    have hnsq : Complex.normSq β = 1 := by
      have hid : β = ⟨w / 2, -(s / 2)⟩ := by
        apply Complex.ext <;> simp [β]
      rw [hid, Complex.normSq_mk]
      linarith [hs_sq]
    rw [Complex.norm_def, hnsq, Real.sqrt_one]
  rw [hfac, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
    Polynomial.mahlerMeasure_X_sub_C, hnorm_α, hnorm_β]
  norm_num

private lemma mahlerMeasure_quad_real {w : ℝ} (hw2 : 2 < w) (hw_ub : w ≤ 61 / 30) :
    (X ^ 2 - C (w : ℂ) * X + 1 : ℂ[X]).mahlerMeasure ≤ 6 / 5 := by
  let s : ℝ := Real.sqrt (w ^ 2 - 4)
  have hs_pos : 0 ≤ w ^ 2 - 4 := by nlinarith
  have hs_sq : s ^ 2 = w ^ 2 - 4 := Real.sq_sqrt hs_pos
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_ub : s ≤ 11 / 30 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    nlinarith
  let r₁ : ℝ := (w + s) / 2
  let r₂ : ℝ := (w - s) / 2
  have hr₁_gt1 : 1 < r₁ := by dsimp only [r₁]; linarith
  have hr₁_ub : r₁ ≤ 6 / 5 := by dsimp only [r₁]; linarith
  have hr_prod : r₁ * r₂ = 1 := by
    dsimp only [r₁, r₂]
    linarith [hs_sq]
  have hr₂_pos : 0 < r₂ := by nlinarith
  have hr₂_le1 : r₂ ≤ 1 := by nlinarith
  have hfac : (X ^ 2 - C (w : ℂ) * X + 1 : ℂ[X]) = (X - C (r₁ : ℂ)) * (X - C (r₂ : ℂ)) := by
    have hsum : (r₁ : ℂ) + (r₂ : ℂ) = (w : ℂ) := by
      exact_mod_cast (show r₁ + r₂ = w by dsimp [r₁, r₂]; ring)
    have hmul : (r₁ : ℂ) * (r₂ : ℂ) = 1 := by exact_mod_cast hr_prod
    calc (X ^ 2 - C (w : ℂ) * X + 1 : ℂ[X])
        = X ^ 2 - C ((r₁ : ℂ) + (r₂ : ℂ)) * X + C ((r₁ : ℂ) * (r₂ : ℂ)) := by
          rw [hsum, hmul, map_one]
      _ = (X - C (r₁ : ℂ)) * (X - C (r₂ : ℂ)) := by simp only [map_add, map_mul]; ring
  rw [hfac, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_X_sub_C,
    Polynomial.mahlerMeasure_X_sub_C, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by linarith), abs_of_pos hr₂_pos,
    max_eq_right hr₁_gt1.le, max_eq_left hr₂_le1, mul_one]
  exact hr₁_ub


theorem main : H1 → H2 → type_of% @LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem := by
  intro h1 h2
  obtain ⟨c, hc1, hc⟩ := h2
  have hcub_lb := thirteen_tenths_le_cubic
  have hμ1 : (1 : ℝ) < min c (13 / 10) := lt_min hc1 (by norm_num)
  unfold LehmerMahlerMeasureProblem.lehmerConstant
  refine lt_of_lt_of_le hμ1 (le_csInf ?_ ?_)
  · refine ⟨2, C (2 : ℤ), ?_, ?_⟩
    · rw [bridge, Polynomial.map_C, Polynomial.mahlerMeasure_const]
      simp
    · rw [bridge, Polynomial.map_C, Polynomial.mahlerMeasure_const]
      simp
  · rintro m ⟨f, hf_gt, rfl⟩
    have hf_ne : f ≠ 0 := by
      intro h0
      rw [h0, bridge, Polynomial.map_zero, Polynomial.mahlerMeasure_zero] at hf_gt
      linarith
    by_cases hlc2 : 2 ≤ |f.leadingCoeff|
    · exact (min_le_right _ _).trans ((by norm_num : (13 / 10 : ℝ) ≤ 2).trans
        (two_le_mahlerMeasureZ_of_two_le_abs_leadingCoeff hlc2))
    have hlc_abs1 : |f.leadingCoeff| = 1 := by
      have hge1 : 1 ≤ |f.leadingCoeff| := Int.one_le_abs (leadingCoeff_ne_zero.mpr hf_ne)
      omega
    obtain ⟨g, hgm, hmg_eq⟩ :
        ∃ g : ℤ[X], g.Monic ∧
          LehmerMahlerMeasureProblem.mahlerMeasureZ g =
            LehmerMahlerMeasureProblem.mahlerMeasureZ f := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hlc_abs1 with h1' | hm1'
      · exact ⟨f, h1', rfl⟩
      · refine ⟨-f, ?_, mahlerMeasureZ_neg f⟩
        rw [Monic, leadingCoeff_neg, hm1', neg_neg]
    rw [← hmg_eq] at hf_gt ⊢
    rcases monic_irreducible_factor_of_gt_one hgm hf_gt with h2_le | ⟨p, hpm, hpi, hpd, hpgt, hple⟩
    · exact (min_le_right _ _).trans (by linarith)
    by_cases hrev : p.reverse = p
    · exact (min_le_left _ _).trans ((hc p hpm hpi hpd hpgt hrev).trans hple)
    · exact (min_le_right _ _).trans (hcub_lb.trans ((h1 p hpm hpi hpd hpgt hrev).trans hple))

end Proof

end OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1
