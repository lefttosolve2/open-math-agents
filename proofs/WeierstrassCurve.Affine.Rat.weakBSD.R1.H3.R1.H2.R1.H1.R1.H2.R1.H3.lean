import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Additive-from-multiplicative transfer (`H3`) for normalized multiplicative coefficient sequences
with degree-two local recurrences at every prime.
-/

namespace OMA.LFunctionAdditive

open Complex Filter LSeries Finset

/-- Degree-two local recurrence implies the addition identity
`a(p^(r + e)) = a(p^r) * a(p^e) - c * a(p^(r - 1)) * a(p^(e - 1))` for `r ≥ 1, e ≥ 1`. -/
lemma prime_pow_add_recurrence {a : ℕ → ℤ} {p : ℕ} {c : ℤ}
    (h1 : a 1 = 1)
    (hrec : ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - c * a (p ^ k)) :
    ∀ r e : ℕ, 1 ≤ r → 1 ≤ e →
      a (p ^ (r + e)) = a (p ^ r) * a (p ^ e) - c * a (p ^ (r - 1)) * a (p ^ (e - 1)) := by
  intro r e hr he
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction e using Nat.strong_induction_on with
  | h e ih =>
    match e with
    | 0 => omega
    | 1 =>
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_one, pow_zero, h1, mul_one]
      have h := hrec r'
      rw [show r' + 1 + 1 = r' + 2 by omega, h]
      ring
    | 2 =>
      simp only [Nat.add_sub_cancel, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
      have h_top := hrec (r' + 1)
      have h_mid := hrec r'
      have h_two := hrec 0
      simp only [zero_add, pow_zero, pow_one, h1, mul_one] at h_two
      rw [show r' + 1 + 2 = r' + 1 + 2 by rfl, h_top,
        show r' + 1 + 1 = r' + 2 by omega, h_mid, h_two]
      ring
    | e' + 3 =>
      have h_top := hrec (r' + e' + 2)
      have h_e := hrec (e' + 1)
      have h_e2 := hrec e'
      have ih1 := ih (e' + 2) (by omega) (by omega)
      have ih2 := ih (e' + 1) (by omega) (by omega)
      rw [show e' + 2 - 1 = e' + 1 by omega] at ih1
      rw [show e' + 1 - 1 = e' by omega] at ih2
      rw [show e' + 3 - 1 = e' + 2 by omega]
      simp only [Nat.add_sub_cancel] at ih1 ih2 ⊢
      rw [show r' + 1 + (e' + 3) = r' + e' + 2 + 2 by omega, h_top,
        show r' + e' + 2 + 1 = r' + 1 + (e' + 2) by omega,
        show r' + e' + 2 = r' + 1 + (e' + 1) by omega, ih1, ih2,
        show e' + 3 = e' + 1 + 2 by omega, h_e, h_e2]
      ring

/-- Every value of a Dirichlet character `χ : DirichletCharacter ℂ q` has norm at most `1`. -/
lemma norm_dirichletCharacter_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖(χ n : ℂ)‖ ≤ 1 := by
  by_cases h0 : χ (n : ZMod q) = 0
  · simp [h0]
  · have hunit : IsUnit (n : ZMod q) := by
      by_contra hnu
      exact h0 (MulChar.map_nonunit χ hnu)
    obtain ⟨u, hu⟩ := hunit
    have hpow : (χ (n : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm_pow : ‖χ (n : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
    rcases lt_trichotomy ‖χ (n : ZMod q)‖ 1 with hlt | heq | hgt
    · exact hlt.le
    · exact heq.le
    · exfalso
      have : 1 < ‖χ (n : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ := one_lt_pow₀ hgt hpos.ne'
      linarith

/-- For `k ≥ 1`, `s ↦ (k : ℂ) ^ (-s)` is entire and bounded by `1` on `0 ≤ Re s`. -/
lemma differentiable_nat_cpow_neg (k : ℕ) (hk : k ≠ 0) :
    Differentiable ℂ (fun s : ℂ => (k : ℂ) ^ (-s)) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  intro s
  have h1 : DifferentiableAt ℂ (fun z : ℂ => -z) s := differentiableAt_id.neg
  exact (DifferentiableAt.const_cpow h1 (Or.inl hk0))

lemma norm_nat_cpow_neg_le_one (k : ℕ) (hk : 1 ≤ k) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(k : ℂ) ^ (-s)‖ ≤ 1 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hkpos, Complex.neg_re]
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)

/-- Shift of an `LSeries` by `p`: `LSeries (fun m => if p ∣ m then f (m / p) else 0) s = p^(-s) * LSeries f s`. -/
lemma LSeries_mul_shift {p : ℕ} (hp : 0 < p) {f : ℕ → ℂ} {s : ℂ} (hf : LSeriesSummable f s) :
    LSeriesSummable (fun m => if p ∣ m then f (m / p) else 0) s ∧
    LSeries (fun m => if p ∣ m then f (m / p) else 0) s = (p : ℂ) ^ (-s) * LSeries f s := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hterm : ∀ n : ℕ, LSeries.term (fun m => if p ∣ m then f (m / p) else 0) s (p * n) =
      (p : ℂ) ^ (-s) * LSeries.term f s n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hpn : p * n ≠ 0 := mul_ne_zero hp.ne' hn
      simp only [LSeries.term, hpn, hn, ↓reduceIte, dvd_mul_right, Nat.mul_div_cancel_left n hp]
      rw [Nat.cast_mul, ← Complex.ofReal_natCast p, ← Complex.ofReal_natCast n,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg n),
        Complex.cpow_neg]
      ring
  have hzero : ∀ m : ℕ, m ∉ Set.range (fun n : ℕ => p * n) →
      LSeries.term (fun m => if p ∣ m then f (m / p) else 0) s m = 0 := by
    intro m hm
    have hndvd : ¬ p ∣ m := fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩
    simp [LSeries.term, hndvd]
  have hinj : Function.Injective (fun n : ℕ => p * n) := mul_right_injective₀ hp.ne'
  have hsum_img : Summable (fun n : ℕ => LSeries.term (fun m => if p ∣ m then f (m / p) else 0) s (p * n)) := by
    simp_rw [hterm]
    exact hf.mul_left ((p : ℂ) ^ (-s))
  have hsum : LSeriesSummable (fun m => if p ∣ m then f (m / p) else 0) s := by
    rw [LSeriesSummable]
    exact (Function.Injective.summable_iff hinj hzero).mp hsum_img
  refine ⟨hsum, ?_⟩
  rw [LSeries, LSeries, ← tsum_mul_left]
  exact (hinj.tsum_eq (Function.support_subset_iff'.mpr hzero)).symm.trans (tsum_congr hterm)

/-- Single-prime step: for `p.Prime`, `r ≥ 1`, `g₀` with `p ∤ g₀`, and any `χ : DirichletCharacter ℂ q`,
`LSeries (fun m => a (p^r * g₀ * m) * χ m) s = (a (p^r) - c * a (p^(r-1)) * χ p * p^(-s)) * LSeries (fun m => a (g₀ * m) * χ m) s`. -/
lemma LSeries_prime_pow_mul {a : ℕ → ℤ} (h1 : a 1 = 1)
    (hmul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    {p : ℕ} (hp : p.Prime) {c : ℤ}
    (hrec : ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - c * a (p ^ k))
    {r g₀ : ℕ} (hr : 1 ≤ r) (hg0 : ¬ p ∣ g₀)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hsum : LSeriesSummable (fun m => (a (g₀ * m) : ℂ) * (χ m : ℂ)) s) :
    LSeriesSummable (fun m => (a (p ^ r * g₀ * m) : ℂ) * (χ m : ℂ)) s ∧
    LSeries (fun m => (a (p ^ r * g₀ * m) : ℂ) * (χ m : ℂ)) s =
      ((a (p ^ r) : ℂ) - (c : ℂ) * (a (p ^ (r - 1)) : ℂ) * (χ p : ℂ) * (p : ℂ) ^ (-s)) *
        LSeries (fun m => (a (g₀ * m) : ℂ) * (χ m : ℂ)) s := by
  have hpoint : ∀ m : ℕ, m ≠ 0 →
      (a (p ^ r * g₀ * m) : ℂ) * (χ m : ℂ) =
        (a (p ^ r) : ℂ) * ((a (g₀ * m) : ℂ) * (χ m : ℂ)) -
          (c : ℂ) * (a (p ^ (r - 1)) : ℂ) * (χ p : ℂ) *
            (if p ∣ m then (a (g₀ * (m / p)) : ℂ) * (χ (m / p) : ℂ) else 0) := by
    intro m hm
    by_cases hpm : p ∣ m
    · rw [if_pos hpm]
      let e := m.factorization p
      let m₀ := m / p ^ e
      have he1 : 1 ≤ e := by
        have := (hp.dvd_iff_one_le_factorization hm).mp hpm
        exact this
      have hm_eq : m = p ^ e * m₀ := (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
      have hm0_ndvd : ¬ p ∣ m₀ := Nat.not_dvd_ordCompl hp hm
      have hcop_r : (p ^ (r + e)).Coprime (g₀ * m₀) :=
        (hp.coprime_iff_not_dvd.mpr (mt hp.dvd_mul.mp (not_or.mpr ⟨hg0, hm0_ndvd⟩))).pow_left _
      have hcop_e : (p ^ e).Coprime (g₀ * m₀) :=
        (hp.coprime_iff_not_dvd.mpr (mt hp.dvd_mul.mp (not_or.mpr ⟨hg0, hm0_ndvd⟩))).pow_left _
      have hcop_e1 : (p ^ (e - 1)).Coprime (g₀ * m₀) :=
        (hp.coprime_iff_not_dvd.mpr (mt hp.dvd_mul.mp (not_or.mpr ⟨hg0, hm0_ndvd⟩))).pow_left _
      have h1_eq : p ^ r * g₀ * m = p ^ (r + e) * (g₀ * m₀) := by
        rw [hm_eq, pow_add]; ring
      have h2_eq : g₀ * m = p ^ e * (g₀ * m₀) := by
        rw [hm_eq]; ring
      have h3_eq : g₀ * (m / p) = p ^ (e - 1) * (g₀ * m₀) := by
        have hmp : m / p = p ^ (e - 1) * m₀ := by
          have : m = p * (p ^ (e - 1) * m₀) := by
            rw [hm_eq, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel he1]
          rw [this, Nat.mul_div_cancel_left _ hp.pos]
        rw [hmp]; ring
      have hchi : (χ p : ℂ) * (χ (m / p) : ℂ) = (χ m : ℂ) := by
        have h := Nat.mul_div_cancel' hpm
        conv_rhs => rw [← h]
        rw [Nat.cast_mul, map_mul]
      rw [h1_eq, h2_eq, h3_eq, hmul _ _ hcop_r, hmul _ _ hcop_e, hmul _ _ hcop_e1,
        prime_pow_add_recurrence h1 hrec r e hr he1]
      push_cast
      linear_combination ((c : ℂ) * (a (p ^ (r - 1)) : ℂ) * (a (p ^ (e - 1)) : ℂ) *
        (a (g₀ * m₀) : ℂ)) * hchi
    · rw [if_neg hpm, mul_zero, sub_zero]
      have hcop : (p ^ r).Coprime (g₀ * m) :=
        (hp.coprime_iff_not_dvd.mpr (mt hp.dvd_mul.mp (not_or.mpr ⟨hg0, hpm⟩))).pow_left _
      rw [mul_assoc, hmul _ _ hcop]
      push_cast
      ring
  have hsh := LSeries_mul_shift hp.pos hsum
  have hA := hsum.smul (a (p ^ r) : ℂ)
  have hB := hsh.1.smul ((c : ℂ) * (a (p ^ (r - 1)) : ℂ) * (χ p : ℂ))
  have hsub_eq : (fun m => (a (p ^ r) : ℂ) * ((a (g₀ * m) : ℂ) * (χ m : ℂ)) -
      (c : ℂ) * (a (p ^ (r - 1)) : ℂ) * (χ p : ℂ) *
        (if p ∣ m then (a (g₀ * (m / p)) : ℂ) * (χ (m / p) : ℂ) else 0)) =
      ((a (p ^ r) : ℂ) • fun m => (a (g₀ * m) : ℂ) * (χ m : ℂ)) -
      (((c : ℂ) * (a (p ^ (r - 1)) : ℂ) * (χ p : ℂ)) •
        fun m => if p ∣ m then (a (g₀ * (m / p)) : ℂ) * (χ (m / p) : ℂ) else 0) := rfl
  have hsum_rhs : LSeriesSummable
      (fun m => (a (p ^ r) : ℂ) * ((a (g₀ * m) : ℂ) * (χ m : ℂ)) -
        (c : ℂ) * (a (p ^ (r - 1)) : ℂ) * (χ p : ℂ) *
          (if p ∣ m then (a (g₀ * (m / p)) : ℂ) * (χ (m / p) : ℂ) else 0)) s := by
    rw [hsub_eq]
    exact hA.sub hB
  have hsum_lhs : LSeriesSummable (fun m => (a (p ^ r * g₀ * m) : ℂ) * (χ m : ℂ)) s :=
    (LSeriesSummable_congr s fun {m} hm => hpoint m hm).mpr hsum_rhs
  refine ⟨hsum_lhs, ?_⟩
  rw [LSeries_congr (fun {m} hm => hpoint m hm) s, hsub_eq, LSeries_sub hA hB,
    LSeries_smul, LSeries_smul, hsh.2]
  ring

/-- Induction over `g ≥ 1`: there exists an entire, strip-bounded factor `P(s)` such that
`LSeries (fun m => a (g * m) * χ m) s = P s * LSeries (fun m => a m * χ m) s`. -/
lemma exists_factor_mul_LSeries {a : ℕ → ℤ} (h1 : a 1 = 1)
    (hmul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hrec : ∀ p : ℕ, p.Prime → ∃ c : ℤ, (c = (p : ℤ) ∨ c = 0) ∧
      ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - c * a (p ^ k))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∀ g : ℕ, 0 < g →
      ∃ P : ℂ → ℂ, Differentiable ℂ P ∧
        (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖P s‖ ≤ M) ∧
        ∀ s : ℂ, LSeriesSummable (fun m => (a m : ℂ) * (χ m : ℂ)) s →
          LSeriesSummable (fun m => (a (g * m) : ℂ) * (χ m : ℂ)) s ∧
          LSeries (fun m => (a (g * m) : ℂ) * (χ m : ℂ)) s =
            P s * LSeries (fun m => (a m : ℂ) * (χ m : ℂ)) s := by
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    intro hg
    by_cases hg1 : g = 1
    · subst hg1
      refine ⟨fun _ => 1, differentiable_const 1, ⟨1, fun _ _ => by simp⟩, fun s hs => ?_⟩
      simpa using hs
    · let p := g.minFac
      have hp : p.Prime := Nat.minFac_prime hg1
      have hpg : p ∣ g := Nat.minFac_dvd g
      let r := g.factorization p
      let g₀ := g / p ^ r
      have hr : 1 ≤ r := (hp.dvd_iff_one_le_factorization hg.ne').mp hpg
      have hg_eq : g = p ^ r * g₀ := (Nat.mul_div_cancel' (Nat.ordProj_dvd g p)).symm
      have hg0_pos : 0 < g₀ := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hg_eq; omega
      have hg0_lt : g₀ < g := by
        have hpr : 1 < p ^ r := one_lt_pow₀ hp.one_lt (by omega)
        calc g₀ = 1 * g₀ := (one_mul g₀).symm
          _ < p ^ r * g₀ := Nat.mul_lt_mul_of_pos_right hpr hg0_pos
          _ = g := hg_eq.symm
      have hg0_ndvd : ¬ p ∣ g₀ := Nat.not_dvd_ordCompl hp hg.ne'
      obtain ⟨P₀, hP₀_diff, ⟨M₀, hM₀⟩, hP₀_eq⟩ := ih g₀ hg0_lt hg0_pos
      obtain ⟨c, _, hc_rec⟩ := hrec p hp
      let F : ℂ → ℂ := fun s =>
        (a (p ^ r) : ℂ) - (c : ℂ) * (a (p ^ (r - 1)) : ℂ) * (χ p : ℂ) * (p : ℂ) ^ (-s)
      have hF_diff : Differentiable ℂ F :=
        (differentiable_const _).sub
          ((differentiable_const _).mul (differentiable_nat_cpow_neg p hp.ne_zero))
      have hF_bdd : ∃ MF : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖F s‖ ≤ MF := by
        refine ⟨‖(a (p ^ r) : ℂ)‖ + ‖(c : ℂ) * (a (p ^ (r - 1)) : ℂ) * (χ p : ℂ)‖, fun s hs => ?_⟩
        calc ‖F s‖
            ≤ ‖(a (p ^ r) : ℂ)‖ + ‖(c : ℂ) * (a (p ^ (r - 1)) : ℂ) * (χ p : ℂ) * (p : ℂ) ^ (-s)‖ :=
              norm_sub_le _ _
          _ = ‖(a (p ^ r) : ℂ)‖ + ‖(c : ℂ) * (a (p ^ (r - 1)) : ℂ) * (χ p : ℂ)‖ * ‖(p : ℂ) ^ (-s)‖ := by
              rw [norm_mul]
          _ ≤ ‖(a (p ^ r) : ℂ)‖ + ‖(c : ℂ) * (a (p ^ (r - 1)) : ℂ) * (χ p : ℂ)‖ * 1 := by
              gcongr
              exact norm_nat_cpow_neg_le_one p hp.one_lt.le hs.1
          _ = _ := by ring
      obtain ⟨MF, hMF⟩ := hF_bdd
      refine ⟨fun s => F s * P₀ s, hF_diff.mul hP₀_diff,
        ⟨max MF 0 * max M₀ 0, fun s hs => ?_⟩, fun s hs => ?_⟩
      · rw [norm_mul]
        exact mul_le_mul ((hMF s hs).trans (le_max_left _ _))
          ((hM₀ s hs).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
      · obtain ⟨hsum0, heq0⟩ := hP₀_eq s hs
        have hstep := LSeries_prime_pow_mul h1 hmul hp hc_rec hr hg0_ndvd χ hsum0
        rw [hg_eq]
        refine ⟨hstep.1, ?_⟩
        rw [hstep.2, heq0]
        ring

/-- If `a` has an entire continuation for its untwisted completed L-series and `a 1 = 1`,
then either `a` is `LSeriesSummable` on all of `3/2 < Re s`, or `a` is NEVER `LSeriesSummable`
on `3/2 < Re s`. -/
lemma summable_dichotomy {a : ℕ → ℤ} (h1 : a 1 = 1)
    {L : ℂ → ℂ} (hL_diff : Differentiable ℂ L)
    (hL_eq : ∀ s : ℂ, 3 / 2 < s.re →
      L s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
        LSeries (fun n : ℕ => (a n : ℂ)) s) :
    (∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ => (a n : ℂ)) s) ∨
    (∀ s : ℂ, 3 / 2 < s.re → ¬ LSeriesSummable (fun n : ℕ => (a n : ℂ)) s) := by
  by_cases h_all : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ => (a n : ℂ)) s
  · exact Or.inl h_all
  · right
    push_neg at h_all
    obtain ⟨s₀, hs₀_re, hs₀_not⟩ := h_all
    intro s₁ hs₁_re hs₁_sum
    -- On the open strip `3/2 < Re s < s₀.re`, `LSeries a s = 0`, hence `L s = 0`.
    let mid : ℂ := (((3 / 2 : ℝ) + s₀.re) / 2 : ℝ)
    have hmid_lo : (3 / 2 : ℝ) < mid.re := by simp [mid]; linarith
    have hmid_hi : mid.re < s₀.re := by simp [mid]; linarith
    have hL_ev : L =ᶠ[nhds mid] 0 := by
      have hopen : IsOpen {z : ℂ | (3 / 2 : ℝ) < z.re ∧ z.re < s₀.re} :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)
      refine Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨hmid_lo, hmid_hi⟩) fun z hz => ?_
      have hz_not : ¬ LSeriesSummable (fun n : ℕ => (a n : ℂ)) z :=
        fun h => hs₀_not (h.of_re_le_re hz.2.le)
      have hz0 : LSeries (fun n : ℕ => (a n : ℂ)) z = 0 :=
        tsum_eq_zero_of_not_summable hz_not
      simp [hL_eq z hz.1, hz0]
    have hL_zero : ∀ z : ℂ, L z = 0 := fun z =>
      ((hL_diff.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ mid) hL_ev) (Set.mem_univ z)
    -- Therefore `LSeries a x = 0` for all real `x > 3/2`.
    have hLS_zero : ∀ x : ℝ, (3 / 2 : ℝ) < x → LSeries (fun n : ℕ => (a n : ℂ)) x = 0 := by
      intro x hx
      have h := hL_eq x (by simpa using hx)
      rw [hL_zero x] at h
      have hpi : ((2 * Real.pi : ℝ) : ℂ) ^ (-(x : ℂ)) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero]
        · exact Complex.exp_ne_zero _
        · exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
      have hgam : Complex.Gamma (x : ℂ) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by simpa using (by linarith : (0 : ℝ) < x))
      have hmul0 : ((2 * Real.pi : ℝ) : ℂ) ^ (-(x : ℂ)) * Complex.Gamma (x : ℂ) ≠ 0 :=
        mul_ne_zero hpi hgam
      exact (mul_eq_zero.mp h.symm).resolve_left hmul0
    -- Yet `LSeries a x → a 1 = 1` as `x → ∞` since `abscissaOfAbsConv < ⊤`.
    let f₀ : ℕ → ℂ := fun n => if n = 0 then 0 else (a n : ℂ)
    have hf₀_sum : LSeriesSummable f₀ s₁ :=
      (LSeriesSummable_congr s₁ fun {n} hn => by simp [f₀, hn]).mpr hs₁_sum
    have habsc : LSeries.abscissaOfAbsConv f₀ < ⊤ :=
      lt_of_le_of_lt hf₀_sum.abscissaOfAbsConv_le (EReal.coe_lt_top _)
    have htend : Tendsto (fun x : ℝ => LSeries (fun n : ℕ => (a n : ℂ)) x) atTop (nhds (1 : ℂ)) := by
      have h := LSeries.tendsto_cpow_mul_atTop (f := f₀) (n := 0)
        (by intro m hm; simp [f₀, Nat.le_zero.mp hm]) habsc
      have hcongr : ∀ x : ℝ, LSeries f₀ x = LSeries (fun n : ℕ => (a n : ℂ)) x := fun x =>
        LSeries_congr (fun {n} hn => by simp [f₀, hn]) x
      simpa [f₀, h1, hcongr] using h
    have htend0 : Tendsto (fun x : ℝ => LSeries (fun n : ℕ => (a n : ℂ)) x) atTop (nhds (0 : ℂ)) :=
      tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Filter.Ioi_mem_atTop (3 / 2 : ℝ))
        fun x hx => (hLS_zero x hx).symm)
    exact one_ne_zero (tendsto_nhds_unique htend htend0)

/-- Complex exponential `e(x)` depends only on `m mod d'` when `x = m * u / d'`. -/
lemma exp_two_pi_I_mul_zmod (d' : ℕ) [NeZero d'] (u : ℤ) (m₁ m₂ : ℕ)
    (h : (m₁ : ZMod d') = (m₂ : ZMod d')) :
    Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * ((u : ℂ) / (d' : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (m₂ : ℂ) * ((u : ℂ) / (d' : ℂ))) := by
  have hd0 : (d' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d')
  have hdvd : (d' : ℤ) ∣ ((m₁ : ℤ) - (m₂ : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr h
  obtain ⟨k, hk⟩ := hdvd
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k * u, ?_⟩
  have hkC : (m₁ : ℂ) - (m₂ : ℂ) = (d' : ℂ) * (k : ℂ) := by exact_mod_cast hk
  have hdiff : 2 * Real.pi * Complex.I * (m₁ : ℂ) * ((u : ℂ) / (d' : ℂ)) -
      2 * Real.pi * Complex.I * (m₂ : ℂ) * ((u : ℂ) / (d' : ℂ)) =
      ((k * u : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    calc 2 * Real.pi * Complex.I * (m₁ : ℂ) * ((u : ℂ) / (d' : ℂ)) -
          2 * Real.pi * Complex.I * (m₂ : ℂ) * ((u : ℂ) / (d' : ℂ))
        = 2 * Real.pi * Complex.I * ((m₁ : ℂ) - (m₂ : ℂ)) * ((u : ℂ) / (d' : ℂ)) := by ring
      _ = 2 * Real.pi * Complex.I * ((d' : ℂ) * (k : ℂ)) * ((u : ℂ) / (d' : ℂ)) := by rw [hkC]
      _ = (k : ℂ) * (u : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hd0]
  linear_combination hdiff

/-- Orthogonality expansion of the unit-stratum additive character mod `d'`. -/
lemma unit_stratum_exp_eq_sum_dirichlet (d' : ℕ) [NeZero d'] (u : ℤ) (m : ℕ) :
    (if m.Coprime d' then
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((u : ℂ) / (d' : ℂ)))
      else 0) =
      ∑ χ : DirichletCharacter ℂ d',
        (((d'.totient : ℂ)⁻¹ *
          ∑ a : (ZMod d')ˣ,
            Complex.exp (2 * Real.pi * Complex.I * ((a.val.val : ℕ) : ℂ) * ((u : ℂ) / (d' : ℂ))) *
              χ (a.val)⁻¹) * (χ m : ℂ)) := by
  have htot0 : (d'.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d'))).ne'
  calc (if m.Coprime d' then
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((u : ℂ) / (d' : ℂ)))
        else 0)
      = (d'.totient : ℂ)⁻¹ *
          ∑ a : (ZMod d')ˣ,
            Complex.exp (2 * Real.pi * Complex.I * ((a.val.val : ℕ) : ℂ) * ((u : ℂ) / (d' : ℂ))) *
              (if (a.val : ZMod d') = (m : ZMod d') then (d'.totient : ℂ) else 0) := by
        by_cases hcop : m.Coprime d'
        · rw [if_pos hcop]
          have hunit : IsUnit (m : ZMod d') := (ZMod.isUnit_iff_coprime m d').mpr hcop
          obtain ⟨um, hum⟩ := hunit
          rw [Finset.sum_eq_single um]
          · rw [if_pos hum]
            have hval : ((um.val.val : ℕ) : ZMod d') = (m : ZMod d') := by
              rw [ZMod.natCast_zmod_val, hum]
            rw [exp_two_pi_I_mul_zmod d' u um.val.val m hval]
            field_simp [htot0]
          · intro a _ ha
            rw [if_neg (fun heq => ha (Units.ext (heq.trans hum.symm))), mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ um) hmem
        · rw [if_neg hcop]
          have hnu : ¬ IsUnit (m : ZMod d') := mt (ZMod.isUnit_iff_coprime m d').mp hcop
          have hzero : ∀ a : (ZMod d')ˣ, (a.val : ZMod d') ≠ (m : ZMod d') := fun a heq =>
            hnu (heq ▸ a.isUnit)
          simp [hzero]
    _ = (d'.totient : ℂ)⁻¹ *
          ∑ a : (ZMod d')ˣ,
            Complex.exp (2 * Real.pi * Complex.I * ((a.val.val : ℕ) : ℂ) * ((u : ℂ) / (d' : ℂ))) *
              ∑ χ : DirichletCharacter ℂ d', χ (a.val)⁻¹ * (χ m : ℂ) := by
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) a.isUnit (m : ZMod d')]
    _ = (d'.totient : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ d',
            (∑ a : (ZMod d')ˣ,
              Complex.exp (2 * Real.pi * Complex.I * ((a.val.val : ℕ) : ℂ) * ((u : ℂ) / (d' : ℂ))) *
                χ (a.val)⁻¹) * (χ m : ℂ) := by
        congr 1
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        ring

/-- Partition `e(n * r)` across divisors `g ∣ r.den` by `gcd(n, r.den) = g`. -/
lemma exp_rat_eq_sum_divisors (r : ℚ) (n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((r : ℝ) : ℂ)) =
      ∑ g ∈ r.den.divisors,
        if g ∣ n then
          if (n / g).Coprime (r.den / g) then
            Complex.exp (2 * Real.pi * Complex.I * ((n / g : ℕ) : ℂ) * ((r.num : ℂ) / ((r.den / g : ℕ) : ℂ)))
          else 0
        else 0 := by
  let g₀ := Nat.gcd n r.den
  have hg₀_dvd_n : g₀ ∣ n := Nat.gcd_dvd_left n r.den
  have hg₀_dvd_d : g₀ ∣ r.den := Nat.gcd_dvd_right n r.den
  have hg₀_mem : g₀ ∈ r.den.divisors := Nat.mem_divisors.mpr ⟨hg₀_dvd_d, r.den_nz⟩
  have hg₀_pos : 0 < g₀ := Nat.pos_of_dvd_of_pos hg₀_dvd_d r.pos
  have hg₀_cop : (n / g₀).Coprime (r.den / g₀) := Nat.coprime_div_gcd_div_gcd hg₀_pos
  rw [Finset.sum_eq_single g₀]
  · rw [if_pos hg₀_dvd_n, if_pos hg₀_cop]
    congr 1
    have hr : ((r : ℝ) : ℂ) = (r.num : ℂ) / (r.den : ℂ) := by
      have h : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
      rw [h]; push_cast; rfl
    have hn_eq : (n : ℂ) = (g₀ : ℂ) * ((n / g₀ : ℕ) : ℂ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg₀_dvd_n).symm
    have hd_eq : (r.den : ℂ) = (g₀ : ℂ) * ((r.den / g₀ : ℕ) : ℂ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg₀_dvd_d).symm
    have hg₀0 : (g₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg₀_pos.ne'
    have hd'0 : ((r.den / g₀ : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd r.pos hg₀_dvd_d) hg₀_pos).ne'
    rw [hr, hn_eq, hd_eq]
    field_simp [hg₀0, hd'0]
  · intro g hg hne
    split_ifs with hgn hcop
    · exfalso
      have hgd : g ∣ r.den := (Nat.mem_divisors.mp hg).1
      have hgcd_eq : Nat.gcd n r.den = g := by
        have h1 : n = g * (n / g) := (Nat.mul_div_cancel' hgn).symm
        have h2 : r.den = g * (r.den / g) := (Nat.mul_div_cancel' hgd).symm
        rw [h1, h2, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
      exact hne hgcd_eq.symm
    · rfl
    · rfl
  · intro hmem; exact absurd hg₀_mem hmem

theorem target : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro a h1 hmul hrec hmult r hr0 hr1
  -- Extract untwisted L-series continuation via the trivial character mod 1
  obtain ⟨L1, hL1_diff, _, hL1_eq⟩ := hmult 1 (1 : DirichletCharacter ℂ 1)
  have hL1_eq' : ∀ s : ℂ, 3 / 2 < s.re →
      L1 s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
        LSeries (fun n : ℕ => (a n : ℂ)) s := by
    intro s hs
    have h := hL1_eq s hs
    have hchi1 : ∀ n : ℕ, ((1 : DirichletCharacter ℂ 1) n : ℂ) = 1 := fun n => by
      have hu : IsUnit (n : ZMod 1) := by
        have : (n : ZMod 1) = 1 := Subsingleton.elim _ _
        rw [this]; exact isUnit_one
      exact MulChar.one_apply hu
    simpa [hchi1] using h
  -- Dichotomy on LSeriesSummable of `a` for `3/2 < Re s`
  rcases summable_dichotomy h1 hL1_diff hL1_eq' with hsum_all | hnosum_all
  · -- Case 1: `a` is LSeriesSummable for all `3/2 < Re s`
    let d := r.den
    have hd_pos : 0 < d := r.pos
    -- For each divisor `g ∈ d.divisors`, build the entire strip-bounded stratum continuation `L_g`
    have hstratum : ∀ g ∈ d.divisors,
        ∃ Lg : ℂ → ℂ, Differentiable ℂ Lg ∧
          (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖Lg s‖ ≤ M) ∧
          ∀ s : ℂ, 3 / 2 < s.re →
            LSeriesSummable (fun n : ℕ =>
              if g ∣ n then
                if (n / g).Coprime (d / g) then
                  (a n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n / g : ℕ) : ℂ) * ((r.num : ℂ) / ((d / g : ℕ) : ℂ)))
                else 0
              else 0) s ∧
            Lg s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
              LSeries (fun n : ℕ =>
                if g ∣ n then
                  if (n / g).Coprime (d / g) then
                    (a n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n / g : ℕ) : ℂ) * ((r.num : ℂ) / ((d / g : ℕ) : ℂ)))
                  else 0
                else 0) s := by
      intro g hg
      have hgd : g ∣ d := (Nat.mem_divisors.mp hg).1
      have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgd hd_pos
      let d' := d / g
      have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd hd_pos hgd) hg_pos
      haveI : NeZero d' := ⟨hd'_pos.ne'⟩
      -- For each character `χ : DirichletCharacter ℂ d'`, choose its `L_χ` and factor `P_χ`
      let coeff (χ : DirichletCharacter ℂ d') : ℂ :=
        (d'.totient : ℂ)⁻¹ *
          ∑ b : (ZMod d')ˣ,
            Complex.exp (2 * Real.pi * Complex.I * ((b.val.val : ℕ) : ℂ) * ((r.num : ℂ) / (d' : ℂ))) *
              χ (b.val)⁻¹
      have hterm : ∀ χ : DirichletCharacter ℂ d',
          ∃ Tχ : ℂ → ℂ, Differentiable ℂ Tχ ∧
            (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖Tχ s‖ ≤ M) ∧
            ∀ s : ℂ, 3 / 2 < s.re →
              LSeriesSummable (fun m : ℕ => coeff χ * ((a (g * m) : ℂ) * (χ m : ℂ))) s ∧
              Tχ s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
                ((g : ℂ) ^ (-s) * LSeries (fun m : ℕ => coeff χ * ((a (g * m) : ℂ) * (χ m : ℂ))) s) := by
        intro χ
        obtain ⟨Lχ, hLχ_diff, ⟨ML, hML⟩, hLχ_eq⟩ := hmult d' χ
        obtain ⟨Pχ, hPχ_diff, ⟨MP, hMP⟩, hPχ_eq⟩ := exists_factor_mul_LSeries h1 hmul hrec χ g hg_pos
        refine ⟨fun s => coeff χ * (g : ℂ) ^ (-s) * Pχ s * Lχ s, ?_, ?_, ?_⟩
        · exact (((differentiable_const _).mul (differentiable_nat_cpow_neg g hg_pos.ne')).mul hPχ_diff).mul hLχ_diff
        · refine ⟨‖coeff χ‖ * max MP 0 * max ML 0, fun s hs => ?_⟩
          rw [norm_mul, norm_mul, norm_mul]
          have hg1 : ‖(g : ℂ) ^ (-s)‖ ≤ 1 := norm_nat_cpow_neg_le_one g hg_pos hs.1
          have hP1 : ‖Pχ s‖ ≤ max MP 0 := (hMP s hs).trans (le_max_left _ _)
          have hL1 : ‖Lχ s‖ ≤ max ML 0 := (hML s hs).trans (le_max_left _ _)
          calc ‖coeff χ‖ * ‖(g : ℂ) ^ (-s)‖ * ‖Pχ s‖ * ‖Lχ s‖
              ≤ ‖coeff χ‖ * 1 * max MP 0 * max ML 0 := by
                gcongr
            _ = ‖coeff χ‖ * max MP 0 * max ML 0 := by ring
        · intro s hs
          have hsum_chi : LSeriesSummable (fun m : ℕ => (a m : ℂ) * (χ m : ℂ)) s := by
            refine Summable.of_norm_bounded_eventually (hsum_all s hs).norm
              (Filter.Eventually.of_forall fun n => ?_)
            simp only [LSeries.term]
            split_ifs
            · simp
            · rw [norm_div, norm_div, norm_mul]
              gcongr
              calc ‖(a n : ℂ)‖ * ‖(χ n : ℂ)‖ ≤ ‖(a n : ℂ)‖ * 1 := by
                    gcongr; exact norm_dirichletCharacter_le_one χ n
                _ = ‖(a n : ℂ)‖ := mul_one _
          obtain ⟨hsum_g, heq_g⟩ := hPχ_eq s hsum_chi
          refine ⟨hsum_g.smul (coeff χ), ?_⟩
          dsimp only
          have hsmul_eq : (fun m : ℕ => coeff χ * ((a (g * m) : ℂ) * (χ m : ℂ))) =
              coeff χ • fun m : ℕ => (a (g * m) : ℂ) * (χ m : ℂ) := rfl
          rw [hsmul_eq, LSeries_smul, heq_g, hLχ_eq s hs]
          ring
      choose T hT_diff hT_bdd hT_eq using hterm
      refine ⟨fun s => ∑ χ : DirichletCharacter ℂ d', T χ s, ?_, ?_, ?_⟩
      · exact Differentiable.fun_sum fun χ _ => hT_diff χ
      · choose MT hMT using hT_bdd
        refine ⟨∑ χ : DirichletCharacter ℂ d', max (MT χ) 0, fun s hs => ?_⟩
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => (hMT χ s hs).trans (le_max_left _ _))
      · intro s hs
        have hpoint_m : (fun m : ℕ =>
            if m.Coprime d' then
              (a (g * m) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((r.num : ℂ) / (d' : ℂ)))
            else 0) =
              ∑ χ : DirichletCharacter ℂ d', fun m : ℕ => coeff χ * ((a (g * m) : ℂ) * (χ m : ℂ)) := by
          ext m
          rw [Finset.sum_apply]
          have h := congrArg (fun z => (a (g * m) : ℂ) * z) (unit_stratum_exp_eq_sum_dirichlet d' r.num m)
          simp only [mul_ite, mul_zero, Finset.mul_sum] at h
          rw [h]
          refine Finset.sum_congr rfl fun χ _ => ?_
          dsimp only [coeff]
          rw [← Finset.mul_sum]
          ring
        have hsum_m : LSeriesSummable
            (fun m : ℕ => if m.Coprime d' then
              (a (g * m) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((r.num : ℂ) / (d' : ℂ)))
            else 0) s := by
          rw [hpoint_m]
          exact LSeriesSummable.sum fun χ _ => (hT_eq χ s hs).1
        have hsh := LSeries_mul_shift hg_pos hsum_m
        have hfun_eq : (fun n : ℕ =>
            if g ∣ n then
              if (n / g).Coprime d' then
                (a n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n / g : ℕ) : ℂ) * ((r.num : ℂ) / (d' : ℂ)))
              else 0
            else 0) =
            (fun n : ℕ =>
              if g ∣ n then
                if (n / g).Coprime d' then
                  (a (g * (n / g)) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n / g : ℕ) : ℂ) * ((r.num : ℂ) / (d' : ℂ)))
                else 0
              else 0) := by
          ext n
          split_ifs with hgn _
          · rw [Nat.mul_div_cancel' hgn]
          · rfl
          · rfl
        rw [hfun_eq]
        refine ⟨hsh.1, ?_⟩
        rw [hsh.2]
        have hLsum : LSeries (fun m : ℕ => if m.Coprime d' then
              (a (g * m) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((r.num : ℂ) / (d' : ℂ)))
            else 0) s =
            ∑ χ : DirichletCharacter ℂ d',
              LSeries (fun m : ℕ => coeff χ * ((a (g * m) : ℂ) * (χ m : ℂ))) s := by
          rw [hpoint_m]
          exact LSeries_sum fun χ _ => (hT_eq χ s hs).1
        rw [hLsum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        exact (hT_eq χ s hs).2
    -- Sum across `g ∈ d.divisors`
    let f_g (g : ℕ) (n : ℕ) : ℂ :=
      if g ∣ n then
        if (n / g).Coprime (d / g) then
          (a n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n / g : ℕ) : ℂ) * ((r.num : ℂ) / ((d / g : ℕ) : ℂ)))
        else 0
      else 0
    have hattach : ∀ g : {x // x ∈ d.divisors},
        ∃ Lg : ℂ → ℂ, Differentiable ℂ Lg ∧
          (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖Lg s‖ ≤ M) ∧
          ∀ s : ℂ, 3 / 2 < s.re →
            LSeriesSummable (f_g g.1) s ∧
            Lg s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * LSeries (f_g g.1) s :=
      fun g => hstratum g.1 g.2
    choose Lg hLg_diff hLg_bdd hLg_eq using hattach
    refine ⟨fun s => ∑ g ∈ d.divisors.attach, Lg g s, ?_, ?_, ?_⟩
    · exact Differentiable.fun_sum fun g _ => hLg_diff g
    · choose Mg hMg using hLg_bdd
      refine ⟨∑ g ∈ d.divisors.attach, max (Mg g) 0, fun s hs => ?_⟩
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => (hMg g s hs).trans (le_max_left _ _))
    · intro s hs
      have hpoint : (fun n : ℕ =>
            (a n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((r : ℝ) : ℂ))) =
          ∑ g ∈ d.divisors.attach, f_g g.1 := by
        ext n
        rw [Finset.sum_apply, exp_rat_eq_sum_divisors r n, Finset.mul_sum, ← Finset.sum_attach d.divisors]
        refine Finset.sum_congr rfl fun g _ => ?_
        dsimp only [f_g, d]
        split_ifs <;> ring
      have hL : LSeries (fun n : ℕ =>
            (a n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((r : ℝ) : ℂ))) s =
          ∑ g ∈ d.divisors.attach, LSeries (f_g g.1) s := by
        rw [hpoint]
        exact LSeries_sum fun g _ => (hLg_eq g s hs).1
      rw [hL, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => (hLg_eq g s hs).2
  · -- Case 2: `a` is NEVER LSeriesSummable for `3/2 < Re s`, so `L := 0` works trivially
    refine ⟨fun _ => 0, differentiable_const 0, ⟨0, fun _ _ => by simp⟩, fun s hs => ?_⟩
    have hnot : ¬ LSeriesSummable (fun n : ℕ =>
        (a n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((r : ℝ) : ℂ))) s := by
      intro hsum
      apply hnosum_all s hs
      refine Summable.of_norm_bounded_eventually hsum.norm
        (Filter.Eventually.of_forall fun n => ?_)
      simp only [LSeries.term]
      split_ifs
      · simp
      · rw [norm_div, norm_div, norm_mul]
        have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((r : ℝ) : ℂ))‖ = 1 := by
          have harg : (2 * Real.pi * Complex.I * (n : ℂ) * ((r : ℝ) : ℂ)) =
              (((2 * Real.pi * (n : ℝ) * (r : ℝ) : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, mul_one]
    have hLS0 : LSeries (fun n : ℕ =>
        (a n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((r : ℝ) : ℂ))) s = 0 :=
      tsum_eq_zero_of_not_summable hnot
    rw [hLS0, mul_zero]

end OMA.LFunctionAdditive

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 :=
  OMA.LFunctionAdditive.target

