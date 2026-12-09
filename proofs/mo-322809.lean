import OMAStatements.S_mo_322809

/-!
# Proof of complete characterization of W₂-geodesic smoothness of f-divergences (MO 322809)

We prove that for any convex generator `f : (0, ∞) → ℝ` with `f 1 = 0` and any strictly positive
continuous reference probability density `q` on `ℝ` with finite second moment:
- If `f` is affine (`f t = a * (t - 1)` for `t > 0`), then `D_f(· ‖ Q) ≡ 0` is geodesically
  `0`-smooth with zero `W₂`-gradient.
- Conversely, if `f` is not affine, its perspective `J ↦ J * f (c / J)` has a strict midpoint
  convexity gap `Δ > 0` at some `c > 0`; applying opposing high-frequency `C¹` monotone
  diffeomorphisms `T_k±(x) = x ± ψ_k(x)` supported on a small interval `[-ρ, ρ]` where
  `p₀ = c * q` cancels any `L²(P₀)` gradient term while keeping the average divergence excess
  bounded below by `Δ * Qmin * ρ / 192 > 0` as `W₂²(P₀, (T_k±)_# P₀) = O(k⁻²) → 0`.
-/

namespace MO322809Proof

open MeasureTheory Filter Topology OMA.S_mo_322809

/-! ### Part 1: Forward direction (affine generator implies 0-smoothness) -/

private lemma integrable_of_admissible {q p : ℝ → ℝ}
    (hq : IsProbDensity2 q) (hp : IsAdmissibleDensity q p) :
    Integrable p volume := by
  rcases hp with ⟨hp_cont, _, m, M, hm, hbound⟩
  refine (hq.2.2.1.const_mul M).mono' hp_cont.aestronglyMeasurable ?_
  filter_upwards with x
  have hqx : 0 < q x := hq.2.1 x
  have hp_nonneg : 0 ≤ p x := le_trans (mul_nonneg hm.le hqx.le) (hbound x).1
  rw [Real.norm_of_nonneg hp_nonneg]
  exact (hbound x).2

private lemma fDiv_eq_zero_of_affine {f q p : ℝ → ℝ} {a : ℝ}
    (haff : ∀ t : ℝ, 0 < t → f t = a * (t - 1))
    (hq : IsProbDensity2 q) (hp : IsAdmissibleDensity q p) :
    fDiv f q p = 0 := by
  have hp_int : Integrable p volume := integrable_of_admissible hq hp
  rcases hp with ⟨_, hp1, m, _, hm, hbound⟩
  have hfun : (fun x => f (p x / q x) * q x) = fun x => a * (p x - q x) := by
    funext x
    have hqx : 0 < q x := hq.2.1 x
    have hpx : 0 < p x := lt_of_lt_of_le (mul_pos hm hqx) (hbound x).1
    rw [haff (p x / q x) (div_pos hpx hqx)]
    field_simp [hqx.ne']
  unfold fDiv
  rw [hfun, integral_const_mul, integral_sub hp_int hq.2.2.1, hp1, hq.2.2.2.1, sub_self, mul_zero]

private lemma affine_imp_smooth {f q : ℝ → ℝ}
    (hq : IsProbDensity2 q) (haff : ∃ a : ℝ, ∀ t : ℝ, 0 < t → f t = a * (t - 1)) :
    ∃ μ : ℝ, IsW2GeodesicallySmooth f q μ := by
  rcases haff with ⟨a, ha⟩
  refine ⟨0, fun p hp => ⟨fun _ => 0, MemLp.zero, fun p' T hp' _ _ => ?_⟩⟩
  rw [fDiv_eq_zero_of_affine ha hq hp', fDiv_eq_zero_of_affine ha hq hp]
  simp

/-! ### Part 2: Convexity and perspective gap for non-affine convex functions -/

private noncomputable def persp (f : ℝ → ℝ) (c J : ℝ) : ℝ := J * f (c / J)

private lemma persp_convexOn {f : ℝ → ℝ} {c : ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hc : 0 < c) :
    ConvexOn ℝ (Set.Ioi 0) (persp f c) := by
  refine ⟨convex_Ioi 0, fun J₁ hJ₁ J₂ hJ₂ a b ha hb hab => ?_⟩
  have hJ₁' : 0 < J₁ := hJ₁
  have hJ₂' : 0 < J₂ := hJ₂
  have hJ : 0 < a * J₁ + b * J₂ := by
    rcases lt_or_eq_of_le ha with ha' | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hJ₁') (mul_nonneg hb hJ₂'.le)
    · simp only [zero_add] at hab
      subst hab
      simpa using hJ₂'
  set J := a * J₁ + b * J₂
  have hα : 0 ≤ a * J₁ / J := div_nonneg (mul_nonneg ha hJ₁'.le) hJ.le
  have hβ : 0 ≤ b * J₂ / J := div_nonneg (mul_nonneg hb hJ₂'.le) hJ.le
  have hαβ : a * J₁ / J + b * J₂ / J = 1 := by
    rw [← add_div, div_self hJ.ne']
  have hcomb : (a * J₁ / J) * (c / J₁) + (b * J₂ / J) * (c / J₂) = c / J := by
    have h1 : (a * J₁ / J) * (c / J₁) = a * c / J := by
      field_simp [hJ₁'.ne', hJ.ne']
    have h2 : (b * J₂ / J) * (c / J₂) = b * c / J := by
      field_simp [hJ₂'.ne', hJ.ne']
    rw [h1, h2, ← add_div, ← add_mul, hab, one_mul]
  have hcvx := hf.2 (div_pos hc hJ₁') (div_pos hc hJ₂') hα hβ hαβ
  simp only [smul_eq_mul] at hcvx ⊢
  rw [hcomb] at hcvx
  unfold persp
  have hmul := mul_le_mul_of_nonneg_left hcvx hJ.le
  calc
    J * f (c / J) ≤ J * (a * J₁ / J * f (c / J₁) + b * J₂ / J * f (c / J₂)) := hmul
    _ = a * (J₁ * f (c / J₁)) + b * (J₂ * f (c / J₂)) := by
      field_simp [hJ.ne']

private lemma persp_midpoint_nonneg {f : ℝ → ℝ} {c u : ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hc : 0 < c) (hu : |u| < 1) :
    0 ≤ (persp f c (1 + u) + persp f c (1 - u)) / 2 - persp f c 1 := by
  have h1 : 0 < 1 + u := by linarith [(abs_lt.mp hu).1]
  have h2 : 0 < 1 - u := by linarith [(abs_lt.mp hu).2]
  have hcvx := (persp_convexOn hf hc).2 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hcvx
  have hcomb : (1 / 2 : ℝ) * (1 + u) + 1 / 2 * (1 - u) = 1 := by ring
  rw [hcomb] at hcvx
  linarith

private lemma persp_midpoint_mono {f : ℝ → ℝ} {c u₁ u₂ : ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hc : 0 < c)
    (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) (hu₂ : u₂ < 1) :
    persp f c (1 + u₁) + persp f c (1 - u₁) ≤
      persp f c (1 + u₂) + persp f c (1 - u₂) := by
  rcases eq_or_lt_of_le (le_trans hu₁ hu₁₂) with rfl | hpos
  · have : u₁ = 0 := le_antisymm hu₁₂ hu₁
    subst this
    exact le_rfl
  · have hpc := persp_convexOn hf hc
    have h1 : 0 < 1 - u₂ := by linarith
    have h2 : 0 < 1 + u₂ := by linarith
    have hα : 0 ≤ (u₂ - u₁) / (2 * u₂) := div_nonneg (by linarith) (by linarith)
    have hβ : 0 ≤ (u₂ + u₁) / (2 * u₂) := div_nonneg (by linarith) (by linarith)
    have hαβ : (u₂ - u₁) / (2 * u₂) + (u₂ + u₁) / (2 * u₂) = 1 := by
      field_simp [hpos.ne']
      ring
    have hβα : (u₂ + u₁) / (2 * u₂) + (u₂ - u₁) / (2 * u₂) = 1 := by
      linarith
    have c1 := hpc.2 h1 h2 hα hβ hαβ
    have c2 := hpc.2 h1 h2 hβ hα hβα
    simp only [smul_eq_mul] at c1 c2
    have e1 : (u₂ - u₁) / (2 * u₂) * (1 - u₂) + (u₂ + u₁) / (2 * u₂) * (1 + u₂) = 1 + u₁ := by
      field_simp [hpos.ne']
      ring
    have e2 : (u₂ + u₁) / (2 * u₂) * (1 - u₂) + (u₂ - u₁) / (2 * u₂) * (1 + u₂) = 1 - u₁ := by
      field_simp [hpos.ne']
      ring
    rw [e1] at c1
    rw [e2] at c2
    have hsum : persp f c (1 + u₁) + persp f c (1 - u₁) ≤
        ((u₂ - u₁) / (2 * u₂) + (u₂ + u₁) / (2 * u₂)) * persp f c (1 - u₂) +
        ((u₂ + u₁) / (2 * u₂) + (u₂ - u₁) / (2 * u₂)) * persp f c (1 + u₂) := by
      linarith
    rw [hαβ, hβα] at hsum
    linarith

private lemma persp_gap_ge_of_abs_ge {f : ℝ → ℝ} {c u : ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hc : 0 < c)
    (hlo : (1 : ℝ) / 3 ≤ |u|) (hhi : |u| < 1) :
    (persp f c (2 / 3) + persp f c (4 / 3)) / 2 - persp f c 1 ≤
      (persp f c (1 + u) + persp f c (1 - u)) / 2 - persp f c 1 := by
  have hm := persp_midpoint_mono hf hc (by norm_num : (0 : ℝ) ≤ 1 / 3) hlo hhi
  have hswap : persp f c (1 + |u|) + persp f c (1 - |u|) =
      persp f c (1 + u) + persp f c (1 - u) := by
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_neg hu]
      linarith [show persp f c (1 + -u) = persp f c (1 - u) by ring_nf,
        show persp f c (1 - -u) = persp f c (1 + u) by ring_nf]
  have h23 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  have h43 : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
  rw [h23, h43, hswap] at hm
  linarith

private lemma affine_on_Icc_of_convex_eq {f : ℝ → ℝ} {u v w : ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (heq : f v = ((w - v) / (w - u)) * f u + ((v - u) / (w - u)) * f w) :
    ∀ t ∈ Set.Icc u w, f t = f u + ((f w - f u) / (w - u)) * (t - u) := by
  have huw : 0 < w - u := by linarith
  have hw : 0 < w := by linarith
  set L : ℝ → ℝ := fun t => f u + ((f w - f u) / (w - u)) * (t - u)
  have hLu : L u = f u := by simp [L]
  have hLw : L w = f w := by
    dsimp [L]
    field_simp [huw.ne']
    ring
  have hLv : L v = f v := by
    rw [heq]
    dsimp [L]
    field_simp [huw.ne']
    ring
  have hle : ∀ t ∈ Set.Icc u w, f t ≤ L t := by
    intro t ht
    have hα : 0 ≤ (w - t) / (w - u) := div_nonneg (by linarith [ht.2]) huw.le
    have hβ : 0 ≤ (t - u) / (w - u) := div_nonneg (by linarith [ht.1]) huw.le
    have hαβ : (w - t) / (w - u) + (t - u) / (w - u) = 1 := by
      field_simp [huw.ne']
      ring
    have hcomb : (w - t) / (w - u) * u + (t - u) / (w - u) * w = t := by
      field_simp [huw.ne']
      ring
    have hcvx := hf.2 hu hw hα hβ hαβ
    simp only [smul_eq_mul] at hcvx
    rw [hcomb] at hcvx
    have hL : (w - t) / (w - u) * f u + (t - u) / (w - u) * f w = L t := by
      dsimp [L]
      field_simp [huw.ne']
      ring
    linarith
  intro t ht
  by_contra hne
  have hlt : f t < L t := lt_of_le_of_ne (hle t ht) hne
  have htu : t ≠ u := by rintro rfl; exact hlt.ne hLu.symm
  have htw : t ≠ w := by rintro rfl; exact hlt.ne hLw.symm
  have htv : t ≠ v := by rintro rfl; exact hlt.ne hLv.symm
  have htpos : 0 < t := lt_of_lt_of_le hu ht.1
  rcases lt_or_gt_of_ne htv with htv' | htv'
  · have htw' : 0 < w - t := by linarith [ht.2]
    have hα : 0 < (w - v) / (w - t) := div_pos (by linarith) htw'
    have hβ : 0 ≤ (v - t) / (w - t) := div_nonneg (by linarith) htw'.le
    have hαβ : (w - v) / (w - t) + (v - t) / (w - t) = 1 := by
      field_simp [htw'.ne']
      ring
    have hcomb : (w - v) / (w - t) * t + (v - t) / (w - t) * w = v := by
      field_simp [htw'.ne']
      ring
    have hcvx := hf.2 htpos hw hα.le hβ hαβ
    simp only [smul_eq_mul] at hcvx
    rw [hcomb] at hcvx
    have hstrict : (w - v) / (w - t) * f t + (v - t) / (w - t) * f w <
        (w - v) / (w - t) * L t + (v - t) / (w - t) * L w := by
      rw [hLw]
      linarith [mul_lt_mul_of_pos_left hlt hα]
    have hLcomb : (w - v) / (w - t) * L t + (v - t) / (w - t) * L w = L v := by
      dsimp [L]
      field_simp [htw'.ne', huw.ne']
      ring
    linarith
  · have htu' : 0 < t - u := by linarith [ht.1]
    have hα : 0 ≤ (t - v) / (t - u) := div_nonneg (by linarith) htu'.le
    have hβ : 0 < (v - u) / (t - u) := div_pos (by linarith) htu'
    have hαβ : (t - v) / (t - u) + (v - u) / (t - u) = 1 := by
      field_simp [htu'.ne']
      ring
    have hcomb : (t - v) / (t - u) * u + (v - u) / (t - u) * t = v := by
      field_simp [htu'.ne']
      ring
    have hcvx := hf.2 hu htpos hα hβ.le hαβ
    simp only [smul_eq_mul] at hcvx
    rw [hcomb] at hcvx
    have hstrict : (t - v) / (t - u) * f u + (v - u) / (t - u) * f t <
        (t - v) / (t - u) * L u + (v - u) / (t - u) * L t := by
      rw [hLu]
      linarith [mul_lt_mul_of_pos_left hlt hβ]
    have hLcomb : (t - v) / (t - u) * L u + (v - u) / (t - u) * L t = L v := by
      dsimp [L]
      field_simp [htu'.ne', huw.ne']
      ring
    linarith

private lemma exists_strict_persp_gap {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hnot : ¬ ∃ a : ℝ, ∀ t : ℝ, 0 < t → f t = a * (t - 1)) :
    ∃ c : ℝ, 0 < c ∧ 0 < (persp f c (2 / 3) + persp f c (4 / 3)) / 2 - persp f c 1 := by
  by_contra hall
  push Not at hall
  have hlocal : ∀ c : ℝ, 0 < c →
      ∃ m b : ℝ, ∀ t ∈ Set.Icc (3 * c / 4) (3 * c / 2), f t = m * t + b := by
    intro c hc
    have hge := persp_midpoint_nonneg hf hc (by norm_num : |(1 : ℝ) / 3| < 1)
    have hle := hall c hc
    have heq : (persp f c (2 / 3) + persp f c (4 / 3)) / 2 = persp f c 1 := by
      have h23 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
      have h43 : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
      rw [h23, h43] at hge
      linarith
    have hfc : f c = ((3 * c / 2 - c) / (3 * c / 2 - 3 * c / 4)) * f (3 * c / 4) +
        ((c - 3 * c / 4) / (3 * c / 2 - 3 * c / 4)) * f (3 * c / 2) := by
      unfold persp at heq
      have h1 : c / (2 / 3) = 3 * c / 2 := by ring
      have h2 : c / (4 / 3) = 3 * c / 4 := by ring
      have h3 : c / 1 = c := by ring
      rw [h1, h2, h3, one_mul] at heq
      have hc1 : (3 * c / 2 - c) / (3 * c / 2 - 3 * c / 4) = 2 / 3 := by
        field_simp [hc.ne']
        ring
      have hc2 : (c - 3 * c / 4) / (3 * c / 2 - 3 * c / 4) = 1 / 3 := by
        field_simp [hc.ne']
        ring
      rw [hc1, hc2]
      linarith
    have haff := affine_on_Icc_of_convex_eq hf (by linarith) (by linarith) (by linarith) hfc
    refine ⟨(f (3 * c / 2) - f (3 * c / 4)) / (3 * c / 2 - 3 * c / 4),
      f (3 * c / 4) - ((f (3 * c / 2) - f (3 * c / 4)) / (3 * c / 2 - 3 * c / 4)) * (3 * c / 4),
      fun t ht => ?_⟩
    rw [haff t ht]
    ring
  obtain ⟨a, b₀, hab₀⟩ := hlocal 1 zero_lt_one
  have hb₀ : b₀ = -a := by
    have h1 := hab₀ 1 (by norm_num)
    linarith
  have hbase : ∀ t ∈ Set.Icc (3 / 4 : ℝ) (3 / 2), f t = a * (t - 1) := by
    intro t ht
    have := hab₀ t (by simpa using ht)
    rw [hb₀] at this
    linarith
  have hind : ∀ n : ℕ, ∀ t ∈ Set.Icc ((3 / 4 : ℝ) ^ (n + 1)) ((3 / 2 : ℝ) ^ (n + 1)),
      f t = a * (t - 1) := by
    intro n
    induction n with
    | zero => simpa using hbase
    | succ n ih =>
      have hpow1_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ (n + 1) := by positivity
      have hpow2_pos : (0 : ℝ) < (3 / 4 : ℝ) ^ (n + 1) := by positivity
      have hle_pow : (3 / 4 : ℝ) ^ (n + 1) ≤ (3 / 4 : ℝ) * (3 / 2 : ℝ) ^ (n + 1) := by
        have : (3 / 4 : ℝ) ^ n ≤ (3 / 2 : ℝ) ^ (n + 1) := by
          calc (3 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            _ ≤ (3 / 2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
        rw [pow_succ']
        nlinarith
      obtain ⟨m₁, b₁, hm₁⟩ := hlocal ((3 / 2 : ℝ) ^ (n + 1)) hpow1_pos
      have hm₁_eq : m₁ = a ∧ b₁ = -a := by
        have ht₁_in : 3 * (3 / 2 : ℝ) ^ (n + 1) / 4 ∈
            Set.Icc ((3 / 4 : ℝ) ^ (n + 1)) ((3 / 2 : ℝ) ^ (n + 1)) :=
          ⟨by linarith, by linarith⟩
        have ht₂_in : (3 / 2 : ℝ) ^ (n + 1) ∈
            Set.Icc ((3 / 4 : ℝ) ^ (n + 1)) ((3 / 2 : ℝ) ^ (n + 1)) :=
          ⟨by linarith, le_rfl⟩
        have e1 : m₁ * (3 * (3 / 2 : ℝ) ^ (n + 1) / 4) + b₁ =
            a * (3 * (3 / 2 : ℝ) ^ (n + 1) / 4 - 1) := by
          rw [← hm₁ _ ⟨le_rfl, by linarith⟩, ih _ ht₁_in]
        have e2 : m₁ * (3 / 2 : ℝ) ^ (n + 1) + b₁ = a * ((3 / 2 : ℝ) ^ (n + 1) - 1) := by
          rw [← hm₁ _ ⟨by linarith, by linarith⟩, ih _ ht₂_in]
        have hdiff : (m₁ - a) * ((3 / 2 : ℝ) ^ (n + 1) - 3 * (3 / 2 : ℝ) ^ (n + 1) / 4) = 0 := by
          linarith
        have ht12 : (3 / 2 : ℝ) ^ (n + 1) - 3 * (3 / 2 : ℝ) ^ (n + 1) / 4 ≠ 0 := by linarith
        have hm1a : m₁ = a := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right ht12)
        rw [hm1a] at e2
        exact ⟨hm1a, by linarith⟩
      have hup : ∀ t ∈ Set.Icc ((3 / 4 : ℝ) ^ (n + 1)) ((3 / 2 : ℝ) ^ (n + 2)),
          f t = a * (t - 1) := by
        intro t ht
        rcases le_or_gt t ((3 / 2 : ℝ) ^ (n + 1)) with hle | hgt
        · exact ih t ⟨ht.1, hle⟩
        · have ht' : t ∈ Set.Icc (3 * (3 / 2 : ℝ) ^ (n + 1) / 4)
              (3 * (3 / 2 : ℝ) ^ (n + 1) / 2) := by
            refine ⟨by linarith, ?_⟩
            have : 3 * (3 / 2 : ℝ) ^ (n + 1) / 2 = (3 / 2 : ℝ) ^ (n + 2) := by
              rw [pow_succ]; ring
            linarith [ht.2]
          rw [hm₁ t ht', hm₁_eq.1, hm₁_eq.2]
          ring
      obtain ⟨m₂, b₂, hm₂⟩ := hlocal ((3 / 4 : ℝ) ^ (n + 1)) hpow2_pos
      have hm₂_eq : m₂ = a ∧ b₂ = -a := by
        have hs₂_le : 3 * (3 / 4 : ℝ) ^ (n + 1) / 2 ≤ (3 / 2 : ℝ) ^ (n + 2) := by
          have : (3 / 4 : ℝ) ^ (n + 1) ≤ (3 / 2 : ℝ) ^ (n + 1) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
          have : 3 * (3 / 2 : ℝ) ^ (n + 1) / 2 = (3 / 2 : ℝ) ^ (n + 2) := by
            rw [pow_succ]; ring
          linarith
        have e1 : m₂ * (3 / 4 : ℝ) ^ (n + 1) + b₂ = a * ((3 / 4 : ℝ) ^ (n + 1) - 1) := by
          rw [← hm₂ _ ⟨by linarith, by linarith⟩, hup _ ⟨le_rfl, by linarith⟩]
        have e2 : m₂ * (3 * (3 / 4 : ℝ) ^ (n + 1) / 2) + b₂ =
            a * (3 * (3 / 4 : ℝ) ^ (n + 1) / 2 - 1) := by
          rw [← hm₂ _ ⟨by linarith, le_rfl⟩, hup _ ⟨by linarith, hs₂_le⟩]
        have hdiff : (m₂ - a) * (3 * (3 / 4 : ℝ) ^ (n + 1) / 2 - (3 / 4 : ℝ) ^ (n + 1)) = 0 := by
          linarith
        have hs12 : 3 * (3 / 4 : ℝ) ^ (n + 1) / 2 - (3 / 4 : ℝ) ^ (n + 1) ≠ 0 := by linarith
        have hm2a : m₂ = a := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hs12)
        rw [hm2a] at e1
        exact ⟨hm2a, by linarith⟩
      intro t ht
      rcases le_or_gt ((3 / 4 : ℝ) ^ (n + 1)) t with hge | hlt
      · exact hup t ⟨hge, ht.2⟩
      · have ht' : t ∈ Set.Icc (3 * (3 / 4 : ℝ) ^ (n + 1) / 4)
            (3 * (3 / 4 : ℝ) ^ (n + 1) / 2) := by
          refine ⟨?_, by linarith⟩
          have : 3 * (3 / 4 : ℝ) ^ (n + 1) / 4 = (3 / 4 : ℝ) ^ (n + 2) := by
            rw [pow_succ]; ring
          linarith [ht.1]
        rw [hm₂ t ht', hm₂_eq.1, hm₂_eq.2]
        ring
  apply hnot
  refine ⟨a, fun t ht => ?_⟩
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (3 / 4 : ℝ) < 1)
  obtain ⟨n₂, hn₂⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr ht) (by norm_num : (2 / 3 : ℝ) < 1)
  set N := max n₁ n₂
  have hlo : (3 / 4 : ℝ) ^ (N + 1) ≤ t := by
    calc (3 / 4 : ℝ) ^ (N + 1) ≤ (3 / 4 : ℝ) ^ n₁ :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ t := hn₁.le
  have hhi : t ≤ (3 / 2 : ℝ) ^ (N + 1) := by
    have h1 : (2 / 3 : ℝ) ^ (N + 1) ≤ t⁻¹ := by
      calc (2 / 3 : ℝ) ^ (N + 1) ≤ (2 / 3 : ℝ) ^ n₂ :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ ≤ t⁻¹ := hn₂.le
    have h2 : (2 / 3 : ℝ) ^ (N + 1) = ((3 / 2 : ℝ) ^ (N + 1))⁻¹ := by
      rw [← inv_pow]; norm_num
    rw [h2] at h1
    exact (inv_le_inv₀ (by positivity) ht).mp h1
  exact hind N t ⟨hlo, hhi⟩

/-! ### Part 3: Constructing the reference interval `[-ρ, ρ]` and admissible density `p₀` -/

private noncomputable def cutoffChi (ρ x : ℝ) : ℝ := max 0 (min 1 (2 - |x| / ρ))

private lemma continuous_cutoffChi (ρ : ℝ) : Continuous (cutoffChi ρ) := by
  unfold cutoffChi
  fun_prop

private lemma cutoffChi_bounds (ρ x : ℝ) : 0 ≤ cutoffChi ρ x ∧ cutoffChi ρ x ≤ 1 := by
  unfold cutoffChi
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma cutoffChi_eq_one {ρ x : ℝ} (hρ : 0 < ρ) (hx : |x| ≤ ρ) :
    cutoffChi ρ x = 1 := by
  unfold cutoffChi
  have h1 : 1 ≤ 2 - |x| / ρ := by
    have : |x| / ρ ≤ 1 := (div_le_one hρ).mpr hx
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma cutoffChi_eq_zero {ρ x : ℝ} (hρ : 0 < ρ) (hx : 2 * ρ ≤ |x|) :
    cutoffChi ρ x = 0 := by
  unfold cutoffChi
  have h1 : 2 - |x| / ρ ≤ 0 := by
    have : 2 ≤ |x| / ρ := (le_div_iff₀ hρ).mpr hx
    linarith
  rw [min_eq_right (by linarith), max_eq_left h1]

private lemma exists_local_const_density {q : ℝ → ℝ} {c : ℝ}
    (hq : IsProbDensity2 q) (hc : 0 < c) :
    ∃ (ρ : ℝ) (p₀ : ℝ → ℝ), 0 < ρ ∧ ρ ≤ 1 / 2 ∧
      IsAdmissibleDensity q p₀ ∧ ∀ x, |x| ≤ ρ → p₀ x = c * q x := by
  obtain ⟨x_max, _, hQmax_ge⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
      hq.1.continuousOn
  set Qmax := q x_max
  have hQmax_pos : 0 < Qmax := hq.2.1 x_max
  set ρ := min (1 / 2 : ℝ) (1 / (16 * c * Qmax))
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ_le : ρ ≤ 1 / 2 := min_le_left _ _
  have hρ_bound : 4 * ρ * c * Qmax ≤ 1 / 4 := by
    have h1 : ρ ≤ 1 / (16 * c * Qmax) := min_le_right _ _
    have h2 : 16 * c * Qmax > 0 := by positivity
    have h3 : ρ * (16 * c * Qmax) ≤ 1 := (le_div_iff₀ h2).mp h1
    linarith
  have hχq_int : Integrable (fun x => cutoffChi ρ x * q x) volume := by
    refine hq.2.2.1.mono' ((continuous_cutoffChi ρ).mul hq.1).aestronglyMeasurable ?_
    filter_upwards with x
    have hqx := hq.2.1 x
    have hχ := cutoffChi_bounds ρ x
    rw [Real.norm_of_nonneg (mul_nonneg hχ.1 hqx.le)]
    nlinarith
  have h1χq_int : Integrable (fun x => (1 - cutoffChi ρ x) * q x) volume := by
    have heq : (fun x => (1 - cutoffChi ρ x) * q x) = fun x => q x - cutoffChi ρ x * q x := by
      funext x; ring
    rw [heq]
    exact hq.2.2.1.sub hχq_int
  set A := ∫ x, cutoffChi ρ x * q x
  set B := ∫ x, (1 - cutoffChi ρ x) * q x
  have hAB : A + B = 1 := by
    dsimp [A, B]
    rw [← integral_add hχq_int h1χq_int]
    have heq : (fun x => cutoffChi ρ x * q x + (1 - cutoffChi ρ x) * q x) = q := by
      funext x; ring
    rw [heq, hq.2.2.2.1]
  have hA_le : A ≤ 4 * ρ * Qmax := by
    have hind_int : Integrable ((Set.Icc (-2 * ρ) (2 * ρ)).indicator (fun _ => Qmax)) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hpw : ∀ x, cutoffChi ρ x * q x ≤
        (Set.Icc (-2 * ρ) (2 * ρ)).indicator (fun _ => Qmax) x := by
      intro x
      by_cases hx : |x| ≤ 2 * ρ
      · have hx_mem : x ∈ Set.Icc (-2 * ρ) (2 * ρ) :=
          ⟨by linarith [(abs_le.mp hx).1], (abs_le.mp hx).2⟩
        rw [Set.indicator_of_mem hx_mem]
        have hx1 : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩
        have hqx : q x ≤ Qmax := hQmax_ge hx1
        have hχ := cutoffChi_bounds ρ x
        nlinarith [hq.2.1 x]
      · push Not at hx
        have hx_not : x ∉ Set.Icc (-2 * ρ) (2 * ρ) :=
          fun h => hx.not_ge (abs_le.mpr ⟨by linarith [h.1], h.2⟩)
        rw [Set.indicator_of_notMem hx_not, cutoffChi_eq_zero hρ_pos hx.le, zero_mul]
    calc A ≤ ∫ x, (Set.Icc (-2 * ρ) (2 * ρ)).indicator (fun _ => Qmax) x :=
          integral_mono hχq_int hind_int hpw
      _ = ∫ x in Set.Icc (-2 * ρ) (2 * ρ), Qmax := integral_indicator measurableSet_Icc
      _ = (volume (Set.Icc (-2 * ρ) (2 * ρ))).toReal * Qmax := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ = 4 * ρ * Qmax := by
          rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
          ring
  have hcA_lt : c * A < 1 / 2 := by nlinarith
  have hB_pos : 0 < B := by
    obtain ⟨x_min, _, hq_ext_le⟩ :=
      isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr (by linarith : 2 * ρ ≤ 2 * ρ + 1)) hq.1.continuousOn
    set q_ext := q x_min
    have hq_ext_pos : 0 < q_ext := hq.2.1 x_min
    have hge1 : ∫ x in Set.Icc (2 * ρ) (2 * ρ + 1), (1 - cutoffChi ρ x) * q x ≤ B :=
      setIntegral_le_integral h1χq_int (ae_of_all _ fun x =>
        mul_nonneg (by linarith [(cutoffChi_bounds ρ x).2]) (hq.2.1 x).le)
    have hge2 : q_ext ≤ ∫ x in Set.Icc (2 * ρ) (2 * ρ + 1), (1 - cutoffChi ρ x) * q x := by
      have hconst : ∫ x in Set.Icc (2 * ρ) (2 * ρ + 1), q_ext = q_ext := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]
        ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        h1χq_int.integrableOn measurableSet_Icc (fun x hx => ?_)
      have habs : 2 * ρ ≤ |x| := by
        rw [abs_of_nonneg (by linarith [hx.1])]
        exact hx.1
      rw [cutoffChi_eq_zero hρ_pos habs, sub_zero, one_mul]
      exact hq_ext_le hx
    linarith
  set d := (1 - c * A) / B
  have hd_pos : 0 < d := div_pos (by linarith) hB_pos
  set p₀ : ℝ → ℝ := fun x => (c * cutoffChi ρ x + d * (1 - cutoffChi ρ x)) * q x
  have hp₀_cont : Continuous p₀ :=
    ((continuous_const.mul (continuous_cutoffChi ρ)).add
      (continuous_const.mul (continuous_const.sub (continuous_cutoffChi ρ)))).mul hq.1
  refine ⟨ρ, p₀, hρ_pos, hρ_le, ?_, ?_⟩
  · refine ⟨hp₀_cont, ?_, min c d, max c d, lt_min hc hd_pos, fun x => ?_⟩
    · have heq : p₀ = fun x => c * (cutoffChi ρ x * q x) + d * ((1 - cutoffChi ρ x) * q x) := by
        funext x; dsimp [p₀]; ring
      rw [heq, integral_add (hχq_int.const_mul c) (h1χq_int.const_mul d),
        integral_const_mul, integral_const_mul]
      change c * A + d * B = 1
      dsimp [d]
      field_simp [hB_pos.ne']
      ring
    · have hχ := cutoffChi_bounds ρ x
      have hqx := (hq.2.1 x).le
      have hmin1 : min c d ≤ c := min_le_left _ _
      have hmin2 : min c d ≤ d := min_le_right _ _
      have hmax1 : c ≤ max c d := le_max_left _ _
      have hmax2 : d ≤ max c d := le_max_right _ _
      constructor
      · dsimp [p₀]
        have : min c d ≤ c * cutoffChi ρ x + d * (1 - cutoffChi ρ x) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hqx
      · dsimp [p₀]
        have : c * cutoffChi ρ x + d * (1 - cutoffChi ρ x) ≤ max c d := by nlinarith
        exact mul_le_mul_of_nonneg_right this hqx
  · intro x hx
    dsimp [p₀]
    rw [cutoffChi_eq_one hρ_pos hx]
    ring

/-! ### Part 4: C¹ bump function, oscillatory perturbations, and monotone diffeomorphisms -/

private noncomputable def bumpEta (ρ x : ℝ) : ℝ := (max 0 (1 - (x / ρ) ^ 2)) ^ 2

private noncomputable def bumpEtaDeriv (ρ x : ℝ) : ℝ :=
  -4 * (x / ρ ^ 2) * max 0 (1 - (x / ρ) ^ 2)

private lemma bumpEta_bounds (ρ x : ℝ) : 0 ≤ bumpEta ρ x ∧ bumpEta ρ x ≤ 1 := by
  unfold bumpEta
  have h0 : 0 ≤ max (0 : ℝ) (1 - (x / ρ) ^ 2) := le_max_left _ _
  have h1 : max (0 : ℝ) (1 - (x / ρ) ^ 2) ≤ 1 :=
    max_le zero_le_one (by nlinarith [sq_nonneg (x / ρ)])
  exact ⟨sq_nonneg _, by nlinarith⟩

private lemma bumpEta_eq_zero {ρ x : ℝ} (hρ : 0 < ρ) (hx : ρ ≤ |x|) : bumpEta ρ x = 0 := by
  unfold bumpEta
  have h1 : 1 ≤ (x / ρ) ^ 2 := by
    have : 1 ≤ |x| / ρ := (one_le_div hρ).mpr hx
    have hsq : (|x| / ρ) ^ 2 = (x / ρ) ^ 2 := by rw [div_pow, sq_abs, ← div_pow]
    nlinarith
  rw [max_eq_left (by linarith), zero_pow (by norm_num)]

private lemma bumpEtaDeriv_eq_zero {ρ x : ℝ} (hρ : 0 < ρ) (hx : ρ ≤ |x|) :
    bumpEtaDeriv ρ x = 0 := by
  unfold bumpEtaDeriv
  have h1 : 1 ≤ (x / ρ) ^ 2 := by
    have : 1 ≤ |x| / ρ := (one_le_div hρ).mpr hx
    have hsq : (|x| / ρ) ^ 2 = (x / ρ) ^ 2 := by rw [div_pow, sq_abs, ← div_pow]
    nlinarith
  rw [max_eq_left (by linarith), mul_zero]

private lemma bumpEtaDeriv_abs_le {ρ x : ℝ} (hρ : 0 < ρ) :
    |bumpEtaDeriv ρ x| ≤ 4 / ρ := by
  by_cases hx : |x| ≤ ρ
  · unfold bumpEtaDeriv
    have h0 : 0 ≤ max (0 : ℝ) (1 - (x / ρ) ^ 2) := le_max_left _ _
    have h1 : max (0 : ℝ) (1 - (x / ρ) ^ 2) ≤ 1 :=
      max_le zero_le_one (by nlinarith [sq_nonneg (x / ρ)])
    rw [abs_mul, abs_mul, abs_of_nonneg h0, show |(-4 : ℝ)| = 4 by norm_num,
      abs_div, abs_of_pos (sq_pos_of_pos hρ)]
    have hxr : |x| / ρ ^ 2 ≤ 1 / ρ := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hρ) hρ]
      nlinarith
    have h2 : 4 * (|x| / ρ ^ 2) * max 0 (1 - (x / ρ) ^ 2) ≤ 4 * (1 / ρ) * 1 := by
      gcongr
    calc 4 * (|x| / ρ ^ 2) * max 0 (1 - (x / ρ) ^ 2)
        ≤ 4 * (1 / ρ) * 1 := h2
      _ = 4 / ρ := by ring
  · push Not at hx
    rw [bumpEtaDeriv_eq_zero hρ hx.le, abs_zero]
    positivity

private lemma bumpEta_ge_on_quarter {ρ x : ℝ} (hρ : 0 < ρ) (hx : |x| ≤ ρ / 4) :
    (225 : ℝ) / 256 ≤ bumpEta ρ x := by
  unfold bumpEta
  have h1 : |x| / ρ ≤ 1 / 4 := by
    rw [div_le_iff₀ hρ]; linarith
  have hsq : (x / ρ) ^ 2 ≤ 1 / 16 := by
    have : (|x| / ρ) ^ 2 = (x / ρ) ^ 2 := by rw [div_pow, sq_abs, ← div_pow]
    nlinarith [div_nonneg (abs_nonneg x) hρ.le]
  have h2 : (15 : ℝ) / 16 ≤ 1 - (x / ρ) ^ 2 := by linarith
  rw [max_eq_right (by linarith)]
  nlinarith

private lemma hasDerivAt_bumpEta {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    HasDerivAt (bumpEta ρ) (bumpEtaDeriv ρ x) x := by
  rcases lt_trichotomy |x| ρ with hlt | heq | hgt
  · have hopen : IsOpen {y : ℝ | |y| < ρ} := isOpen_lt continuous_abs continuous_const
    have hev : bumpEta ρ =ᶠ[𝓝 x] fun y => (1 - (y / ρ) ^ 2) ^ 2 := by
      filter_upwards [hopen.mem_nhds hlt] with y hy
      unfold bumpEta
      have hsq : (y / ρ) ^ 2 < 1 := by
        have h1 : |y| / ρ < 1 := (div_lt_one hρ).mpr hy
        have h2 : (|y| / ρ) ^ 2 = (y / ρ) ^ 2 := by rw [div_pow, sq_abs, ← div_pow]
        nlinarith [div_nonneg (abs_nonneg y) hρ.le]
      rw [max_eq_right (by linarith)]
    have hpoly : HasDerivAt (fun y => (1 - (y / ρ) ^ 2) ^ 2)
        (-4 * (x / ρ ^ 2) * (1 - (x / ρ) ^ 2)) x := by
      have hd1 : HasDerivAt (fun y => y / ρ) (1 / ρ) x := (hasDerivAt_id x).div_const ρ
      have hd2 : HasDerivAt (fun y => (y / ρ) ^ 2) (2 * (x / ρ) * (1 / ρ)) x := by
        simpa [pow_one] using hd1.fun_pow 2
      have hd3 : HasDerivAt (fun y => 1 - (y / ρ) ^ 2) (0 - 2 * (x / ρ) * (1 / ρ)) x :=
        (hasDerivAt_const x 1).sub hd2
      have hd4 := hd3.fun_pow 2
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd4
      refine hd4.congr_deriv ?_
      field_simp [hρ.ne']
      ring
    have hval : bumpEtaDeriv ρ x = -4 * (x / ρ ^ 2) * (1 - (x / ρ) ^ 2) := by
      unfold bumpEtaDeriv
      have hsq : (x / ρ) ^ 2 < 1 := by
        have h1 : |x| / ρ < 1 := (div_lt_one hρ).mpr hlt
        have h2 : (|x| / ρ) ^ 2 = (x / ρ) ^ 2 := by rw [div_pow, sq_abs, ← div_pow]
        nlinarith [div_nonneg (abs_nonneg x) hρ.le]
      rw [max_eq_right (by linarith)]
    rw [hval]
    exact hpoly.congr_of_eventuallyEq hev
  · rw [bumpEtaDeriv_eq_zero hρ heq.ge]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    rw [bumpEta_eq_zero hρ heq.ge]
    simp only [sub_zero, smul_eq_mul]
    have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        ‖t⁻¹ * bumpEta ρ (x + t)‖ ≤ (9 / ρ ^ 2) * |t| := by
      have hmem : Metric.ball (0 : ℝ) ρ ∈ 𝓝[≠] (0 : ℝ) :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hρ)
      filter_upwards [hmem, self_mem_nhdsWithin] with t ht ht0
      have ht_abs : |t| < ρ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have hne : t ≠ 0 := ht0
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (bumpEta_bounds ρ (x + t)).1]
      unfold bumpEta
      by_cases hpos : 0 ≤ 1 - ((x + t) / ρ) ^ 2
      · rw [max_eq_right hpos]
        have hxsq : x ^ 2 = ρ ^ 2 := by rw [← sq_abs, heq]
        have hdiff : 1 - ((x + t) / ρ) ^ 2 = -(2 * x * t + t ^ 2) / ρ ^ 2 := by
          field_simp [hρ.ne']
          linarith
        have hnum : |2 * x * t + t ^ 2| ≤ 3 * ρ * |t| := by
          calc |2 * x * t + t ^ 2| ≤ |2 * x * t| + |t ^ 2| := abs_add_le _ _
            _ = 2 * |x| * |t| + |t| * |t| := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), sq, abs_mul]
            _ = 2 * ρ * |t| + |t| * |t| := by rw [heq]
            _ ≤ 2 * ρ * |t| + ρ * |t| := by nlinarith [abs_nonneg t]
            _ = 3 * ρ * |t| := by ring
        have hle : 1 - ((x + t) / ρ) ^ 2 ≤ 3 * |t| / ρ := by
          rw [hdiff]
          calc -(2 * x * t + t ^ 2) / ρ ^ 2 ≤ |-(2 * x * t + t ^ 2) / ρ ^ 2| := le_abs_self _
            _ = |2 * x * t + t ^ 2| / ρ ^ 2 := by
                rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hρ)]
            _ ≤ (3 * ρ * |t|) / ρ ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg ρ)
            _ = 3 * |t| / ρ := by field_simp [hρ.ne']
        have hsq_le : (1 - ((x + t) / ρ) ^ 2) ^ 2 ≤ (3 * |t| / ρ) ^ 2 :=
          pow_le_pow_left₀ hpos hle 2
        have hinv : |t|⁻¹ * (3 * |t| / ρ) ^ 2 = (9 / ρ ^ 2) * |t| := by
          have ht_pos : |t| ≠ 0 := abs_ne_zero.mpr hne
          field_simp [ht_pos, hρ.ne']
          ring
        calc |t|⁻¹ * (1 - ((x + t) / ρ) ^ 2) ^ 2 ≤ |t|⁻¹ * (3 * |t| / ρ) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr (abs_nonneg t))
          _ = (9 / ρ ^ 2) * |t| := hinv
      · push Not at hpos
        rw [max_eq_left hpos.le, zero_pow (by norm_num), mul_zero]
        positivity
    have htend : Tendsto (fun t : ℝ => (9 / ρ ^ 2) * |t|) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => (9 / ρ ^ 2) * |t|) (𝓝 0) (𝓝 ((9 / ρ ^ 2) * |0|)) :=
        (continuous_const.mul continuous_abs).tendsto 0
      simpa using h0.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hbound htend
  · have hopen : IsOpen {y : ℝ | ρ < |y|} := isOpen_lt continuous_const continuous_abs
    have hev : bumpEta ρ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hgt] with y hy
      exact bumpEta_eq_zero hρ hy.le
    rw [bumpEtaDeriv_eq_zero hρ hgt.le]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private lemma contDiff_bumpEta {ρ : ℝ} (hρ : 0 < ρ) : ContDiff ℝ 1 (bumpEta ρ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_bumpEta hρ x).differentiableAt, ?_⟩
  have hderiv : deriv (bumpEta ρ) = bumpEtaDeriv ρ := by
    funext x
    exact (hasDerivAt_bumpEta hρ x).deriv
  rw [hderiv]
  unfold bumpEtaDeriv
  fun_prop

private noncomputable def oscPsi (ρ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (1 / (4 * Real.pi * (k : ℝ))) * bumpEta ρ x * Real.sin (2 * Real.pi * (k : ℝ) * x)

private noncomputable def oscPsiDeriv (ρ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (1 / (4 * Real.pi * (k : ℝ))) * bumpEtaDeriv ρ x * Real.sin (2 * Real.pi * (k : ℝ) * x) +
    (1 / 2) * bumpEta ρ x * Real.cos (2 * Real.pi * (k : ℝ) * x)

private lemma hasDerivAt_oscPsi {ρ : ℝ} {k : ℕ} (hρ : 0 < ρ) (hk : 0 < k) (x : ℝ) :
    HasDerivAt (oscPsi ρ k) (oscPsiDeriv ρ k x) x := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd1 : HasDerivAt (fun y => (1 / (4 * Real.pi * (k : ℝ))) * bumpEta ρ y)
      ((1 / (4 * Real.pi * (k : ℝ))) * bumpEtaDeriv ρ x) x :=
    (hasDerivAt_bumpEta hρ x).const_mul _
  have hd2 : HasDerivAt (fun y => Real.sin (2 * Real.pi * (k : ℝ) * y))
      (Real.cos (2 * Real.pi * (k : ℝ) * x) * (2 * Real.pi * (k : ℝ))) x := by
    have hlin : HasDerivAt (fun y => 2 * Real.pi * (k : ℝ) * y) (2 * Real.pi * (k : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (k : ℝ))
    exact hlin.sin
  refine (hd1.mul hd2).congr_deriv ?_
  unfold oscPsiDeriv
  field_simp [hk', hpi]
  ring

private lemma contDiff_oscPsi {ρ : ℝ} {k : ℕ} (hρ : 0 < ρ) (hk : 0 < k) :
    ContDiff ℝ 1 (oscPsi ρ k) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_oscPsi hρ hk x).differentiableAt, ?_⟩
  have hderiv : deriv (oscPsi ρ k) = oscPsiDeriv ρ k := by
    funext x; exact (hasDerivAt_oscPsi hρ hk x).deriv
  rw [hderiv]
  unfold oscPsiDeriv bumpEtaDeriv bumpEta
  fun_prop

private lemma oscPsi_abs_le {ρ : ℝ} {k : ℕ} (hk : 0 < k) (x : ℝ) :
    |oscPsi ρ k x| ≤ 1 / (4 * Real.pi * (k : ℝ)) := by
  unfold oscPsi
  have hpos : 0 < 1 / (4 * Real.pi * (k : ℝ)) := by
    have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have := Real.pi_pos
    positivity
  have hb := bumpEta_bounds ρ x
  have hs := Real.abs_sin_le_one (2 * Real.pi * (k : ℝ) * x)
  rw [abs_mul, abs_mul, abs_of_pos hpos, abs_of_nonneg hb.1]
  calc (1 / (4 * Real.pi * (k : ℝ))) * bumpEta ρ x * |Real.sin (2 * Real.pi * (k : ℝ) * x)|
      ≤ (1 / (4 * Real.pi * (k : ℝ))) * 1 * 1 := by
        gcongr
        exact hb.2
    _ = 1 / (4 * Real.pi * (k : ℝ)) := by ring

private lemma oscPsi_eq_zero {ρ : ℝ} {k : ℕ} (hρ : 0 < ρ) {x : ℝ} (hx : ρ ≤ |x|) :
    oscPsi ρ k x = 0 := by
  unfold oscPsi
  rw [bumpEta_eq_zero hρ hx, mul_zero, zero_mul]

private lemma oscPsiDeriv_eq_zero {ρ : ℝ} {k : ℕ} (hρ : 0 < ρ) {x : ℝ} (hx : ρ ≤ |x|) :
    oscPsiDeriv ρ k x = 0 := by
  unfold oscPsiDeriv
  rw [bumpEtaDeriv_eq_zero hρ hx, bumpEta_eq_zero hρ hx]
  simp

private lemma oscPsiDeriv_abs_le {ρ : ℝ} {k : ℕ} (hρ : 0 < ρ) (hk : 0 < k)
    (hklarge : 100 / (Real.pi * ρ) ≤ (k : ℝ)) (x : ℝ) :
    |oscPsiDeriv ρ k x| ≤ 51 / 100 := by
  unfold oscPsiDeriv
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (1 / (4 * Real.pi * (k : ℝ))) * (4 / ρ) ≤ 1 / 100 := by
    have hmul : 100 ≤ Real.pi * ρ * (k : ℝ) := by
      have := (div_le_iff₀ (mul_pos hpi hρ)).mp hklarge
      linarith
    have hsimp : (1 / (4 * Real.pi * (k : ℝ))) * (4 / ρ) = 1 / (Real.pi * ρ * (k : ℝ)) := by
      field_simp [hpi.ne', hρ.ne', hkpos.ne']
    rw [hsimp]
    exact one_div_le_one_div_of_le (by norm_num) hmul
  have hb := bumpEta_bounds ρ x
  have hbd := bumpEtaDeriv_abs_le hρ (x := x)
  have hs := Real.abs_sin_le_one (2 * Real.pi * (k : ℝ) * x)
  have hc := Real.abs_cos_le_one (2 * Real.pi * (k : ℝ) * x)
  have hpos : 0 < 1 / (4 * Real.pi * (k : ℝ)) := by positivity
  have h4ρ : 0 ≤ 4 / ρ := by positivity
  calc |oscPsiDeriv ρ k x|
      ≤ |(1 / (4 * Real.pi * (k : ℝ))) * bumpEtaDeriv ρ x *
            Real.sin (2 * Real.pi * (k : ℝ) * x)| +
        |(1 / 2) * bumpEta ρ x * Real.cos (2 * Real.pi * (k : ℝ) * x)| := abs_add_le _ _
    _ = (1 / (4 * Real.pi * (k : ℝ))) * |bumpEtaDeriv ρ x| *
            |Real.sin (2 * Real.pi * (k : ℝ) * x)| +
        (1 / 2) * bumpEta ρ x * |Real.cos (2 * Real.pi * (k : ℝ) * x)| := by
          rw [abs_mul, abs_mul, abs_of_pos hpos, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hb.1]
    _ ≤ (1 / (4 * Real.pi * (k : ℝ))) * (4 / ρ) * 1 + (1 / 2) * 1 * 1 := by
          gcongr
          exact hb.2
    _ ≤ 1 / 100 + 1 / 2 := by linarith
    _ = 51 / 100 := by norm_num

private noncomputable def transportMap (ρ : ℝ) (k : ℕ) (s : ℝ) (x : ℝ) : ℝ :=
  x + s * oscPsi ρ k x

private lemma hasDerivAt_transportMap {ρ : ℝ} {k : ℕ} {s : ℝ}
    (hρ : 0 < ρ) (hk : 0 < k) (x : ℝ) :
    HasDerivAt (transportMap ρ k s) (1 + s * oscPsiDeriv ρ k x) x :=
  (hasDerivAt_id x).add ((hasDerivAt_oscPsi hρ hk x).const_mul s)

private lemma transportMap_eq_id {ρ : ℝ} {k : ℕ} {s : ℝ}
    (hρ : 0 < ρ) {x : ℝ} (hx : ρ ≤ |x|) :
    transportMap ρ k s x = x := by
  unfold transportMap
  rw [oscPsi_eq_zero hρ hx, mul_zero, add_zero]

private lemma transportMap_deriv_bounds {ρ : ℝ} {k : ℕ} {s : ℝ}
    (hρ : 0 < ρ) (hk : 0 < k) (hklarge : 100 / (Real.pi * ρ) ≤ (k : ℝ))
    (hs : |s| = 1) (x : ℝ) :
    49 / 100 ≤ deriv (transportMap ρ k s) x ∧ deriv (transportMap ρ k s) x ≤ 151 / 100 := by
  rw [(hasDerivAt_transportMap hρ hk x).deriv]
  have h1 : |s * oscPsiDeriv ρ k x| ≤ 51 / 100 := by
    rw [abs_mul, hs, one_mul]
    exact oscPsiDeriv_abs_le hρ hk hklarge x
  have h2 := abs_le.mp h1
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

private lemma isMonotoneDiffeo_transportMap {ρ : ℝ} {k : ℕ} {s : ℝ}
    (hρ : 0 < ρ) (hk : 0 < k) (hklarge : 100 / (Real.pi * ρ) ≤ (k : ℝ))
    (hs : |s| = 1) :
    IsMonotoneDiffeo (transportMap ρ k s) := by
  have hcd : ContDiff ℝ 1 (transportMap ρ k s) :=
    contDiff_id.add (contDiff_const.mul (contDiff_oscPsi hρ hk))
  have hpos : ∀ x, 0 < deriv (transportMap ρ k s) x := fun x =>
    lt_of_lt_of_le (by norm_num) (transportMap_deriv_bounds hρ hk hklarge hs x).1
  have hstrict : StrictMono (transportMap ρ k s) :=
    strictMono_of_deriv_pos hpos
  have hsurj : Function.Surjective (transportMap ρ k s) := by
    intro y
    by_cases hy : ρ ≤ |y|
    · exact ⟨y, transportMap_eq_id hρ hy⟩
    · push Not at hy
      have h1 : transportMap ρ k s (-ρ) = -ρ :=
        transportMap_eq_id hρ (by rw [abs_neg, abs_of_pos hρ])
      have h2 : transportMap ρ k s ρ = ρ :=
        transportMap_eq_id hρ (by rw [abs_of_pos hρ])
      have hy_mem : y ∈ Set.Icc (transportMap ρ k s (-ρ)) (transportMap ρ k s ρ) := by
        rw [h1, h2]
        exact (abs_lt.mp hy).imp le_of_lt le_of_lt
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -ρ ≤ ρ)
        hcd.continuous.continuousOn hy_mem
      exact ⟨x, hx⟩
  exact ⟨hcd, ⟨hstrict.injective, hsurj⟩, hpos⟩

/-! ### Part 5: Pushforward density, change of variables, and W₂ upper bound -/

private noncomputable def pushforwardDensity (p T : ℝ → ℝ) (y : ℝ) : ℝ :=
  p (Function.invFun T y) / deriv T (Function.invFun T y)

private lemma continuous_invFun_of_monotoneDiffeo {T : ℝ → ℝ} (hT : IsMonotoneDiffeo T) :
    Continuous (Function.invFun T) := by
  have hstrict : StrictMono T := strictMono_of_deriv_pos hT.2.2
  let e : ℝ ≃ₜ ℝ := (hstrict.orderIsoOfSurjective T hT.2.1.2).toHomeomorph
  have heq : Function.invFun T = e.symm := by
    funext y
    apply hT.2.1.1
    rw [Function.invFun_eq (hT.2.1.2 y)]
    exact (e.apply_symm_apply y).symm
  rw [heq]
  exact e.symm.continuous

private lemma map_densityMeasure_eq {p T : ℝ → ℝ} (hT : IsMonotoneDiffeo T) :
    Measure.map T (densityMeasure p) = densityMeasure (pushforwardDensity p T) := by
  have hT_cont : Continuous T := hT.1.continuous
  have hT_meas : Measurable T := hT_cont.measurable
  have hinv_left : ∀ x, Function.invFun T (T x) = x := Function.leftInverse_invFun hT.2.1.1
  refine Measure.ext fun t ht => ?_
  rw [Measure.map_apply hT_meas ht]
  unfold densityMeasure
  rw [withDensity_apply _ (hT_meas ht), withDensity_apply _ ht]
  have himg : T '' (T ⁻¹' t) = t := Set.image_preimage_eq t hT.2.1.2
  conv_rhs => rw [← himg]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (hT_meas ht)
    (fun x _ => (hT.1.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt)
    hT.2.1.1.injOn]
  refine setLIntegral_congr_fun (hT_meas ht) fun x _ => ?_
  have hd : 0 < deriv T x := hT.2.2 x
  unfold pushforwardDensity
  rw [hinv_left x, abs_of_pos hd, ← ENNReal.ofReal_mul hd.le]
  congr 1
  field_simp [hd.ne']

private lemma isAdmissible_pushforward {q p T : ℝ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hq : IsProbDensity2 q) (hp : IsAdmissibleDensity q p)
    (hT : IsMonotoneDiffeo T) (hTid : ∀ x, ρ ≤ |x| → T x = x)
    (hTderiv : ∀ x, 49 / 100 ≤ deriv T x ∧ deriv T x ≤ 151 / 100) :
    IsAdmissibleDensity q (pushforwardDensity p T) := by
  have hinv_cont : Continuous (Function.invFun T) := continuous_invFun_of_monotoneDiffeo hT
  have hinv_left : ∀ x, Function.invFun T (T x) = x := Function.leftInverse_invFun hT.2.1.1
  have hinv_right : ∀ y, T (Function.invFun T y) = y := Function.rightInverse_invFun hT.2.1.2
  have hderiv_cont : Continuous (deriv T) := (contDiff_one_iff_deriv.mp hT.1).2
  have hcont : Continuous (pushforwardDensity p T) :=
    (hp.1.comp hinv_cont).div (hderiv_cont.comp hinv_cont) (fun y => (hT.2.2 _).ne')
  have hint1 : ∫ y, pushforwardDensity p T y = 1 := by
    have himg : T '' Set.univ = Set.univ := Set.image_univ_of_surjective hT.2.1.2
    rw [← MeasureTheory.setIntegral_univ, ← himg]
    rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (hT.1.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt)
      hT.2.1.1.injOn]
    simp only [MeasureTheory.setIntegral_univ, smul_eq_mul]
    have heq : (fun x => |deriv T x| * pushforwardDensity p T (T x)) = p := by
      funext x
      have hd : 0 < deriv T x := hT.2.2 x
      unfold pushforwardDensity
      rw [hinv_left x, abs_of_pos hd]
      field_simp [hd.ne']
    rw [heq, hp.2.1]
  rcases hp.2.2 with ⟨m, M, hm, hbound⟩
  have hM_pos : 0 < M := by
    have h0 := hbound 0
    have hq0 := hq.2.1 0
    nlinarith
  obtain ⟨y_min, _, hq_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by linarith : -ρ ≤ ρ)) hq.1.continuousOn
  obtain ⟨y_max, _, hq_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith : -ρ ≤ ρ)) hq.1.continuousOn
  set Qmin := q y_min
  set Qmax := q y_max
  have hQmin : 0 < Qmin := hq.2.1 y_min
  have hQmax : 0 < Qmax := hq.2.1 y_max
  refine ⟨hcont, hint1,
    min (m / (151 / 100)) (m * Qmin / ((151 / 100) * Qmax)),
    max (M / (49 / 100)) (M * Qmax / ((49 / 100) * Qmin)),
    lt_min (by positivity) (by positivity), fun y => ?_⟩
  set x := Function.invFun T y
  have hTx : T x = y := hinv_right y
  have hd := hTderiv x
  have hd_pos : 0 < deriv T x := hT.2.2 x
  have hqy : 0 < q y := hq.2.1 y
  have hqx : 0 < q x := hq.2.1 x
  have hpx := hbound x
  by_cases hy : ρ ≤ |y|
  · have hxy : x = y := by
      apply hT.2.1.1
      rw [hTx, hTid y hy]
    unfold pushforwardDensity
    rw [show Function.invFun T y = x from rfl, hxy]
    have hdy_pos : 0 < deriv T y := hT.2.2 y
    have hdy := hTderiv y
    constructor
    · calc min (m / (151 / 100)) (m * Qmin / ((151 / 100) * Qmax)) * q y
          ≤ (m / (151 / 100)) * q y := mul_le_mul_of_nonneg_right (min_le_left _ _) hqy.le
        _ = m * q y / (151 / 100) := by ring
        _ ≤ p y / deriv T y := by
            rw [div_le_div_iff₀ (by norm_num) hdy_pos]
            have hpy_nn : 0 ≤ p y := le_trans (mul_nonneg hm.le hqy.le) (hbound y).1
            exact mul_le_mul (hbound y).1 hdy.2 hdy_pos.le hpy_nn
    · calc p y / deriv T y ≤ M * q y / (49 / 100) := by
            rw [div_le_div_iff₀ hdy_pos (by norm_num)]
            exact mul_le_mul (hbound y).2 hdy.1 (by norm_num) (mul_nonneg hM_pos.le hqy.le)
        _ = (M / (49 / 100)) * q y := by ring
        _ ≤ max (M / (49 / 100)) (M * Qmax / ((49 / 100) * Qmin)) * q y :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hqy.le
  · push Not at hy
    have hx_lt : |x| < ρ := by
      by_contra hge
      push Not at hge
      have : y = x := by rw [← hTx, hTid x hge]
      rw [this] at hy
      linarith
    have hx_mem : x ∈ Set.Icc (-ρ) ρ := abs_le.mp hx_lt.le
    have hy_mem : y ∈ Set.Icc (-ρ) ρ := abs_le.mp hy.le
    have hqx_lo : Qmin ≤ q x := hq_min hx_mem
    have hqx_hi : q x ≤ Qmax := hq_max hx_mem
    have hqy_lo : Qmin ≤ q y := hq_min hy_mem
    have hqy_hi : q y ≤ Qmax := hq_max hy_mem
    unfold pushforwardDensity
    rw [show Function.invFun T y = x from rfl]
    constructor
    · calc min (m / (151 / 100)) (m * Qmin / ((151 / 100) * Qmax)) * q y
          ≤ (m * Qmin / ((151 / 100) * Qmax)) * q y :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hqy.le
        _ ≤ (m * Qmin / ((151 / 100) * Qmax)) * Qmax :=
            mul_le_mul_of_nonneg_left hqy_hi (by positivity)
        _ = m * Qmin / (151 / 100) := by field_simp [hQmax.ne']
        _ ≤ m * q x / (151 / 100) := by gcongr
        _ ≤ p x / deriv T x := by
            rw [div_le_div_iff₀ (by norm_num) hd_pos]
            have hpx_nn : 0 ≤ p x := le_trans (mul_nonneg hm.le hqx.le) hpx.1
            exact mul_le_mul hpx.1 hd.2 hd_pos.le hpx_nn
    · calc p x / deriv T x ≤ M * q x / (49 / 100) := by
            rw [div_le_div_iff₀ hd_pos (by norm_num)]
            exact mul_le_mul hpx.2 hd.1 (by norm_num) (mul_nonneg hM_pos.le hqx.le)
        _ ≤ M * Qmax / (49 / 100) := by gcongr
        _ = (M * Qmax / ((49 / 100) * Qmin)) * Qmin := by field_simp [hQmin.ne']
        _ ≤ (M * Qmax / ((49 / 100) * Qmin)) * q y :=
            mul_le_mul_of_nonneg_left hqy_lo (by positivity)
        _ ≤ max (M / (49 / 100)) (M * Qmax / ((49 / 100) * Qmin)) * q y :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hqy.le

private lemma fDiv_pushforward_eq {f q p T : ℝ → ℝ} (hT : IsMonotoneDiffeo T) :
    fDiv f q (pushforwardDensity p T) =
      ∫ x, f (p x / (q (T x) * deriv T x)) * (q (T x) * deriv T x) := by
  have hinv_left : ∀ x, Function.invFun T (T x) = x := Function.leftInverse_invFun hT.2.1.1
  unfold fDiv
  have himg : T '' Set.univ = Set.univ := Set.image_univ_of_surjective hT.2.1.2
  rw [← MeasureTheory.setIntegral_univ, ← himg]
  rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hT.1.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt)
    hT.2.1.1.injOn]
  simp only [MeasureTheory.setIntegral_univ, smul_eq_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  have hd : 0 < deriv T x := hT.2.2 x
  unfold pushforwardDensity
  rw [hinv_left x, abs_of_pos hd, div_div, mul_comm (deriv T x) (q (T x))]
  ring

private lemma w2Sq_nonneg (P P' : Measure ℝ) : 0 ≤ w2Sq P P' := by
  unfold w2Sq
  refine Real.sInf_nonneg ?_
  rintro c ⟨γ, _, _, rfl⟩
  exact integral_nonneg fun z => sq_nonneg _

private lemma w2Sq_pushforward_le {q p T : ℝ → ℝ} {B : ℝ}
    (hq : IsProbDensity2 q) (hp : IsAdmissibleDensity q p) (hT : IsMonotoneDiffeo T)
    (hdisp : ∀ x, |T x - x| ≤ B) :
    w2Sq (densityMeasure p) (densityMeasure (pushforwardDensity p T)) ≤ B ^ 2 := by
  have hp_int : Integrable p volume := integrable_of_admissible hq hp
  have hp_nonneg : ∀ x, 0 ≤ p x := by
    rcases hp.2.2 with ⟨m, _, hm, hbound⟩
    intro x
    exact le_trans (mul_nonneg hm.le (hq.2.1 x).le) (hbound x).1
  have hmap : Measure.map T (densityMeasure p) = densityMeasure (pushforwardDensity p T) :=
    map_densityMeasure_eq hT
  have hP_fin : IsFiniteMeasure (densityMeasure p) := by
    refine ⟨?_⟩
    unfold densityMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp_nonneg)).mp hp_int.hasFiniteIntegral
  have hP_univ : (densityMeasure p Set.univ).toReal = 1 := by
    unfold densityMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nonneg),
      hp.2.1, ENNReal.ofReal_one, ENNReal.toReal_one]
  set φ : ℝ → ℝ × ℝ := fun x => (x, T x)
  have hφ_cont : Continuous φ := continuous_id.prodMk hT.1.continuous
  set γ : Measure (ℝ × ℝ) := Measure.map φ (densityMeasure p)
  have hcouple : IsCoupling (densityMeasure p) (densityMeasure (pushforwardDensity p T)) γ := by
    refine ⟨?_, ?_⟩
    · dsimp [γ]
      rw [Measure.map_map continuous_fst.measurable hφ_cont.measurable]
      change Measure.map id (densityMeasure p) = densityMeasure p
      exact Measure.map_id
    · dsimp [γ]
      rw [Measure.map_map continuous_snd.measurable hφ_cont.measurable]
      exact hmap
  have hint_x : Integrable (fun x => (T x - x) ^ 2) (densityMeasure p) := by
    refine (integrable_const (B ^ 2)).mono'
      (((hT.1.continuous.sub continuous_id).pow 2).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (T x - x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hdisp x) 2
  have hmeas_sq : AEStronglyMeasurable (fun z : ℝ × ℝ => (z.2 - z.1) ^ 2) γ :=
    (by fun_prop : Continuous (fun z : ℝ × ℝ => (z.2 - z.1) ^ 2)).aestronglyMeasurable
  have hint_γ : Integrable (fun z : ℝ × ℝ => (z.2 - z.1) ^ 2) γ := by
    dsimp [γ]
    rw [integrable_map_measure hmeas_sq hφ_cont.measurable.aemeasurable]
    exact hint_x
  have hval : ∫ z, (z.2 - z.1) ^ 2 ∂γ = ∫ x, (T x - x) ^ 2 ∂(densityMeasure p) := by
    dsimp [γ]
    exact integral_map hφ_cont.measurable.aemeasurable hmeas_sq
  have hle_B : ∫ x, (T x - x) ^ 2 ∂(densityMeasure p) ≤ B ^ 2 := by
    calc ∫ x, (T x - x) ^ 2 ∂(densityMeasure p)
        ≤ ∫ _x, B ^ 2 ∂(densityMeasure p) := by
          refine integral_mono hint_x (integrable_const _) fun x => ?_
          rw [← sq_abs (T x - x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hdisp x) 2
      _ = (densityMeasure p Set.univ).toReal * B ^ 2 := by
          rw [integral_const, smul_eq_mul, Measure.real]
      _ = B ^ 2 := by rw [hP_univ, one_mul]
  have hmem : (∫ z, (z.2 - z.1) ^ 2 ∂γ) ∈
      { c : ℝ | ∃ γ' : Measure (ℝ × ℝ),
        IsCoupling (densityMeasure p) (densityMeasure (pushforwardDensity p T)) γ' ∧
        Integrable (fun z : ℝ × ℝ => (z.2 - z.1) ^ 2) γ' ∧
        c = ∫ z, (z.2 - z.1) ^ 2 ∂γ' } :=
    ⟨γ, hcouple, hint_γ, rfl⟩
  have hbdd : BddBelow { c : ℝ | ∃ γ' : Measure (ℝ × ℝ),
      IsCoupling (densityMeasure p) (densityMeasure (pushforwardDensity p T)) γ' ∧
      Integrable (fun z : ℝ × ℝ => (z.2 - z.1) ^ 2) γ' ∧
      c = ∫ z, (z.2 - z.1) ^ 2 ∂γ' } := by
    refine ⟨0, ?_⟩
    rintro c ⟨γ', _, _, rfl⟩
    exact integral_nonneg fun z => sq_nonneg _
  exact le_trans (csInf_le hbdd hmem) (by linarith)

/-! ### Part 6: Reverse direction (oscillatory lower bound and contradiction) -/

private lemma cos_ge_four_fifths_on_subinterval {k j : ℕ} (hk : 0 < k) {x : ℝ}
    (hx : x ∈ Set.Ico ((j : ℝ) / (k : ℝ)) (((j : ℝ) + 1 / 12) / (k : ℝ))) :
    (4 : ℝ) / 5 ≤ Real.cos (2 * Real.pi * (k : ℝ) * x) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpi : 0 < Real.pi := Real.pi_pos
  set θ := 2 * Real.pi * (k : ℝ) * x - 2 * Real.pi * (j : ℝ)
  have hcos : Real.cos (2 * Real.pi * (k : ℝ) * x) = Real.cos θ := by
    have : 2 * Real.pi * (k : ℝ) * x = θ + (j : ℤ) * (2 * Real.pi) := by
      dsimp [θ]; push_cast; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have hθ0 : 0 ≤ θ := by
    dsimp [θ]
    have : (j : ℝ) ≤ (k : ℝ) * x := (div_le_iff₀ hk').mp hx.1 |> fun h => by linarith
    nlinarith
  have hθ1 : θ ≤ Real.pi / 6 := by
    dsimp [θ]
    have : (k : ℝ) * x ≤ (j : ℝ) + 1 / 12 :=
      ((lt_div_iff₀ hk').mp hx.2).le |> fun h => by linarith
    nlinarith
  rw [hcos]
  have hmono : Real.cos (Real.pi / 6) ≤ Real.cos θ :=
    Real.strictAntiOn_cos.antitoneOn ⟨hθ0, by linarith⟩ ⟨by linarith, by linarith⟩ hθ1
  rw [Real.cos_pi_div_six] at hmono
  have hsqrt : (4 : ℝ) / 5 ≤ Real.sqrt 3 / 2 := by
    have : ((8 : ℝ) / 5) ^ 2 ≤ 3 := by norm_num
    have h2 : (8 : ℝ) / 5 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le this
    linarith
  exact le_trans hsqrt hmono

private lemma persp_osc_integral_lower_bound {f q : ℝ → ℝ} {c ρ Qmin : ℝ} {k : ℕ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hc : 0 < c) (hq : IsProbDensity2 q)
    (hρ : 0 < ρ) (hQmin : 0 < Qmin) (hq_min : ∀ x ∈ Set.Icc (-ρ) ρ, Qmin ≤ q x)
    (hk_pos : 0 < k) (hk_100 : 100 / (Real.pi * ρ) ≤ (k : ℝ)) (hk_rho : 16 / ρ ≤ (k : ℝ))
    (hΔ : 0 < (persp f c (2 / 3) + persp f c (4 / 3)) / 2 - persp f c 1)
    (hGk_int : IntegrableOn (fun x =>
      ((persp f c (1 + oscPsiDeriv ρ k x) + persp f c (1 - oscPsiDeriv ρ k x)) / 2 -
        persp f c 1) * q x) (Set.Icc (-ρ) ρ) volume) :
    ((persp f c (2 / 3) + persp f c (4 / 3)) / 2 - persp f c 1) * Qmin * ρ / 96 ≤
      ∫ x in Set.Icc (-ρ) ρ,
        ((persp f c (1 + oscPsiDeriv ρ k x) + persp f c (1 - oscPsiDeriv ρ k x)) / 2 -
          persp f c 1) * q x := by
  set Δ := (persp f c (2 / 3) + persp f c (4 / 3)) / 2 - persp f c 1
  set G_k : ℝ → ℝ := fun x =>
    ((persp f c (1 + oscPsiDeriv ρ k x) + persp f c (1 - oscPsiDeriv ρ k x)) / 2 -
      persp f c 1) * q x
  have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  set M : ℕ := Nat.floor ((k : ℝ) * ρ / 4) - 1
  have hM_ge : (k : ℝ) * ρ / 8 ≤ (M : ℝ) := by
    have hkρ : 4 ≤ (k : ℝ) * ρ / 4 := by
      have := (div_le_iff₀ hρ).mp hk_rho
      linarith
    have hfl : (k : ℝ) * ρ / 4 - 1 < (Nat.floor ((k : ℝ) * ρ / 4) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hfl_ge1 : 1 ≤ Nat.floor ((k : ℝ) * ρ / 4) := by
      have : (1 : ℝ) ≤ (k : ℝ) * ρ / 4 := by linarith
      exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr this).ne'
    have hM_cast : (M : ℝ) = (Nat.floor ((k : ℝ) * ρ / 4) : ℝ) - 1 := by
      dsimp [M]; simpa using Nat.cast_sub (R := ℝ) hfl_ge1
    linarith
  set I_j : ℕ → Set ℝ := fun j => Set.Ico ((j : ℝ) / (k : ℝ)) (((j : ℝ) + 1 / 12) / (k : ℝ))
  set S_k : Set ℝ := ⋃ j ∈ Finset.range M, I_j j
  have hSk_sub : S_k ⊆ Set.Icc (-ρ) ρ := by
    intro x hx
    simp only [S_k, Set.mem_iUnion, Finset.mem_range] at hx
    rcases hx with ⟨j, hj, hxj⟩
    have hj_le : (j : ℝ) + 1 ≤ (Nat.floor ((k : ℝ) * ρ / 4) : ℝ) := by
      have h1 : j + 1 ≤ Nat.floor ((k : ℝ) * ρ / 4) := by omega
      exact_mod_cast h1
    have hfl_le : (Nat.floor ((k : ℝ) * ρ / 4) : ℝ) ≤ (k : ℝ) * ρ / 4 :=
      Nat.floor_le (by positivity)
    have hlo : 0 ≤ x := le_trans (by positivity) hxj.1
    have hhi : x ≤ ρ / 4 := by
      have h1 : x ≤ ((j : ℝ) + 1) / (k : ℝ) := le_trans hxj.2.le (by gcongr; linarith)
      have h2 : ((j : ℝ) + 1) / (k : ℝ) ≤ ((k : ℝ) * ρ / 4) / (k : ℝ) := by gcongr; linarith
      have h3 : ((k : ℝ) * ρ / 4) / (k : ℝ) = ρ / 4 := by field_simp [hk_r.ne']
      linarith
    exact ⟨by linarith, by linarith⟩
  have hSk_meas : MeasurableSet S_k :=
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico
  have hDisj : (Finset.range M : Set ℕ).PairwiseDisjoint I_j := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
      have h3 : ((j₁ : ℝ) + 1 / 12) / (k : ℝ) ≤ (j₂ : ℝ) / (k : ℝ) := by gcongr; linarith
      linarith [hx₁.2, hx₂.1]
    · have hj : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
      have h3 : ((j₂ : ℝ) + 1 / 12) / (k : ℝ) ≤ (j₁ : ℝ) / (k : ℝ) := by gcongr; linarith
      linarith [hx₂.2, hx₁.1]
  have hGk_nonneg : ∀ x ∈ Set.Icc (-ρ) ρ, 0 ≤ G_k x := by
    intro x _
    dsimp [G_k]
    refine mul_nonneg ?_ (hq.2.1 x).le
    exact persp_midpoint_nonneg hf hc
      (lt_of_le_of_lt (oscPsiDeriv_abs_le hρ hk_pos hk_100 x) (by norm_num))
  have hGk_on_Sk : ∀ x ∈ S_k, Δ * Qmin ≤ G_k x := by
    intro x hx
    have hx_mem : x ∈ Set.Icc (-ρ) ρ := hSk_sub hx
    simp only [S_k, Set.mem_iUnion, Finset.mem_range] at hx
    rcases hx with ⟨j, hj, hxj⟩
    have hj_le : (j : ℝ) + 1 ≤ (Nat.floor ((k : ℝ) * ρ / 4) : ℝ) := by
      have h1 : j + 1 ≤ Nat.floor ((k : ℝ) * ρ / 4) := by omega
      exact_mod_cast h1
    have hfl_le : (Nat.floor ((k : ℝ) * ρ / 4) : ℝ) ≤ (k : ℝ) * ρ / 4 :=
      Nat.floor_le (by positivity)
    have hx_quarter : |x| ≤ ρ / 4 := by
      have hlo : 0 ≤ x := le_trans (by positivity) hxj.1
      have hhi : x ≤ ρ / 4 := by
        have h1 : x ≤ ((j : ℝ) + 1) / (k : ℝ) := le_trans hxj.2.le (by gcongr; linarith)
        have h2 : ((j : ℝ) + 1) / (k : ℝ) ≤ ((k : ℝ) * ρ / 4) / (k : ℝ) := by gcongr; linarith
        have h3 : ((k : ℝ) * ρ / 4) / (k : ℝ) = ρ / 4 := by field_simp [hk_r.ne']
        linarith
      rw [abs_of_nonneg hlo]
      exact hhi
    have heta : (225 : ℝ) / 256 ≤ bumpEta ρ x := bumpEta_ge_on_quarter hρ hx_quarter
    have hcos : (4 : ℝ) / 5 ≤ Real.cos (2 * Real.pi * (k : ℝ) * x) :=
      cos_ge_four_fifths_on_subinterval hk_pos hxj
    have hterm1 : |(1 / (4 * Real.pi * (k : ℝ))) * bumpEtaDeriv ρ x *
        Real.sin (2 * Real.pi * (k : ℝ) * x)| ≤ 1 / 100 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have h1 : (1 / (4 * Real.pi * (k : ℝ))) * (4 / ρ) ≤ 1 / 100 := by
        have hmul : 100 ≤ Real.pi * ρ * (k : ℝ) := by
          have := (div_le_iff₀ (mul_pos hpi hρ)).mp hk_100
          linarith
        have hsimp : (1 / (4 * Real.pi * (k : ℝ))) * (4 / ρ) = 1 / (Real.pi * ρ * (k : ℝ)) := by
          field_simp [hpi.ne', hρ.ne', hk_r.ne']
        rw [hsimp]
        exact one_div_le_one_div_of_le (by norm_num) hmul
      have hbd := bumpEtaDeriv_abs_le hρ (x := x)
      have hs := Real.abs_sin_le_one (2 * Real.pi * (k : ℝ) * x)
      have h4ρ : 0 ≤ 4 / ρ := by positivity
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * Real.pi * (k : ℝ)))]
      calc (1 / (4 * Real.pi * (k : ℝ))) * |bumpEtaDeriv ρ x| *
            |Real.sin (2 * Real.pi * (k : ℝ) * x)|
          ≤ (1 / (4 * Real.pi * (k : ℝ))) * (4 / ρ) * 1 := by gcongr
        _ ≤ 1 / 100 := by linarith
    have hderiv_ge : (1 : ℝ) / 3 ≤ oscPsiDeriv ρ k x := by
      unfold oscPsiDeriv
      have h1 := (abs_le.mp hterm1).1
      nlinarith
    have hgap : Δ ≤ (persp f c (1 + oscPsiDeriv ρ k x) +
        persp f c (1 - oscPsiDeriv ρ k x)) / 2 - persp f c 1 :=
      persp_gap_ge_of_abs_ge hf hc (le_trans hderiv_ge (le_abs_self _))
        (lt_of_le_of_lt (oscPsiDeriv_abs_le hρ hk_pos hk_100 x) (by norm_num))
    dsimp [G_k]
    exact mul_le_mul hgap (hq_min x hx_mem) hQmin.le (le_trans hΔ.le hgap)
  have hSk_fin : volume S_k ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hSk_sub) measure_Icc_lt_top).ne
  have hstep1 : ∫ x in S_k, Δ * Qmin ≤ ∫ x in S_k, G_k x :=
    setIntegral_mono_on (integrableOn_const (hs := hSk_fin))
      (hGk_int.mono_set hSk_sub) hSk_meas hGk_on_Sk
  have hstep2 : ∫ x in S_k, G_k x ≤ ∫ x in Set.Icc (-ρ) ρ, G_k x :=
    setIntegral_mono_set hGk_int (ae_restrict_of_forall_mem measurableSet_Icc hGk_nonneg)
      (Eventually.of_forall hSk_sub)
  have hconst_sum : ∫ x in S_k, (Δ * Qmin) = (M : ℝ) * (1 / (12 * (k : ℝ))) * (Δ * Qmin) := by
    rw [integral_biUnion_finset (Finset.range M) (fun _ _ => measurableSet_Ico) hDisj
      (fun j _ => integrableOn_const (hs := measure_Ico_lt_top.ne))]
    have heach : ∀ j ∈ Finset.range M,
        ∫ _x in I_j j, (Δ * Qmin) = (1 / (12 * (k : ℝ))) * (Δ * Qmin) := by
      intro j _
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico]
      have hlen : ((j : ℝ) + 1 / 12) / (k : ℝ) - (j : ℝ) / (k : ℝ) = 1 / (12 * (k : ℝ)) := by
        field_simp [hk_r.ne']; ring
      rw [hlen, ENNReal.toReal_ofReal (by positivity)]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hvol_ge : Δ * Qmin * ρ / 96 ≤ (M : ℝ) * (1 / (12 * (k : ℝ))) * (Δ * Qmin) := by
    have h1 : ρ / 96 ≤ (M : ℝ) * (1 / (12 * (k : ℝ))) := by
      have : ((k : ℝ) * ρ / 8) * (1 / (12 * (k : ℝ))) = ρ / 96 := by
        field_simp [hk_r.ne']; ring
      rw [← this]
      exact mul_le_mul_of_nonneg_right hM_ge (by positivity)
    nlinarith [mul_pos hΔ hQmin]
  linarith

private lemma fDiv_pointwise_approx_on_Icc {f q p₀ : ℝ → ℝ}
    {c ρ Qmin ε δ_h δ_q : ℝ} {k : ℕ}
    (hq : IsProbDensity2 q) (hρ : 0 < ρ)
    (hq_min : ∀ x ∈ Set.Icc (-ρ) ρ, Qmin ≤ q x)
    (hp₀_local : ∀ x, |x| ≤ ρ → p₀ x = c * q x)
    (hk_pos : 0 < k) (hk_100 : 100 / (Real.pi * ρ) ≤ (k : ℝ))
    (hk_dq : 1 / (4 * Real.pi * δ_q) < (k : ℝ))
    (hδ_h_pos : 0 < δ_h) (hδ_q_pos : 0 < δ_q)
    (hδ_h : ∀ J₁ ∈ Set.Icc (1 / 4 : ℝ) 2, ∀ J₂ ∈ Set.Icc (1 / 4 : ℝ) 2,
      dist J₁ J₂ < δ_h → dist (persp f c J₁) (persp f c J₂) < ε)
    (hδ_q : ∀ x ∈ Set.Icc (-ρ) ρ, ∀ y ∈ Set.Icc (-ρ) ρ,
      dist x y < δ_q → dist (q x) (q y) < min (Qmin / 4) (δ_h * Qmin / 4))
    (x : ℝ) (hx : x ∈ Set.Icc (-ρ) ρ) :
    ((persp f c (1 + oscPsiDeriv ρ k x) + persp f c (1 - oscPsiDeriv ρ k x)) / 2 -
      persp f c 1) * q x - ε * q x ≤
    (f (p₀ x / (q (transportMap ρ k 1 x) * deriv (transportMap ρ k 1) x)) *
        (q (transportMap ρ k 1 x) * deriv (transportMap ρ k 1) x) +
     f (p₀ x / (q (transportMap ρ k (-1) x) * deriv (transportMap ρ k (-1)) x)) *
        (q (transportMap ρ k (-1) x) * deriv (transportMap ρ k (-1)) x)) / 2 -
    f (p₀ x / q x) * q x := by
  have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hTp : IsMonotoneDiffeo (transportMap ρ k 1) :=
    isMonotoneDiffeo_transportMap hρ hk_pos hk_100 (by norm_num)
  have hTm : IsMonotoneDiffeo (transportMap ρ k (-1)) :=
    isMonotoneDiffeo_transportMap hρ hk_pos hk_100 (by norm_num)
  have hpx : p₀ x = c * q x := hp₀_local x (abs_le.mpr hx)
  have hqx : 0 < q x := hq.2.1 x
  have hqx_lo : Qmin ≤ q x := hq_min x hx
  set Jp := (q (transportMap ρ k 1 x) / q x) * deriv (transportMap ρ k 1) x
  set Jm := (q (transportMap ρ k (-1) x) / q x) * deriv (transportMap ρ k (-1)) x
  have hDx_persp :
      (f (p₀ x / (q (transportMap ρ k 1 x) * deriv (transportMap ρ k 1) x)) *
          (q (transportMap ρ k 1 x) * deriv (transportMap ρ k 1) x) +
       f (p₀ x / (q (transportMap ρ k (-1) x) * deriv (transportMap ρ k (-1)) x)) *
          (q (transportMap ρ k (-1) x) * deriv (transportMap ρ k (-1)) x)) / 2 -
      f (p₀ x / q x) * q x =
      ((persp f c Jp + persp f c Jm) / 2 - persp f c 1) * q x := by
    dsimp [persp, Jp, Jm]
    rw [hpx]
    have h1 : c * q x / (q (transportMap ρ k 1 x) * deriv (transportMap ρ k 1) x) =
        c / (q (transportMap ρ k 1 x) / q x * deriv (transportMap ρ k 1) x) := by
      field_simp [hqx.ne', (hq.2.1 (transportMap ρ k 1 x)).ne', (hTp.2.2 x).ne']
    have h2 : c * q x / (q (transportMap ρ k (-1) x) * deriv (transportMap ρ k (-1)) x) =
        c / (q (transportMap ρ k (-1) x) / q x * deriv (transportMap ρ k (-1)) x) := by
      field_simp [hqx.ne', (hq.2.1 (transportMap ρ k (-1) x)).ne', (hTm.2.2 x).ne']
    have h3 : c * q x / q x = c / 1 := by field_simp [hqx.ne']
    rw [h1, h2, h3]
    field_simp [hqx.ne']
  have hTp_mem : transportMap ρ k 1 x ∈ Set.Icc (-ρ) ρ := by
    have hstrict : StrictMono (transportMap ρ k 1) := strictMono_of_deriv_pos hTp.2.2
    have hlo : -ρ ≤ transportMap ρ k 1 x := by
      simpa [transportMap_eq_id hρ (by rw [abs_neg, abs_of_pos hρ] : ρ ≤ |-ρ|)] using
        hstrict.monotone hx.1
    have hhi : transportMap ρ k 1 x ≤ ρ := by
      simpa [transportMap_eq_id hρ (by rw [abs_of_pos hρ] : ρ ≤ |ρ|)] using
        hstrict.monotone hx.2
    exact ⟨hlo, hhi⟩
  have hTm_mem : transportMap ρ k (-1) x ∈ Set.Icc (-ρ) ρ := by
    have hstrict : StrictMono (transportMap ρ k (-1)) := strictMono_of_deriv_pos hTm.2.2
    have hlo : -ρ ≤ transportMap ρ k (-1) x := by
      simpa [transportMap_eq_id hρ (by rw [abs_neg, abs_of_pos hρ] : ρ ≤ |-ρ|)] using
        hstrict.monotone hx.1
    have hhi : transportMap ρ k (-1) x ≤ ρ := by
      simpa [transportMap_eq_id hρ (by rw [abs_of_pos hρ] : ρ ≤ |ρ|)] using
        hstrict.monotone hx.2
    exact ⟨hlo, hhi⟩
  have hstep_lt : 1 / (4 * Real.pi * (k : ℝ)) < δ_q := by
    have h1 : 1 < (k : ℝ) * (4 * Real.pi * δ_q) := (div_lt_iff₀ (by positivity)).mp hk_dq
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hdist_p : dist (transportMap ρ k 1 x) x < δ_q := by
    rw [Real.dist_eq]
    unfold transportMap
    have : |x + 1 * oscPsi ρ k x - x| = |oscPsi ρ k x| := by ring_nf
    rw [this]
    exact lt_of_le_of_lt (oscPsi_abs_le hk_pos x) hstep_lt
  have hdist_m : dist (transportMap ρ k (-1) x) x < δ_q := by
    rw [Real.dist_eq]
    unfold transportMap
    have : |x + -1 * oscPsi ρ k x - x| = |oscPsi ρ k x| := by
      rw [show x + -1 * oscPsi ρ k x - x = -oscPsi ρ k x by ring, abs_neg]
    rw [this]
    exact lt_of_le_of_lt (oscPsi_abs_le hk_pos x) hstep_lt
  have hq_close_p : |q (transportMap ρ k 1 x) - q x| < min (Qmin / 4) (δ_h * Qmin / 4) := by
    simpa [Real.dist_eq] using hδ_q (transportMap ρ k 1 x) hTp_mem x hx hdist_p
  have hq_close_m : |q (transportMap ρ k (-1) x) - q x| < min (Qmin / 4) (δ_h * Qmin / 4) := by
    simpa [Real.dist_eq] using hδ_q (transportMap ρ k (-1) x) hTm_mem x hx hdist_m
  have hdp_eq : deriv (transportMap ρ k 1) x = 1 + oscPsiDeriv ρ k x := by
    rw [(hasDerivAt_transportMap hρ hk_pos x).deriv, one_mul]
  have hdm_eq : deriv (transportMap ρ k (-1)) x = 1 - oscPsiDeriv ρ k x := by
    rw [(hasDerivAt_transportMap hρ hk_pos x).deriv]; ring
  have hdp_bdd := transportMap_deriv_bounds hρ hk_pos hk_100 (by norm_num : |(1 : ℝ)| = 1) x
  have hdm_bdd := transportMap_deriv_bounds hρ hk_pos hk_100 (by norm_num : |(-1 : ℝ)| = 1) x
  have hJp_dist : dist Jp (1 + oscPsiDeriv ρ k x) < δ_h := by
    rw [Real.dist_eq, ← hdp_eq]
    have heq : Jp - deriv (transportMap ρ k 1) x =
        ((q (transportMap ρ k 1 x) - q x) / q x) * deriv (transportMap ρ k 1) x := by
      dsimp [Jp]; field_simp [hqx.ne']
    rw [heq, abs_mul, abs_div, abs_of_pos hqx, abs_of_pos (hTp.2.2 x)]
    have h1 : |q (transportMap ρ k 1 x) - q x| < δ_h * Qmin / 4 :=
      lt_of_lt_of_le hq_close_p (min_le_right _ _)
    have h2 : |q (transportMap ρ k 1 x) - q x| / q x < δ_h / 4 := by
      rw [div_lt_iff₀ hqx]; nlinarith
    nlinarith [hdp_bdd.2]
  have hJm_dist : dist Jm (1 - oscPsiDeriv ρ k x) < δ_h := by
    rw [Real.dist_eq, ← hdm_eq]
    have heq : Jm - deriv (transportMap ρ k (-1)) x =
        ((q (transportMap ρ k (-1) x) - q x) / q x) * deriv (transportMap ρ k (-1)) x := by
      dsimp [Jm]; field_simp [hqx.ne']
    rw [heq, abs_mul, abs_div, abs_of_pos hqx, abs_of_pos (hTm.2.2 x)]
    have h1 : |q (transportMap ρ k (-1) x) - q x| < δ_h * Qmin / 4 :=
      lt_of_lt_of_le hq_close_m (min_le_right _ _)
    have h2 : |q (transportMap ρ k (-1) x) - q x| / q x < δ_h / 4 := by
      rw [div_lt_iff₀ hqx]; nlinarith
    nlinarith [hdm_bdd.2]
  have hJp_mem : Jp ∈ Set.Icc (1 / 4 : ℝ) 2 := by
    have h1 : |q (transportMap ρ k 1 x) - q x| < Qmin / 4 :=
      lt_of_lt_of_le hq_close_p (min_le_left _ _)
    have h2 : |q (transportMap ρ k 1 x) - q x| / q x ≤ 1 / 4 := by
      rw [div_le_iff₀ hqx]; linarith
    have h3 : |q (transportMap ρ k 1 x) / q x - 1| ≤ 1 / 4 := by
      rwa [show q (transportMap ρ k 1 x) / q x - 1 = (q (transportMap ρ k 1 x) - q x) / q x by
        field_simp [hqx.ne'], abs_div, abs_of_pos hqx]
    have h4 := abs_le.mp h3
    have hq_lo : (3 : ℝ) / 4 ≤ q (transportMap ρ k 1 x) / q x := by linarith [h4.1]
    have hq_hi : q (transportMap ρ k 1 x) / q x ≤ 5 / 4 := by linarith [h4.2]
    refine ⟨?_, ?_⟩
    · change (1 / 4 : ℝ) ≤ (q (transportMap ρ k 1 x) / q x) * deriv (transportMap ρ k 1) x
      calc (1 / 4 : ℝ) ≤ (3 / 4) * (49 / 100) := by norm_num
        _ ≤ (q (transportMap ρ k 1 x) / q x) * deriv (transportMap ρ k 1) x :=
          mul_le_mul hq_lo hdp_bdd.1 (by norm_num) (by linarith)
    · change (q (transportMap ρ k 1 x) / q x) * deriv (transportMap ρ k 1) x ≤ 2
      calc (q (transportMap ρ k 1 x) / q x) * deriv (transportMap ρ k 1) x
          ≤ (5 / 4) * (151 / 100) :=
            mul_le_mul hq_hi hdp_bdd.2 (by linarith [hdp_bdd.1]) (by norm_num)
        _ ≤ 2 := by norm_num
  have hJm_mem : Jm ∈ Set.Icc (1 / 4 : ℝ) 2 := by
    have h1 : |q (transportMap ρ k (-1) x) - q x| < Qmin / 4 :=
      lt_of_lt_of_le hq_close_m (min_le_left _ _)
    have h2 : |q (transportMap ρ k (-1) x) - q x| / q x ≤ 1 / 4 := by
      rw [div_le_iff₀ hqx]; linarith
    have h3 : |q (transportMap ρ k (-1) x) / q x - 1| ≤ 1 / 4 := by
      rwa [show q (transportMap ρ k (-1) x) / q x - 1 =
        (q (transportMap ρ k (-1) x) - q x) / q x by field_simp [hqx.ne'],
        abs_div, abs_of_pos hqx]
    have h4 := abs_le.mp h3
    have hq_lo : (3 : ℝ) / 4 ≤ q (transportMap ρ k (-1) x) / q x := by linarith [h4.1]
    have hq_hi : q (transportMap ρ k (-1) x) / q x ≤ 5 / 4 := by linarith [h4.2]
    refine ⟨?_, ?_⟩
    · change (1 / 4 : ℝ) ≤ (q (transportMap ρ k (-1) x) / q x) * deriv (transportMap ρ k (-1)) x
      calc (1 / 4 : ℝ) ≤ (3 / 4) * (49 / 100) := by norm_num
        _ ≤ (q (transportMap ρ k (-1) x) / q x) * deriv (transportMap ρ k (-1)) x :=
          mul_le_mul hq_lo hdm_bdd.1 (by norm_num) (by linarith)
    · change (q (transportMap ρ k (-1) x) / q x) * deriv (transportMap ρ k (-1)) x ≤ 2
      calc (q (transportMap ρ k (-1) x) / q x) * deriv (transportMap ρ k (-1)) x
          ≤ (5 / 4) * (151 / 100) :=
            mul_le_mul hq_hi hdm_bdd.2 (by linarith [hdm_bdd.1]) (by norm_num)
        _ ≤ 2 := by norm_num
  have hdp_mem : 1 + oscPsiDeriv ρ k x ∈ Set.Icc (1 / 4 : ℝ) 2 := by
    rw [← hdp_eq]; exact ⟨by linarith [hdp_bdd.1], by linarith [hdp_bdd.2]⟩
  have hdm_mem : 1 - oscPsiDeriv ρ k x ∈ Set.Icc (1 / 4 : ℝ) 2 := by
    rw [← hdm_eq]; exact ⟨by linarith [hdm_bdd.1], by linarith [hdm_bdd.2]⟩
  have hhp : |persp f c Jp - persp f c (1 + oscPsiDeriv ρ k x)| < ε := by
    simpa [Real.dist_eq] using hδ_h Jp hJp_mem (1 + oscPsiDeriv ρ k x) hdp_mem hJp_dist
  have hhm : |persp f c Jm - persp f c (1 - oscPsiDeriv ρ k x)| < ε := by
    simpa [Real.dist_eq] using hδ_h Jm hJm_mem (1 - oscPsiDeriv ρ k x) hdm_mem hJm_dist
  have hhp' := (abs_lt.mp hhp).1
  have hhm' := (abs_lt.mp hhm).1
  rw [hDx_persp]
  have hcomb : ((persp f c (1 + oscPsiDeriv ρ k x) + persp f c (1 - oscPsiDeriv ρ k x)) / 2 -
      persp f c 1) - ε ≤ (persp f c Jp + persp f c Jm) / 2 - persp f c 1 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcomb hqx.le
  linarith

private lemma integrable_fDiv_integrand {f q p : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hq : IsProbDensity2 q) (hp : IsAdmissibleDensity q p) :
    Integrable (fun x => f (p x / q x) * q x) volume := by
  have hf_cont_oi : ContinuousOn f (Set.Ioi 0) := by
    have := hf.continuousOn_interior
    rwa [interior_Ioi] at this
  rcases hp with ⟨hp_cont, _, m, M, hm, hbound⟩
  have hmeas : AEStronglyMeasurable (fun x => f (p x / q x) * q x) volume := by
    have hratio_cont : Continuous (fun x => p x / q x) :=
      hp_cont.div hq.1 (fun x => (hq.2.1 x).ne')
    have hfcomp : Continuous (fun x => f (p x / q x)) :=
      hf_cont_oi.comp_continuous hratio_cont fun x =>
        div_pos (lt_of_lt_of_le (mul_pos hm (hq.2.1 x)) (hbound x).1) (hq.2.1 x)
    exact (hfcomp.mul hq.1).aestronglyMeasurable
  have hcomp_bdd : ∃ C : ℝ, ∀ t ∈ Set.Icc m M, |f t| ≤ C := by
    by_cases hne : m ≤ M
    · obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hne)
        ((hf_cont_oi.mono fun t ht => lt_of_lt_of_le hm ht.1).abs)
      exact ⟨|f t₀|, fun t ht => ht₀ ht⟩
    · exact ⟨0, fun t ht => absurd (le_trans ht.1 ht.2) hne⟩
  rcases hcomp_bdd with ⟨C, hC⟩
  refine (hq.2.2.1.const_mul (max C 0)).mono' hmeas ?_
  filter_upwards with x
  have hqx := hq.2.1 x
  have hmem : p x / q x ∈ Set.Icc m M :=
    ⟨(le_div_iff₀ hqx).mpr (hbound x).1, (div_le_iff₀ hqx).mpr (hbound x).2⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hqx]
  exact mul_le_mul_of_nonneg_right (le_trans (hC _ hmem) (le_max_left _ _)) hqx.le

private lemma integrable_pullback_fDiv {f q p₀ T : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hq : IsProbDensity2 q) (hT : IsMonotoneDiffeo T)
    (hTadm : IsAdmissibleDensity q (pushforwardDensity p₀ T)) :
    Integrable (fun x => f (p₀ x / (q (T x) * deriv T x)) * (q (T x) * deriv T x)) volume := by
  have hinv_left : ∀ x, Function.invFun T (T x) = x := Function.leftInverse_invFun hT.2.1.1
  have h1 := (integrable_fDiv_integrand hf hq hTadm).integrableOn (s := Set.univ)
  have himg : T '' Set.univ = Set.univ := Set.image_univ_of_surjective hT.2.1.2
  rw [← himg] at h1
  have h2 := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hT.1.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt)
    hT.2.1.1.injOn _).mp h1
  rw [integrableOn_univ] at h2
  refine h2.congr (ae_of_all _ fun x => ?_)
  have hd : 0 < deriv T x := hT.2.2 x
  unfold pushforwardDensity
  simp only [smul_eq_mul]
  rw [hinv_left x, abs_of_pos hd, div_div, mul_comm (deriv T x) (q (T x))]
  ring

private lemma smooth_imp_affine {f q : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hq : IsProbDensity2 q)
    (hsmooth : ∃ μ : ℝ, IsW2GeodesicallySmooth f q μ) :
    ∃ a : ℝ, ∀ t : ℝ, 0 < t → f t = a * (t - 1) := by
  by_contra hnot
  rcases hsmooth with ⟨μ, hμ⟩
  obtain ⟨c, hc, hΔ⟩ := exists_strict_persp_gap hf hf1 hnot
  set Δ := (persp f c (2 / 3) + persp f c (4 / 3)) / 2 - persp f c 1
  obtain ⟨ρ, p₀, hρ, _, hp₀_adm, hp₀_local⟩ := exists_local_const_density hq hc
  obtain ⟨G, hG_lp, hG_ineq⟩ := hμ p₀ hp₀_adm
  have hp₀_int : Integrable p₀ volume := integrable_of_admissible hq hp₀_adm
  have hp₀_nonneg : ∀ x, 0 ≤ p₀ x := by
    rcases hp₀_adm.2.2 with ⟨m, _, hm, hbound⟩
    intro x
    exact le_trans (mul_nonneg hm.le (hq.2.1 x).le) (hbound x).1
  have hP₀_fin : IsFiniteMeasure (densityMeasure p₀) := by
    refine ⟨?_⟩
    unfold densityMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp₀_nonneg)).mp hp₀_int.hasFiniteIntegral
  obtain ⟨x_min, _, hq_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by linarith : -ρ ≤ ρ)) hq.1.continuousOn
  set Qmin := q x_min
  have hQmin : 0 < Qmin := hq.2.1 x_min
  have hpersp_cont : ContinuousOn (persp f c) (Set.Icc (1 / 4 : ℝ) 2) := by
    have hcont_oi : ContinuousOn (persp f c) (Set.Ioi 0) := by
      have := (persp_convexOn hf hc).continuousOn_interior
      rwa [interior_Ioi] at this
    exact hcont_oi.mono fun J hJ => lt_of_lt_of_le (by norm_num) hJ.1
  have hpersp_uc : UniformContinuousOn (persp f c) (Set.Icc (1 / 4 : ℝ) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hpersp_cont
  have hqIcc_pos : 0 < ∫ x in Set.Icc (-ρ) ρ, q x := by
    have h1 : ∫ x in Set.Icc (-ρ) ρ, Qmin ≤ ∫ x in Set.Icc (-ρ) ρ, q x :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hq.2.2.1.integrableOn measurableSet_Icc (fun x hx => hq_min hx)
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)] at h1
    nlinarith
  set ε := (Δ * Qmin * ρ / 192) / (∫ x in Set.Icc (-ρ) ρ, q x)
  have hε : 0 < ε := by positivity
  rw [Metric.uniformContinuousOn_iff] at hpersp_uc
  obtain ⟨δ_h, hδ_h_pos, hδ_h⟩ := hpersp_uc ε hε
  have hq_uc : UniformContinuousOn q (Set.Icc (-ρ) ρ) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hq.1.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hq_uc
  have hη_q : 0 < min (Qmin / 4) (δ_h * Qmin / 4) := lt_min (by positivity) (by positivity)
  obtain ⟨δ_q, hδ_q_pos, hδ_q⟩ := hq_uc _ hη_q
  set μ_pos := max μ 0
  have hμ_pos : 0 ≤ μ_pos := le_max_right _ _
  have htarget_pos : 0 < Δ * Qmin * ρ / 192 := by positivity
  obtain ⟨k, hk_big⟩ := exists_nat_gt
    (max (max (100 / (Real.pi * ρ)) (1 / (4 * Real.pi * δ_q)))
      (max (16 / ρ) (Real.sqrt (μ_pos / (Δ * Qmin * ρ / 192)) + 1)))
  have hk_100 : 100 / (Real.pi * ρ) ≤ (k : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk_big.le
  have hk_pos : 0 < k := by
    have : (0 : ℝ) < (k : ℝ) :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 100 / (Real.pi * ρ)) hk_100
    exact Nat.cast_pos.mp this
  have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hk_dq : 1 / (4 * Real.pi * δ_q) < (k : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hk_big
  have hk_rho : 16 / ρ ≤ (k : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk_big.le
  have hk_mu : Real.sqrt (μ_pos / (Δ * Qmin * ρ / 192)) < (k : ℝ) := by
    have := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hk_big
    linarith
  have hTp : IsMonotoneDiffeo (transportMap ρ k 1) :=
    isMonotoneDiffeo_transportMap hρ hk_pos hk_100 (by norm_num)
  have hTm : IsMonotoneDiffeo (transportMap ρ k (-1)) :=
    isMonotoneDiffeo_transportMap hρ hk_pos hk_100 (by norm_num)
  have hp_p_adm : IsAdmissibleDensity q (pushforwardDensity p₀ (transportMap ρ k 1)) :=
    isAdmissible_pushforward hρ hq hp₀_adm hTp (fun x hx => transportMap_eq_id hρ hx)
      (fun x => transportMap_deriv_bounds hρ hk_pos hk_100 (by norm_num) x)
  have hp_m_adm : IsAdmissibleDensity q (pushforwardDensity p₀ (transportMap ρ k (-1))) :=
    isAdmissible_pushforward hρ hq hp₀_adm hTm (fun x hx => transportMap_eq_id hρ hx)
      (fun x => transportMap_deriv_bounds hρ hk_pos hk_100 (by norm_num) x)
  have hineq_p := hG_ineq _ _ hp_p_adm hTp (map_densityMeasure_eq hTp)
  have hineq_m := hG_ineq _ _ hp_m_adm hTm (map_densityMeasure_eq hTm)
  have hgrad_cancel :
      (∫ x, G x * (transportMap ρ k 1 x - x) ∂(densityMeasure p₀)) +
      (∫ x, G x * (transportMap ρ k (-1) x - x) ∂(densityMeasure p₀)) = 0 := by
    have hpsi_lp : MemLp (oscPsi ρ k) 2 (densityMeasure p₀) := by
      refine MemLp.of_bound (contDiff_oscPsi hρ hk_pos).continuous.aestronglyMeasurable
        (1 / (4 * Real.pi * (k : ℝ))) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs]
      exact oscPsi_abs_le hk_pos x
    have _ : Integrable (fun x => G x * oscPsi ρ k x) (densityMeasure p₀) :=
      hG_lp.integrable_mul hpsi_lp
    have h1 : ∀ x, G x * (transportMap ρ k 1 x - x) = G x * oscPsi ρ k x := fun x => by
      unfold transportMap; ring
    have h2 : ∀ x, G x * (transportMap ρ k (-1) x - x) = -(G x * oscPsi ρ k x) := fun x => by
      unfold transportMap; ring
    simp_rw [h1, h2]
    rw [integral_neg, add_neg_cancel]
  have hw2_p : w2Sq (densityMeasure p₀)
      (densityMeasure (pushforwardDensity p₀ (transportMap ρ k 1))) ≤
      (1 / (4 * Real.pi * (k : ℝ))) ^ 2 :=
    w2Sq_pushforward_le hq hp₀_adm hTp fun x => by
      unfold transportMap; simpa using oscPsi_abs_le hk_pos x
  have hw2_m : w2Sq (densityMeasure p₀)
      (densityMeasure (pushforwardDensity p₀ (transportMap ρ k (-1)))) ≤
      (1 / (4 * Real.pi * (k : ℝ))) ^ 2 :=
    w2Sq_pushforward_le hq hp₀_adm hTm fun x => by
      unfold transportMap
      rw [show x + -1 * oscPsi ρ k x - x = -oscPsi ρ k x by ring, abs_neg]
      exact oscPsi_abs_le hk_pos x
  have hupper : (fDiv f q (pushforwardDensity p₀ (transportMap ρ k 1)) +
      fDiv f q (pushforwardDensity p₀ (transportMap ρ k (-1)))) / 2 - fDiv f q p₀ ≤
      (μ_pos / 2) * (1 / (4 * Real.pi * (k : ℝ))) ^ 2 := by
    have h1 : (μ / 2) * w2Sq (densityMeasure p₀)
          (densityMeasure (pushforwardDensity p₀ (transportMap ρ k 1))) ≤
        (μ_pos / 2) * (1 / (4 * Real.pi * (k : ℝ))) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left μ 0]) (w2Sq_nonneg _ _))
        (mul_le_mul_of_nonneg_left hw2_p (by linarith))
    have h2 : (μ / 2) * w2Sq (densityMeasure p₀)
          (densityMeasure (pushforwardDensity p₀ (transportMap ρ k (-1)))) ≤
        (μ_pos / 2) * (1 / (4 * Real.pi * (k : ℝ))) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left μ 0]) (w2Sq_nonneg _ _))
        (mul_le_mul_of_nonneg_left hw2_m (by linarith))
    linarith
  have hint_p0 := integrable_fDiv_integrand hf hq hp₀_adm
  have hint_pp := integrable_pullback_fDiv hf hq hTp hp_p_adm
  have hint_pm := integrable_pullback_fDiv hf hq hTm hp_m_adm
  set D_x : ℝ → ℝ := fun x =>
    (f (p₀ x / (q (transportMap ρ k 1 x) * deriv (transportMap ρ k 1) x)) *
        (q (transportMap ρ k 1 x) * deriv (transportMap ρ k 1) x) +
     f (p₀ x / (q (transportMap ρ k (-1) x) * deriv (transportMap ρ k (-1)) x)) *
        (q (transportMap ρ k (-1) x) * deriv (transportMap ρ k (-1)) x)) / 2 -
    f (p₀ x / q x) * q x
  have hsum_int : Integrable (fun x =>
      (f (p₀ x / (q (transportMap ρ k 1 x) * deriv (transportMap ρ k 1) x)) *
          (q (transportMap ρ k 1 x) * deriv (transportMap ρ k 1) x) +
       f (p₀ x / (q (transportMap ρ k (-1) x) * deriv (transportMap ρ k (-1)) x)) *
          (q (transportMap ρ k (-1) x) * deriv (transportMap ρ k (-1)) x)) / 2) volume :=
    (hint_pp.add hint_pm).div_const 2
  have hDx_int : Integrable D_x volume := hsum_int.sub hint_p0
  have hdiff_eq : (fDiv f q (pushforwardDensity p₀ (transportMap ρ k 1)) +
      fDiv f q (pushforwardDensity p₀ (transportMap ρ k (-1)))) / 2 - fDiv f q p₀ =
      ∫ x in Set.Icc (-ρ) ρ, D_x x := by
    rw [fDiv_pushforward_eq hTp, fDiv_pushforward_eq hTm]
    unfold fDiv
    rw [← integral_add hint_pp hint_pm, ← integral_div, ← integral_sub hsum_int hint_p0]
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Set.Icc (-ρ) ρ
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have habs : ρ ≤ |x| := by
        by_contra hlt
        push Not at hlt
        exact hx (abs_le.mp hlt.le)
      have hTp_id : transportMap ρ k 1 x = x := transportMap_eq_id hρ habs
      have hTm_id : transportMap ρ k (-1) x = x := transportMap_eq_id hρ habs
      have hTp_d : deriv (transportMap ρ k 1) x = 1 := by
        rw [(hasDerivAt_transportMap hρ hk_pos x).deriv, oscPsiDeriv_eq_zero hρ habs,
          mul_zero, add_zero]
      have hTm_d : deriv (transportMap ρ k (-1)) x = 1 := by
        rw [(hasDerivAt_transportMap hρ hk_pos x).deriv, oscPsiDeriv_eq_zero hρ habs,
          mul_zero, add_zero]
      dsimp [D_x]
      rw [hTp_id, hTm_id, hTp_d, hTm_d, mul_one]
      ring
  set G_k : ℝ → ℝ := fun x =>
    ((persp f c (1 + oscPsiDeriv ρ k x) + persp f c (1 - oscPsiDeriv ρ k x)) / 2 -
      persp f c 1) * q x
  have hGk_int : IntegrableOn G_k (Set.Icc (-ρ) ρ) volume := by
    have hcd : Continuous (oscPsiDeriv ρ k) := by
      unfold oscPsiDeriv bumpEtaDeriv bumpEta; fun_prop
    have hp1 : ContinuousOn (fun x => persp f c (1 + oscPsiDeriv ρ k x)) (Set.Icc (-ρ) ρ) :=
      hpersp_cont.comp (continuous_const.add hcd).continuousOn fun x _ => by
        have hb := abs_le.mp (oscPsiDeriv_abs_le hρ hk_pos hk_100 x)
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hp2 : ContinuousOn (fun x => persp f c (1 - oscPsiDeriv ρ k x)) (Set.Icc (-ρ) ρ) :=
      hpersp_cont.comp (continuous_const.sub hcd).continuousOn fun x _ => by
        have hb := abs_le.mp (oscPsiDeriv_abs_le hρ hk_pos hk_100 x)
        exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
    exact ((((hp1.add hp2).div_const 2).sub continuousOn_const).mul
      hq.1.continuousOn).integrableOn_Icc
  have hInt_Gk_ge : Δ * Qmin * ρ / 96 ≤ ∫ x in Set.Icc (-ρ) ρ, G_k x :=
    persp_osc_integral_lower_bound hf hc hq hρ hQmin (fun x hx => hq_min hx)
      hk_pos hk_100 hk_rho hΔ hGk_int
  have hlower : Δ * Qmin * ρ / 192 ≤
      (fDiv f q (pushforwardDensity p₀ (transportMap ρ k 1)) +
        fDiv f q (pushforwardDensity p₀ (transportMap ρ k (-1)))) / 2 - fDiv f q p₀ := by
    rw [hdiff_eq]
    have hmono : ∫ x in Set.Icc (-ρ) ρ, (G_k x - ε * q x) ≤ ∫ x in Set.Icc (-ρ) ρ, D_x x :=
      setIntegral_mono_on (hGk_int.sub (hq.2.2.1.integrableOn.const_mul ε))
        hDx_int.integrableOn measurableSet_Icc (fun x hx =>
          fDiv_pointwise_approx_on_Icc hq hρ (fun y hy => hq_min hy) hp₀_local
            hk_pos hk_100 hk_dq hδ_h_pos hδ_q_pos hδ_h hδ_q x hx)
    rw [integral_sub hGk_int (hq.2.2.1.integrableOn.const_mul ε), integral_const_mul] at hmono
    have hε_eq : ε * ∫ x in Set.Icc (-ρ) ρ, q x = Δ * Qmin * ρ / 192 := by
      dsimp [ε]
      exact div_mul_cancel₀ _ hqIcc_pos.ne'
    linarith
  have hfinal : Δ * Qmin * ρ / 192 ≤ (μ_pos / 2) * (1 / (4 * Real.pi * (k : ℝ))) ^ 2 :=
    le_trans hlower hupper
  have hpi_ge : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
  have hstrict_lt : (μ_pos / 2) * (1 / (4 * Real.pi * (k : ℝ))) ^ 2 < Δ * Qmin * ρ / 192 := by
    have h1 : (1 / (4 * Real.pi * (k : ℝ))) ^ 2 ≤ 1 / (k : ℝ) ^ 2 := by
      rw [one_div_pow]
      refine one_div_le_one_div_of_le (sq_pos_of_pos hk_r) ?_
      have hle_k : (k : ℝ) ≤ 4 * Real.pi * (k : ℝ) :=
        le_mul_of_one_le_left hk_r.le hpi_ge
      exact pow_le_pow_left₀ hk_r.le hle_k 2
    have h2 : μ_pos / (Δ * Qmin * ρ / 192) < (k : ℝ) ^ 2 := by
      have := pow_lt_pow_left₀ hk_mu (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at this
    have h3 : μ_pos < (Δ * Qmin * ρ / 192) * (k : ℝ) ^ 2 := by
      linarith [(div_lt_iff₀ htarget_pos).mp h2]
    have h4 : μ_pos * (1 / (k : ℝ) ^ 2) < Δ * Qmin * ρ / 192 := by
      rw [mul_one_div, div_lt_iff₀ (sq_pos_of_pos hk_r)]
      exact h3
    calc (μ_pos / 2) * (1 / (4 * Real.pi * (k : ℝ))) ^ 2
        ≤ (μ_pos / 2) * (1 / (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ μ_pos * (1 / (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (one_div_nonneg.mpr (sq_nonneg (k : ℝ)))
      _ < Δ * Qmin * ρ / 192 := h4
  linarith

end MO322809Proof

theorem OMA.solution : type_of% @OMA.S_mo_322809.main := by
  intro f q hf hf1 hq
  exact ⟨MO322809Proof.smooth_imp_affine hf hf1 hq, MO322809Proof.affine_imp_smooth hq⟩
