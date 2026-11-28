import OMAStatements.S_oeis_a247335
import Mathlib

namespace OMA.ProofA247335

open OMA.S_oeis_a247335 PowerSeries

noncomputable def center (t : ℝ) : ℝ := 2 * (t - 1) / (3 * (t + 1))
noncomputable def radius (t : ℝ) : ℝ := 4 * t / (t + 1)^2

lemma radius_of_inscribed {x y r : ℝ} (h : Inscribed x y r) :
    r = 1 - (3*x/2)^2 := by
  rcases h with ⟨_, hy, _, _, _, hd⟩
  rw [hy] at hd
  nlinarith only [hd]

lemma radius_center (t : ℝ) (ht : 0 < t) :
    radius t = 1 - (3 * center t / 2)^2 := by
  have ht' : t + 1 ≠ 0 := by linarith
  unfold radius center
  field_simp [ht'] <;> ring

lemma parameterize {x y r : ℝ} (h : Inscribed x y r) :
    ∃ t : ℝ, 0 < t ∧ x = center t ∧ y = r ∧ r = radius t := by
  have hr := radius_of_inscribed h
  rcases h with ⟨hp, hy, hl, hu, _, _⟩
  have hminus : 0 < 1 - 3*x/2 := by
    have hn : 0 ≤ 1 - 3*x/2 := by linarith
    rcases hn.eq_or_lt with hz | hpos
    · exfalso
      have hx : 3*x/2 = 1 := by linarith
      rw [hx] at hr
      norm_num at hr
      linarith
    · exact hpos
  have hplus : 0 < 1 + 3*x/2 := by
    have hn : 0 ≤ 1 + 3*x/2 := by linarith
    rcases hn.eq_or_lt with hz | hpos
    · exfalso
      have hx : 3*x/2 = -1 := by linarith
      rw [hx] at hr
      norm_num at hr
      linarith
    · exact hpos
  have hdiff : 0 < 2 - 3*x := by linarith
  let t : ℝ := (2 + 3*x) / (2 - 3*x)
  have ht : 0 < t := div_pos (by linarith) hdiff
  have hden : 3 * (t + 1) ≠ 0 := by positivity
  have ht_mul : t * (2 - 3*x) = 2 + 3*x := by
    dsimp [t]
    exact div_mul_cancel₀ _ (ne_of_gt hdiff)
  have hx : x = center t := by
    unfold center
    apply (eq_div_iff hden).2
    linear_combination -ht_mul
  refine ⟨t, ht, hx, hy, ?_⟩
  rw [radius_center t ht, ← hx]
  exact hr

lemma inscribed_parameter (t : ℝ) (ht : 0 < t) :
    Inscribed (center t) (radius t) (radius t) := by
  have hd : 0 < 3 * (t + 1) := by positivity
  have hr := radius_center t ht
  refine ⟨by unfold radius; positivity, rfl, ?_, ?_, ?_, ?_⟩
  · unfold center
    apply (le_div_iff₀ hd).2
    linarith
  · unfold center
    apply (div_le_iff₀ hd).2
    linarith
  · nlinarith only [hr, sq_nonneg (3 * center t / 2)]
  · nlinarith only [hr]

lemma center_eq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : center s = center t) : s = t := by
  have hs' : s + 1 ≠ 0 := by linarith
  have ht' : t + 1 ≠ 0 := by linarith
  unfold center at h
  field_simp [hs', ht'] at h
  nlinarith only [h]

lemma gap (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (center s - center t)^2 = 4 * radius s * radius t ↔ s^2 + t^2 = 38*s*t := by
  have hs' : s + 1 ≠ 0 := by linarith
  have ht' : t + 1 ≠ 0 := by linarith
  let den := (s + 1)^2 * (t + 1)^2
  have hden : den ≠ 0 := mul_ne_zero (pow_ne_zero 2 hs') (pow_ne_zero 2 ht')
  have hleft : (center s - center t)^2 = ((16/9 : ℝ)*(s-t)^2)/den := by
    unfold center den
    field_simp [hs', ht'] <;> ring
  have hright : 4 * radius s * radius t = (64*s*t)/den := by
    unfold radius den
    field_simp [hs', ht'] <;> ring
  rw [hleft, hright, div_left_inj' hden]
  constructor <;> intro h <;> nlinarith only [h]

lemma inverse_radius (t : ℝ) (ht : 0 < t) :
    1 / radius t = (t + t⁻¹ + 2) / 4 := by
  have ht' : t + 1 ≠ 0 := by linarith
  unfold radius
  field_simp [ne_of_gt ht, ht'] <;> ring

lemma existence : ∃ u v R : ℕ → ℝ, IsChain u v R := by
  let d : ℝ := 19 + 6 * Real.sqrt 10
  have hd : 1 < d := by
    dsimp [d]
    linarith [Real.sqrt_nonneg (10 : ℝ)]
  have hq : d^2 + 1 = 38*d := by
    dsimp [d]
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)]
  let t : ℕ → ℝ := fun n => d^n
  have ht (n : ℕ) : 0 < t n := pow_pos (by linarith : 0 < d) n
  have inc (n : ℕ) : t n < t (n+1) := by
    change d^n < d^(n+1)
    rw [pow_succ]
    nlinarith only [mul_pos (ht n) (by linarith : 0 < d - 1)]
  refine ⟨fun n => center (t n), fun n => radius (t n), fun n => radius (t n), ?_, ?_, ?_, ?_⟩
  · intro n
    exact inscribed_parameter (t n) (ht n)
  · norm_num [radius, t]
  · intro n
    refine ⟨?_, Or.inl ?_⟩
    · intro h
      exact (ne_of_gt (inc n)) (center_eq (ht (n+1)) (ht n) (congrArg Prod.fst h))
    · have hs : (t (n+1))^2 + (t n)^2 = 38 * t (n+1) * t n := by
        dsimp [t]
        rw [pow_succ d n]
        linear_combination (d^n)^2 * hq
      have he := (gap (t (n+1)) (t n) (ht _) (ht _)).mpr hs
      nlinarith only [he]
  · intro n h
    have he := center_eq (ht (n+2)) (ht n) (congrArg Prod.fst h)
    exact (ne_of_gt (lt_trans (inc n) (inc (n+1)))) he

lemma curvature_rules (u v R : ℕ → ℝ) (h : IsChain u v R) :
    1 / R 0 = 1 ∧ 1 / R 1 = 10 ∧ 1 / R 2 = 361 ∧
      (∀ n, 3 ≤ n → 1 / R n = 39*(1/R (n-1)) - 39*(1/R (n-2)) + 1/R (n-3)) := by
  rcases h with ⟨hi, hR0, htch, hforward⟩
  choose t ht hx hy hr using fun n => parameterize (hi n)
  have hd (n : ℕ) : (u (n+1) - u n)^2 = 4*R (n+1)*R n := by
    rcases htch n with ⟨hne, he | he⟩
    · rw [hy (n+1), hy n] at he
      nlinarith only [he]
    · rw [hy (n+1), hy n] at he
      have hu : u (n+1) = u n := by
        by_contra hneq
        nlinarith only [he, sq_pos_of_ne_zero (sub_ne_zero.mpr hneq)]
      have hrad : R (n+1) = R n := by
        rw [radius_of_inscribed (hi (n+1)), radius_of_inscribed (hi n), hu]
      exact (hne (by rw [hy (n+1), hy n, hrad, hu])).elim
  have hq (n : ℕ) : (t (n+1))^2 + (t n)^2 = 38*t (n+1)*t n := by
    apply (gap (t (n+1)) (t n) (ht _) (ht _)).mp
    rw [← hx (n+1), ← hx n, ← hr (n+1), ← hr n]
    exact hd n
  have hne (n : ℕ) : t (n+2) ≠ t n := by
    intro he
    apply hforward n
    rw [hy (n+2), hy n, hx (n+2), hx n, hr (n+2), hr n, he]
  have hadd (n : ℕ) : t (n+2) + t n = 38*t (n+1) := by
    have hzero : (t (n+2) - t n) * (t (n+2) + t n - 38*t (n+1)) = 0 := by
      linear_combination hq (n+1) - hq n
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (hne n)))
  have hprod (n : ℕ) : t (n+2)*t n = (t (n+1))^2 := by
    linear_combination t n * hadd n - hq n
  have hinv (n : ℕ) : (t (n+2))⁻¹ + (t n)⁻¹ = 38 * (t (n+1))⁻¹ := by
    field_simp [ne_of_gt (ht n), ne_of_gt (ht (n+1)), ne_of_gt (ht (n+2))]
    linear_combination t (n+1) * hadd n - 38 * hprod n
  have hform (n : ℕ) : 1 / R n = (t n + (t n)⁻¹ + 2) / 4 := by
    rw [hr n, inverse_radius (t n) (ht n)]
  have hrec (n : ℕ) : 1/R (n+2) - 38*(1/R (n+1)) + 1/R n = -18 := by
    rw [hform (n+2), hform (n+1), hform n]
    linear_combination (1/4 : ℝ) * hadd n + (1/4 : ℝ) * hinv n
  have ht0 : t 0 = 1 := by
    have he := hr 0
    rw [hR0, radius] at he
    field_simp [show t 0 + 1 ≠ 0 by linarith [ht 0]] at he
    by_contra hn
    nlinarith only [he, sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  have hfirst : t 1 + (t 1)⁻¹ = 38 := by
    have he := hq 0
    norm_num [ht0] at he
    field_simp [ne_of_gt (ht 1)]
    nlinarith only [he]
  have h0 : 1 / R 0 = 1 := by rw [hR0, div_one]
  have h1 : 1 / R 1 = 10 := by rw [hform]; linarith only [hfirst]
  have h2 : 1 / R 2 = 361 := by
    have hh := hrec 0
    change 1/R 2 - 38*(1/R 1) + 1/R 0 = -18 at hh
    linarith only [hh, h0, h1]
  refine ⟨h0, h1, h2, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n-3, by omega⟩
  change 1/R (m+3) = 39*(1/R (m+2)) - 39*(1/R (m+1)) + 1/R m
  linear_combination hrec (m+1) - hrec m

lemma generating (a : ℕ → ℝ) (h0 : a 0 = 1) (h1 : a 1 = 10) (h2 : a 2 = 361)
    (hr : ∀ n, 3 ≤ n → a n = 39*a (n-1) - 39*a (n-2) + a (n-3)) :
    PowerSeries.mk a * ((X - 1) * (X^2 - 38*X + 1)) = -(10*X^2 - 29*X + 1) := by
  let p : PowerSeries ℝ := PowerSeries.mk a
  change p * ((X - 1) * (X^2 - 38*X + 1)) = -(10*X^2 - 29*X + 1)
  have hexpand : p * ((X - 1) * (X^2 - 38*X + 1)) =
      p * X^3 - (C (39 : ℝ)*p) * X^2 + (C (39 : ℝ)*p) * X^1 - p := by
    simp only [map_ofNat]
    ring
  have hright : -(10*X^2 - 29*X + 1 : PowerSeries ℝ) = -(X^2*C (10 : ℝ) - X*C (29 : ℝ) + 1) := by
    simp only [map_ofNat]
    ring
  rw [hexpand, hright]
  simp only [pow_one]
  apply PowerSeries.ext
  intro n
  have hs (q : PowerSeries ℝ) : (coeff n) (q * X) = if 1 ≤ n then (coeff (n-1)) q else 0 := by
    simpa only [pow_one] using PowerSeries.coeff_mul_X_pow' q 1 n
  dsimp [p]
  simp only [map_add, map_sub, map_neg, PowerSeries.coeff_mul_X_pow', hs,
    PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_X,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_one]
  rcases n with _ | _ | _ | n
  · norm_num [h0]
  · norm_num [h0, h1]
  · norm_num [h0, h1, h2]
  · have h := hr (n+3) (by omega)
    have h1' : 1 ≤ n.succ.succ.succ := by omega
    have h2' : 2 ≤ n.succ.succ.succ := by omega
    have h3' : 3 ≤ n.succ.succ.succ := by omega
    simp only [if_pos h1', if_pos h2', if_pos h3', Nat.succ_ne_zero, if_false,
      show n.succ.succ.succ ≠ 1 by omega, show n.succ.succ.succ ≠ 2 by omega,
      zero_mul, sub_zero, add_zero, neg_zero]
    change a n - 39*a (n+1) + 39*a (n+2) - a (n+3) = 0
    change a (n+3) = 39*a (n+2) - 39*a (n+1) + a n at h
    linarith only [h]

end OMA.ProofA247335

open OMA.S_oeis_a247335 OMA.ProofA247335 in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a247335.main := by
  refine ⟨existence, ?_⟩
  intro u v R h
  rcases curvature_rules u v R h with ⟨h0, h1, h2, hr⟩
  exact ⟨hr, generating (fun n => 1 / R n) h0 h1 h2 hr⟩
