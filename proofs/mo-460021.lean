import OMAStatements.S_mo_460021
import Mathlib

-- Problem: mo-460021, longest circular arc in a convex polygon (MathOverflow 460021, Nandakumar R).
-- Upstream: statements/mo-460021.lean (declaration OMA.S_mo_460021.main), formalized by @davidNbreslauer.
-- Credit: @timlantin (AI-assisted: proof found and formalized with Claude Code)
--
-- Proof idea.  The region is convex, closed and bounded.  (1) Existence: a longest chord pq exists by
-- compactness, and a flat arc through a triangle pqW beats it, so near-optimal arcs have bounded radius
-- and angle bounded below; the admissible parameters then form a compact set.  (2) A strict major arc
-- has a convex hull containing a full circle of radius r(1 - cos a)/2, which is longer (Jordan).
-- (3) Chord data correspond to arcs through cheb (cos b) m = cos (m b); sin x >= x - x^3/6.
-- (4) In the thin triangle an arc ending at a base corner has half-angle at most arctan(1/4) and
-- chord at most 8, hence length < 8.081; one ending at the apex has length <= pi sqrt(17)/2; a full
-- circle has length <= pi; an explicit arc of half-angle 1/4 tangent to both legs is longer than 8.081.

namespace OMA.P460021
open OMA.S_mo_460021 Real

def Conv3 (P : Point → Prop) : Prop :=
  ∀ x y z : Point, P x → P y → P z → ∀ s t w : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ w → s + t + w = 1 →
    P (s*x.1 + t*y.1 + w*z.1, s*x.2 + t*y.2 + w*z.2)

lemma conv2 {P : Point → Prop} (h : Conv3 P) {x y : Point} (hx : P x) (hy : P y) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) : P (s*x.1 + t*y.1, s*x.2 + t*y.2) := by
  have := h x y y hx hy hy s t 0 hs ht le_rfl (by linarith)
  simpa using this

lemma hull {P : Point → Prop} (hP : Conv3 P) {c e : Point} {r k : ℝ}
    (he : e.1^2 + e.2^2 = 1) (hfit : capFits P c e r k) (q1 q2 : ℝ)
    (hq : q1^2 + q2^2 ≤ 1) (hk : k ≤ e.1*q1 + e.2*q2) :
    P (c.1 + r*q1, c.2 + r*q2) := by
  obtain ⟨s, hs⟩ : ∃ s, s = e.1*q1 + e.2*q2 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = -e.2*q1 + e.1*q2 := ⟨_, rfl⟩
  have hst : s^2 + τ^2 = q1^2+q2^2 := by rw [hs, hτ]; linear_combination (q1^2+q2^2) * he
  have hq1 : q1 = s*e.1 - τ*e.2 := by rw [hs, hτ]; linear_combination (-q1) * he
  have hq2 : q2 = s*e.2 + τ*e.1 := by rw [hs, hτ]; linear_combination (-q2) * he
  rw [← hs] at hk
  have hs1 : 0 ≤ 1 - s^2 := by nlinarith [sq_nonneg τ]
  obtain ⟨h, hh⟩ : ∃ h, h = Real.sqrt (1 - s^2) := ⟨_, rfl⟩
  have hh2 : h^2 = 1 - s^2 := by rw [hh]; exact Real.sq_sqrt hs1
  have hh0 : 0 ≤ h := by rw [hh]; exact Real.sqrt_nonneg _
  have hp : P (c.1 + r*(s*e.1 - h*e.2), c.2 + r*(s*e.2 + h*e.1)) :=
    hfit (s*e.1 - h*e.2, s*e.2 + h*e.1)
      (by show (s*e.1 - h*e.2)^2 + (s*e.2 + h*e.1)^2 = 1; linear_combination (s^2+h^2)*he + hh2)
      (by show k ≤ e.1*(s*e.1 - h*e.2) + e.2*(s*e.2 + h*e.1)
          have : e.1*(s*e.1 - h*e.2) + e.2*(s*e.2 + h*e.1) = s := by linear_combination s*he
          rw [this]; exact hk)
  have hm : P (c.1 + r*(s*e.1 + h*e.2), c.2 + r*(s*e.2 - h*e.1)) :=
    hfit (s*e.1 + h*e.2, s*e.2 - h*e.1)
      (by show (s*e.1 + h*e.2)^2 + (s*e.2 - h*e.1)^2 = 1; linear_combination (s^2+h^2)*he + hh2)
      (by show k ≤ e.1*(s*e.1 + h*e.2) + e.2*(s*e.2 - h*e.1)
          have : e.1*(s*e.1 + h*e.2) + e.2*(s*e.2 - h*e.1) = s := by linear_combination s*he
          rw [this]; exact hk)
  have hτh : τ^2 ≤ h^2 := by nlinarith
  have hτb := abs_le_of_sq_le_sq' hτh hh0
  rcases eq_or_lt_of_le hh0 with h0 | hpos
  · have hτ0 : τ = 0 := by nlinarith [sq_nonneg τ]
    have e1 : c.1 + r*q1 = c.1 + r*(s*e.1 - h*e.2) := by
      linear_combination r*hq1 - r*e.2*hτ0 - r*e.2*h0
    have e2 : c.2 + r*q2 = c.2 + r*(s*e.2 + h*e.1) := by
      linear_combination r*hq2 + r*e.1*hτ0 + r*e.1*h0
    rw [e1, e2]; exact hp
  · obtain ⟨lam, hlam⟩ : ∃ l, l = (h+τ)/(2*h) := ⟨_, rfl⟩
    obtain ⟨mu, hmu⟩ : ∃ l, l = (h-τ)/(2*h) := ⟨_, rfl⟩
    have hl0 : 0 ≤ lam := by rw [hlam]; exact div_nonneg (by linarith [hτb.1]) (by linarith)
    have hm0 : 0 ≤ mu := by rw [hmu]; exact div_nonneg (by linarith [hτb.2]) (by linarith)
    have hsum : lam + mu = 1 := by rw [hlam, hmu]; field_simp; ring
    have hdiff : (lam - mu)*h = τ := by rw [hlam, hmu]; field_simp; ring
    have key := conv2 hP hp hm hl0 hm0 hsum
    have e1 : c.1 + r*q1 = lam*(c.1 + r*(s*e.1 - h*e.2)) + mu*(c.1 + r*(s*e.1 + h*e.2)) := by
      linear_combination (-(c.1 + r*s*e.1))*hsum + r*e.2*hdiff + r*hq1
    have e2 : c.2 + r*q2 = lam*(c.2 + r*(s*e.2 + h*e.1)) + mu*(c.2 + r*(s*e.2 - h*e.1)) := by
      linear_combination (-(c.2 + r*s*e.2))*hsum - r*e.1*hdiff + r*hq2
    rw [e1, e2]; exact key

/-- A strict major arc is not longest: its hull contains a longer full circle. -/
lemma major_improve {P : Point → Prop} (hP : Conv3 P) (A : CircularArc) (hA : Fits P A)
    (h1 : π/2 < A.a) (h2 : A.a < π) : ∃ B : CircularArc, Fits P B ∧ length A < length B := by
  obtain ⟨k, hk⟩ : ∃ k, k = cos A.a := ⟨_, rfl⟩
  have hk1 : -1 ≤ k := by rw [hk]; exact neg_one_le_cos _
  have hr := A.pos
  have hsin : 2/π * (A.a - π/2) < sin (A.a - π/2) := mul_lt_sin (by linarith) (by linarith)
  rw [sin_sub_pi_div_two, ← hk] at hsin
  have h3 : 2*(A.a - π/2) < -k*π := by
    have := mul_lt_mul_of_pos_right hsin pi_pos
    rwa [show 2/π*(A.a - π/2)*π = 2*(A.a - π/2) by field_simp] at this
  have hk0 : k < 0 := by nlinarith [pi_pos]
  have hα : 0 ≤ (1+k)/2 := by linarith
  have hβ : 0 ≤ (1-k)/2 := by linarith
  refine ⟨⟨(A.center.1 + A.r*((1+k)/2)*A.middle.1, A.center.2 + A.r*((1+k)/2)*A.middle.2),
    A.middle, A.unit, A.r*((1-k)/2), by nlinarith, π, pi_pos, le_rfl⟩, ?_, ?_⟩
  · intro u hu _
    show P (A.center.1 + A.r*((1+k)/2)*A.middle.1 + A.r*((1-k)/2)*u.1,
      A.center.2 + A.r*((1+k)/2)*A.middle.2 + A.r*((1-k)/2)*u.2)
    have hmu1 : A.middle.1*u.1 + A.middle.2*u.2 ≤ 1 := by
      nlinarith [sq_nonneg (A.middle.1-u.1), sq_nonneg (A.middle.2-u.2), A.unit]
    have hmu2 : -1 ≤ A.middle.1*u.1 + A.middle.2*u.2 := by
      nlinarith [sq_nonneg (A.middle.1+u.1), sq_nonneg (A.middle.2+u.2), A.unit]
    have hA' : capFits P A.center A.middle A.r k := by rw [hk]; exact hA
    have key := hull hP A.unit hA' ((1+k)/2*A.middle.1 + (1-k)/2*u.1)
      ((1+k)/2*A.middle.2 + (1-k)/2*u.2)
      (by
        have : ((1+k)/2*A.middle.1 + (1-k)/2*u.1)^2 + ((1+k)/2*A.middle.2 + (1-k)/2*u.2)^2
            = 1 - 2*((1+k)/2)*((1-k)/2)*(1 - (A.middle.1*u.1 + A.middle.2*u.2)) := by
          linear_combination ((1+k)/2)^2 * A.unit + ((1-k)/2)^2 * hu
        rw [this]
        nlinarith [mul_nonneg (mul_nonneg hα hβ) (sub_nonneg.2 hmu1)])
      (by
        have : A.middle.1*((1+k)/2*A.middle.1 + (1-k)/2*u.1)
            + A.middle.2*((1+k)/2*A.middle.2 + (1-k)/2*u.2)
            = (1+k)/2 + (1-k)/2*(A.middle.1*u.1 + A.middle.2*u.2) := by
          linear_combination (1+k)/2 * A.unit
        rw [this]
        nlinarith [mul_nonneg hβ (by linarith : (0:ℝ) ≤ A.middle.1*u.1 + A.middle.2*u.2 + 1)])
    have e1 : A.center.1 + A.r*((1+k)/2)*A.middle.1 + A.r*((1-k)/2)*u.1
        = A.center.1 + A.r*((1+k)/2*A.middle.1 + (1-k)/2*u.1) := by ring
    have e2 : A.center.2 + A.r*((1+k)/2)*A.middle.2 + A.r*((1-k)/2)*u.2
        = A.center.2 + A.r*((1+k)/2*A.middle.2 + (1-k)/2*u.2) := by ring
    rw [e1, e2]; exact key
  · show 2*A.r*A.a < 2*(A.r*((1-k)/2))*π
    nlinarith [mul_pos hr (by nlinarith : (0:ℝ) < π*(1-k) - 2*A.a)]

lemma cheb_cos (β : ℝ) : ∀ n : ℕ,
    cheb (cos β) n = cos (n*β) ∧ cheb (cos β) (n+1) = cos (((n+1 : ℕ) : ℝ)*β)
  | 0 => by simp [cheb]
  | n+1 => by
    obtain ⟨h0, h1⟩ := cheb_cos β n
    refine ⟨h1, ?_⟩
    show 2*cos β*cheb (cos β) (n+1) - cheb (cos β) n = _
    rw [h0, h1]
    have e1 : ((n+1+1 : ℕ) : ℝ)*β = ((n+1:ℕ):ℝ)*β + β := by push_cast; ring
    have e2 : (n:ℝ)*β = ((n+1:ℕ):ℝ)*β - β := by push_cast; ring
    rw [e1, e2, cos_add, cos_sub]; ring

lemma abs_sin_nat_mul (x : ℝ) (hx : 0 ≤ sin x) : ∀ n : ℕ, |sin (n*x)| ≤ n * sin x
  | 0 => by simp
  | n+1 => by
    have ih := abs_sin_nat_mul x hx n
    have e : ((n+1:ℕ):ℝ)*x = n*x + x := by push_cast; ring
    rw [e, sin_add]
    have h1 : |sin (n*x)*cos x| ≤ n*sin x*1 := by
      rw [abs_mul]; exact mul_le_mul ih (abs_cos_le_one x) (abs_nonneg _) (by positivity)
    have h2 : |cos (n*x)*sin x| ≤ 1*sin x := by
      rw [abs_mul]
      exact mul_le_mul (abs_cos_le_one _) (le_of_eq (abs_of_nonneg hx)) (abs_nonneg _) zero_le_one
    have h3 := abs_add_le (sin (n*x)*cos x) (cos (n*x)*sin x)
    push_cast; linarith

lemma sin_lt_nat_mul_sin {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (h0 : 0 < a) (h1 : a ≤ π) :
    sin a < m * sin (a/m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨x, hx⟩ : ∃ x, x = a/((n+1:ℕ):ℝ) := ⟨_, rfl⟩
  rw [← hx]
  have hmpos : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  have hxpos : 0 < x := by rw [hx]; exact div_pos h0 hmpos
  have hxle : x ≤ π/2 := by rw [hx, div_le_iff₀ hmpos]; push_cast; nlinarith [pi_pos]
  have ha : a = n*x + x := by rw [hx]; push_cast; field_simp
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hxpos (by linarith [pi_pos])
  have hc0 : 0 ≤ cos x := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hxle
  have hc1 : cos x < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hxle hxpos; simpa using this
  have h3 := (abs_le.mp (abs_sin_nat_mul x hs.le n)).2
  have h4 := cos_le_one (n*x)
  rw [ha, sin_add]; push_cast
  nlinarith [mul_le_mul_of_nonneg_right h3 hc0, mul_le_mul_of_nonneg_right h4 hs.le,
    mul_pos (mul_pos (by linarith : (0:ℝ) < n) hs) (sub_pos.2 hc1)]

/-- The arc point at signed angle `φ` from the middle direction. -/
noncomputable def ptc (c e : Point) (r φ : ℝ) : Point :=
  (c.1 + r*(cos φ*e.1 - sin φ*e.2), c.2 + r*(sin φ*e.1 + cos φ*e.2))

lemma fits_angle {P : Point → Prop} {c e : Point} {r a : ℝ} (hfit : capFits P c e r (cos a))
    (he : e.1^2 + e.2^2 = 1) (ha : a ≤ π) {φ : ℝ} (hφ : |φ| ≤ a) : P (ptc c e r φ) := by
  apply hfit (cos φ*e.1 - sin φ*e.2, sin φ*e.1 + cos φ*e.2)
  · show (cos φ*e.1 - sin φ*e.2)^2 + (sin φ*e.1 + cos φ*e.2)^2 = 1
    linear_combination (cos φ^2+sin φ^2)*he + sin_sq_add_cos_sq φ
  · show cos a ≤ e.1*(cos φ*e.1 - sin φ*e.2) + e.2*(sin φ*e.1 + cos φ*e.2)
    have : e.1*(cos φ*e.1 - sin φ*e.2) + e.2*(sin φ*e.1 + cos φ*e.2) = cos φ := by
      linear_combination cos φ * he
    rw [this, ← cos_abs φ]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ha hφ

lemma fits_of_angle {P : Point → Prop} {c e : Point} {r a : ℝ} (he : e.1^2 + e.2^2 = 1)
    (ha0 : 0 < a) (ha : a ≤ π) (h : ∀ θ ∈ Set.Icc (-1:ℝ) 1, P (ptc c e r (θ*a))) :
    capFits P c e r (cos a) := by
  intro u hu hb
  obtain ⟨s, hs⟩ : ∃ s, s = e.1*u.1 + e.2*u.2 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = -e.2*u.1 + e.1*u.2 := ⟨_, rfl⟩
  have hst : s^2 + τ^2 = 1 := by rw [hs, hτ]; linear_combination (u.1^2+u.2^2) * he + hu
  have hu1 : u.1 = s*e.1 - τ*e.2 := by rw [hs, hτ]; linear_combination (-u.1) * he
  have hu2 : u.2 = τ*e.1 + s*e.2 := by rw [hs, hτ]; linear_combination (-u.2) * he
  rw [← hs] at hb
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg τ]
  have hs2 : -1 ≤ s := by nlinarith [sq_nonneg τ]
  have key : ∀ φ : ℝ, |φ| ≤ a → cos φ = s → sin φ = τ → P (c.1 + r*u.1, c.2 + r*u.2) := by
    intro φ hφ hc hsn
    have hφ' := abs_le.mp hφ
    have := h (φ/a) ⟨by rw [le_div_iff₀ ha0]; linarith, by rw [div_le_iff₀ ha0]; linarith⟩
    rw [div_mul_cancel₀ _ ha0.ne'] at this
    simp only [ptc] at this
    rw [hc, hsn, ← hu1, ← hu2] at this
    exact this
  have hφ0 : arccos s ≤ a := by
    have := arccos_le_arccos hb
    rwa [arccos_cos ha0.le ha] at this
  have hφ1 : 0 ≤ arccos s := arccos_nonneg s
  have hsin : sin (arccos s) = |τ| := by
    rw [sin_arccos, show 1 - s^2 = τ^2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_total 0 τ with hτ0 | hτ0
  · exact key (arccos s) (by rw [abs_of_nonneg hφ1]; exact hφ0) (cos_arccos hs2 hs1)
      (by rw [hsin, abs_of_nonneg hτ0])
  · exact key (-arccos s) (by rw [abs_neg, abs_of_nonneg hφ1]; exact hφ0)
      (by rw [cos_neg]; exact cos_arccos hs2 hs1)
      (by rw [sin_neg, hsin, abs_of_nonpos hτ0]; ring)

/-- A flat arc through a triangle with base `M ± h d` beats the base. -/
lemma frame_arc {P : Point → Prop} (hP : Conv3 P) (M1 M2 d1 d2 σ h w1 w2 : ℝ)
    (hd : d1^2+d2^2 = 1) (hσ : σ*σ = 1) (hh : 0 < h) (hw2 : 0 < w2)
    (hp : P (M1 - h*d1, M2 - h*d2)) (hq : P (M1 + h*d1, M2 + h*d2))
    (hW : P (M1 + w1*d1 + w2*(-σ*d2), M2 + w1*d2 + w2*(σ*d1))) :
    ∃ A : CircularArc, Fits P A ∧ A.r * sin A.a = h := by
  obtain ⟨K, hK⟩ : ∃ K, K = h + |w1| := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; positivity
  have hK1 : h + w1 ≤ K := by rw [hK]; linarith [le_abs_self w1]
  have hK2 : h - w1 ≤ K := by rw [hK]; linarith [neg_abs_le w1]
  obtain ⟨k, hk⟩ : ∃ k, k = h*K/w2 := ⟨_, rfl⟩
  have hkw : k*w2 = h*K := by rw [hk]; field_simp
  have hkpos : 0 < k := by rw [hk]; positivity
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (h^2+k^2) := ⟨_, rfl⟩
  have hr2 : r^2 = h^2+k^2 := by rw [hr]; exact Real.sq_sqrt (by positivity)
  have hrpos : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 (by positivity)
  have hkr : k < r := by nlinarith
  have hkr1 : k/r < 1 := by rw [div_lt_one hrpos]; exact hkr
  have hkr0 : 0 ≤ k/r := by positivity
  obtain ⟨a, ha⟩ : ∃ a, a = arccos (k/r) := ⟨_, rfl⟩
  have hapos : 0 < a := by rw [ha]; exact arccos_pos.2 hkr1
  have hale : a ≤ π := by rw [ha]; exact arccos_le_pi _
  have hcos : cos a = k/r := by rw [ha]; exact cos_arccos (by linarith) hkr1.le
  have hrc : r*cos a = k := by rw [hcos]; field_simp
  have hsin0 : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi hapos.le hale
  have hrs : r*sin a = h := by
    have : (r*sin a)^2 = h^2 := by
      linear_combination r^2 * sin_sq_add_cos_sq a - (r*cos a + k)*hrc + hr2
    exact (sq_eq_sq₀ (by positivity) hh.le).mp this
  refine ⟨⟨(M1 - k*(-σ*d2), M2 - k*(σ*d1)), (-σ*d2, σ*d1),
    by show (-σ*d2)^2+(σ*d1)^2 = 1; linear_combination σ^2*hd + hσ, r, hrpos, a, hapos, hale⟩,
    ?_, hrs⟩
  intro u hu hb
  show P (M1 - k*(-σ*d2) + r*u.1, M2 - k*(σ*d1) + r*u.2)
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = d1*u.1 + d2*u.2 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = -σ*d2*u.1 + σ*d1*u.2 := ⟨_, rfl⟩
  have hu1 : u.1 = ξ*d1 - η*σ*d2 := by
    rw [hξ, hη]; linear_combination (-u.1)*hd + (d1*d2*u.2 - u.1*d2^2)*hσ
  have hu2 : u.2 = ξ*d2 + η*σ*d1 := by
    rw [hξ, hη]; linear_combination (-u.2)*hd + (d1*d2*u.1 - u.2*d1^2)*hσ
  have hξη : ξ^2 + η^2 = 1 := by
    rw [hξ, hη]; linear_combination (u.1^2+u.2^2)*hd + hu + (-d2*u.1+d1*u.2)^2*hσ
  have hb' : k/r ≤ η := by
    have : (-σ*d2, σ*d1).1 * u.1 + (-σ*d2, σ*d1).2 * u.2 = η := by rw [hη]
    rw [← hcos, ← this]; exact hb
  obtain ⟨x, hx⟩ : ∃ x, x = r*ξ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r*η - k := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by
    have := (div_le_iff₀ hrpos).mp hb'; rw [hy]; linarith
  have hxy : (h-x)*(h+x) = y*(y+2*k) := by
    rw [hx, hy]; linear_combination (-r^2)*hξη - hr2
  have hxh : x^2 ≤ h^2 := by nlinarith [mul_nonneg hy0 (by linarith : (0:ℝ) ≤ y+2*k)]
  have hxb := abs_le_of_sq_le_sq' hxh hh.le
  have c1 : y*K ≤ (h-x)*w2 := by
    have hx' : 0 ≤ h - x := by linarith [hxb.2]
    have h1 : k*y ≤ (h-x)*h := by linarith [mul_nonneg hy0 hy0, mul_nonneg hx' hx', hxy]
    have e : k*y*w2 = h*(y*K) := by linear_combination y*hkw
    have h2 : h*(y*K) ≤ h*((h-x)*w2) := by linarith [mul_le_mul_of_nonneg_right h1 hw2.le]
    exact le_of_mul_le_mul_left h2 hh
  have c2 : y*K ≤ (h+x)*w2 := by
    have hx' : 0 ≤ h + x := by linarith [hxb.1]
    have h1 : k*y ≤ (h+x)*h := by linarith [mul_nonneg hy0 hy0, mul_nonneg hx' hx', hxy]
    have e : k*y*w2 = h*(y*K) := by linear_combination y*hkw
    have h2 : h*(y*K) ≤ h*((h+x)*w2) := by linarith [mul_le_mul_of_nonneg_right h1 hw2.le]
    exact le_of_mul_le_mul_left h2 hh
  obtain ⟨t, ht'⟩ : ∃ t, t = y/w2 := ⟨_, rfl⟩
  have ht : t*w2 = y := by rw [ht']; field_simp
  have ht0 : 0 ≤ t := by rw [ht']; positivity
  obtain ⟨s, hs'⟩ : ∃ s, s = (x + h - t*(w1+h))/(2*h) := ⟨_, rfl⟩
  have hs : 2*h*s = x + h - t*(w1+h) := by rw [hs']; field_simp
  obtain ⟨α, hα⟩ : ∃ α, α = 1 - s - t := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    have h1 : 0 ≤ (x + h - t*(w1+h))*w2 := by
      have e : (x + h - t*(w1+h))*w2 = (h+x)*w2 - y*(h+w1) := by linear_combination (-(w1+h))*ht
      rw [e]; linarith [mul_le_mul_of_nonneg_left hK1 hy0]
    have h2 : 0 ≤ x + h - t*(w1+h) := nonneg_of_mul_nonneg_left h1 hw2
    rw [hs']; positivity
  have hα0 : 0 ≤ α := by
    have h1 : 0 ≤ (h - x - t*(h-w1))*w2 := by
      have e : (h - x - t*(h-w1))*w2 = (h-x)*w2 - y*(h-w1) := by linear_combination (-(h-w1))*ht
      rw [e]; linarith [mul_le_mul_of_nonneg_left hK2 hy0]
    have h2 : 0 ≤ h - x - t*(h-w1) := nonneg_of_mul_nonneg_left h1 hw2
    have h3 : 0 ≤ α*(2*h) := by
      have e : α*(2*h) = h - x - t*(h-w1) := by linear_combination (2*h)*hα - hs
      rw [e]; exact h2
    exact nonneg_of_mul_nonneg_left h3 (by linarith)
  have key := hP _ _ _ hp hq hW α s t hα0 hs0 ht0 (by rw [hα]; ring)
  have e1 : M1 - k*(-σ*d2) + r*u.1
      = α*(M1 - h*d1) + s*(M1 + h*d1) + t*(M1 + w1*d1 + w2*(-σ*d2)) := by
    linear_combination (-(M1 - h*d1))*hα + (-d1)*hs + σ*d2*ht + r*hu1 + (-d1)*hx + σ*d2*hy
  have e2 : M2 - k*(σ*d1) + r*u.2
      = α*(M2 - h*d2) + s*(M2 + h*d2) + t*(M2 + w1*d2 + w2*(σ*d1)) := by
    linear_combination (-(M2 - h*d2))*hα + (-d2)*hs + (-σ*d1)*ht + r*hu2 + (-d2)*hx
      + (-σ*d1)*hy
  rw [e1, e2]; exact key


lemma chord_sq (c e : Point) (r φ : ℝ) (he : e.1^2 + e.2^2 = 1) :
    ((ptc c e r φ).1 - (ptc c e r (-φ)).1)^2 + ((ptc c e r φ).2 - (ptc c e r (-φ)).2)^2
      = (2*r*sin φ)^2 := by
  simp only [ptc, cos_neg, sin_neg]
  linear_combination (4*r^2*sin φ^2)*he

set_option maxHeartbeats 1000000 in
/-- Maximization of `r * g a` over fitting arcs, for `sin a < g a ≤ a`. -/
theorem exists_max {P : Point → Prop} (hP : Conv3 P) (hcl : IsClosed {z : Point | P z})
    (hsb : SolidBounded P) (g : ℝ → ℝ) (hg : Continuous g)
    (hg1 : ∀ a, 0 < a → a ≤ π → sin a < g a) (hg2 : ∀ a, 0 < a → a ≤ π → g a ≤ a) :
    ∃ A : CircularArc, Fits P A ∧ ∀ B : CircularArc, Fits P B → B.r * g B.a ≤ A.r * g A.a := by
  obtain ⟨⟨z, ρ, hρ, hball⟩, R, hR⟩ := hsb
  have hz : P z := hball z (by nlinarith [sq_pos_of_pos hρ])
  have hbox : ∀ x : Point, P x → |x.1| ≤ |R| ∧ |x.2| ≤ |R| := fun x hx =>
    ⟨sq_le_sq.mp (by nlinarith [hR x hx, sq_nonneg x.2]),
     sq_le_sq.mp (by nlinarith [hR x hx, sq_nonneg x.1])⟩
  have hS : IsCompact {z : Point | P z} := by
    refine IsCompact.of_isClosed_subset ((isCompact_Icc (a := -|R|) (b := |R|)).prod
      (isCompact_Icc (a := -|R|) (b := |R|))) hcl ?_
    intro x hx
    exact ⟨abs_le.mp (hbox x hx).1, abs_le.mp (hbox x hx).2⟩
  obtain ⟨pq, hpq, hmax⟩ := (hS.prod hS).exists_isMaxOn ⟨(z, z), hz, hz⟩
    (f := fun x : Point × Point => (x.1.1 - x.2.1)^2 + (x.1.2 - x.2.2)^2)
    (by fun_prop : Continuous _).continuousOn
  obtain ⟨p, q⟩ := pq
  have hp : P p := hpq.1
  have hq : P q := hpq.2
  obtain ⟨Dsq, hDsq⟩ : ∃ D, D = (p.1 - q.1)^2 + (p.2 - q.2)^2 := ⟨_, rfl⟩
  have hD : ∀ x y : Point, P x → P y → (x.1 - y.1)^2 + (x.2 - y.2)^2 ≤ Dsq := by
    intro x y hx hy
    have := isMaxOn_iff.mp hmax (x, y) ⟨hx, hy⟩
    rw [hDsq]; exact this
  have hDpos : 0 < Dsq := by
    have h1 : P (z.1 + ρ/2, z.2) :=
      hball _ (by show (z.1 + ρ/2 - z.1)^2 + (z.2 - z.2)^2 < ρ^2; nlinarith [sq_pos_of_pos hρ])
    have h2 : (z.1 + ρ/2 - z.1)^2 + (z.2 - z.2)^2 ≤ Dsq := hD _ _ h1 hz
    nlinarith [sq_pos_of_pos hρ]
  -- an arc beating the longest chord
  obtain ⟨A0, hA0, hA0s⟩ : ∃ A : CircularArc, Fits P A ∧ (2*(A.r * sin A.a))^2 = Dsq := by
    obtain ⟨D, hDdef⟩ : ∃ D, D = Real.sqrt Dsq := ⟨_, rfl⟩
    have hD2 : D^2 = Dsq := by rw [hDdef]; exact Real.sq_sqrt hDpos.le
    have hD0 : 0 < D := by rw [hDdef]; exact Real.sqrt_pos.2 hDpos
    obtain ⟨d1, hd1'⟩ : ∃ d, d = (q.1 - p.1)/D := ⟨_, rfl⟩
    obtain ⟨d2, hd2'⟩ : ∃ d, d = (q.2 - p.2)/D := ⟨_, rfl⟩
    have hd1 : D*d1 = q.1 - p.1 := by rw [hd1']; field_simp
    have hd2 : D*d2 = q.2 - p.2 := by rw [hd2']; field_simp
    have hd : d1^2 + d2^2 = 1 := by
      have : D^2*(d1^2+d2^2) = D^2*1 := by
        linear_combination (D*d1 + (q.1-p.1))*hd1 + (D*d2 + (q.2 - p.2))*hd2 - hD2 - hDsq
      exact mul_left_cancel₀ (by positivity : D^2 ≠ 0) this
    obtain ⟨M1, hM1⟩ : ∃ M, M = (p.1+q.1)/2 := ⟨_, rfl⟩
    obtain ⟨M2, hM2⟩ : ∃ M, M = (p.2+q.2)/2 := ⟨_, rfl⟩
    obtain ⟨χ, hχ⟩ : ∃ χ, χ = -d2*(z.1 - M1) + d1*(z.2 - M2) := ⟨_, rfl⟩
    obtain ⟨σ, hσ, hσχ⟩ : ∃ σ : ℝ, σ*σ = 1 ∧ 0 ≤ σ*χ := by
      rcases le_total 0 χ with h | h
      · exact ⟨1, by ring, by linarith⟩
      · exact ⟨-1, by ring, by linarith⟩
    have hW : P (z.1 + ρ/2*(-σ*d2), z.2 + ρ/2*(σ*d1)) := by
      apply hball
      show (z.1 + ρ/2*(-σ*d2) - z.1)^2 + (z.2 + ρ/2*(σ*d1) - z.2)^2 < ρ^2
      have : (z.1 + ρ/2*(-σ*d2) - z.1)^2 + (z.2 + ρ/2*(σ*d1) - z.2)^2 = ρ^2/4 := by
        linear_combination (ρ^2/4*σ^2)*hd + (ρ^2/4)*hσ
      rw [this]; nlinarith [sq_pos_of_pos hρ]
    obtain ⟨w1, hw1⟩ : ∃ w, w = d1*(z.1 + ρ/2*(-σ*d2) - M1) + d2*(z.2 + ρ/2*(σ*d1) - M2) :=
      ⟨_, rfl⟩
    obtain ⟨w2, hw2⟩ : ∃ w, w = -σ*d2*(z.1 + ρ/2*(-σ*d2) - M1) + σ*d1*(z.2 + ρ/2*(σ*d1) - M2) :=
      ⟨_, rfl⟩
    have hw2pos : 0 < w2 := by
      have : w2 = σ*χ + ρ/2 := by
        rw [hw2, hχ]; linear_combination (ρ/2*σ^2)*hd + (ρ/2)*hσ
      rw [this]; linarith
    have e1 : M1 + w1*d1 + w2*(-σ*d2) = z.1 + ρ/2*(-σ*d2) := by
      rw [hw1, hw2]
      linear_combination (z.1 + ρ/2*(-σ*d2) - M1)*hd
        - (d1*d2*(z.2 + ρ/2*(σ*d1) - M2) - (z.1 + ρ/2*(-σ*d2) - M1)*d2^2)*hσ
    have e2 : M2 + w1*d2 + w2*(σ*d1) = z.2 + ρ/2*(σ*d1) := by
      rw [hw1, hw2]
      linear_combination (z.2 + ρ/2*(σ*d1) - M2)*hd
        - (d1*d2*(z.1 + ρ/2*(-σ*d2) - M1) - (z.2 + ρ/2*(σ*d1) - M2)*d1^2)*hσ
    have e3 : M1 - D/2*d1 = p.1 := by rw [hM1]; linear_combination (-1/2)*hd1
    have e4 : M2 - D/2*d2 = p.2 := by rw [hM2]; linear_combination (-1/2)*hd2
    have e5 : M1 + D/2*d1 = q.1 := by rw [hM1]; linear_combination (1/2)*hd1
    have e6 : M2 + D/2*d2 = q.2 := by rw [hM2]; linear_combination (1/2)*hd2
    obtain ⟨A, hA, hAs⟩ := frame_arc hP M1 M2 d1 d2 σ (D/2) w1 w2 hd hσ (by positivity) hw2pos
      (by rw [e3, e4]; exact hp) (by rw [e5, e6]; exact hq) (by rw [e1, e2]; exact hW)
    exact ⟨A, hA, by rw [hAs, ← hD2]; ring⟩
  have hA0a := A0.angle
  have hsin0 : 0 ≤ sin A0.a := sin_nonneg_of_nonneg_of_le_pi hA0a.1.le hA0a.2
  have hrs0 : 0 ≤ A0.r * sin A0.a := mul_nonneg A0.pos.le hsin0
  obtain ⟨S0, hS0⟩ : ∃ S, S = A0.r * g A0.a := ⟨_, rfl⟩
  have hS0gt : A0.r * sin A0.a < S0 := by
    rw [hS0]; exact mul_lt_mul_of_pos_left (hg1 _ hA0a.1 hA0a.2) A0.pos
  have hS0pos : 0 < S0 := by linarith
  have hDS : Dsq < 4*S0^2 := by nlinarith
  obtain ⟨ν, hν⟩ : ∃ ν, ν = 1 - Dsq/(4*S0^2) := ⟨_, rfl⟩
  have hν' : 4*S0^2*(1-ν) = Dsq := by rw [hν]; field_simp; ring
  have hνpos : 0 < ν := by
    rw [hν, sub_pos, div_lt_one (by positivity)]; exact hDS
  have hν1 : ν ≤ 1 := by
    have : 0 ≤ Dsq/(4*S0^2) := by positivity
    rw [hν]; linarith
  obtain ⟨r1, hr1⟩ : ∃ r, r = Real.sqrt (Dsq/(4*ν)) := ⟨_, rfl⟩
  have hr1pos : 0 < r1 := by rw [hr1]; exact Real.sqrt_pos.2 (by positivity)
  let X := (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ
  let box : Set X := (Set.Icc (-(|R|+r1)) (|R|+r1) ×ˢ Set.Icc (-(|R|+r1)) (|R|+r1)) ×ˢ
    ((Set.Icc (-1:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1) ×ˢ (Set.Icc (S0/π) r1 ×ˢ Set.Icc (S0/r1) π))
  let T : Set X := {x : X | x.2.1.1^2 + x.2.1.2^2 = 1} ∩
    ⋂ θ ∈ Set.Icc (-1:ℝ) 1, {x : X | P (ptc x.1 x.2.1 x.2.2.1 (θ * x.2.2.2))}
  have hboxc : IsCompact box :=
    (isCompact_Icc.prod isCompact_Icc).prod
      ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
  have hTc : IsClosed T := by
    refine (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_biInter fun θ _ => ?_)
    exact hcl.preimage (f := fun x : X => ptc x.1 x.2.1 x.2.2.1 (θ * x.2.2.2))
      (by unfold ptc; fun_prop)
  have hKc : IsCompact (box ∩ T) := hboxc.inter_right hTc
  have hmem : ∀ B : CircularArc, Fits P B → S0 ≤ B.r * g B.a →
      ((B.center, B.middle, B.r, B.a) : X) ∈ box ∩ T := by
    intro B hB hS
    have hBa := B.angle
    have hgB := hg2 B.a hBa.1 hBa.2
    have hrB := B.pos
    have hrν : 4*B.r^2*ν ≤ Dsq := by
      rcases le_or_gt (π/2) B.a with hbig | hsmall
      · have h1 := fits_angle hB B.unit hBa.2 (φ := π/2)
          (by rw [abs_of_nonneg (by positivity)]; exact hbig)
        have h2 := fits_angle hB B.unit hBa.2 (φ := -(π/2))
          (by rw [abs_neg, abs_of_nonneg (by positivity)]; exact hbig)
        have h3 := hD _ _ h1 h2
        rw [chord_sq _ _ _ _ B.unit, sin_pi_div_two] at h3
        linarith [mul_le_mul_of_nonneg_left hν1 (by positivity : (0:ℝ) ≤ 4*B.r^2)]
      · have hc : 0 < cos B.a := cos_pos_of_mem_Ioo ⟨by linarith, hsmall⟩
        have htan := lt_tan hBa.1 hsmall
        rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at htan
        have h1 := fits_angle hB B.unit hBa.2 (φ := B.a) (by rw [abs_of_nonneg hBa.1.le])
        have h2 := fits_angle hB B.unit hBa.2 (φ := -B.a)
          (by rw [abs_neg, abs_of_nonneg hBa.1.le])
        have h3 := hD _ _ h1 h2
        rw [chord_sq _ _ _ _ B.unit] at h3
        have h5 : S0*cos B.a ≤ B.r*sin B.a :=
          calc S0*cos B.a ≤ (B.r*g B.a)*cos B.a := mul_le_mul_of_nonneg_right hS hc.le
            _ ≤ (B.r*B.a)*cos B.a :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgB hrB.le) hc.le
            _ ≤ B.r*sin B.a := by nlinarith [mul_le_mul_of_nonneg_left htan.le hrB.le]
        have h6 : (2*(S0*cos B.a))^2 ≤ (2*B.r*sin B.a)^2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h7 : cos B.a^2 ≤ 1 - ν := by
          have : 4*S0^2*cos B.a^2 ≤ 4*S0^2*(1-ν) := by rw [hν']; linarith
          exact le_of_mul_le_mul_left this (by positivity)
        have h8 : ν ≤ sin B.a^2 := by linarith [sin_sq_add_cos_sq B.a]
        linarith [mul_le_mul_of_nonneg_left h8 (by positivity : (0:ℝ) ≤ 4*B.r^2)]
    have hr1B : B.r ≤ r1 := by
      rw [hr1]
      exact (Real.le_sqrt' hrB).mpr (by rw [le_div_iff₀ (by positivity)]; linarith)
    have hra : S0 ≤ B.r * B.a := le_trans hS (mul_le_mul_of_nonneg_left hgB hrB.le)
    have hmid := hB B.middle B.unit (by nlinarith [cos_le_one B.a, B.unit])
    have hb := hbox _ hmid
    have he1 : |B.middle.1| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [B.unit, sq_nonneg B.middle.2])
    have he2 : |B.middle.2| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [B.unit, sq_nonneg B.middle.1])
    have he1' := abs_le.mp he1
    have he2' := abs_le.mp he2
    have hb1 := abs_le.mp hb.1
    have hb2 := abs_le.mp hb.2
    simp only at hb1 hb2
    refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨he1', he2'⟩, ⟨?_, hr1B⟩, ⟨?_, hBa.2⟩⟩, B.unit, ?_⟩
    · show -(|R|+r1) ≤ B.center.1
      linarith [hb1.1, mul_le_mul_of_nonneg_left he1'.2 hrB.le]
    · show B.center.1 ≤ |R|+r1
      linarith [hb1.2, mul_le_mul_of_nonneg_left he1'.1 hrB.le]
    · show -(|R|+r1) ≤ B.center.2
      linarith [hb2.1, mul_le_mul_of_nonneg_left he2'.2 hrB.le]
    · show B.center.2 ≤ |R|+r1
      linarith [hb2.2, mul_le_mul_of_nonneg_left he2'.1 hrB.le]
    · show S0/π ≤ B.r
      rw [div_le_iff₀ pi_pos]; nlinarith [mul_le_mul_of_nonneg_left hBa.2 hrB.le]
    · show S0/r1 ≤ B.a
      rw [div_le_iff₀ hr1pos]; nlinarith [mul_le_mul_of_nonneg_right hr1B hBa.1.le]
    · refine Set.mem_iInter₂.mpr fun θ hθ => ?_
      exact fits_angle hB B.unit hBa.2
        (by rw [abs_mul, abs_of_nonneg hBa.1.le]
            nlinarith [abs_le.mpr hθ, abs_nonneg θ, hBa.1])
  have hA0mem := hmem A0 hA0 hS0.le
  obtain ⟨x, hxK, hxmax⟩ := hKc.exists_isMaxOn ⟨_, hA0mem⟩
    (f := fun x : X => x.2.2.1 * g x.2.2.2) (by fun_prop : Continuous _).continuousOn
  obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨hxr0, hxr1⟩, ⟨hxa0, hxa1⟩⟩, hxu, hxT⟩ := hxK
  have hxr : 0 < x.2.2.1 := lt_of_lt_of_le (by positivity) hxr0
  have hxa : 0 < x.2.2.2 := lt_of_lt_of_le (by positivity) hxa0
  have hxfit : capFits P x.1 x.2.1 x.2.2.1 (cos x.2.2.2) :=
    fits_of_angle hxu hxa hxa1 (fun θ hθ => Set.mem_iInter₂.mp hxT θ hθ)
  refine ⟨⟨x.1, x.2.1, hxu, x.2.2.1, hxr, x.2.2.2, hxa, hxa1⟩, hxfit, fun B hB => ?_⟩
  show B.r * g B.a ≤ x.2.2.1 * g x.2.2.2
  have hA0le : S0 ≤ x.2.2.1 * g x.2.2.2 := by
    rw [hS0]; exact isMaxOn_iff.mp hxmax _ hA0mem
  rcases le_or_gt S0 (B.r * g B.a) with h | h
  · exact isMaxOn_iff.mp hxmax _ (hmem B hB h)
  · linarith

lemma exists_longest {P : Point → Prop} (hP : Conv3 P) (hcl : IsClosed {z : Point | P z})
    (hsb : SolidBounded P) : ∃ A, Longest P A := by
  obtain ⟨A, hA, hmax⟩ := exists_max hP hcl hsb (fun a => a) continuous_id
    (fun a h0 _ => sin_lt h0) (fun a _ _ => le_rfl)
  refine ⟨A, hA, fun B hB => ?_⟩
  have h : B.r * B.a ≤ A.r * A.a := hmax B hB
  show 2*B.r*B.a ≤ 2*A.r*A.a
  linarith

lemma longest_angle {P : Point → Prop} (hP : Conv3 P) (A : CircularArc) (hA : Longest P A) :
    A.a ≤ π/2 ∨ A.a = π := by
  by_contra hcon
  obtain ⟨hc1, hc2⟩ := not_or.mp hcon
  obtain ⟨B, hB, hlt⟩ := major_improve hP A hA.1 (not_le.mp hc1) (lt_of_le_of_ne A.angle.2 hc2)
  have := hA.2 B hB
  linarith

lemma chords {P : Point → Prop} (hP : Conv3 P) (hcl : IsClosed {z : Point | P z})
    (hsb : SolidBounded P) (m : ℕ) (hm : 2 ≤ m) :
    ∃ B : ChordData, admissible P m B ∧
      (∀ C : ChordData, admissible P m C → score m C ≤ score m B) ∧
      ∃ A : CircularArc, Fits P A ∧ A.center = B.center ∧ A.middle = B.middle ∧ A.r = B.r ∧
        cos (A.a/m) = B.t ∧ sin (A.a/m) = B.s ∧ score m B ≤ length A ∧
        ∀ C : CircularArc, Fits P C → (1 - (π/m)^2/6) * length C ≤ score m B := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hsinle : ∀ a : ℝ, 0 ≤ a → (m:ℝ) * sin (a/m) ≤ a := fun a h0 => by
    have := sin_le (div_nonneg h0 hm0.le)
    calc (m:ℝ) * sin (a/m) ≤ m * (a/m) := mul_le_mul_of_nonneg_left this hm0.le
      _ = a := by field_simp
  obtain ⟨A, hA, hmax⟩ := exists_max hP hcl hsb (fun a => m * sin (a/m)) (by fun_prop)
    (fun a h0 h1 => sin_lt_nat_mul_sin hm h0 h1) (fun a h0 _ => hsinle a h0.le)
  have hAa := A.angle
  have hx0 : 0 < A.a/m := div_pos hAa.1 hm0
  have hx1 : A.a/m ≤ π/m := div_le_div_of_nonneg_right hAa.2 hm0.le
  have hπm : π/m ≤ π := div_le_self pi_pos.le (by linarith)
  have hmc : (m:ℝ) * (A.a/m) = A.a := by field_simp
  have hadm : admissible P m ⟨A.center, A.middle, A.r, cos (A.a/m), sin (A.a/m)⟩ := by
    refine ⟨A.unit, A.pos, sin_pos_of_pos_of_lt_pi hx0 (by nlinarith [pi_pos]),
      cos_sq_add_sin_sq _, cos_le_cos_of_nonneg_of_le_pi hx0.le hπm hx1, ?_⟩
    show capFits P A.center A.middle A.r (cheb (cos (A.a/m)) m)
    rw [(cheb_cos (A.a/m) m).1, hmc]; exact hA
  refine ⟨⟨A.center, A.middle, A.r, cos (A.a/m), sin (A.a/m)⟩, hadm, ?_,
    A, hA, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro C hC
    obtain ⟨hCu, hCr, hCs, hCts, hCt, hCfit⟩ := hC
    have ht1 : C.t < 1 := by nlinarith
    have ht0 : -1 ≤ C.t := by nlinarith
    obtain ⟨β, hβ⟩ : ∃ β, β = arccos C.t := ⟨_, rfl⟩
    have hcβ : cos β = C.t := by rw [hβ]; exact cos_arccos ht0 ht1.le
    have hsβ : sin β = C.s := by
      rw [hβ, sin_arccos, show 1 - C.t^2 = C.s^2 by linarith, Real.sqrt_sq hCs.le]
    have hβ0 : 0 < β := by rw [hβ]; exact arccos_pos.2 ht1
    have hβ1 : β ≤ π/m := by
      have := arccos_le_arccos hCt
      rwa [arccos_cos (by positivity) hπm, ← hβ] at this
    have hmβ : (m:ℝ)*β ≤ π := by
      have := mul_le_mul_of_nonneg_left hβ1 hm0.le
      rwa [show (m:ℝ)*(π/m) = π by field_simp] at this
    have hfit : Fits P ⟨C.center, C.middle, hCu, C.r, hCr, m*β, by positivity, hmβ⟩ := by
      show capFits P C.center C.middle C.r (cos (m*β))
      rw [← (cheb_cos β m).1, hcβ]; exact hCfit
    have h : C.r * (m * sin (m*β/m)) ≤ A.r * (m * sin (A.a/m)) := hmax _ hfit
    rw [mul_div_cancel_left₀ β hm0.ne', hsβ] at h
    show 2*m*C.r*C.s ≤ 2*m*A.r*sin (A.a/m)
    linarith
  · show 2*m*A.r*sin (A.a/m) ≤ 2*A.r*A.a
    nlinarith [mul_le_mul_of_nonneg_left (hsinle A.a hAa.1.le) A.pos.le]
  · intro C hC
    have h : C.r * (m * sin (C.a/m)) ≤ A.r * (m * sin (A.a/m)) := hmax C hC
    have hCa := C.angle
    have hx : 0 < C.a/m := div_pos hCa.1 hm0
    have hxle : C.a/m ≤ π/m := div_le_div_of_nonneg_right hCa.2 hm0.le
    have h1 := sin_ge_sub_cube hx.le
    have h2 : (C.a/m)^2 ≤ (π/m)^2 := pow_le_pow_left₀ hx.le hxle 2
    have h3 : (m:ℝ)*(C.a/m) = C.a := by field_simp
    have h4 : (m:ℝ)*(C.a/m)*(1 - (π/m)^2/6) ≤ m*sin (C.a/m) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hm0.le hx.le),
        mul_le_mul_of_nonneg_left h1 hm0.le]
    rw [h3] at h4
    show (1 - (π/m)^2/6) * (2*C.r*C.a) ≤ 2*m*A.r*sin (A.a/m)
    nlinarith [mul_le_mul_of_nonneg_left h4 C.pos.le]

lemma region_conv {n : ℕ} (p : Fin n → Halfplane) : Conv3 (region p) := by
  intro x y z hx hy hz s t w hs ht hw hsum i
  have h1 := hx i
  have h2 := hy i
  have h3 := hz i
  show (p i).1*(s*x.1 + t*y.1 + w*z.1) + (p i).2.1*(s*x.2+t*y.2+w*z.2) ≤ (p i).2.2
  have e : (p i).2.2 = s*(p i).2.2 + t*(p i).2.2 + w*(p i).2.2 := by
    rw [← add_mul, ← add_mul, hsum, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht,
    mul_le_mul_of_nonneg_left h3 hw]

lemma region_closed {n : ℕ} (p : Fin n → Halfplane) : IsClosed {z : Point | region p z} := by
  have : {z : Point | region p z}
      = ⋂ i, {z : Point | (p i).1*z.1 + (p i).2.1*z.2 ≤ (p i).2.2} := by
    ext z; simp [region]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)


/-! ### The thin triangle -/

lemma tri_conv : Conv3 thinTriangle := by
  intro x y z hx hy hz s t w hs ht hw hsum
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨y1, y2, y3⟩ := hy
  obtain ⟨z1, z2, z3⟩ := hz
  refine ⟨?_, ?_, ?_⟩
  · show 0 ≤ s*x.2 + t*y.2 + w*z.2
    linarith [mul_nonneg hs x1, mul_nonneg ht y1, mul_nonneg hw z1]
  · show s*x.1 + t*y.1 + w*z.1 + 4*(s*x.2 + t*y.2 + w*z.2) ≤ 4
    linarith [mul_le_mul_of_nonneg_left x2 hs, mul_le_mul_of_nonneg_left y2 ht,
      mul_le_mul_of_nonneg_left z2 hw]
  · show -(s*x.1 + t*y.1 + w*z.1) + 4*(s*x.2 + t*y.2 + w*z.2) ≤ 4
    linarith [mul_le_mul_of_nonneg_left x3 hs, mul_le_mul_of_nonneg_left y3 ht,
      mul_le_mul_of_nonneg_left z3 hw]

lemma tri_closed : IsClosed {z : Point | thinTriangle z} := by
  have : {z : Point | thinTriangle z} = {z : Point | 0 ≤ z.2} ∩
      ({z : Point | z.1 + 4*z.2 ≤ 4} ∩ {z : Point | -z.1 + 4*z.2 ≤ 4}) := by
    ext z; exact Iff.rfl
  rw [this]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))

lemma tri_sb : SolidBounded thinTriangle := by
  refine ⟨⟨(0, 1/2), 1/4, by norm_num, fun x hx => ?_⟩, 5, fun x hx => ?_⟩
  · have hx' : (x.1 - 0)^2 + (x.2 - 1/2)^2 < (1/4:ℝ)^2 := hx
    have h1 : (x.2 - 1/2)^2 < (1/4:ℝ)^2 := by nlinarith [sq_nonneg (x.1 - 0)]
    have h2 : (x.1)^2 < (1/4:ℝ)^2 := by nlinarith [sq_nonneg (x.2 - 1/2)]
    have h3 := abs_lt_of_sq_lt_sq' h1 (by norm_num)
    have h4 := abs_lt_of_sq_lt_sq' h2 (by norm_num)
    refine ⟨?_, ?_, ?_⟩ <;> linarith [h3.1, h3.2, h4.1, h4.2]
  · obtain ⟨h1, h2, h3⟩ := hx
    nlinarith [mul_nonneg h1 h1, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - x.2) h1,
      mul_nonneg (by linarith : (0:ℝ) ≤ 4 - x.1) (by linarith : (0:ℝ) ≤ 4 + x.1)]

lemma tangent_ineq (A B a : ℝ) (ha : 0 < a)
    (h : ∀ φ : ℝ, |φ| ≤ a → A*cos φ + B*sin φ ≤ A*cos a + B*sin a) :
    A*sin a - B*cos a ≤ 0 := by
  have key : ∀ δ ∈ Set.Ioo (0:ℝ) (min a 1), A*sin (a-δ) - B*cos (a-δ) ≤ 0 := by
    rintro δ ⟨hδ0, hδ1⟩
    have hδa : δ < a := lt_of_lt_of_le hδ1 (min_le_left _ _)
    have hδ1' : δ < 1 := lt_of_lt_of_le hδ1 (min_le_right _ _)
    have h1 := h (a - 2*δ) (by rw [abs_le]; constructor <;> linarith)
    have hs : 0 < sin δ := sin_pos_of_pos_of_lt_pi hδ0 (by linarith [pi_gt_three])
    have e1 : cos (a - 2*δ) = cos (a-δ) * cos δ + sin (a-δ) * sin δ := by
      rw [show a - 2*δ = (a - δ) - δ by ring, cos_sub]
    have e2 : sin (a - 2*δ) = sin (a-δ) * cos δ - cos (a-δ) * sin δ := by
      rw [show a - 2*δ = (a - δ) - δ by ring, sin_sub]
    have e3 := cos_add (a-δ) δ
    have e4 := sin_add (a-δ) δ
    rw [sub_add_cancel] at e3 e4
    rw [e1, e2, e3, e4] at h1
    by_contra hcon
    have := mul_pos (lt_of_not_ge hcon) hs
    nlinarith
  have hcont : Continuous (fun δ : ℝ => A*sin (a-δ) - B*cos (a-δ)) := by fun_prop
  have ht : Filter.Tendsto (fun δ : ℝ => A*sin (a-δ) - B*cos (a-δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (A*sin (a-0) - B*cos (a-0))) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto ht (Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_min ha one_pos)) key)
  simpa using this

lemma tangent_fn (c e : Point) (r a σ l1 l2 b : ℝ) (hr : 0 < r) (ha0 : 0 < a)
    (hσ : σ = 1 ∨ σ = -1)
    (H : ∀ φ : ℝ, |φ| ≤ a → l1*(ptc c e r φ).1 + l2*(ptc c e r φ).2 ≤ b)
    (hE : l1*(ptc c e r (σ*a)).1 + l2*(ptc c e r (σ*a)).2 = b) :
    (l1*e.1 + l2*e.2)*sin a - σ*(-l1*e.2 + l2*e.1)*cos a ≤ 0 := by
  apply tangent_ineq (l1*e.1+l2*e.2) (σ*(-l1*e.2 + l2*e.1)) a ha0
  intro φ hφ
  have h1 := H (σ*φ) (by rcases hσ with rfl | rfl <;> simpa using hφ)
  rw [← hE] at h1
  simp only [ptc] at h1
  have h2 : r*((l1*e.1+l2*e.2)*cos φ + σ*(-l1*e.2 + l2*e.1)*sin φ)
      ≤ r*((l1*e.1+l2*e.2)*cos a + σ*(-l1*e.2 + l2*e.1)*sin a) := by
    rcases hσ with rfl | rfl
    · simp only [one_mul] at h1 ⊢
      linarith
    · simp only [neg_mul, one_mul, cos_neg, sin_neg] at h1 ⊢
      linarith
  exact le_of_mul_le_mul_left h2 hr

lemma ends (c e : Point) (r a σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ptc c e r (σ*a) = (c.1 + r*(cos a*e.1 - σ*sin a*e.2), c.2 + r*(σ*sin a*e.1 + cos a*e.2)) ∧
    ptc c e r (-(σ*a)) = (c.1 + r*(cos a*e.1 + σ*sin a*e.2),
      c.2 + r*(-(σ*sin a)*e.1 + cos a*e.2)) := by
  rcases hσ with rfl | rfl
  · refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
      simp only [ptc, one_mul, neg_mul, cos_neg, sin_neg, neg_neg] <;> ring
  · refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
      simp only [ptc, one_mul, neg_mul, cos_neg, sin_neg, neg_neg] <;> ring

lemma cone1 (X Y : ℝ) (h : X^2+Y^2 = 1) (hY : 0 ≤ Y) (h4 : 4*Y ≤ X) :
    X ≤ 1 ∧ 17*Y^2 ≤ 1 ∧ 1 ≤ X + Y := by
  have hX : 0 ≤ X := by linarith
  refine ⟨by nlinarith [sq_nonneg Y, sq_nonneg (X-1)], ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 h4) (by linarith : (0:ℝ) ≤ X + 4*Y)]
  · by_contra hcon
    have h1 := mul_pos (sub_pos.2 (not_le.mp hcon)) (by linarith : (0:ℝ) < 1 + (X+Y))
    nlinarith [mul_nonneg hX hY]

lemma cone2 (X Y X' Y' : ℝ) (h : X^2+Y^2 = 1) (h' : X'^2+Y'^2 = 1) (hY : 0 ≤ Y) (h4 : 4*Y ≤ X)
    (hY' : 0 ≤ Y') (h4' : 4*Y' ≤ X') : 16 ≤ 17*(X*X' + Y*Y')^2 := by
  obtain ⟨hX1, hYs, _⟩ := cone1 X Y h hY h4
  obtain ⟨hX'1, hYs', _⟩ := cone1 X' Y' h' hY' h4'
  have hX0 : 0 ≤ X := by linarith
  have hX'0 : 0 ≤ X' := by linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = X*Y' - Y*X' := ⟨_, rfl⟩
  have hZ1 : Z ≤ Y' := by
    rw [hZ]; nlinarith [mul_nonneg hY hX'0, mul_nonneg (sub_nonneg.2 hX1) hY']
  have hZ2 : -Y ≤ Z := by
    rw [hZ]; nlinarith [mul_nonneg hX0 hY', mul_nonneg (sub_nonneg.2 hX'1) hY]
  have hZs : 17*Z^2 ≤ 1 := by
    rcases le_total 0 Z with hz | hz
    · nlinarith [mul_le_mul hZ1 hZ1 hz hY']
    · nlinarith [mul_le_mul (by linarith : -Z ≤ Y) (by linarith : -Z ≤ Y) (by linarith) hY]
  have : (X*X' + Y*Y')^2 = 1 - Z^2 := by
    rw [hZ]; linear_combination (X'^2+Y'^2)*h + h'
  rw [this]; linarith

lemma num_bound (r a : ℝ) (hr : 0 < r) (ha0 : 0 < a) (ha : a ≤ π/2)
    (hc2 : 16 ≤ 17*cos a^2) (hS8' : 2*r*sin a ≤ 8) : 2*r*a ≤ 8081/1000 := by
  have hcos : 0 ≤ cos a := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) ha
  have ha1 : a ≤ 1 := by
    by_contra hcon
    have h1 := cos_le_cos_of_nonneg_of_le_pi zero_le_one (by linarith [pi_pos]) (not_le.mp hcon).le
    have h2 := Real.cos_bound (x := 1) (by norm_num)
    have h3 := (abs_le.mp h2).2
    norm_num at h3
    have h4 : cos a ≤ 6/10 := by linarith
    nlinarith [mul_le_mul h4 h4 hcos (by norm_num)]
  have hcb := Real.cos_bound (x := a) (by rw [abs_of_pos ha0]; exact ha1)
  rw [abs_of_pos ha0] at hcb
  have hcu := (abs_le.mp hcb).2
  have hy : a^2 ≤ 6012/100000 := by
    by_contra hcon
    have hlt := not_le.mp hcon
    have ha2 : a^2 ≤ 1 := by nlinarith
    have h1 := mul_nonneg (sub_nonneg.2 hlt.le)
      (by linarith : (0:ℝ) ≤ 1/2 - 5*(a^2 + 6012/100000)/96)
    have h2 : cos a ≤ 9701283/10000000 := by nlinarith
    nlinarith [mul_le_mul h2 h2 hcos (by norm_num)]
  have hsg := sin_ge_sub_cube ha0.le
  have h1 : 2*r*(a - a^3/6) ≤ 8 := by
    have := mul_le_mul_of_nonneg_left hsg (by positivity : (0:ℝ) ≤ 2*r)
    linarith
  have h2 := mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ) ≤ 2*r*a)
  nlinarith

/-- An arc in the thin triangle ending at a base corner is shorter than 8.081. -/
lemma base_corner (c e : Point) (r a σ τ : ℝ) (he : e.1^2 + e.2^2 = 1) (hr : 0 < r)
    (ha0 : 0 < a) (ha : a ≤ π/2) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (H : ∀ φ : ℝ, |φ| ≤ a → thinTriangle (ptc c e r φ))
    (hE : ptc c e r (σ*a) = (4*τ, 0)) : 2*r*a ≤ 8081/1000 := by
  have hσ2 : σ*σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hτ2 : τ*τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hHτ : ∀ φ : ℝ, |φ| ≤ a → τ*(ptc c e r φ).1 + 4*(ptc c e r φ).2 ≤ 4 := by
    intro φ hφ
    obtain ⟨_, h2, h3⟩ := H φ hφ
    rcases hτ with rfl | rfl <;> linarith
  have T1 := tangent_fn c e r a σ 0 (-1) 0 hr ha0 hσ
    (fun φ hφ => by have := (H φ hφ).1; linarith) (by rw [hE]; norm_num)
  have T2 := tangent_fn c e r a σ τ 4 4 hr ha0 hσ hHτ (by rw [hE]; linarith)
  obtain ⟨hE1, hE2⟩ := Prod.mk.inj ((ends c e r a σ hσ).1.symm.trans hE)
  have hF := H (-(σ*a)) (by rcases hσ with rfl | rfl <;> simp [abs_of_pos ha0])
  have hFτ := hHτ (-(σ*a)) (by rcases hσ with rfl | rfl <;> simp [abs_of_pos ha0])
  rw [(ends c e r a σ hσ).2] at hF hFτ
  obtain ⟨f1, f2, f3⟩ := hF
  dsimp only at f1 f2 f3 hFτ
  have hsin : 0 < sin a := sin_pos_of_pos_of_lt_pi ha0 (by linarith [pi_pos])
  have hcos : 0 ≤ cos a := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) ha
  obtain ⟨S, hS⟩ : ∃ S, S = 2*r*sin a := ⟨_, rfl⟩
  have hSpos : 0 < S := by rw [hS]; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = -τ*(σ*e.2) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = -σ*e.1 := ⟨_, rfl⟩
  obtain ⟨X', hX'⟩ : ∃ X, X = -τ*(sin a*e.1 + σ*cos a*e.2) := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y, Y = sin a*e.2 - σ*cos a*e.1 := ⟨_, rfl⟩
  have hXY : X^2 + Y^2 = 1 := by
    rw [hX, hY]; linear_combination σ^2*e.2^2*hτ2 + σ^2*he + hσ2
  have hXY' : X'^2 + Y'^2 = 1 := by
    rw [hX', hY']
    linear_combination (sin a*e.1 + σ*cos a*e.2)^2*hτ2 + (cos a^2)*hσ2
      + (sin a^2 + σ^2*cos a^2)*he + sin_sq_add_cos_sq a
  have hdot : X*X' + Y*Y' = cos a := by
    rw [hX, hY, hX', hY']
    linear_combination (σ*e.2*(sin a*e.1 + σ*cos a*e.2))*hτ2 + (cos a*(e.1^2+e.2^2))*hσ2
      + cos a*he
  have hY0 : 0 ≤ Y := by
    have : 0 ≤ S*Y := by rw [hS, hY]; linarith
    exact nonneg_of_mul_nonneg_right this hSpos
  have hXY4 : 4*Y ≤ X := by
    have : 0 ≤ S*(X - 4*Y) := by
      rw [hS, hX, hY]
      have e : τ*(c.1 + r*(cos a*e.1 + σ*sin a*e.2)) + 4*(c.2 + r*(-(σ*sin a)*e.1 + cos a*e.2))
          = 4 - 2*r*sin a*(-τ*(σ*e.2) - 4*(-σ*e.1)) := by
        linear_combination τ*hE1 + 4*hE2 + 4*hτ2
      linarith
    linarith [nonneg_of_mul_nonneg_right this hSpos]
  have hS8 : S*(X + 4*Y) ≤ 8 := by
    rw [hS, hX, hY]
    rcases hτ with rfl | rfl
    · linarith
    · linarith
  have hY'0 : 0 ≤ Y' := by rw [hY']; linarith
  have hXY4' : 4*Y' ≤ X' := by rw [hX', hY']; linarith
  obtain ⟨hX1, hYs, hXYs⟩ := cone1 X Y hXY hY0 hXY4
  have hc2 : 16 ≤ 17*cos a^2 := by
    rw [← hdot]; exact cone2 X Y X' Y' hXY hXY' hY0 hXY4 hY'0 hXY4'
  have hS8' : S ≤ 8 := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : (1:ℝ) ≤ X + 4*Y) hSpos.le]
  rw [hS] at hS8'
  exact num_bound r a hr ha0 ha hc2 hS8'

/-- An arc in the thin triangle ending at the apex is short. -/
lemma top_corner (c e : Point) (r a σ : ℝ) (he : e.1^2 + e.2^2 = 1) (hr : 0 < r)
    (ha0 : 0 < a) (ha : a ≤ π/2) (hσ : σ = 1 ∨ σ = -1)
    (H : ∀ φ : ℝ, |φ| ≤ a → thinTriangle (ptc c e r φ))
    (hE : ptc c e r (σ*a) = (0, 1)) : 2*r*a ≤ 7 := by
  have hσ2 : σ*σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨hE1, hE2⟩ := Prod.mk.inj ((ends c e r a σ hσ).1.symm.trans hE)
  have hF := H (-(σ*a)) (by rcases hσ with rfl | rfl <;> simp [abs_of_pos ha0])
  rw [(ends c e r a σ hσ).2] at hF
  obtain ⟨f1, f2, f3⟩ := hF
  dsimp only at f1 f2 f3
  obtain ⟨x', hx'⟩ : ∃ x, x = c.1 + r*(cos a*e.1 + σ*sin a*e.2) := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y, y = c.2 + r*(-(σ*sin a)*e.1 + cos a*e.2) := ⟨_, rfl⟩
  rw [← hx', ← hy'] at f2 f3
  rw [← hy'] at f1
  have hS : (2*r*sin a)^2 = x'^2 + (y'-1)^2 := by
    have e1 : x' = 2*r*σ*sin a*e.2 := by rw [hx']; linear_combination hE1
    have e2 : y' - 1 = -(2*r*σ*sin a*e.1) := by rw [hy']; linear_combination hE2
    rw [e1, e2]
    linear_combination (-(4*r^2*sin a^2*(e.1^2+e.2^2)))*hσ2 - (4*r^2*sin a^2)*he
  have hb : x'^2 + (y'-1)^2 ≤ 17 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 4*(1-y') - x') (by linarith : (0:ℝ) ≤ 4*(1-y') + x'),
      mul_nonneg f1 (by linarith : (0:ℝ) ≤ 1 - y'), mul_nonneg f1 f1]
  have hsin : 0 < sin a := sin_pos_of_pos_of_lt_pi ha0 (by linarith [pi_pos])
  have hS2 : 2*r*sin a ≤ 42/10 :=
    (abs_le_of_sq_le_sq' (by rw [hS]; norm_num; linarith) (by norm_num)).2
  have hj := mul_le_sin ha0.le ha
  have hj' : 2*a ≤ π*sin a := by
    have := mul_le_mul_of_nonneg_left hj pi_pos.le
    rwa [show π*(2/π*a) = 2*a by field_simp] at this
  nlinarith [mul_le_mul_of_nonneg_left hj' hr.le, pi_lt_d2, mul_pos hr hsin, pi_pos]

/-- The comparison arc: half-angle `1/4`, tangent to both legs, ends on the base. -/
lemma cos_quarter : (484455502959:ℝ)/500000000000 ≤ cos (1/4) := by
  have h0 : (999877926583:ℝ)/1000000000000 ≤ cos (1/64) := by
    have h := Real.cos_bound (x := 1/64) (by rw [abs_of_nonneg] <;> norm_num)
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/64)] at h
    have h' := (abs_le.mp h).1
    norm_num at h' ⊢
    linarith
  have dbl : ∀ (x b b' : ℝ), 0 ≤ b → b ≤ cos x → b' ≤ 2*b^2 - 1 → b' ≤ cos (2*x) := by
    intro x b b' hb0 hb hb'
    rw [cos_two_mul]
    nlinarith [mul_le_mul hb hb hb0 (le_trans hb0 hb)]
  have h1 : (199902347227:ℝ)/200000000000 ≤ cos (1/32) := by
    have := dbl (1/64) _ ((199902347227:ℝ)/200000000000) (by norm_num) h0 (by norm_num)
    rwa [show (2:ℝ)*(1/64) = 1/32 by norm_num] at this
  have h2 : (998047421343:ℝ)/1000000000000 ≤ cos (1/16) := by
    have := dbl (1/32) _ ((998047421343:ℝ)/1000000000000) (by norm_num) h1 (by norm_num)
    rwa [show (2:ℝ)*(1/32) = 1/16 by norm_num] at this
  have h3 : (496098655249:ℝ)/500000000000 ≤ cos (1/8) := by
    have := dbl (1/16) _ ((496098655249:ℝ)/500000000000) (by norm_num) h2 (by norm_num)
    rwa [show (2:ℝ)*(1/16) = 1/8 by norm_num] at this
  have := dbl (1/8) _ ((484455502959:ℝ)/500000000000) (by norm_num) h3 (by norm_num)
  rwa [show (2:ℝ)*(1/8) = 1/4 by norm_num] at this

lemma good_arc : ∃ A : CircularArc, Fits thinTriangle A ∧ 8081/1000 < length A := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = cos (1/4:ℝ) := ⟨_, rfl⟩
  have hκ0 := cos_quarter
  rw [← hκ] at hκ0
  have hκ1 : κ ≤ 1 := by rw [hκ]; exact cos_le_one _
  have hs1 : Real.sqrt 17 < 41231057/10000000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs2 : (412/100:ℝ) < Real.sqrt 17 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs3 : Real.sqrt 17^2 = 17 := Real.sq_sqrt (by norm_num)
  have hden : 0 < Real.sqrt 17 - 4*κ := by linarith
  obtain ⟨R, hR⟩ : ∃ R, R = 4/(Real.sqrt 17 - 4*κ) := ⟨_, rfl⟩
  have hRpos : 0 < R := by rw [hR]; positivity
  have hRd : R*(Real.sqrt 17 - 4*κ) = 4 := by rw [hR]; field_simp
  refine ⟨⟨(0, -(R*κ)), (0, 1), by norm_num, R, hRpos, 1/4, by norm_num,
    by linarith [pi_gt_three]⟩, ?_, ?_⟩
  · intro u hu hb
    have hb' : κ ≤ u.2 := by
      have : cos (1/4:ℝ) ≤ (0:ℝ)*u.1 + 1*u.2 := hb
      rw [hκ]; linarith
    have h1 : u.1 + 4*u.2 ≤ Real.sqrt 17 :=
      le_trans (le_abs_self _) (Real.abs_le_sqrt (by nlinarith [sq_nonneg (4*u.1 - u.2)]))
    have h2 : -u.1 + 4*u.2 ≤ Real.sqrt 17 :=
      le_trans (le_abs_self _) (Real.abs_le_sqrt (by nlinarith [sq_nonneg (4*u.1 + u.2)]))
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ -(R*κ) + R*u.2
      nlinarith [mul_nonneg hRpos.le (sub_nonneg.2 hb')]
    · show 0 + R*u.1 + 4*(-(R*κ) + R*u.2) ≤ 4
      nlinarith [mul_le_mul_of_nonneg_left h1 hRpos.le]
    · show -(0 + R*u.1) + 4*(-(R*κ) + R*u.2) ≤ 4
      nlinarith [mul_le_mul_of_nonneg_left h2 hRpos.le]
  · show 8081/1000 < 2*R*(1/4)
    have : 16162/1000 < R := by
      rw [hR, lt_div_iff₀ hden]; linarith
    linarith

lemma tri_final (A : CircularArc) (hA : Longest thinTriangle A) :
    A.a < π ∧ ¬corner (endpoints A 1) ∧ ¬corner (endpoints A (-1)) := by
  obtain ⟨A1, hA1, hlen1⟩ := good_arc
  have hL : 8081/1000 < 2*A.r*A.a := lt_of_lt_of_le hlen1 (hA.2 A1 hA1)
  have hr := A.pos
  have ha_lt : A.a < π := by
    by_contra h
    have ha : A.a = π := le_antisymm A.angle.2 (not_lt.mp h)
    have hm1 : -1 ≤ A.middle.2 ∧ A.middle.2 ≤ 1 := by
      constructor <;> nlinarith [A.unit, sq_nonneg (A.middle.2+1), sq_nonneg (A.middle.2-1),
        sq_nonneg A.middle.1]
    have h1 : thinTriangle (A.center.1 + A.r*0, A.center.2 + A.r*1) :=
      hA.1 (0, 1) (by norm_num) (by rw [ha, cos_pi]; show (-1:ℝ) ≤ A.middle.1*0 + A.middle.2*1; linarith [hm1.1])
    have h2 : thinTriangle (A.center.1 + A.r*0, A.center.2 + A.r*(-1)) :=
      hA.1 (0, -1) (by norm_num) (by rw [ha, cos_pi]; show (-1:ℝ) ≤ A.middle.1*0 + A.middle.2*(-1); linarith [hm1.2])
    obtain ⟨_, p2, p3⟩ := h1
    obtain ⟨q1, _, _⟩ := h2
    dsimp only at p2 p3 q1
    have : 2*A.r ≤ 1 := by linarith
    rw [ha] at hL
    nlinarith [pi_lt_d2, pi_pos]
  have ha2 : A.a ≤ π/2 := (longest_angle tri_conv A hA).resolve_right ha_lt.ne
  have H : ∀ φ : ℝ, |φ| ≤ A.a → thinTriangle (ptc A.center A.middle A.r φ) :=
    fun φ hφ => fits_angle hA.1 A.unit A.angle.2 hφ
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ¬corner (ptc A.center A.middle A.r (σ*A.a)) := by
    intro σ hσ hc
    rcases hc with h | h | h
    · have := base_corner A.center A.middle A.r A.a σ (-1) A.unit hr A.angle.1 ha2 hσ
        (Or.inr rfl) H (by rw [h]; norm_num)
      linarith
    · have := base_corner A.center A.middle A.r A.a σ 1 A.unit hr A.angle.1 ha2 hσ
        (Or.inl rfl) H (by rw [h]; norm_num)
      linarith
    · have := top_corner A.center A.middle A.r A.a σ A.unit hr A.angle.1 ha2 hσ H h
      linarith
  have e1 : endpoints A 1 = ptc A.center A.middle A.r (1*A.a) := by simp [endpoints, ptc]
  have e2 : endpoints A (-1) = ptc A.center A.middle A.r (-1*A.a) := by simp [endpoints, ptc]
  rw [e1, e2]
  exact ⟨ha_lt, key 1 (Or.inl rfl), key (-1) (Or.inr rfl)⟩

end OMA.P460021

theorem OMA.solution : type_of% @OMA.S_mo_460021.main := by
  refine ⟨fun n p hsb => ⟨OMA.P460021.exists_longest (OMA.P460021.region_conv p)
    (OMA.P460021.region_closed p) hsb,
    fun A hA => OMA.P460021.longest_angle (OMA.P460021.region_conv p) A hA,
    fun m hm => OMA.P460021.chords (OMA.P460021.region_conv p)
      (OMA.P460021.region_closed p) hsb m hm⟩,
    OMA.P460021.exists_longest OMA.P460021.tri_conv OMA.P460021.tri_closed OMA.P460021.tri_sb,
    OMA.P460021.tri_final⟩
