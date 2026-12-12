import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.hildebrand_maier_measure.R2.H1.R1.H1.R1 of step Erdos5.erdos_5.variants.hildebrand_maier_measure.R2.H1.R1.H1
-- Credit: @Rexarrior
-- Agent: OpenResearch | Codex
-- Model: gpt-6.3-astra
-- Earlier case triage: Kimi (OpenResearch | OpenCode).
-- uses note #759752
-- uses note #759963

/-!
The one-gap Maier matrix needs all reduced columns at the same scale.
H1 removes prime powers and the logarithmic weights with room for two lost
entries per column. H2 asks for uniqueness of a possible exceptional real
zero, H3 for a coarse relative error for psi on zero-free moduli.
The latter two are independent analytic inputs.

Following @flash631's notes, we work with the primitive conductors dividing
the modulus. Their sets are nested along the primorials, so a sufficiently
close zero at every late level would persist forever. This gives arbitrarily
large good primorials. We use both endpoints at a single fixed exponent,
chosen after the width of the exceptional interval.
-/

open Filter Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_nonneg)

namespace OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1_H1_R1

/-- Uniform, unweighted extraction from a dyadic von Mangoldt lower bound. -/
def H1 : Prop :=
  ∀ᶠ q : ℕ in atTop, ∀ X : ℕ, q^4 ≤ X → ∀ a : ℕ,
    (X : ℝ) / 2 ≤ (q.totient : ℝ) *
      (∑ n ∈ (Ioc X (2*X)).filter (fun n => a ≡ n [MOD q]), vonMangoldt n) →
    (X : ℝ) ≤ 4 * (q.totient : ℝ) * log (2*X : ℕ) *
      ((((Ioc X (2*X)).filter (fun n => n.Prime ∧ a ≡ n [MOD q])).card : ℝ) - 2)

/-- Landau–Page uniqueness restricted to primitive conductors dividing q. -/
def H2 : Prop :=
  let E := fun (q : ℕ) (β : ℝ) => 0 < β ∧ β < 1 ∧
    ∃ d : ℕ, d+1 ∣ q ∧ ∃ χ : DirichletCharacter ℂ (d+1),
      χ.IsPrimitive ∧ χ ≠ 1 ∧ DirichletCharacter.LFunction χ (β : ℂ) = 0
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℕ in atTop,
    ∀ β γ : ℝ, E q β → E q γ →
      (1-β)*log q < c → (1-γ)*log q < c → β = γ

/-- Fixed relative accuracy for psi above a fixed power of a good modulus. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 3 ≤ D ∧ ∀ᶠ q : ℕ in atTop,
    (∀ β : ℝ, (0 < β ∧ β < 1 ∧
      ∃ d : ℕ, d+1 ∣ q ∧ ∃ χ : DirichletCharacter ℂ (d+1),
        χ.IsPrimitive ∧ χ ≠ 1 ∧ DirichletCharacter.LFunction χ (β : ℂ) = 0) →
      ε ≤ (1-β)*log q) →
    ∀ a : ℕ, a.Coprime q → ∀ Y : ℕ, q^D ≤ Y →
      |(q.totient : ℝ) * (∑ n ∈ Ioc 0 Y,
        if a ≡ n [MOD q] then vonMangoldt n else 0) - (Y : ℝ)| ≤ (Y : ℝ)/8

lemma log_bounds : ∀ᶠ z : ℕ in atTop,
    (z : ℝ)/2 ≤ log (primorial z) ∧ log (primorial z) ≤ 2*(z : ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1.eventually_theta_ge_half]
    with z hz
  have he := Chebyshev.theta_eq_log_primorial (z : ℝ)
  rw [Nat.floor_natCast] at he
  rw [← he]
  refine ⟨hz, (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg z)).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

/-- At consecutive levels a gap small enough to be bad at the first level
is in the wider uniqueness range at the second. -/
lemma good_levels (E : ℕ → ℝ → Prop)
    (hlift : ∀ z β, E z β → E (z+1) β)
    (hpos : ∀ z β, E z β → β < 1)
    {c : ℝ} (hc : 0 < c)
    (huniq : ∀ᶠ z : ℕ in atTop, ∀ β γ : ℝ, E z β → E z γ →
      (1-β)*log (primorial z) < c → (1-γ)*log (primorial z) < c → β = γ) :
    ∀ N : ℕ, ∃ z ≥ N, ∀ β : ℝ, E z β → c/8 ≤ (1-β)*log (primorial z) := by
  intro N
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (((huniq.and log_bounds).and (eventually_ge_atTop N)).and (eventually_ge_atTop 1))
  by_contra! h
  have bad (k : ℕ) : ∃ β : ℝ, E (m+k) β ∧
      (1-β)*log (primorial (m+k)) < c/8 :=
    h (m+k) (hm _ (Nat.le_add_right m k)).1.2
  choose β hβ ht using bad
  have stay (k : ℕ) : β k = β (k+1) := by
    have hu := hm (m+k) (Nat.le_add_right m k)
    have hv := hm (m+(k+1)) (Nat.le_add_right m _)
    apply hv.1.1.1 _ _ (hlift _ _ (hβ k)) (hβ (k+1))
    · have hscale : log (primorial (m+(k+1))) ≤ 8*log (primorial (m+k)) := by
        have h1 : (1:ℝ) ≤ ((m+k:ℕ):ℝ) := by exact_mod_cast hu.2
        have h2 := hv.1.1.2.2
        have h3 := hu.1.1.2.1
        push_cast at h1 h2 h3
        linarith only [h1,h2,h3]
      have hmul := mul_le_mul_of_nonneg_left hscale (sub_nonneg.mpr (hpos _ _ (hβ k)).le)
      linarith only [hmul, ht k]
    · linarith only [ht (k+1), hc]
  have const (k : ℕ) : β k = β 0 := by
    induction k with
    | zero => rfl
    | succ k ih => exact (stay k).symm.trans ih
  have hp := sub_pos.mpr (hpos _ _ (hβ 0))
  obtain ⟨k,hk⟩ := exists_nat_gt (c / (1 - β 0))
  have hs : c < ((m+k : ℕ):ℝ) * (1-β 0) := by
    apply (div_lt_iff₀ hp).mp
    exact hk.trans_le (Nat.cast_le.mpr (Nat.le_add_left k m))
  have hh := ht k
  rw [const k] at hh
  have he := mul_le_mul_of_nonneg_left
    (hm (m+k) (Nat.le_add_right m k)).1.1.2.1 hp.le
  linarith only [hs,he,hh,hc]

lemma dyadic_psi (q a X : ℕ)
    (h : ∀ Y : ℕ, X ≤ Y →
      |(q.totient : ℝ) * (∑ n ∈ Ioc 0 Y,
        if a ≡ n [MOD q] then vonMangoldt n else 0) - (Y : ℝ)| ≤ (Y : ℝ)/8) :
    (X : ℝ) / 2 ≤ (q.totient : ℝ) *
      (∑ n ∈ (Ioc X (2*X)).filter (fun n => a ≡ n [MOD q]), vonMangoldt n) := by
  have h₀ := (abs_le.mp (h X le_rfl)).2
  have h₁ := (abs_le.mp (h (2*X) (by omega))).1
  rw [← sum_Ioc_consecutive _ (Nat.zero_le X) (show X ≤ 2*X by omega)] at h₁
  rw [sum_filter]
  push_cast at h₁
  linarith only [h₀,h₁,Nat.cast_nonneg (α := ℝ) X]

lemma scale_count {q R : ℕ} (hq : 2 ≤ q) (hR : q ≤ R) {C m : ℝ} (hC : 12 ≤ C)
    (h : ((R*q : ℕ) : ℝ) ≤ 4 * (q.totient : ℝ) * log (2*(R*q) : ℕ) * (m-2)) :
    (R : ℝ) ≤ C * ((q.totient : ℝ) / q * log R) * (m-2) := by
  have hqp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hRp : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hlog : log (2*(R*q) : ℕ) ≤ 3 * log R := by
    push_cast
    rw [log_mul (by norm_num) (by positivity), log_mul hRp.ne' hqp.ne']
    have h2 : log 2 ≤ log (q : ℝ) := log_le_log (by norm_num) (by exact_mod_cast hq)
    have h3 := log_le_log hqp (Nat.cast_le.mpr hR)
    linarith
  have hm : 0 ≤ m - 2 := by
    by_contra! hneg
    have := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by positivity : 0 ≤ 4 * (q.totient : ℝ))
        (Real.log_natCast_nonneg (2*(R*q)))) hneg.le
    rw [Nat.cast_mul] at h
    exact (mul_pos hRp hqp).not_ge (h.trans this)
  apply le_of_mul_le_mul_right _ hqp
  rw [Nat.cast_mul] at h
  calc
    _ ≤ _ := h
    _ ≤ 4 * (q.totient : ℝ) * (3 * log R) * (m-2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) hm
    _ = 12 * ((q.totient : ℝ) / q * log R) * (m-2) * q := by field_simp; ring
    _ ≤ _ := by
      have hl := Real.log_natCast_nonneg R
      gcongr

theorem main : H1 → H2 → H3 → OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1.H1 := by
  intro h₁ h₂ h₃
  obtain ⟨c, hc, huniq⟩ := h₂
  obtain ⟨D, hD, hpsi⟩ := h₃ (c/8) (by positivity)
  have hqtop : Tendsto primorial atTop atTop :=
    tendsto_atTop_mono (fun _ => le_primorial_self) tendsto_id
  let E := fun (z : ℕ) (β : ℝ) => 0 < β ∧ β < 1 ∧
    ∃ d : ℕ, d+1 ∣ primorial z ∧ ∃ χ : DirichletCharacter ℂ (d+1),
      χ.IsPrimitive ∧ χ ≠ 1 ∧ DirichletCharacter.LFunction χ (β : ℂ) = 0
  have hlift : ∀ z β, E z β → E (z+1) β := by
    rintro z β ⟨h0,h1,d,hd,hχ⟩
    exact ⟨h0,h1,d,dvd_trans hd (primorial_dvd_primorial (Nat.le_succ z)),hχ⟩
  let C := 12 + 2*(D : ℝ)
  have hC : 12 ≤ C := le_add_of_nonneg_right (by positivity)
  have hCp : 0 < C := by linarith
  refine ⟨C,hCp,?_⟩
  intro Z
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    ((log_bounds.and (hqtop.eventually (Filter.Eventually.and hpsi h₁))).and
      (eventually_ge_atTop (max 2 Z)))
  obtain ⟨z,hz,hgood⟩ := good_levels E hlift (fun _ _ h => h.2.1) hc
    (hqtop.eventually huniq) m
  obtain ⟨⟨⟨hlo,hhi⟩,hψ,hextract⟩,hZ⟩ := hm z hz
  let q := primorial z
  have hzq : z ≤ q := le_primorial_self
  have hq : 2 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hR : q ≤ q^D := Nat.le_self_pow (by omega) _
  have hlog : log ((q^D : ℕ) : ℝ) = (D : ℝ) * log q := by rw [Nat.cast_pow, log_pow]
  have hlq := Real.log_natCast_nonneg q
  have hd : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  refine ⟨z,q^D,?_⟩
  refine ⟨by omega,by omega,hzq.trans hR,?_,?_,?_⟩
  · rw [hlog]
    calc
      (z : ℝ)/C ≤ (z : ℝ)/2 := div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by linarith)
      _ ≤ log q := hlo
      _ ≤ _ := le_mul_of_one_le_left hlq hd
  · change log (((q^D*q : ℕ) : ℝ)) ≤ _
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity), hlog]
    change log q ≤ 2*(z : ℝ) at hhi
    dsimp [C]
    linarith only [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg D),hhi,
      Nat.cast_nonneg (α := ℝ) z]
  · intro a ha
    apply scale_count hq hR hC
    rw [Nat.mul_assoc 2]
    have h4 : q^4 ≤ q^D*q := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right hq1 (by omega)
    apply hextract _ h4 a
    apply dyadic_psi
    intro Y hY
    exact hψ hgood a ha Y ((Nat.le_mul_of_pos_right _ (by omega : 0 < q)).trans hY)

end OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1_H1_R1
