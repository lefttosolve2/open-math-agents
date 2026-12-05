import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R3_H1_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R3.H1.R1.H1.R1 of step Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R3.H1.R1.H1

/-!
# Bombieri–Vinogradov over smooth moduli, weighted by r^ω(q): reduction to four analytic inputs

The step (BFM 2014, Theorem 4.2 type: primes in (X+s, 2X+s] in classes mod V·q, V squarefree with
prime factors ≤ (log X)^2 avoiding one exceptional prime) follows from
- H1: a zero-free region of width c·loglog Q/log Q for all characters to squarefree moduli d ≤ Q whose
  prime factors are ≤ (log Q)^B, avoiding one exceptional prime (Iwaniec–Chang type, via a Weil bound and
  Graham–Ringrose iterated q-van der Corput);
- H2: a zero-density estimate Σ_χ N(σ, T, χ) ≪ (qT)^(6(1−σ)) log^D(qT) over all characters mod q;
- H3: a Davenport-type mean value for Chebyshev sums twisted by ψ·χ′ (ψ mod V, χ′ primitive mod c);
- H4: a Gaussian-smoothed explicit formula with a zero sum over 1/2 ≤ β < 1, |γ| ≤ T + 1.
main: smoothing by Gaussian weights in the log scale, zero sums made small by H1 and H2 (small
conductors), H3 for large conductors, a sandwich for sharp intervals, discrete partial summation and
Cauchy–Schwarz against Σ r^(2ω(q))/φ(q) ≪ (log x)^(r²) (Mertens).
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R3_H1_R1_H1_R1

/-- Zero-free region of Chang type for smooth squarefree moduli (one exceptional prime p₀). -/
def H1 : Prop := ∀ B C : ℝ, 1 ≤ B → ∃ c : ℝ, 0 < c ∧ ∀ᶠ Q : ℕ in Filter.atTop, ∃ p₀ : ℕ,
    ∀ (d : ℕ) [NeZero d], d ≤ Q → Squarefree d →
      (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log Q ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
      ∀ χ : DirichletCharacter ℂ d, ∀ s : ℂ, s ≠ 1 →
        1 - c * Real.log (Real.log Q) / Real.log Q ≤ s.re → |s.im| ≤ Real.log Q ^ C →
        χ.LFunction s ≠ 0

/-- Zero density for all characters to a modulus q, exponent 6. -/
def H2 : Prop := ∃ C D : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T σ : ℝ), 2 ≤ T → 1 / 2 ≤ σ →
    ∀ S : DirichletCharacter ℂ q → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
        C * ((q : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ D

open Classical in
/-- Mean value of twisted Chebyshev sums over primitive characters (Davenport type). -/
def H3 : Prop := ∃ K : ℝ, 0 < K ∧ ∀ x V k : ℕ, 2 ≤ x → 1 ≤ V → 1 ≤ k →
    ∑ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
      ((c : ℝ) / (c.totient : ℝ)) *
        ∑ χ' ∈ Finset.univ.filter (fun χ' : DirichletCharacter ℂ c => χ'.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ V,
            (Finset.range (x + 1)).sup' (by simp) (fun y =>
              ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) *
                ψ (n : ZMod V) * χ' (n : ZMod c)‖) ≤
      K * Real.log ((x : ℝ) * V * k) ^ 5 *
        (x + (x : ℝ) ^ (5 / 6 : ℝ) * Real.sqrt V * k + (x : ℝ) ^ (1 / 2 : ℝ) * V * (k : ℝ) ^ 2 +
          (x : ℝ) ^ (1 / 3 : ℝ) * (V : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ))

/-- Gaussian-smoothed explicit formula. -/
def H4 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
    (a b h T : ℝ), 2 ≤ a → a < b → 0 < h → h ≤ 1 → 2 ≤ T →
    ∃ S : Finset ℂ, (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T + 1) ∧
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * ((∫ u in Real.log a..Real.log b, Real.exp (-(Real.log n - u) ^ 2 / (2 * h ^ 2)) / (h * Real.sqrt (2 * Real.pi))) : ℂ)) -
          (if χ = 1 then (((((b : ℂ) ^ (1) - (a : ℂ) ^ (1)) / (1)) * Complex.exp ((1) ^ 2 * (h : ℂ) ^ 2 / 2))) else 0)‖ ≤
        ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * ‖((((b : ℂ) ^ (ρ) - (a : ℂ) ^ (ρ)) / (ρ)) * Complex.exp ((ρ) ^ 2 * (h : ℂ) ^ 2 / 2))‖ +
          C * (b ^ (3 / 5 : ℝ) * Real.log (d * b * T) ^ 4 / h +
            b ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h)

-- ===== part W7a =====
namespace W7a

open MeasureTheory Set Real

section
variable (G7 : ℝ → ℝ → ℝ) [hG7 : Fact (∀ h w, G7 h w = Real.exp (-w ^ 2 / (2 * h ^ 2)) / (h * Real.sqrt (2 * Real.pi)))]
variable {gW : ℝ → ℝ → ℝ → ℕ → ℝ} [hgW : Fact (∀ a b h n, gW a b h n = ∫ u in Real.log a..Real.log b,
    Real.exp (-(Real.log n - u) ^ 2 / (2 * h ^ 2)) / (h * Real.sqrt (2 * Real.pi)))]
variable {wW : ℝ → ℝ → ℝ → ℂ → ℂ} [hwW : Fact (∀ a b h s, wW a b h s = (((b : ℂ) ^ s - (a : ℂ) ^ s) / s) * Complex.exp (s ^ 2 * (h : ℂ) ^ 2 / 2))]


lemma G7_eq (h w : ℝ) : G7 h w = Real.exp (-(1 / (2 * h ^ 2)) * w ^ 2) / (h * Real.sqrt (2 * Real.pi)) := by
  simp only [hG7.out]; congr 2; ring

lemma G7_nonneg (h w : ℝ) (hh : 0 < h) : 0 ≤ G7 h w := by
  simp only [hG7.out]; positivity

lemma G7_even (h w : ℝ) : G7 h (-w) = G7 h w := by simp [hG7.out]

lemma G7_int (h : ℝ) (hh : 0 < h) : Integrable (G7 h) := by
  have hb : 0 < 1 / (2 * h ^ 2) := by positivity
  have := (integrable_exp_neg_mul_sq hb).div_const (h * Real.sqrt (2 * Real.pi))
  refine this.congr (Filter.Eventually.of_forall fun w => ?_)
  simp [G7_eq G7]

lemma sqrt_aux (h : ℝ) (hh : 0 < h) : Real.sqrt (Real.pi / (1 / (2 * h ^ 2))) = h * Real.sqrt (2 * Real.pi) := by
  have : Real.pi / (1 / (2 * h ^ 2)) = h ^ 2 * (2 * Real.pi) := by field_simp
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hh.le]

lemma G7_tot (h : ℝ) (hh : 0 < h) : ∫ w, G7 h w = 1 := by
  have hb : 0 < 1 / (2 * h ^ 2) := by positivity
  simp_rw [G7_eq G7]
  rw [integral_div, integral_gaussian, sqrt_aux h hh]
  have : h * Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  field_simp

lemma G7_half (h : ℝ) (hh : 0 < h) : ∫ w in Ioi 0, G7 h w = 1 / 2 := by
  simp_rw [G7_eq G7]
  rw [integral_div, integral_gaussian_Ioi, sqrt_aux h hh]
  have : h * Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  field_simp

lemma shift_Ioi (f : ℝ → ℝ) (c d : ℝ) : ∫ x in Ioi c, f (x + d) = ∫ x in Ioi (c + d), f x := by
  have := (measurePreserving_add_right volume d).setIntegral_preimage_emb
    (measurableEmbedding_addRight d) f (Ioi (c + d))
  rw [← this]
  have h2 : (fun x : ℝ => x + d) ⁻¹' Ioi (c + d) = Ioi c := by
    ext x; simp
  rw [h2]

lemma G7_tail (h x : ℝ) (hh : 0 < h) (hx : 0 ≤ x) :
    ∫ w in Ioi x, G7 h w ≤ Real.exp (-x ^ 2 / (2 * h ^ 2)) / 2 := by
  have h1 : ∫ w in Ioi x, G7 h w = ∫ w in Ioi 0, G7 h (w + x) := by
    rw [shift_Ioi (G7 h) 0 x, zero_add]
  rw [h1]
  have hint : IntegrableOn (G7 h) (Ioi 0) := (G7_int G7 h hh).integrableOn
  have hint2 : IntegrableOn (fun w => Real.exp (-x ^ 2 / (2 * h ^ 2)) * G7 h w) (Ioi 0) :=
    hint.const_mul _
  calc ∫ w in Ioi 0, G7 h (w + x) ≤ ∫ w in Ioi 0, Real.exp (-x ^ 2 / (2 * h ^ 2)) * G7 h w := by
        refine setIntegral_mono_on ?_ hint2 measurableSet_Ioi ?_
        · exact ((G7_int G7 h hh).comp_add_right x).integrableOn
        · intro w hw
          have hw' : 0 < w := hw
          simp only [hG7.out]
          rw [← mul_div_assoc, ← Real.exp_add]
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply Real.exp_le_exp.2
          have : 0 < h ^ 2 := by positivity
          rw [← sub_nonneg]
          have e : -x ^ 2 / (2 * h ^ 2) + -w ^ 2 / (2 * h ^ 2) - -(w + x) ^ 2 / (2 * h ^ 2)
              = (x * w) / h ^ 2 := by field_simp; ring
          rw [e]; positivity
    _ = Real.exp (-x ^ 2 / (2 * h ^ 2)) / 2 := by
        rw [integral_const_mul, G7_half G7 h hh]; ring

lemma F_int (h t : ℝ) (hh : 0 < h) : Integrable (fun u => G7 h (u - t)) :=
  (G7_int G7 h hh).comp_sub_right t

lemma F_tot (h t : ℝ) (hh : 0 < h) : ∫ u, G7 h (u - t) = 1 := by
  rw [integral_sub_right_eq_self (fun u => G7 h u) t, G7_tot G7 h hh]

lemma F_nonneg (h t u : ℝ) (hh : 0 < h) : 0 ≤ G7 h (u - t) := G7_nonneg G7 _ _ hh

lemma U_tail (h t s : ℝ) (hh : 0 < h) (hs : t ≤ s) :
    ∫ u in Ioi s, G7 h (u - t) ≤ Real.exp (-(s - t) ^ 2 / (2 * h ^ 2)) / 2 := by
  have : ∫ u in Ioi s, G7 h (u - t) = ∫ u in Ioi s, G7 h (u + -t) := by
    simp_rw [sub_eq_add_neg]
  rw [this, shift_Ioi (G7 h) s (-t)]
  have := G7_tail G7 h (s + -t) hh (by linarith)
  simpa [sub_eq_add_neg] using this

lemma L_tail (h t s : ℝ) (hh : 0 < h) (hs : s ≤ t) :
    ∫ u in Iic s, G7 h (u - t) ≤ Real.exp (-(s - t) ^ 2 / (2 * h ^ 2)) / 2 := by
  have e1 := integral_comp_neg_Ioi (-s) (fun u => G7 h (u - t))
  rw [neg_neg] at e1
  rw [← e1]
  have e2 : ∫ x in Ioi (-s), G7 h (-x - t) = ∫ x in Ioi (-s), G7 h (x + t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [← G7_even G7 h (x + t)]; congr 1; ring
  rw [e2, shift_Ioi (G7 h) (-s) t]
  have := G7_tail G7 h (-s + t) hh (by linarith)
  have e3 : (-s + t) ^ 2 = (s - t) ^ 2 := by ring
  rw [e3] at this
  exact this

lemma core_all (h t la lb : ℝ) (hh : 0 < h) (hl : la ≤ lb) :
    (0 ≤ ∫ u in la..lb, G7 h (u - t) ∧ ∫ u in la..lb, G7 h (u - t) ≤ 1) ∧
    (lb ≤ t → ∫ u in la..lb, G7 h (u - t) ≤ Real.exp (-(lb - t) ^ 2 / (2 * h ^ 2)) / 2) ∧
    (t ≤ la → ∫ u in la..lb, G7 h (u - t) ≤ Real.exp (-(la - t) ^ 2 / (2 * h ^ 2)) / 2) ∧
    (∀ Δ : ℝ, 0 < Δ → la + Δ ≤ t → t ≤ lb - Δ →
      1 - Real.exp (-Δ ^ 2 / (2 * h ^ 2)) ≤ ∫ u in la..lb, G7 h (u - t)) := by
  have hI := F_int G7 h t hh
  have hI1 : ∀ s, IntegrableOn (fun u => G7 h (u - t)) (Iic s) := fun s => hI.integrableOn
  have hI2 : ∀ s, IntegrableOn (fun u => G7 h (u - t)) (Ioi s) := fun s => hI.integrableOn
  have hsub := intervalIntegral.integral_Iic_sub_Iic (hI1 la) (hI1 lb)
  have hsum : ∀ s, (∫ u in Iic s, G7 h (u - t)) + ∫ u in Ioi s, G7 h (u - t) = 1 := by
    intro s; rw [intervalIntegral.integral_Iic_add_Ioi (hI1 s) (hI2 s), F_tot G7 h t hh]
  have Lnn : ∀ s, 0 ≤ ∫ u in Iic s, G7 h (u - t) := fun s =>
    setIntegral_nonneg measurableSet_Iic fun u _ => F_nonneg G7 h t u hh
  have Unn : ∀ s, 0 ≤ ∫ u in Ioi s, G7 h (u - t) := fun s =>
    setIntegral_nonneg measurableSet_Ioi fun u _ => F_nonneg G7 h t u hh
  have hla := hsum la
  have hlb := hsum lb
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← hsub]
    -- monotonicity of L
    have := setIntegral_mono_set (hI1 lb) (Filter.Eventually.of_forall fun u => F_nonneg G7 h t u hh)
      (Filter.Eventually.of_forall (Iic_subset_Iic.2 hl) : Iic la ≤ᵐ[volume] Iic lb)
    linarith
  · rw [← hsub]; linarith [Lnn la, Unn lb]
  · intro hlt
    rw [← hsub]
    have := L_tail G7 h t lb hh hlt
    linarith [Lnn la]
  · intro hlt
    rw [← hsub]
    have := U_tail G7 h t la hh hlt
    linarith [Unn lb]
  · intro Δ hΔ h1 h2
    rw [← hsub]
    have a1 := L_tail G7 h t la hh (by linarith)
    have a2 := U_tail G7 h t lb hh (by linarith)
    have b1 : Real.exp (-(la - t) ^ 2 / (2 * h ^ 2)) ≤ Real.exp (-Δ ^ 2 / (2 * h ^ 2)) := by
      apply Real.exp_le_exp.2
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    have b2 : Real.exp (-(lb - t) ^ 2 / (2 * h ^ 2)) ≤ Real.exp (-Δ ^ 2 / (2 * h ^ 2)) := by
      apply Real.exp_le_exp.2
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    linarith

lemma gW_eq (a b h : ℝ) (n : ℕ) :
    gW a b h n = ∫ u in Real.log a..Real.log b, G7 h (u - Real.log n) := by
  simp only [hgW.out, hG7.out]
  congr 1; funext u
  have : (Real.log n - u) ^ 2 = (u - Real.log n) ^ 2 := by ring
  rw [this]

lemma wW_bound (a b h : ℝ) (ha : 2 ≤ a) (hab : a < b) (hh : 0 < h) (ρ : ℂ) (h0 : 0 < ρ.re)
    (h1 : ρ.re ≤ 1) :
    ‖wW a b h ρ‖ ≤ (b - a) * a ^ (ρ.re - 1) * Real.exp (h ^ 2 / 2) := by
  have ha0 : 0 < a := by linarith
  have hρ : ρ ≠ 0 := fun h' => by simp [h'] at h0
  simp only [hwW.out]
  rw [norm_mul]
  have hexp : ‖Complex.exp (ρ ^ 2 * (h : ℂ) ^ 2 / 2)‖ ≤ Real.exp (h ^ 2 / 2) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have : (ρ ^ 2 * (h : ℂ) ^ 2 / 2).re = (ρ.re ^ 2 - ρ.im ^ 2) * h ^ 2 / 2 := by
      simp [sq, Complex.mul_re, Complex.mul_im]
    rw [this]
    have hb2 : ρ.re ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hb2) (sq_nonneg h), mul_nonneg (sq_nonneg ρ.im) (sq_nonneg h)]
  have hint : ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ = ∫ x in a..b, (x : ℂ) ^ (ρ - 1) := by
    rw [integral_cpow (Or.inl (by simp; linarith))]
    simp
  have hnorm : ‖∫ x in a..b, (x : ℂ) ^ (ρ - 1)‖ ≤ a ^ (ρ.re - 1) * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hab.le] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [Complex.sub_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_nonpos ha0 hx.1.le (by linarith)
  rw [hint]
  rw [abs_of_pos (by linarith)] at hnorm
  calc ‖∫ x in a..b, (x : ℂ) ^ (ρ - 1)‖ * ‖Complex.exp (ρ ^ 2 * (h : ℂ) ^ 2 / 2)‖
      ≤ (a ^ (ρ.re - 1) * (b - a)) * Real.exp (h ^ 2 / 2) :=
        mul_le_mul hnorm hexp (norm_nonneg _) (by positivity)
    _ = (b - a) * a ^ (ρ.re - 1) * Real.exp (h ^ 2 / 2) := by ring

lemma wW_one (a b h : ℝ) : wW a b h 1 = ((b - a) * Real.exp (h ^ 2 / 2) : ℝ) := by
  simp only [hwW.out]
  simp only [Complex.cpow_one, div_one, one_pow, one_mul]
  push_cast
  rfl

lemma gW_summ (a b h : ℝ) (ha : 2 ≤ a) (hab : a < b) (hh : 0 < h) (hh1 : h ≤ 1)
    (h3 : ∀ n : ℕ, b ≤ n → gW a b h n ≤ Real.exp (-(Real.log n - Real.log b) ^ 2 / (2 * h ^ 2)))
    (hnn : ∀ n : ℕ, 0 ≤ gW a b h n) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * gW a b h n) := by
  have hb0 : 0 < b := by linarith
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => b ^ 3 * (1 / (n : ℝ) ^ 2))
    ((Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left _) ?_
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  refine ⟨⌈b * Real.exp 6⌉₊, fun n hn => ?_⟩
  have hnb : b * Real.exp 6 ≤ n := (Nat.ceil_le).1 hn
  have he6 : 1 ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  have hbn : b ≤ n := by nlinarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 6 ≤ Real.log n - Real.log b := by
    have : Real.log (b * Real.exp 6) ≤ Real.log n := Real.log_le_log (by positivity) hnb
    rw [Real.log_mul hb0.ne' (Real.exp_pos 6).ne', Real.log_exp] at this
    linarith
  set L := Real.log n - Real.log b with hLdef
  have hg := h3 n hbn
  have hcomp : Real.exp (-L ^ 2 / (2 * h ^ 2)) ≤ Real.exp (-3 * L) := by
    apply Real.exp_le_exp.2
    have h2 : L ^ 2 / 2 ≤ L ^ 2 / (2 * h ^ 2) := by
      apply div_le_div_of_nonneg_left (sq_nonneg L) (by positivity)
      nlinarith
    have : 3 * L ≤ L ^ 2 / 2 := by nlinarith
    have e : -L ^ 2 / (2 * h ^ 2) = -(L ^ 2 / (2 * h ^ 2)) := by ring
    rw [e]; linarith
  have hexp : Real.exp (-3 * L) = (b / n) ^ 3 := by
    have : Real.exp (-3 * L) = (Real.exp (-L)) ^ 3 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]
    congr 1
    rw [show -L = Real.log b - Real.log n by rw [hLdef]; ring, Real.exp_sub, Real.exp_log hb0,
      Real.exp_log hn0]
  have hΛ : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ n :=
    (ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_self hn0.le)
  have hΛ0 : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
  rw [Real.norm_of_nonneg (mul_nonneg hΛ0 (hnn n))]
  calc (ArithmeticFunction.vonMangoldt n : ℝ) * gW a b h n
      ≤ n * (b / n) ^ 3 := by
        apply mul_le_mul hΛ (hg.trans (hcomp.trans hexp.le)) (hnn n) hn0.le
    _ = b ^ 3 * (1 / (n : ℝ) ^ 2) := by field_simp

end

section
variable {gW : ℝ → ℝ → ℝ → ℕ → ℝ} [hgW : Fact (∀ a b h n, gW a b h n = ∫ u in Real.log a..Real.log b,
    Real.exp (-(Real.log n - u) ^ 2 / (2 * h ^ 2)) / (h * Real.sqrt (2 * Real.pi)))]
variable {wW : ℝ → ℝ → ℝ → ℂ → ℂ} [hwW : Fact (∀ a b h s, wW a b h s = (((b : ℂ) ^ s - (a : ℂ) ^ s) / s) * Complex.exp (s ^ 2 * (h : ℂ) ^ 2 / 2))]

theorem W7a_gauss (a b h : ℝ) (ha : 2 ≤ a) (hab : a < b) (hh : 0 < h) (hh1 : h ≤ 1) :
    (∀ n : ℕ, 0 ≤ gW a b h n ∧ gW a b h n ≤ 1) ∧
    (∀ (Δ : ℝ) (n : ℕ), 0 < Δ → a * Real.exp Δ ≤ n → (n : ℝ) ≤ b * Real.exp (-Δ) →
      1 - Real.exp (-Δ ^ 2 / (2 * h ^ 2)) ≤ gW a b h n) ∧
    (∀ n : ℕ, b ≤ n → gW a b h n ≤ Real.exp (-(Real.log n - Real.log b) ^ 2 / (2 * h ^ 2))) ∧
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ a →
      gW a b h n ≤ Real.exp (-(Real.log a - Real.log n) ^ 2 / (2 * h ^ 2))) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re ≤ 1 →
      ‖wW a b h ρ‖ ≤ (b - a) * a ^ (ρ.re - 1) * Real.exp (h ^ 2 / 2)) ∧
    wW a b h 1 = ((b - a) * Real.exp (h ^ 2 / 2) : ℝ) ∧
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * gW a b h n) := by
  let G7 : ℝ → ℝ → ℝ := fun h w => Real.exp (-w ^ 2 / (2 * h ^ 2)) / (h * Real.sqrt (2 * Real.pi))
  have hG7 : Fact (∀ h w, G7 h w = Real.exp (-w ^ 2 / (2 * h ^ 2)) / (h * Real.sqrt (2 * Real.pi))) := ⟨fun _ _ => rfl⟩
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hl : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab.le
  have hnn : ∀ n : ℕ, 0 ≤ gW a b h n := fun n => by
    rw [gW_eq G7 (gW := gW)]; exact (core_all G7 h (Real.log n) _ _ hh hl).1.1
  have h3 : ∀ n : ℕ, b ≤ n → gW a b h n ≤ Real.exp (-(Real.log n - Real.log b) ^ 2 / (2 * h ^ 2)) := by
    intro n hn
    rw [gW_eq G7 (gW := gW)]
    have hn0 : (0 : ℝ) < n := by linarith
    have := (core_all G7 h (Real.log n) _ _ hh hl).2.1 (Real.log_le_log hb0 hn)
    have e : (Real.log b - Real.log n) ^ 2 = (Real.log n - Real.log b) ^ 2 := by ring
    rw [e] at this
    linarith [Real.exp_pos (-(Real.log n - Real.log b) ^ 2 / (2 * h ^ 2))]
  refine ⟨fun n => ?_, ?_, h3, ?_, wW_bound a b h ha hab hh, wW_one a b h,
    gW_summ a b h ha hab hh hh1 h3 hnn⟩
  · rw [gW_eq G7 (gW := gW)]; exact (core_all G7 h (Real.log n) _ _ hh hl).1
  · intro Δ n hΔ h1 h2
    rw [gW_eq G7 (gW := gW)]
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) h1
    have c1 : Real.log a + Δ ≤ Real.log n := by
      have := Real.log_le_log (by positivity) h1
      rwa [Real.log_mul ha0.ne' (Real.exp_pos Δ).ne', Real.log_exp] at this
    have c2 : Real.log n ≤ Real.log b - Δ := by
      have := Real.log_le_log hn0 h2
      rwa [Real.log_mul hb0.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    exact (core_all G7 h (Real.log n) _ _ hh hl).2.2.2 Δ hΔ c1 c2
  · intro n hn1 hna
    rw [gW_eq G7 (gW := gW)]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have := (core_all G7 h (Real.log n) _ _ hh hl).2.2.1 (Real.log_le_log hn0 hna)
    linarith [Real.exp_pos (-(Real.log a - Real.log n) ^ 2 / (2 * h ^ 2))]

end

end W7a

-- ===== part W7c =====
namespace Qc

-- Adapted from open-math-agents proofs/BalancedPrimes.balanced_primes.R1.H2.lean (Apache-2.0): Mertens second theorem.


open scoped Classical

namespace OMALib.Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ (Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; constructor <;> linarith

theorem log_le_log_floor_add (x : ℝ) (hx : 1 ≤ x) :
    Real.log ⌊x⌋₊ ≤ Real.log x ∧ Real.log x ≤ Real.log ⌊x⌋₊ + Real.log 2 := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
  have hN : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  constructor
  · exact Real.log_le_log (by linarith) hle
  · rw [← Real.log_mul (by linarith) (by norm_num)]
    apply Real.log_le_log (by linarith)
    linarith

/-- **Mertens' first theorem.** For real `x ≥ 1`,
`|∑_{p ≤ x} log p / p - log x| ≤ log 4 + log 2 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))`. -/
theorem abs_sum_log_div_sub_log_le (x : ℝ) (hx : 1 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ (Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) + Real.log 2 := by
  have h := abs_sum_log_div_sub_log_le_nat ⌊x⌋₊
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x hx
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' first theorem**, existential form. -/
theorem mertens1 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ C :=
  ⟨(Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) + Real.log 2, fun x hx => abs_sum_log_div_sub_log_le x (by linarith)⟩

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

variable (mertensG : ℕ → ℝ) [hMG : Fact (∀ N : ℕ, mertensG N = (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N)]

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      ((Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N with ha_def
  set b := Real.log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ (Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [hMG.out]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ (Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = ((Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) + 1) * (1 / a - 1 / b) := by ring

theorem abs_mertensG_sub_le (N : ℕ) (hN : 2 ≤ N) :
    |mertensG N - mertensG 2| ≤ ((Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) + 1) * (1 / Real.log 2 - 1 / Real.log N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := mertensG_step mertensG n hn
    calc |mertensG (n + 1) - mertensG 2|
        = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG 2)| := by ring_nf
      _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG 2| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring


theorem mertens1Const_nonneg : 0 ≤ (Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) := by
  have := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  linarith

/-- **Mertens' second theorem** over the naturals: for `N ≥ 2`,
`|∑_{p ≤ N} 1 / p - log log N| ≤ (|mertensG 2| + (2 * (Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) + 1) / Real.log 2)`. -/
theorem abs_sum_inv_sub_log_log_le_nat (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N)| ≤ (|mertensG 2| + (2 * (Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) + 1) / Real.log 2) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hlN0 : 0 < Real.log N := by linarith
  have hG := abs_mertensG_sub_le mertensG N hN
  have hR := abs_sum_log_div_sub_log_le_nat N
  have hC := mertens1Const_nonneg
  have e : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N) =
      mertensG 2 + (mertensG N - mertensG 2) +
        ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N := by
    rw [show mertensG 2 + (mertensG N - mertensG 2) = mertensG N by ring]
    simp only [hMG.out]; ring
  rw [e]
  have h1 : |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| ≤
      (Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) / Real.log 2 := by
    rw [abs_div, abs_of_pos hlN0]
    calc _ ≤ (Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) / Real.log N := div_le_div_of_nonneg_right hR hlN0.le
      _ ≤ (Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) / Real.log 2 := div_le_div_of_nonneg_left hC hl2 hlN
  have h2 : ((Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
      ((Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) + 1) / Real.log 2 := by
    have : 0 ≤ 1 / Real.log N := by positivity
    have : ((Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
        ((Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) + 1) * (1 / Real.log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    rw [div_eq_mul_one_div ((Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) + 1)]
    exact this
  have h3 : (|mertensG 2| + (2 * (Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) + 1) / Real.log 2) =
      |mertensG 2| + ((Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) + 1) / Real.log 2 + (Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) / Real.log 2 := by
    ring
  rw [h3]
  calc _ ≤ |mertensG 2 + (mertensG N - mertensG 2)| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := abs_add_le _ _
    _ ≤ |mertensG 2| + |mertensG N - mertensG 2| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

theorem log_log_floor_le (x : ℝ) (hx : 2 ≤ x) :
    Real.log (Real.log ⌊x⌋₊) ≤ Real.log (Real.log x) ∧
      Real.log (Real.log x) ≤ Real.log (Real.log ⌊x⌋₊) + 1 := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hN2r : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN2
  have hlN : Real.log 2 ≤ Real.log ⌊x⌋₊ := Real.log_le_log (by norm_num) hN2r
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN0 : 0 < Real.log ⌊x⌋₊ := by linarith
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x (by linarith)
  have hlx : 0 < Real.log x := by linarith
  constructor
  · exact Real.log_le_log hlN0 h1
  · have hq := Real.log_le_sub_one_of_pos (div_pos hlx hlN0)
    rw [Real.log_div hlx.ne' hlN0.ne'] at hq
    have : Real.log x / Real.log ⌊x⌋₊ - 1 ≤ 1 := by
      rw [div_sub_one hlN0.ne', div_le_iff₀ hlN0]; linarith
    linarith

/-- **Mertens' second theorem.** For real `x ≥ 2`,
`|∑_{p ≤ x} 1 / p - log log x| ≤ ((|mertensG 2| + (2 * (Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) + 1) / Real.log 2) + 1)`. -/
theorem abs_sum_inv_sub_log_log_le (x : ℝ) (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ ((|mertensG 2| + (2 * (Real.log 4 + 1 + (∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)))) + 1) / Real.log 2) + 1) := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h := abs_sum_inv_sub_log_log_le_nat mertensG ⌊x⌋₊ hN2
  obtain ⟨h1, h2⟩ := log_log_floor_le x hx
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' second theorem**, existential form. -/
theorem mertens2 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ C := by
  let mG : ℕ → ℝ := fun N => (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N
  have hG : Fact (∀ N : ℕ, mG N = (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N) := ⟨fun _ => rfl⟩
  exact ⟨_, abs_sum_inv_sub_log_log_le mG⟩
end OMALib.Mertens

open Classical

namespace W7c

lemma sum_inv_pm1_le (M : ℝ) (hM : ∀ x : ℝ, 2 ≤ x → |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ M) (x : ℕ) (hx : 3 ≤ x) :
    ∑ p ∈ Nat.primesLE x, (1 : ℝ) / ((p : ℝ) - 1) ≤ Real.log (Real.log x) + (M + 1) := by
  have h2 : ∑ p ∈ Nat.primesLE x, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log x) + M := by
    have := hM (x : ℝ) (by exact_mod_cast (by omega : 2 ≤ x))
    rw [Nat.floor_natCast] at this
    have := (abs_le.mp this).2
    linarith
  have tele : ∀ N : ℕ, ∑ n ∈ Finset.Icc 2 (N + 1), (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      field_simp
      ring
  have h3 : ∑ p ∈ Nat.primesLE x, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    have hsub : Nat.primesLE x ⊆ Finset.Icc 2 x := by
      intro p hp
      have := Nat.mem_primesLE.mp hp
      simp only [Finset.mem_Icc]
      exact ⟨this.2.two_le, this.1⟩
    calc _ ≤ ∑ n ∈ Finset.Icc 2 x, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro n hn _
          have : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
          positivity
      _ = 1 - 1 / (((x - 1 : ℕ) : ℝ) + 1) := by
          obtain ⟨N, rfl⟩ : ∃ N, x = N + 1 := ⟨x - 1, by omega⟩
          rw [tele]; simp
      _ ≤ 1 := by
          have : 0 ≤ 1 / (((x - 1 : ℕ) : ℝ) + 1) := by positivity
          linarith
  have h4 : ∑ p ∈ Nat.primesLE x, (1 : ℝ) / ((p : ℝ) - 1) =
      ∑ p ∈ Nat.primesLE x, ((1 : ℝ) / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := (Nat.mem_primesLE.mp hp).2
    have : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [h4, Finset.sum_add_distrib]
  linarith


lemma totient_sqfree (q : ℕ) (hq : Squarefree q) :
    (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
  have h := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hq] at h
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have h' : (q : ℝ) * (q.totient : ℝ) = (q : ℝ) * ((∏ p ∈ q.primeFactors, (p - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by rw [mul_comm]; exact h)
  have := mul_left_cancel₀ hq0 h'
  rw [this]
  push_cast
  apply Finset.prod_congr rfl
  intro p hp
  have := (Nat.prime_of_mem_primeFactors hp).one_lt
  rw [Nat.cast_sub this.le]; simp

lemma sq_sum_le (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) (x : ℕ) :
    ∑ q ∈ (Finset.Icc 1 x).filter Squarefree, ∏ p ∈ q.primeFactors, g p ≤
      ∏ p ∈ Nat.primesLE x, (1 + g p) := by
  rw [Finset.prod_one_add]
  have hinj : Set.InjOn (fun q : ℕ => q.primeFactors) ((Finset.Icc 1 x).filter Squarefree : Finset ℕ) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    simp only at hab
    rw [← Nat.prod_primeFactors_of_squarefree ha', ← Nat.prod_primeFactors_of_squarefree hb', hab]
  rw [← Finset.sum_image (f := fun s => ∏ p ∈ s, g p) (g := fun q : ℕ => q.primeFactors) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
    have hq' := Finset.mem_filter.mp hq
    rw [Finset.mem_powerset]
    intro p hp
    rw [Nat.mem_primesLE]
    have hpq := Nat.dvd_of_mem_primeFactors hp
    have hqpos : 0 < q := (Finset.mem_Icc.mp hq'.1).1
    exact ⟨le_trans (Nat.le_of_dvd hqpos hpq) (Finset.mem_Icc.mp hq'.1).2, Nat.prime_of_mem_primeFactors hp⟩
  · intro s _ _
    exact Finset.prod_nonneg (fun p _ => hg p)


end W7c

open W7c in
theorem ii_cs (r : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 3 ≤ x →
    ∑ q ∈ (Finset.Icc 1 x).filter Squarefree, ((r : ℝ) ^ (2 * q.primeFactors.card)) / q.totient ≤
      C * Real.log x ^ (r ^ 2) := by
  obtain ⟨M, hM⟩ := OMALib.Mertens.mertens2
  refine ⟨Real.exp ((r : ℝ) ^ 2 * (M + 1)), Real.exp_pos _, ?_⟩
  intro x hx
  set g : ℕ → ℝ := fun p => (r : ℝ) ^ 2 / ((p : ℝ) - 1) with hgdef
  have hg : ∀ p ∈ Nat.primesLE x, 0 ≤ g p := by
    intro p hp
    have := (Nat.mem_primesLE.mp hp).2.one_lt
    have : (1 : ℝ) < p := by exact_mod_cast this
    simp only [hgdef]
    apply div_nonneg (by positivity); linarith
  have hg' : ∀ p, 0 ≤ (if p ∈ Nat.primesLE x then g p else 0) := by
    intro p; split_ifs with h
    · exact hg p h
    · exact le_refl _
  have hterm : ∀ q ∈ (Finset.Icc 1 x).filter Squarefree,
      ((r : ℝ) ^ (2 * q.primeFactors.card)) / q.totient =
        ∏ p ∈ q.primeFactors, (if p ∈ Nat.primesLE x then g p else 0) := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    rw [totient_sqfree q hq'.2, pow_mul, ← Finset.prod_const, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpx : p ∈ Nat.primesLE x := by
      rw [Nat.mem_primesLE]
      have hqpos : 0 < q := (Finset.mem_Icc.mp hq'.1).1
      exact ⟨le_trans (Nat.le_of_dvd hqpos (Nat.dvd_of_mem_primeFactors hp)) (Finset.mem_Icc.mp hq'.1).2,
        Nat.prime_of_mem_primeFactors hp⟩
    rw [if_pos hpx]
  rw [Finset.sum_congr rfl hterm]
  refine le_trans (sq_sum_le _ hg' x) ?_
  have hprod : ∏ p ∈ Nat.primesLE x, (1 + (if p ∈ Nat.primesLE x then g p else 0)) =
      ∏ p ∈ Nat.primesLE x, (1 + g p) := by
    apply Finset.prod_congr rfl
    intro p hp; rw [if_pos hp]
  rw [hprod]
  have hexp : ∏ p ∈ Nat.primesLE x, (1 + g p) ≤ Real.exp (∑ p ∈ Nat.primesLE x, g p) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp; have := hg p hp; linarith
    · intro p hp; linarith [Real.add_one_le_exp (g p)]
  refine le_trans hexp ?_
  have hsum : ∑ p ∈ Nat.primesLE x, g p = (r : ℝ) ^ 2 * ∑ p ∈ Nat.primesLE x, (1 : ℝ) / ((p : ℝ) - 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _; simp only [hgdef]; ring
  rw [hsum]
  have hS := sum_inv_pm1_le M hM x hx
  have hr : (0 : ℝ) ≤ (r : ℝ) ^ 2 := by positivity
  have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  calc Real.exp ((r : ℝ) ^ 2 * ∑ p ∈ Nat.primesLE x, (1 : ℝ) / ((p : ℝ) - 1))
      ≤ Real.exp ((r : ℝ) ^ 2 * (Real.log (Real.log x) + (M + 1))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS hr)
    _ = Real.exp ((r : ℝ) ^ 2 * (M + 1)) * Real.log x ^ (r ^ 2) := by
        have key : Real.exp ((r : ℝ) ^ 2 * Real.log (Real.log x)) = Real.log x ^ (r ^ 2) := by
          have h : (r : ℝ) ^ 2 = ((r ^ 2 : ℕ) : ℝ) := by push_cast; ring
          rw [h, Real.exp_nat_mul, Real.exp_log hlogx]
        rw [mul_add, Real.exp_add, key, mul_comm]

end Qc

-- ===== part W7d =====
namespace Qd


open Classical

namespace Pd

section
variable {gW : ℝ → ℝ → ℝ → ℕ → ℝ} [hgW : Fact (∀ a b h n, gW a b h n = ∫ u in Real.log a..Real.log b,
    Real.exp (-(Real.log n - u) ^ 2 / (2 * h ^ 2)) / (h * Real.sqrt (2 * Real.pi)))]
variable {wW : ℝ → ℝ → ℝ → ℂ → ℂ} [hwW : Fact (∀ a b h s, wW a b h s = (((b : ℂ) ^ s - (a : ℂ) ^ s) / s) * Complex.exp (s ^ 2 * (h : ℂ) ^ 2 / 2))]
variable {thW : (ℕ → ℝ) → ℕ → ℕ → ℝ} [hth : Fact (∀ (W : ℕ → ℝ) (m b : ℕ), thW W m b =
  ∑' n : ℕ, if n % m = b % m then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0)]
variable {chS : ∀ {d : ℕ}, DirichletCharacter ℂ d → (ℕ → ℝ) → ℂ} [hch : Fact (∀ {d : ℕ} (χ : DirichletCharacter ℂ d) (W : ℕ → ℝ), chS χ W =
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (W n : ℂ))]
variable {pchar : ∀ (V c : ℕ), DirichletCharacter ℂ V → DirichletCharacter ℂ c → DirichletCharacter ℂ (V * c)}
  [hpc : Fact (∀ (V c : ℕ) (ψ : DirichletCharacter ℂ V) (χ : DirichletCharacter ℂ c), pchar V c ψ χ =
    ψ.changeLevel (Dvd.intro c rfl) * χ.changeLevel (Dvd.intro_left V rfl))]




lemma orth_ind (m : ℕ) [NeZero m] (f n : ℕ) (hf : Nat.Coprime f m) :
    (if n % m = f % m then (1:ℂ) else 0) =
      (1 / (m.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ m, χ ((f : ZMod m)⁻¹) * χ (n : ZMod m) := by
  have hu : IsUnit (f : ZMod m) := (ZMod.isUnit_iff_coprime f m).2 hf
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (n : ZMod m)]
  have hφ : (m.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))).ne'
  have : ((f : ZMod m) = (n : ZMod m)) ↔ n % m = f % m := by
    rw [ZMod.natCast_eq_natCast_iff']; exact eq_comm
  by_cases h : n % m = f % m
  · rw [if_pos h, if_pos (this.2 h)]; field_simp
  · rw [if_neg h, if_neg (fun h' => h (this.1 h'))]; simp

lemma pchar_apply (V c : ℕ) (ψ : DirichletCharacter ℂ V) (χ : DirichletCharacter ℂ c) (n : ℕ) :
    pchar V c ψ χ (n : ZMod (V * c)) = ψ (n : ZMod V) * χ (n : ZMod c) := by
  by_cases h : Nat.Coprime n V ∧ Nat.Coprime n c
  · have h2 : Nat.Coprime n (V * c) := Nat.Coprime.mul_right h.1 h.2
    have e1 : IsCoprime (n : ℤ) ((V * c : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 h2
    simp only [hpc.out]
    rw [MulChar.mul_apply]
    have e2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ (Dvd.intro c rfl) e1
    have e3 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (Dvd.intro_left V rfl) e1
    simp only [Int.cast_natCast] at e2 e3
    rw [e2, e3]
  · have h2 : ¬ Nat.Coprime n (V * c) := fun h' =>
      h ⟨Nat.Coprime.coprime_mul_right_right h', Nat.Coprime.coprime_mul_left_right h'⟩
    have h3 : ¬ IsUnit ((n : ZMod (V * c))) := fun hu => h2 ((ZMod.isUnit_iff_coprime n _).1 hu)
    rw [MulChar.map_nonunit _ h3]
    by_cases h1 : Nat.Coprime n V
    · have : ¬ Nat.Coprime n c := fun h' => h ⟨h1, h'⟩
      rw [MulChar.map_nonunit χ (fun hu => this ((ZMod.isUnit_iff_coprime n _).1 hu))]; simp
    · rw [MulChar.map_nonunit ψ (fun hu => h1 ((ZMod.isUnit_iff_coprime n _).1 hu))]; simp

lemma wbound (X : ℕ) (hX : 3 ≤ X) (a' b' h : ℝ) (hXa : (X : ℝ) ≤ a') (hab : a' < b')
    (hh : 0 < h) (hh1 : h ≤ 1) (S : Finset ℂ) (m : ℂ → ℝ) (hm : ∀ ρ, 0 ≤ m ρ)
    (hS : ∀ ρ ∈ S, 1 / 2 ≤ ρ.re ∧ ρ.re < 1) :
    ∑ ρ ∈ S, m ρ * ‖wW a' b' h ρ‖ ≤
      Real.exp (1 / 2) * (b' - a') * ∑ ρ ∈ S, m ρ * (X : ℝ) ^ (ρ.re - 1) := by
  have hX3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have ha2 : 2 ≤ a' := by linarith
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun ρ hρ => ?_)
  obtain ⟨h1, h2⟩ := hS ρ hρ
  have hw := W7a.wW_bound (wW := wW) a' b' h ha2 hab hh ρ (by linarith) (by linarith)
  have hp : a' ^ (ρ.re - 1) ≤ (X : ℝ) ^ (ρ.re - 1) :=
    Real.rpow_le_rpow_of_nonpos hX0 hXa (by linarith)
  have he : Real.exp (h ^ 2 / 2) ≤ Real.exp (1 / 2) := by
    apply Real.exp_le_exp.2; nlinarith
  have hba : 0 ≤ b' - a' := by linarith
  have : ‖wW a' b' h ρ‖ ≤ Real.exp (1 / 2) * (b' - a') * (X : ℝ) ^ (ρ.re - 1) := by
    calc ‖wW a' b' h ρ‖ ≤ (b' - a') * a' ^ (ρ.re - 1) * Real.exp (h ^ 2 / 2) := hw
      _ ≤ (b' - a') * (X : ℝ) ^ (ρ.re - 1) * Real.exp (1 / 2) := by
          gcongr
      _ = _ := by ring
  calc m ρ * ‖wW a' b' h ρ‖ ≤ m ρ * (Real.exp (1 / 2) * (b' - a') * (X : ℝ) ^ (ρ.re - 1)) :=
        mul_le_mul_of_nonneg_left this (hm ρ)
    _ = _ := by ring

lemma exp_half_le : Real.exp (1 / 2) ≤ 3 := by
  have := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

lemma card_chars (V : ℕ) [NeZero V] : Fintype.card (DirichletCharacter ℂ V) = V.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ V
lemma vm_nonneg (n : ℕ) : (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) :=
  ArithmeticFunction.vonMangoldt_nonneg

lemma term_norm_le (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (ψ : ℂ) (hψ : ‖ψ‖ ≤ 1)
    (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n) (n : ℕ) :
    ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (ψ * χ (n : ZMod d)) * (W n : ℂ)‖ ≤
      (ArithmeticFunction.vonMangoldt n : ℝ) * W n := by
  rw [norm_mul, norm_mul, norm_mul]
  have h1 : ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ = (ArithmeticFunction.vonMangoldt n : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (vm_nonneg n)]
  have h2 : ‖(W n : ℂ)‖ = W n := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hW n)]
  rw [h1, h2]
  have h3 : ‖ψ‖ * ‖χ (n : ZMod d)‖ ≤ 1 := by
    have := χ.norm_le_one (n : ZMod d)
    calc ‖ψ‖ * ‖χ (n : ZMod d)‖ ≤ 1 * 1 :=
          mul_le_mul hψ this (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  have h4 : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := vm_nonneg n
  have h5 : 0 ≤ W n := hW n
  calc (ArithmeticFunction.vonMangoldt n : ℝ) * (‖ψ‖ * ‖χ (n : ZMod d)‖) * W n
      ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * 1 * W n := by gcongr
    _ = _ := by ring


lemma summ_chi (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n)
    (hs : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * W n)) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (W n : ℂ)) := by
  refine Summable.of_norm_bounded hs (fun n => ?_)
  have := term_norm_le d χ 1 (by simp) W hW n
  simpa using this

lemma thW_expand (V a : ℕ) [NeZero V] (hcop : Nat.Coprime a V) (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n)
    (hs : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * W n)) :
    ((thW W V a : ℝ) : ℂ) = (1 / (V.totient : ℂ)) *
      ∑ ψ : DirichletCharacter ℂ V, ψ ((a : ZMod V)⁻¹) * chS ψ W := by
  simp only [hth.out, hch.out]
  rw [Complex.ofReal_tsum]
  have hterm : ∀ n : ℕ, (((if n % V = a % V then (ArithmeticFunction.vonMangoldt n : ℝ) * W n
      else 0 : ℝ)) : ℂ) = (1 / (V.totient : ℂ)) * ∑ ψ : DirichletCharacter ℂ V,
        ψ ((a : ZMod V)⁻¹) * ((ArithmeticFunction.vonMangoldt n : ℂ) * ψ (n : ZMod V) * (W n : ℂ)) := by
    intro n
    have h1 := orth_ind V a n hcop
    calc (((if n % V = a % V then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0 : ℝ)) : ℂ)
        = (if n % V = a % V then (1 : ℂ) else 0) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) * (W n : ℂ)) := by
          split_ifs <;> simp
      _ = ((1 / (V.totient : ℂ)) * ∑ ψ : DirichletCharacter ℂ V, ψ ((a : ZMod V)⁻¹) * ψ (n : ZMod V)) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) * (W n : ℂ)) := by rw [h1]
      _ = _ := by
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl (fun ψ _ => ?_)
          ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  congr 1
  rw [Summable.tsum_finsetSum (fun ψ _ => (summ_chi V ψ W hW hs).mul_left _)]
  refine Finset.sum_congr rfl (fun ψ _ => ?_)
  rw [tsum_mul_left]

theorem ii_diag {chS : ∀ {d : ℕ}, DirichletCharacter ℂ d → (ℕ → ℝ) → ℂ} [hch : Fact (∀ {d : ℕ} (χ : DirichletCharacter ℂ d) (W : ℕ → ℝ), chS χ W =
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (W n : ℂ))] (hE : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
    (a b h T : ℝ), 2 ≤ a → a < b → 0 < h → h ≤ 1 → 2 ≤ T →
    ∃ S : Finset ℂ, (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T + 1) ∧
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (gW a b h n : ℂ)) -
          (if χ = 1 then wW a b h 1 else 0)‖ ≤
        ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * ‖wW a b h ρ‖ +
          C * (b ^ (3 / 5 : ℝ) * Real.log (d * b * T) ^ 4 / h +
            b ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X p₀ : ℕ) (B E K ε₀ : ℝ), (∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) → Squarefree d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
    ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Real.log X ^ E) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
        Real.log X ^ (-K)) → 3 ≤ X →
      ∀ (V a : ℕ), 1 ≤ V → Squarefree V → (V : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) →
        (∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ V) →
        Nat.Coprime a V →
        ∀ (a' b' h T : ℝ), (X : ℝ) ≤ a' → a' < b' → b' ≤ 4 * X → 0 < h → h ≤ 1 → 2 ≤ T →
          T + 1 ≤ Real.log X ^ E →
          |thW (gW a' b' h) V a - (b' - a') * Real.exp (h ^ 2 / 2) / V.totient| ≤
            3 * (b' - a') * Real.log X ^ (-K) / V.totient +
              C * (b' ^ (3 / 5 : ℝ) * Real.log (V * b' * T) ^ 4 / h +
                b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h) := by
  obtain ⟨C, hC, hE'⟩ := hE
  refine ⟨C, hC, ?_⟩
  intro X p₀ B E K ε₀ hZ hX V a hV hsq hVX hpr hp0 hcop a' b' h T hXa hab hb hh hh1 hT hTE
  haveI : NeZero V := ⟨by omega⟩
  have hX3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have ha2 : 2 ≤ a' := by linarith
  choose S hS using fun ψ : DirichletCharacter ℂ V => hE' V ψ a' b' h T ha2 hab hh hh1 hT
  have hZV := hZ V hVX hsq hpr hp0 S (fun ψ ρ hρ => by
    obtain ⟨h1, h2, h3, h4⟩ := (hS ψ).1 ρ hρ
    exact ⟨h1, h2, h3, h4.trans hTE⟩)
  set Err : ℝ := b' ^ (3 / 5 : ℝ) * Real.log (V * b' * T) ^ 4 / h +
    b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h with hErr
  have hErr0 : 0 ≤ Err := by
    have hb0 : 0 < b' := by linarith
    have : 0 ≤ Real.log (V * b' * T) ^ 4 := by positivity
    rw [hErr]; positivity
  have hmain := (W7a.W7a_gauss (gW := gW) (wW := wW) a' b' h ha2 hab hh hh1)
  have hW : ∀ n, 0 ≤ gW a' b' h n := fun n => (hmain.1 n).1
  have hsum := hmain.2.2.2.2.2.2
  have hφ : (0 : ℝ) < V.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hlog0 : 0 ≤ Real.log X ^ (-K) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  -- per character bound
  have hper : ∀ ψ : DirichletCharacter ℂ V,
      ‖chS ψ (gW a' b' h) - (if ψ = 1 then wW a' b' h 1 else 0)‖ ≤
        Real.exp (1 / 2) * (b' - a') *
          ∑ ρ ∈ S ψ, ((analyticOrderAt ψ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) + C * Err := by
    intro ψ
    obtain ⟨hz, hn⟩ := hS ψ
    rw [hch.out]
    refine hn.trans ?_
    have := wbound (wW := wW) X hX a' b' h hXa hab hh hh1 (S ψ)
      (fun ρ => ((analyticOrderAt ψ.LFunction ρ).toNat : ℝ)) (fun ρ => by positivity)
      (fun ρ hρ => ⟨(hz ρ hρ).2.1, (hz ρ hρ).2.2.1⟩)
    linarith
  have hid : ((thW (gW a' b' h) V a - (b' - a') * Real.exp (h ^ 2 / 2) / V.totient : ℝ) : ℂ) =
      (1 / (V.totient : ℂ)) * ∑ ψ : DirichletCharacter ℂ V, ψ ((a : ZMod V)⁻¹) *
        (chS ψ (gW a' b' h) - (if ψ = 1 then wW a' b' h 1 else 0)) := by
    have hu : IsUnit ((a : ZMod V)⁻¹) := by
      have : IsUnit (a : ZMod V) := (ZMod.isUnit_iff_coprime a V).2 hcop
      obtain ⟨u, hu'⟩ := this
      rw [← hu', ZMod.inv_coe_unit]
      exact Units.isUnit _
    rw [Complex.ofReal_sub, thW_expand (chS := chS) (thW := thW) V a hcop _ hW hsum]
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (1 : DirichletCharacter ℂ V)
      (fun ψ => ψ ((a : ZMod V)⁻¹) * wW a' b' h 1)]
    simp only [Finset.mem_univ, if_true]
    rw [MulChar.one_apply hu, one_mul, (hmain.2.2.2.2.2.1)]
    have hφc : (V.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
    push_cast
    field_simp
  have hnorm : |thW (gW a' b' h) V a - (b' - a') * Real.exp (h ^ 2 / 2) / V.totient| ≤
      (1 / (V.totient : ℝ)) * ∑ ψ : DirichletCharacter ℂ V,
        (Real.exp (1 / 2) * (b' - a') *
          ∑ ρ ∈ S ψ, ((analyticOrderAt ψ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) + C * Err) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hid, norm_mul]
    have h1 : ‖(1 / (V.totient : ℂ))‖ = 1 / (V.totient : ℝ) := by
      simp [abs_of_pos hφ]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ψ _ => ?_))
    rw [norm_mul]
    calc ‖ψ ((a : ZMod V)⁻¹)‖ * _ ≤ 1 * _ :=
          mul_le_mul_of_nonneg_right (ψ.norm_le_one _) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hper ψ
  refine hnorm.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    card_chars, nsmul_eq_mul]
  have hbA : 0 ≤ b' - a' := by linarith
  have hexp := exp_half_le
  have hz : Real.exp (1 / 2) * (b' - a') * ∑ ψ : DirichletCharacter ℂ V,
      ∑ ρ ∈ S ψ, ((analyticOrderAt ψ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
      3 * (b' - a') * Real.log X ^ (-K) := by
    have hz0 : 0 ≤ ∑ ψ : DirichletCharacter ℂ V,
      ∑ ρ ∈ S ψ, ((analyticOrderAt ψ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) :=
      Finset.sum_nonneg (fun ψ _ => Finset.sum_nonneg (fun ρ _ => by positivity))
    calc _ ≤ 3 * (b' - a') * ∑ ψ : DirichletCharacter ℂ V,
      ∑ ρ ∈ S ψ, ((analyticOrderAt ψ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) := by
          gcongr
      _ ≤ _ := by gcongr
  have e1 : (1 / (V.totient : ℝ)) * (Real.exp (1 / 2) * (b' - a') * ∑ ψ : DirichletCharacter ℂ V,
      ∑ ρ ∈ S ψ, ((analyticOrderAt ψ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1)) ≤
      3 * (b' - a') * Real.log X ^ (-K) / V.totient := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hz hφ.le
  have e2 : (1 / (V.totient : ℝ)) * ((V.totient : ℝ) * (C * Err)) = C * Err := by
    field_simp
  rw [mul_add, e2]
  linarith

lemma crt_aux (V c : ℕ) (hcop : Nat.Coprime V c) (u w : ℕ) :
    ∃ n : ℕ, (n : ZMod V) = (u : ZMod V) ∧ (n : ZMod c) = (w : ZMod c) := by
  obtain ⟨n, h1, h2⟩ := Nat.chineseRemainder hcop u w
  exact ⟨n, (ZMod.natCast_eq_natCast_iff _ _ _).2 h1, (ZMod.natCast_eq_natCast_iff _ _ _).2 h2⟩

lemma pchar_ne_one (V c : ℕ) [NeZero V] [NeZero c] (hcop : Nat.Coprime V c) (hc : 2 ≤ c)
    (χ : DirichletCharacter ℂ c) (hχ : χ.IsPrimitive) (ψ : DirichletCharacter ℂ V) :
    pchar V c ψ χ ≠ 1 := by
  intro h1
  have hχ1 : χ = 1 := by
    refine MulChar.ext' (fun x => ?_)
    obtain ⟨n, hn1, hn2⟩ := crt_aux V c hcop 1 (x.val)
    have hnx : (n : ZMod c) = x := by rw [hn2, ZMod.natCast_zmod_val]
    have hp := pchar_apply (pchar := pchar) V c ψ χ n
    rw [h1, hn1, hnx, Nat.cast_one, map_one, one_mul] at hp
    by_cases hu : IsUnit x
    · rw [MulChar.one_apply hu]
      rw [← hp]
      have hu1 : Nat.Coprime n V := by
        rw [← ZMod.isUnit_iff_coprime, hn1]; simp
      have hu2 : Nat.Coprime n c := by
        rw [← ZMod.isUnit_iff_coprime, hnx]; exact hu
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n _).2 (Nat.Coprime.mul_right hu1 hu2))
    · rw [MulChar.map_nonunit χ hu, MulChar.map_nonunit (1 : DirichletCharacter ℂ c) hu]
  rw [DirichletCharacter.isPrimitive_def, hχ1, DirichletCharacter.conductor_one] at hχ
  omega

lemma pchar_inj (V c : ℕ) [NeZero V] [NeZero c] (hcop : Nat.Coprime V c)
    (χ : DirichletCharacter ℂ c) : Function.Injective (fun ψ : DirichletCharacter ℂ V => pchar V c ψ χ) := by
  intro ψ1 ψ2 h
  refine MulChar.ext' (fun x => ?_)
  obtain ⟨n, hn1, hn2⟩ := crt_aux V c hcop (x.val) 1
  have hnx : (n : ZMod V) = x := by rw [hn1, ZMod.natCast_zmod_val]
  have e1 := pchar_apply (pchar := pchar) V c ψ1 χ n
  have e2 := pchar_apply (pchar := pchar) V c ψ2 χ n
  have h' : pchar V c ψ1 χ = pchar V c ψ2 χ := h
  rw [h'] at e1
  rw [e1] at e2
  rw [hn2, hnx, Nat.cast_one, map_one, mul_one, mul_one] at e2
  exact e2

theorem ii_small (hE : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
    (a b h T : ℝ), 2 ≤ a → a < b → 0 < h → h ≤ 1 → 2 ≤ T →
    ∃ S : Finset ℂ, (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T + 1) ∧
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (gW a b h n : ℂ)) -
          (if χ = 1 then wW a b h 1 else 0)‖ ≤
        ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * ‖wW a b h ρ‖ +
          C * (b ^ (3 / 5 : ℝ) * Real.log (d * b * T) ^ 4 / h +
            b ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X p₀ : ℕ) (B E K ε₀ : ℝ), (∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) → Squarefree d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
    ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Real.log X ^ E) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
        Real.log X ^ (-K)) → 3 ≤ X →
      ∀ (V c : ℕ), 1 ≤ V → 2 ≤ c → Squarefree (V * c) →
        ((V * c : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) →
        (∀ p : ℕ, p.Prime → p ∣ V * c → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ V * c) →
        ∀ χ : DirichletCharacter ℂ c, χ.IsPrimitive →
        ∀ (a' b' h T : ℝ), (X : ℝ) ≤ a' → a' < b' → b' ≤ 4 * X → 0 < h → h ≤ 1 → 2 ≤ T →
          T + 1 ≤ Real.log X ^ E →
          ∑ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) (gW a' b' h)‖ ≤
            3 * (b' - a') * Real.log X ^ (-K) +
              V * C * (b' ^ (3 / 5 : ℝ) * Real.log (V * c * b' * T) ^ 4 / h +
                b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h) := by
  obtain ⟨C, hC, hE'⟩ := hE
  refine ⟨C, hC, ?_⟩
  intro X p₀ B E K ε₀ hZ hX V c hV hc hsq hVX hpr hp0 χ hχ a' b' h T hXa hab hb hh hh1 hT hTE
  haveI : NeZero V := ⟨by omega⟩
  haveI : NeZero c := ⟨by omega⟩
  haveI : NeZero (V * c) := ⟨Nat.mul_ne_zero (NeZero.ne V) (NeZero.ne c)⟩
  have hcop : Nat.Coprime V c := ((Nat.squarefree_mul_iff).1 hsq).1
  have hX3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have ha2 : 2 ≤ a' := by linarith
  choose Sψ hSψ using fun ψ : DirichletCharacter ℂ V =>
    hE' (V * c) (pchar V c ψ χ) a' b' h T ha2 hab hh hh1 hT
  have hinj := pchar_inj (pchar := pchar) V c hcop χ
  let Sb : DirichletCharacter ℂ (V * c) → Finset ℂ := fun χ'' =>
    if hh' : ∃ ψ : DirichletCharacter ℂ V, pchar V c ψ χ = χ'' then Sψ hh'.choose else ∅
  have hSb : ∀ ψ, Sb (pchar V c ψ χ) = Sψ ψ := by
    intro ψ
    have hex : ∃ ψ' : DirichletCharacter ℂ V, pchar V c ψ' χ = pchar V c ψ χ := ⟨ψ, rfl⟩
    show (if hh' : ∃ ψ' : DirichletCharacter ℂ V, pchar V c ψ' χ = pchar V c ψ χ
      then Sψ hh'.choose else ∅) = _
    rw [dif_pos hex]
    have : hex.choose = ψ := hinj hex.choose_spec
    rw [this]
  have hSe : ∀ χ'', (¬ ∃ ψ : DirichletCharacter ℂ V, pchar V c ψ χ = χ'') → Sb χ'' = ∅ := by
    intro χ'' hn
    show (if hh' : ∃ ψ : DirichletCharacter ℂ V, pchar V c ψ χ = χ'' then Sψ hh'.choose else ∅) = _
    rw [dif_neg hn]
  have hZV := hZ (V * c) hVX hsq hpr hp0 Sb (fun χ'' ρ hρ => by
    by_cases hex : ∃ ψ : DirichletCharacter ℂ V, pchar V c ψ χ = χ''
    · obtain ⟨ψ, rfl⟩ := hex
      rw [hSb] at hρ
      obtain ⟨h1, h2, h3, h4⟩ := (hSψ ψ).1 ρ hρ
      exact ⟨h1, h2, h3, h4.trans hTE⟩
    · rw [hSe χ'' hex] at hρ
      simp at hρ)
  set Err : ℝ := b' ^ (3 / 5 : ℝ) * Real.log (V * c * b' * T) ^ 4 / h +
    b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h with hErr
  have hErr0 : 0 ≤ Err := by
    have hb0 : 0 < b' := by linarith
    have : 0 ≤ Real.log (V * c * b' * T) ^ 4 := by positivity
    rw [hErr]; positivity
  have hlog0 : 0 ≤ Real.log X ^ (-K) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hper : ∀ ψ : DirichletCharacter ℂ V,
      ‖chS (pchar V c ψ χ) (gW a' b' h)‖ ≤
        Real.exp (1 / 2) * (b' - a') *
          ∑ ρ ∈ Sψ ψ, ((analyticOrderAt (pchar V c ψ χ).LFunction ρ).toNat : ℝ) *
            (X : ℝ) ^ (ρ.re - 1) + C * Err := by
    intro ψ
    obtain ⟨hz, hn⟩ := hSψ ψ
    rw [if_neg (pchar_ne_one (pchar := pchar) V c hcop hc χ hχ ψ), sub_zero] at hn
    have hcast : (((V * c : ℕ) : ℝ)) * b' * T = V * c * b' * T := by push_cast; ring
    rw [hcast] at hn
    have := wbound (wW := wW) X hX a' b' h hXa hab hh hh1 (Sψ ψ)
      (fun ρ => ((analyticOrderAt (pchar V c ψ χ).LFunction ρ).toNat : ℝ)) (fun ρ => by positivity)
      (fun ρ hρ => ⟨(hz ρ hρ).2.1, (hz ρ hρ).2.2.1⟩)
    have h2 := hn; rw [← hch.out (pchar V c ψ χ) (gW a' b' h)] at h2
    linarith
  have hsub : ∑ ψ : DirichletCharacter ℂ V, ∑ ρ ∈ Sψ ψ,
        ((analyticOrderAt (pchar V c ψ χ).LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
      Real.log X ^ (-K) := by
    refine le_trans ?_ hZV
    have e : ∑ ψ : DirichletCharacter ℂ V, ∑ ρ ∈ Sψ ψ,
        ((analyticOrderAt (pchar V c ψ χ).LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) =
        ∑ ψ : DirichletCharacter ℂ V, ∑ ρ ∈ Sb (pchar V c ψ χ),
        ((analyticOrderAt (pchar V c ψ χ).LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) := by
      refine Finset.sum_congr rfl (fun ψ _ => ?_)
      rw [hSb]
    rw [e, ← Finset.sum_image (s := (Finset.univ : Finset (DirichletCharacter ℂ V)))
      (g := fun ψ => pchar V c ψ χ)
      (f := fun χ'' => ∑ ρ ∈ Sb χ'', ((analyticOrderAt χ''.LFunction ρ).toNat : ℝ) *
        (X : ℝ) ^ (ρ.re - 1)) (fun x _ y _ hxy => hinj hxy)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg (fun ρ _ => by positivity))
  refine (Finset.sum_le_sum (fun ψ _ => hper ψ)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    card_chars, nsmul_eq_mul]
  have hbA : 0 ≤ b' - a' := by linarith
  have hexp := exp_half_le
  have hz0 : 0 ≤ ∑ ψ : DirichletCharacter ℂ V, ∑ ρ ∈ Sψ ψ,
      ((analyticOrderAt (pchar V c ψ χ).LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) :=
    Finset.sum_nonneg (fun ψ _ => Finset.sum_nonneg (fun ρ _ => by positivity))
  have hz : Real.exp (1 / 2) * (b' - a') * ∑ ψ : DirichletCharacter ℂ V, ∑ ρ ∈ Sψ ψ,
      ((analyticOrderAt (pchar V c ψ χ).LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
      3 * (b' - a') * Real.log X ^ (-K) := by
    calc _ ≤ 3 * (b' - a') * ∑ ψ : DirichletCharacter ℂ V, ∑ ρ ∈ Sψ ψ,
        ((analyticOrderAt (pchar V c ψ χ).LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) := by
          gcongr
      _ ≤ _ := by gcongr
  have hφV : ((V.totient : ℕ) : ℝ) ≤ V := by exact_mod_cast Nat.totient_le V
  have : (V.totient : ℝ) * (C * Err) ≤ V * C * Err := by
    have : (V.totient : ℝ) * (C * Err) ≤ (V : ℝ) * (C * Err) :=
      mul_le_mul_of_nonneg_right hφV (by positivity)
    linarith
  linarith

end
end Pd

end Qd

-- ===== part W7e =====
namespace Qe

open Classical

section
variable {thW : (ℕ → ℝ) → ℕ → ℕ → ℝ} [hth : Fact (∀ (W : ℕ → ℝ) (m b : ℕ), thW W m b =
  ∑' n : ℕ, if n % m = b % m then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0)]
variable {chS : ∀ {d : ℕ}, DirichletCharacter ℂ d → (ℕ → ℝ) → ℂ} [hch : Fact (∀ {d : ℕ} (χ : DirichletCharacter ℂ d) (W : ℕ → ℝ), chS χ W =
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (W n : ℂ))]
variable {pchar : ∀ (V c : ℕ), DirichletCharacter ℂ V → DirichletCharacter ℂ c → DirichletCharacter ℂ (V * c)}
  [hpc : Fact (∀ (V c : ℕ) (ψ : DirichletCharacter ℂ V) (χ : DirichletCharacter ℂ c), pchar V c ψ χ =
    ψ.changeLevel (Dvd.intro c rfl) * χ.changeLevel (Dvd.intro_left V rfl))]

lemma orth_ind (m : ℕ) [NeZero m] (f n : ℕ) (hf : Nat.Coprime f m) :
    (if n % m = f % m then (1:ℂ) else 0) =
      (1 / (m.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ m, χ ((f : ZMod m)⁻¹) * χ (n : ZMod m) := by
  have hu : IsUnit (f : ZMod m) := (ZMod.isUnit_iff_coprime f m).2 hf
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (n : ZMod m)]
  have hφ : (m.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))).ne'
  have : ((f : ZMod m) = (n : ZMod m)) ↔ n % m = f % m := by
    rw [ZMod.natCast_eq_natCast_iff']; exact eq_comm
  by_cases h : n % m = f % m
  · rw [if_pos h, if_pos (this.2 h)]; field_simp
  · rw [if_neg h, if_neg (fun h' => h (this.1 h'))]; simp

lemma pchar_apply (V c : ℕ) (ψ : DirichletCharacter ℂ V) (χ : DirichletCharacter ℂ c) (n : ℕ) :
    pchar V c ψ χ (n : ZMod (V * c)) = ψ (n : ZMod V) * χ (n : ZMod c) := by
  by_cases h : Nat.Coprime n V ∧ Nat.Coprime n c
  · have h2 : Nat.Coprime n (V * c) := Nat.Coprime.mul_right h.1 h.2
    have e1 : IsCoprime (n : ℤ) ((V * c : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 h2
    simp only [hpc.out]
    rw [MulChar.mul_apply]
    have e2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ (Dvd.intro c rfl) e1
    have e3 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (Dvd.intro_left V rfl) e1
    simp only [Int.cast_natCast] at e2 e3
    rw [e2, e3]
  · have h2 : ¬ Nat.Coprime n (V * c) := fun h' =>
      h ⟨Nat.Coprime.coprime_mul_right_right h', Nat.Coprime.coprime_mul_left_right h'⟩
    have h3 : ¬ IsUnit ((n : ZMod (V * c))) := fun hu => h2 ((ZMod.isUnit_iff_coprime n _).1 hu)
    rw [MulChar.map_nonunit _ h3]
    by_cases h1 : Nat.Coprime n V
    · have : ¬ Nat.Coprime n c := fun h' => h ⟨h1, h'⟩
      rw [MulChar.map_nonunit χ (fun hu => this ((ZMod.isUnit_iff_coprime n _).1 hu))]; simp
    · rw [MulChar.map_nonunit ψ (fun hu => h1 ((ZMod.isUnit_iff_coprime n _).1 hu))]; simp

lemma prim_apply (q : ℕ) [NeZero q] (χ' : DirichletCharacter ℂ q) (n : ℕ) (h : Nat.Coprime n q) :
    χ'.primitiveCharacter (n : ZMod χ'.conductor) = χ' (n : ZMod q) := by
  have := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ' (a := (n : ℤ))
    (Nat.isCoprime_iff_coprime.2 h)
  simpa using this

lemma sum_prim_le (q : ℕ) [NeZero q] (g : (c : ℕ) → DirichletCharacter ℂ c → ℝ)
    (hg : ∀ c χ, 0 ≤ g c χ) :
    ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), g χ'.conductor χ'.primitiveCharacter ≤
      ∑ c ∈ q.divisors.erase 1,
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive), g c χ := by
  let Φ : DirichletCharacter ℂ q → (Σ c : ℕ, DirichletCharacter ℂ c) :=
    fun χ => ⟨χ.conductor, χ.primitiveCharacter⟩
  let Ψ : (Σ c : ℕ, DirichletCharacter ℂ c) → DirichletCharacter ℂ q :=
    fun s => if h : s.1 ∣ q then DirichletCharacter.changeLevel (R := ℂ) h s.2 else 1
  have hΨ : ∀ χ, Ψ (Φ χ) = χ := by
    intro χ
    simp only [Ψ, Φ]
    rw [dif_pos χ.conductor_dvd_level]
    exact χ.changeLevel_primitiveCharacter
  have hinj : Function.Injective Φ := Function.LeftInverse.injective hΨ
  have e1 : ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      g χ'.conductor χ'.primitiveCharacter =
      ∑ s ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ q)).image Φ, g s.1 s.2 := by
    rw [Finset.sum_image (fun x _ y _ h => hinj h)]
  rw [e1]
  have e2 : ∑ c ∈ q.divisors.erase 1,
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive), g c χ =
      ∑ s ∈ (q.divisors.erase 1).sigma
        (fun c => Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive)),
        g s.1 s.2 := by
    rw [Finset.sum_sigma]
  rw [e2]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.1 hs
    have hχ1 : χ ≠ 1 := (Finset.mem_erase.1 hχ).1
    rw [Finset.mem_sigma]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_erase, Nat.mem_divisors]
      exact ⟨fun h => hχ1 (DirichletCharacter.eq_one_iff_conductor_eq_one.2 h),
        χ.conductor_dvd_level, NeZero.ne q⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, χ.primitiveCharacter_isPrimitive⟩
  · intro s _ _
    exact hg _ _

lemma tsum_double {ι κ : Type*} (s : Finset ι) (t : Finset κ) (F : ι → κ → ℕ → ℂ)
    (hF : ∀ i k, Summable (F i k)) (u : ι → κ → ℂ) (c : ℂ) :
    ∑' n, c * ∑ i ∈ s, ∑ k ∈ t, u i k * F i k n =
      c * ∑ i ∈ s, ∑ k ∈ t, u i k * ∑' n, F i k n := by
  rw [tsum_mul_left]
  congr 1
  have h1 : ∀ i k, Summable (fun n => u i k * F i k n) := fun i k => (hF i k).mul_left _
  have h2 : ∀ i, Summable (fun n => ∑ k ∈ t, u i k * F i k n) :=
    fun i => summable_sum (fun k _ => h1 i k)
  rw [Summable.tsum_finsetSum (fun i _ => h2 i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Summable.tsum_finsetSum (fun k _ => h1 i k)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [tsum_mul_left]

lemma vm_nonneg (n : ℕ) : (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) :=
  ArithmeticFunction.vonMangoldt_nonneg

lemma term_norm_le (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (ψ : ℂ) (hψ : ‖ψ‖ ≤ 1)
    (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n) (n : ℕ) :
    ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (ψ * χ (n : ZMod d)) * (W n : ℂ)‖ ≤
      (ArithmeticFunction.vonMangoldt n : ℝ) * W n := by
  rw [norm_mul, norm_mul, norm_mul]
  have h1 : ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ = (ArithmeticFunction.vonMangoldt n : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (vm_nonneg n)]
  have h2 : ‖(W n : ℂ)‖ = W n := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hW n)]
  rw [h1, h2]
  have h3 : ‖ψ‖ * ‖χ (n : ZMod d)‖ ≤ 1 := by
    have := χ.norm_le_one (n : ZMod d)
    calc ‖ψ‖ * ‖χ (n : ZMod d)‖ ≤ 1 * 1 :=
          mul_le_mul hψ this (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  have h4 : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := vm_nonneg n
  have h5 : 0 ≤ W n := hW n
  calc (ArithmeticFunction.vonMangoldt n : ℝ) * (‖ψ‖ * ‖χ (n : ZMod d)‖) * W n
      ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * 1 * W n := by gcongr
    _ = _ := by ring

lemma T_vs_chS (V q : ℕ) [NeZero V] [NeZero q] (ψ : DirichletCharacter ℂ V)
    (χ' : DirichletCharacter ℂ q) (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n)
    (hs : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * W n)) :
    ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (ψ (n : ZMod V) * χ' (n : ZMod q)) *
        (W n : ℂ)) -
      chS (pchar V χ'.conductor ψ χ'.primitiveCharacter) W‖ ≤
      ∑' n : ℕ, (if Nat.gcd n q ≠ 1 then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0) := by
  have : NeZero χ'.conductor := ⟨DirichletCharacter.conductor_ne_zero χ'⟩
  have hge : ∀ n : ℕ, 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * W n :=
    fun n => mul_nonneg (vm_nonneg n) (hW n)
  have hsE : Summable (fun n : ℕ =>
      (if Nat.gcd n q ≠ 1 then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0)) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
    · split_ifs <;> [exact hge n; exact le_rfl]
    · split_ifs <;> [exact le_rfl; exact hge n]
  have hn1 : ∀ n, ‖(ψ (n : ZMod V))‖ ≤ 1 := fun n => ψ.norm_le_one _
  have hS1 : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) *
      (ψ (n : ZMod V) * χ' (n : ZMod q)) * (W n : ℂ)) :=
    Summable.of_norm_bounded hs (fun n => term_norm_le q χ' _ (hn1 n) W hW n)
  have hS2 : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) *
      (pchar V χ'.conductor ψ χ'.primitiveCharacter) (n : ZMod (V * χ'.conductor)) *
        (W n : ℂ)) := by
    refine Summable.of_norm_bounded hs (fun n => ?_)
    have := term_norm_le χ'.conductor χ'.primitiveCharacter _ (hn1 n) W hW n
    rw [pchar_apply]
    exact this
  simp only [hch.out]
  rw [← hS1.tsum_sub hS2]
  refine tsum_of_norm_bounded hsE.hasSum (fun n => ?_)
  rw [pchar_apply]
  by_cases hc : Nat.gcd n q ≠ 1
  · rw [if_pos hc]
    have hnu : ¬ IsUnit (n : ZMod q) := fun hu => hc ((ZMod.isUnit_iff_coprime n q).1 hu)
    rw [MulChar.map_nonunit χ' hnu]
    have := term_norm_le χ'.conductor χ'.primitiveCharacter _ (hn1 n) W hW n
    calc _ = ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (ψ (n : ZMod V) *
            χ'.primitiveCharacter (n : ZMod χ'.conductor)) * (W n : ℂ)‖ := by
          rw [mul_zero, mul_zero, zero_mul, zero_sub, norm_neg]
      _ ≤ _ := this
  · rw [if_neg hc]
    push_neg at hc
    rw [prim_apply q χ' n hc]
    simp

lemma pointwise (V q f a : ℕ) [NeZero V] [NeZero q] (hVq : Nat.Coprime V q)
    (hfa : f % V = a % V) (hfV : Nat.Coprime f V) (hfq : Nat.Coprime f q) (W : ℕ → ℝ) (n : ℕ) :
    (((if n % (V * q) = f % (V * q) then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0 : ℝ)) : ℂ) =
      (1 / (q.totient : ℂ)) * (if (n % V = a % V ∧ Nat.Coprime n q)
          then (((ArithmeticFunction.vonMangoldt n : ℝ) * W n : ℝ) : ℂ) else 0) +
      (1 / ((V.totient : ℂ) * (q.totient : ℂ))) *
        ∑ ψ : DirichletCharacter ℂ V, ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          (ψ ((f : ZMod V)⁻¹) * χ' ((f : ZMod q)⁻¹)) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) * (ψ (n : ZMod V) * χ' (n : ZMod q)) *
              (W n : ℂ)) := by
  have h1 := orth_ind V f n hfV
  have h2 := orth_ind q f n hfq
  have hu : IsUnit (f : ZMod q) := (ZMod.isUnit_iff_coprime f q).2 hfq
  have hone : (1 : DirichletCharacter ℂ q) ((f : ZMod q)⁻¹) *
      (1 : DirichletCharacter ℂ q) (n : ZMod q) = if Nat.Coprime n q then 1 else 0 := by
    have hinv : IsUnit ((f : ZMod q)⁻¹) := by
      obtain ⟨u, hu'⟩ := hu
      rw [← hu', ZMod.inv_coe_unit]
      exact Units.isUnit _
    rw [MulChar.one_apply hinv]
    by_cases hc : Nat.Coprime n q
    · rw [if_pos hc, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).2 hc)]; simp
    · rw [if_neg hc, MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime n q).1 h))]
      simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)), hone] at h2
  have hind : (((if n % (V * q) = f % (V * q) then (ArithmeticFunction.vonMangoldt n : ℝ) * W n
        else 0 : ℝ)) : ℂ) =
      (if n % V = f % V then (1:ℂ) else 0) * (if n % q = f % q then (1:ℂ) else 0) *
        ((ArithmeticFunction.vonMangoldt n : ℂ) * (W n : ℂ)) := by
    have hiff : n % (V * q) = f % (V * q) ↔ (n % V = f % V ∧ n % q = f % q) := by
      have := Nat.modEq_and_modEq_iff_modEq_mul (a := n) (b := f) hVq
      exact this.symm
    by_cases hA : n % V = f % V <;> by_cases hB : n % q = f % q
    · rw [if_pos (hiff.2 ⟨hA, hB⟩), if_pos hA, if_pos hB]; push_cast; ring
    · rw [if_neg (fun h => hB (hiff.1 h).2), if_pos hA, if_neg hB]; simp
    · rw [if_neg (fun h => hA (hiff.1 h).1), if_neg hA]; simp
    · rw [if_neg (fun h => hA (hiff.1 h).1), if_neg hA]; simp
  rw [hind]
  have hPc : (if (n % V = a % V ∧ Nat.Coprime n q)
          then (((ArithmeticFunction.vonMangoldt n : ℝ) * W n : ℝ) : ℂ) else 0) =
      (if n % V = f % V then (1:ℂ) else 0) * (if Nat.Coprime n q then (1:ℂ) else 0) *
        ((ArithmeticFunction.vonMangoldt n : ℂ) * (W n : ℂ)) := by
    rw [← hfa]
    by_cases hA : n % V = f % V <;> by_cases hB : Nat.Coprime n q <;> simp [hA, hB]
  rw [hPc]
  have hABG : (∑ ψ : DirichletCharacter ℂ V, ψ ((f : ZMod V)⁻¹) * ψ (n : ZMod V)) *
        (∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          χ' ((f : ZMod q)⁻¹) * χ' (n : ZMod q)) *
        ((ArithmeticFunction.vonMangoldt n : ℂ) * (W n : ℂ)) =
      ∑ ψ : DirichletCharacter ℂ V, ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          (ψ ((f : ZMod V)⁻¹) * χ' ((f : ZMod q)⁻¹)) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) * (ψ (n : ZMod V) * χ' (n : ZMod q)) *
              (W n : ℂ)) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun ψ _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun χ' _ => ?_)
    ring
  rw [← hABG]
  have hφV : (V.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne V))).ne'
  have hφq : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  set A := ∑ ψ : DirichletCharacter ℂ V, ψ ((f : ZMod V)⁻¹) * ψ (n : ZMod V)
  set B := ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          χ' ((f : ZMod q)⁻¹) * χ' (n : ZMod q)
  set G := (ArithmeticFunction.vonMangoldt n : ℂ) * (W n : ℂ)
  set iV := (if n % V = f % V then (1:ℂ) else 0)
  set iq := (if n % q = f % q then (1:ℂ) else 0)
  set c := (if Nat.Coprime n q then (1:ℂ) else 0)
  have e1 : iV = 1 / (V.totient : ℂ) * A := h1
  have e2 : iq = 1 / (q.totient : ℂ) * (c + B) := h2
  have : iV * iq * G = (1 / (q.totient : ℂ)) * (iV * c * G) +
      1 / ((V.totient : ℂ) * (q.totient : ℂ)) * (A * B * G) := by
    rw [e2]
    have : iV * (1 / (q.totient : ℂ) * (c + B)) * G =
        (1 / (q.totient : ℂ)) * (iV * c * G) + (1 / (q.totient : ℂ)) * (iV * B * G) := by ring
    rw [this, e1]
    field_simp
  exact this

lemma ite_summable (p : ℕ → Prop) [DecidablePred p] (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n)
    (hs : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * W n)) :
    Summable (fun n : ℕ => if p n then (((ArithmeticFunction.vonMangoldt n : ℝ) * W n : ℝ) : ℂ)
      else 0) := by
  refine Summable.of_norm_bounded hs (fun n => ?_)
  have hge : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * W n := mul_nonneg (vm_nonneg n) (hW n)
  split_ifs
  · rw [Complex.norm_real, Real.norm_of_nonneg hge]
  · simpa using hge

lemma ite_summable_real (p : ℕ → Prop) [DecidablePred p] (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n)
    (hs : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * W n)) :
    Summable (fun n : ℕ => if p n then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0) := by
  have hge : ∀ n : ℕ, 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * W n :=
    fun n => mul_nonneg (vm_nonneg n) (hW n)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · split_ifs <;> [exact hge n; exact le_rfl]
  · split_ifs <;> [exact le_rfl; exact hge n]

lemma P_bound (V q a : ℕ) [NeZero V] [NeZero q] (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n)
    (hs : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * W n)) :
    ‖(∑' n : ℕ, (1 / (q.totient : ℂ)) * (if (n % V = a % V ∧ Nat.Coprime n q)
          then (((ArithmeticFunction.vonMangoldt n : ℝ) * W n : ℝ) : ℂ) else 0)) -
      ((thW W V a / q.totient : ℝ) : ℂ)‖ ≤
    (1 / (q.totient : ℝ)) * ∑' n : ℕ,
      (if Nat.gcd n q ≠ 1 then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0) := by
  have hge : ∀ n : ℕ, 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * W n :=
    fun n => mul_nonneg (vm_nonneg n) (hW n)
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have e1 : ((thW W V a / q.totient : ℝ) : ℂ) = ∑' n : ℕ, (1 / (q.totient : ℂ)) *
      (if n % V = a % V then (((ArithmeticFunction.vonMangoldt n : ℝ) * W n : ℝ) : ℂ) else 0) := by
    simp only [hth.out]
    rw [Complex.ofReal_div, Complex.ofReal_tsum, div_eq_mul_inv, mul_comm, ← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    split_ifs <;> simp
  rw [e1]
  have s1 : Summable (fun n : ℕ => (1 / (q.totient : ℂ)) * (if (n % V = a % V ∧ Nat.Coprime n q)
          then (((ArithmeticFunction.vonMangoldt n : ℝ) * W n : ℝ) : ℂ) else 0)) :=
    (ite_summable (fun n => n % V = a % V ∧ Nat.Coprime n q) W hW hs).mul_left _
  have s2 : Summable (fun n : ℕ => (1 / (q.totient : ℂ)) *
      (if n % V = a % V then (((ArithmeticFunction.vonMangoldt n : ℝ) * W n : ℝ) : ℂ) else 0)) :=
    (ite_summable (fun n => n % V = a % V) W hW hs).mul_left _
  rw [← s1.tsum_sub s2]
  have hsE := ite_summable_real (fun n => Nat.gcd n q ≠ 1) W hW hs
  rw [← tsum_mul_left]
  refine tsum_of_norm_bounded ((hsE.mul_left (1 / (q.totient : ℝ))).hasSum) (fun n => ?_)
  rw [← mul_sub, norm_mul]
  have hn : ‖(1 / (q.totient : ℂ))‖ = 1 / (q.totient : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [hn]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hA : n % V = a % V <;> by_cases hB : Nat.Coprime n q
  · rw [if_pos ⟨hA, hB⟩, if_pos hA, sub_self, norm_zero]
    exact ite_nonneg (hge n) le_rfl
  · have hB' : Nat.gcd n q ≠ 1 := hB
    rw [if_neg (fun h => hB h.2), if_pos hA, zero_sub, norm_neg, if_pos hB',
      Complex.norm_real, Real.norm_of_nonneg (hge n)]
  · rw [if_neg (fun h => hA h.1), if_neg hA, sub_zero, norm_zero]
    exact ite_nonneg (hge n) le_rfl
  · rw [if_neg (fun h => hA h.1), if_neg hA, sub_zero, norm_zero]
    exact ite_nonneg (hge n) le_rfl

theorem ii_expand (V q f a : ℕ) (hV : 1 ≤ V) (hq : 1 ≤ q) (hVq : Nat.Coprime V q)
    (hsq : Squarefree q) (hfa : f % V = a % V) (hf : Nat.Coprime f (V * q)) (W : ℕ → ℝ)
    (hW : ∀ n, 0 ≤ W n) (hs : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * W n)) :
    |thW W (V * q) f - thW W V a / q.totient| ≤
      1 / ((V.totient : ℝ) * q.totient) *
        ∑ c ∈ q.divisors.erase 1,
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive),
            ∑ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) W‖ +
      2 * ∑' n : ℕ, (if Nat.gcd n q ≠ 1 then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0) := by
  have : NeZero V := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  have hfV : Nat.Coprime f V := Nat.Coprime.coprime_mul_right_right hf
  have hfq : Nat.Coprime f q := Nat.Coprime.coprime_mul_left_right hf
  have hge : ∀ n : ℕ, 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * W n :=
    fun n => mul_nonneg (vm_nonneg n) (hW n)
  have hφV : (1 : ℝ) ≤ V.totient := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne V))
  have hφq : (1 : ℝ) ≤ q.totient := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hPb := P_bound (thW := thW) V q a W hW hs
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∑' n : ℕ,
      (if Nat.gcd n q ≠ 1 then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0) := ⟨_, rfl⟩
  rw [← hE] at hPb ⊢
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact tsum_nonneg (fun n => ite_nonneg (hge n) le_rfl)
  have hTc : ∀ (ψ : DirichletCharacter ℂ V) (χ' : DirichletCharacter ℂ q),
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (ψ (n : ZMod V) * χ' (n : ZMod q)) *
        (W n : ℂ))‖ ≤ ‖chS (pchar V χ'.conductor ψ χ'.primitiveCharacter) W‖ + E := by
    intro ψ χ'
    have := T_vs_chS (chS := chS) (pchar := pchar) V q ψ χ' W hW hs
    rw [← hE] at this
    have h2 := norm_sub_norm_le (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
      (ψ (n : ZMod V) * χ' (n : ZMod q)) * (W n : ℂ))
      (chS (pchar V χ'.conductor ψ χ'.primitiveCharacter) W)
    linarith
  have hF : ∀ (ψ : DirichletCharacter ℂ V) (χ' : DirichletCharacter ℂ q),
      Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) *
        (ψ (n : ZMod V) * χ' (n : ZMod q)) * (W n : ℂ)) := fun ψ χ' =>
    Summable.of_norm_bounded hs (fun n => term_norm_le q χ' _ (ψ.norm_le_one _) W hW n)
  -- decomposition
  have hsP : Summable (fun n : ℕ => (1 / (q.totient : ℂ)) * (if (n % V = a % V ∧ Nat.Coprime n q)
          then (((ArithmeticFunction.vonMangoldt n : ℝ) * W n : ℝ) : ℂ) else 0)) :=
    (ite_summable (fun n => n % V = a % V ∧ Nat.Coprime n q) W hW hs).mul_left _
  have hsR : Summable (fun n : ℕ => (1 / ((V.totient : ℂ) * (q.totient : ℂ))) *
        ∑ ψ : DirichletCharacter ℂ V, ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          (ψ ((f : ZMod V)⁻¹) * χ' ((f : ZMod q)⁻¹)) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) * (ψ (n : ZMod V) * χ' (n : ZMod q)) *
              (W n : ℂ))) :=
    (summable_sum (fun ψ _ => summable_sum (fun χ' _ => (hF ψ χ').mul_left _))).mul_left _
  have hdec : ((thW W (V * q) f : ℝ) : ℂ) =
      (∑' n : ℕ, (1 / (q.totient : ℂ)) * (if (n % V = a % V ∧ Nat.Coprime n q)
          then (((ArithmeticFunction.vonMangoldt n : ℝ) * W n : ℝ) : ℂ) else 0)) +
      ∑' n : ℕ, (1 / ((V.totient : ℂ) * (q.totient : ℂ))) *
        ∑ ψ : DirichletCharacter ℂ V, ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          (ψ ((f : ZMod V)⁻¹) * χ' ((f : ZMod q)⁻¹)) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) * (ψ (n : ZMod V) * χ' (n : ZMod q)) *
              (W n : ℂ)) := by
    rw [← hsP.tsum_add hsR]
    simp only [hth.out]
    rw [Complex.ofReal_tsum]
    exact tsum_congr (fun n => pointwise V q f a hVq hfa hfV hfq W n)
  have hR := tsum_double (Finset.univ : Finset (DirichletCharacter ℂ V))
    (Finset.univ.erase (1 : DirichletCharacter ℂ q))
    (fun ψ χ' n => (ArithmeticFunction.vonMangoldt n : ℂ) * (ψ (n : ZMod V) * χ' (n : ZMod q)) *
      (W n : ℂ)) hF (fun ψ χ' => ψ ((f : ZMod V)⁻¹) * χ' ((f : ZMod q)⁻¹))
    (1 / ((V.totient : ℂ) * (q.totient : ℂ)))
  -- bound on R
  have hnc : ‖(1 / ((V.totient : ℂ) * (q.totient : ℂ)))‖ = 1 / ((V.totient : ℝ) * q.totient) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hRb : ‖∑' n : ℕ, (1 / ((V.totient : ℂ) * (q.totient : ℂ))) *
        ∑ ψ : DirichletCharacter ℂ V, ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          (ψ ((f : ZMod V)⁻¹) * χ' ((f : ZMod q)⁻¹)) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) * (ψ (n : ZMod V) * χ' (n : ZMod q)) *
              (W n : ℂ))‖ ≤
      1 / ((V.totient : ℝ) * q.totient) * ∑ ψ : DirichletCharacter ℂ V,
        ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          (‖chS (pchar V χ'.conductor ψ χ'.primitiveCharacter) W‖ + E) := by
    rw [hR, norm_mul, hnc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ψ _ => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun χ' _ => ?_))
    rw [norm_mul]
    have hu : ‖ψ ((f : ZMod V)⁻¹) * χ' ((f : ZMod q)⁻¹)‖ ≤ 1 := by
      rw [norm_mul]
      calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (ψ.norm_le_one _) (χ'.norm_le_one _) (norm_nonneg _)
            zero_le_one
        _ = 1 := by norm_num
    calc _ ≤ 1 * ‖∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
          (ψ (n : ZMod V) * χ' (n : ZMod q)) * (W n : ℂ)‖ :=
          mul_le_mul_of_nonneg_right hu (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hTc ψ χ'
  -- counting
  have hcV : (Fintype.card (DirichletCharacter ℂ V) : ℝ) = V.totient := by
    have := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ V
    rw [Nat.card_eq_fintype_card] at this
    exact_mod_cast this
  have hcq : (Fintype.card (DirichletCharacter ℂ q) : ℝ) = q.totient := by
    have := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [Nat.card_eq_fintype_card] at this
    exact_mod_cast this
  have hcnt : ∑ ψ : DirichletCharacter ℂ V, ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), E ≤
      (V.totient : ℝ) * q.totient * E := by
    rw [Finset.sum_const, Finset.card_univ, Finset.sum_const, nsmul_eq_mul, hcV]
    have hc : (((Finset.univ.erase (1 : DirichletCharacter ℂ q)).card : ℕ) : ℝ) ≤ q.totient := by
      rw [← hcq, ← Finset.card_univ]
      exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
    rw [nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by linarith)) hE0
  have hS1 : ∑ ψ : DirichletCharacter ℂ V, ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      ‖chS (pchar V χ'.conductor ψ χ'.primitiveCharacter) W‖ ≤
      ∑ c ∈ q.divisors.erase 1,
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive),
            ∑ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) W‖ := by
    rw [Finset.sum_comm]
    exact sum_prim_le q (fun c χ => ∑ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) W‖)
      (fun c χ => Finset.sum_nonneg (fun ψ _ => norm_nonneg _))
  have hsplit : ∑ ψ : DirichletCharacter ℂ V, ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          (‖chS (pchar V χ'.conductor ψ χ'.primitiveCharacter) W‖ + E) =
      (∑ ψ : DirichletCharacter ℂ V, ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖chS (pchar V χ'.conductor ψ χ'.primitiveCharacter) W‖) +
      ∑ ψ : DirichletCharacter ℂ V, ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), E := by
    simp only [Finset.sum_add_distrib]
  -- assemble
  have hD : ((thW W (V * q) f - thW W V a / q.totient : ℝ) : ℂ) =
      ((∑' n : ℕ, (1 / (q.totient : ℂ)) * (if (n % V = a % V ∧ Nat.Coprime n q)
          then (((ArithmeticFunction.vonMangoldt n : ℝ) * W n : ℝ) : ℂ) else 0)) -
        ((thW W V a / q.totient : ℝ) : ℂ)) +
      ∑' n : ℕ, (1 / ((V.totient : ℂ) * (q.totient : ℂ))) *
        ∑ ψ : DirichletCharacter ℂ V, ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          (ψ ((f : ZMod V)⁻¹) * χ' ((f : ZMod q)⁻¹)) *
            ((ArithmeticFunction.vonMangoldt n : ℂ) * (ψ (n : ZMod V) * χ' (n : ZMod q)) *
              (W n : ℂ)) := by
    rw [Complex.ofReal_sub, hdec]; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hD]
  refine (norm_add_le _ _).trans ?_
  have hb1 : (1 / (q.totient : ℝ)) * E ≤ E :=
    mul_le_of_le_one_left hE0 (by rw [div_le_one (by linarith)]; exact hφq)
  have hpos : (0 : ℝ) < (V.totient : ℝ) * q.totient := by positivity
  have hb2 : 1 / ((V.totient : ℝ) * q.totient) * ∑ ψ : DirichletCharacter ℂ V,
      ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), E ≤ E := by
    rw [one_div, inv_mul_le_iff₀ hpos]
    linarith
  have hb3 : 1 / ((V.totient : ℝ) * q.totient) * ∑ ψ : DirichletCharacter ℂ V,
      ∑ χ' ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        ‖chS (pchar V χ'.conductor ψ χ'.primitiveCharacter) W‖ ≤
      1 / ((V.totient : ℝ) * q.totient) * ∑ c ∈ q.divisors.erase 1,
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive),
            ∑ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) W‖ :=
    mul_le_mul_of_nonneg_left hS1 (by positivity)
  rw [hsplit, mul_add] at hRb
  linarith

end

end Qe

-- ===== part W7i =====
namespace Qi



open Classical

namespace Pi

section
variable {gW : ℝ → ℝ → ℝ → ℕ → ℝ} [hgW : Fact (∀ a b h n, gW a b h n = ∫ u in Real.log a..Real.log b,
    Real.exp (-(Real.log n - u) ^ 2 / (2 * h ^ 2)) / (h * Real.sqrt (2 * Real.pi)))]
variable {wW : ℝ → ℝ → ℝ → ℂ → ℂ} [hwW : Fact (∀ a b h s, wW a b h s = (((b : ℂ) ^ s - (a : ℂ) ^ s) / s) * Complex.exp (s ^ 2 * (h : ℂ) ^ 2 / 2))]
variable {thW : (ℕ → ℝ) → ℕ → ℕ → ℝ} [hth : Fact (∀ (W : ℕ → ℝ) (m b : ℕ), thW W m b =
  ∑' n : ℕ, if n % m = b % m then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0)]
variable {chS : ∀ {d : ℕ}, DirichletCharacter ℂ d → (ℕ → ℝ) → ℂ} [hch : Fact (∀ {d : ℕ} (χ : DirichletCharacter ℂ d) (W : ℕ → ℝ), chS χ W =
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (W n : ℂ))]
variable {pchar : ∀ (V c : ℕ), DirichletCharacter ℂ V → DirichletCharacter ℂ c → DirichletCharacter ℂ (V * c)}
  [hpc : Fact (∀ (V c : ℕ) (ψ : DirichletCharacter ℂ V) (χ : DirichletCharacter ℂ c), pchar V c ψ χ =
    ψ.changeLevel (Dvd.intro c rfl) * χ.changeLevel (Dvd.intro_left V rfl))]


lemma orth_ind (m : ℕ) [NeZero m] (f n : ℕ) (hf : Nat.Coprime f m) :
    (if n % m = f % m then (1:ℂ) else 0) =
      (1 / (m.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ m, χ ((f : ZMod m)⁻¹) * χ (n : ZMod m) := by
  have hu : IsUnit (f : ZMod m) := (ZMod.isUnit_iff_coprime f m).2 hf
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (n : ZMod m)]
  have hφ : (m.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))).ne'
  have : ((f : ZMod m) = (n : ZMod m)) ↔ n % m = f % m := by
    rw [ZMod.natCast_eq_natCast_iff']; exact eq_comm
  by_cases h : n % m = f % m
  · rw [if_pos h, if_pos (this.2 h)]; field_simp
  · rw [if_neg h, if_neg (fun h' => h (this.1 h'))]; simp

lemma vm_nonneg (n : ℕ) : (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) :=
  ArithmeticFunction.vonMangoldt_nonneg

lemma term_norm_le (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (ψ : ℂ) (hψ : ‖ψ‖ ≤ 1)
    (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n) (n : ℕ) :
    ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (ψ * χ (n : ZMod d)) * (W n : ℂ)‖ ≤
      (ArithmeticFunction.vonMangoldt n : ℝ) * W n := by
  rw [norm_mul, norm_mul, norm_mul]
  have h1 : ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ = (ArithmeticFunction.vonMangoldt n : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (vm_nonneg n)]
  have h2 : ‖(W n : ℂ)‖ = W n := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hW n)]
  rw [h1, h2]
  have h3 : ‖ψ‖ * ‖χ (n : ZMod d)‖ ≤ 1 := by
    have := χ.norm_le_one (n : ZMod d)
    calc ‖ψ‖ * ‖χ (n : ZMod d)‖ ≤ 1 * 1 :=
          mul_le_mul hψ this (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  have h4 : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := vm_nonneg n
  have h5 : 0 ≤ W n := hW n
  calc (ArithmeticFunction.vonMangoldt n : ℝ) * (‖ψ‖ * ‖χ (n : ZMod d)‖) * W n
      ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * 1 * W n := by gcongr
    _ = _ := by ring

/-! New material for part (i). -/

lemma chS_summ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n)
    (hs : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * W n)) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (W n : ℂ)) := by
  refine Summable.of_norm_bounded hs (fun n => ?_)
  have := term_norm_le d χ 1 (by simp) W hW n
  simpa using this

lemma thW_orth (V a : ℕ) [NeZero V] (hc : Nat.Coprime a V) (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n)
    (hs : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * W n)) :
    (V.totient : ℂ) * ((thW W V a : ℝ) : ℂ) =
      ∑ ψ : DirichletCharacter ℂ V, ψ ((a : ZMod V)⁻¹) * chS ψ W := by
  have hφ : (V.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne V))).ne'
  simp only [hth.out]
  rw [Complex.ofReal_tsum]
  have h1 : ∀ n : ℕ, (((if n % V = a % V then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0 : ℝ)) : ℂ) =
      (1 / (V.totient : ℂ)) * ∑ ψ : DirichletCharacter ℂ V, ψ ((a : ZMod V)⁻¹) *
        ((ArithmeticFunction.vonMangoldt n : ℂ) * ψ (n : ZMod V) * (W n : ℂ)) := by
    intro n
    have e0 : (((if n % V = a % V then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0 : ℝ)) : ℂ) =
        (if n % V = a % V then (1:ℂ) else 0) *
          ((ArithmeticFunction.vonMangoldt n : ℂ) * (W n : ℂ)) := by
      split_ifs <;> simp
    rw [e0, orth_ind V a n hc, mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl (fun ψ _ => by ring)
  simp_rw [h1]
  have h2 : ∀ ψ : DirichletCharacter ℂ V, Summable (fun n : ℕ => ψ ((a : ZMod V)⁻¹) *
      ((ArithmeticFunction.vonMangoldt n : ℂ) * ψ (n : ZMod V) * (W n : ℂ))) :=
    fun ψ => (chS_summ V ψ W hW hs).mul_left _
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun ψ _ => h2 ψ)]
  have : (V.totient : ℂ) * (1 / (V.totient : ℂ)) = 1 := by field_simp
  rw [← mul_assoc, this, one_mul]
  refine Finset.sum_congr rfl (fun ψ _ => ?_)
  rw [tsum_mul_left, hch.out]

lemma card_chars (V : ℕ) [NeZero V] :
    (Fintype.card (DirichletCharacter ℂ V) : ℝ) = V.totient := by
  have := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ V
  rw [Nat.card_eq_fintype_card] at this
  exact_mod_cast this

lemma lowerW {chS : ∀ {d : ℕ}, DirichletCharacter ℂ d → (ℕ → ℝ) → ℂ} [hch : Fact (∀ {d : ℕ} (χ : DirichletCharacter ℂ d) (W : ℕ → ℝ), chS χ W =
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (W n : ℂ))] (C : ℝ) (hC : 0 < C)
    (hEC : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
      (a b h T : ℝ), 2 ≤ a → a < b → 0 < h → h ≤ 1 → 2 ≤ T →
      ∃ S : Finset ℂ, (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T + 1) ∧
        ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (gW a b h n : ℂ)) -
            (if χ = 1 then wW a b h 1 else 0)‖ ≤
          ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * ‖wW a b h ρ‖ +
            C * (b ^ (3 / 5 : ℝ) * Real.log (d * b * T) ^ 4 / h +
              b ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h))
    (X p₀ : ℕ) (B E K ε₀ : ℝ) (hZ : (∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) → Squarefree d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
    ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Real.log X ^ E) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
        Real.log X ^ (-K))) (hX : 0 < X)
    (V a : ℕ) (hV : 1 ≤ V) (hsq : Squarefree V) (hV3 : (V : ℝ) ≤ (X : ℝ) ^ (3 * ε₀))
    (hpr : ∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log X ^ B) (hp₀ : p₀.Prime → ¬ p₀ ∣ V)
    (hcop : Nat.Coprime a V)
    (a' b' h T : ℝ) (ha1 : (X : ℝ) ≤ a') (ha2 : 2 ≤ a') (hab : a' < b') (hh : 0 < h)
    (hh1 : h ≤ 1) (hT2 : 2 ≤ T) (hTE : T + 1 ≤ Real.log X ^ E) :
    (b' - a') * Real.exp (h ^ 2 / 2) - (b' - a') * Real.exp (1 / 2) * Real.log X ^ (-K) -
        (V.totient : ℝ) * (C * (b' ^ (3 / 5 : ℝ) * Real.log (V * b' * T) ^ 4 / h +
              b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h)) ≤
      (V.totient : ℝ) * thW (gW a' b' h) V a := by
  haveI : NeZero V := ⟨by omega⟩
  obtain ⟨hnn, -, -, -, hwb, hw1, hsum⟩ := W7a.W7a_gauss (gW := gW) (wW := wW) a' b' h ha2 hab hh hh1
  choose S hS1 hS2 using fun ψ : DirichletCharacter ℂ V =>
    hEC V ψ a' b' h T ha2 hab hh hh1 hT2
  have hz := hZ V hV3 hsq hpr hp₀ S (fun χ ρ hρ => by
    have t := hS1 χ ρ hρ
    exact ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.trans hTE⟩)
  have horth := thW_orth (chS := chS) (thW := thW) V a hcop (gW a' b' h) (fun n => (hnn n).1) hsum
  set w1 : ℝ := (b' - a') * Real.exp (h ^ 2 / 2) with hw1def
  have hau : IsUnit (a : ZMod V) := (ZMod.isUnit_iff_coprime a V).2 hcop
  have hu : IsUnit ((a : ZMod V)⁻¹) :=
    IsUnit.of_mul_eq_one (a : ZMod V) (ZMod.inv_mul_of_unit _ hau)
  have hdelta : (w1 : ℂ) = ∑ ψ : DirichletCharacter ℂ V,
      ψ ((a : ZMod V)⁻¹) * (if ψ = 1 then (w1 : ℂ) else 0) := by
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ V)]
    · simp [MulChar.one_apply hu]
    · intro ψ _ hψ; simp [hψ]
    · intro h1; exact absurd (Finset.mem_univ _) h1
  have key : ‖(V.totient : ℂ) * ((thW (gW a' b' h) V a : ℝ) : ℂ) - (w1 : ℂ)‖ ≤
      ∑ ψ : DirichletCharacter ℂ V,
        ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * ψ (n : ZMod V) * (gW a' b' h n : ℂ)) -
          (if ψ = 1 then wW a' b' h 1 else 0)‖ := by
    rw [horth]
    conv_lhs => rw [hdelta]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ψ _ => ?_))
    rw [← mul_sub, norm_mul, hw1]
    have := ψ.norm_le_one ((a : ZMod V)⁻¹)
    have h0 : 0 ≤ ‖chS ψ (gW a' b' h) - (if ψ = 1 then ((w1:ℝ):ℂ) else 0)‖ := norm_nonneg _
    calc ‖ψ ((a : ZMod V)⁻¹)‖ * ‖chS ψ (gW a' b' h) - (if ψ = 1 then ((w1:ℝ):ℂ) else 0)‖
        ≤ 1 * ‖chS ψ (gW a' b' h) - (if ψ = 1 then ((w1:ℝ):ℂ) else 0)‖ :=
          mul_le_mul_of_nonneg_right this h0
      _ = _ := by rw [one_mul, hch.out]
  have hb : 0 ≤ b' - a' := by linarith
  have hrho : ∀ ψ : DirichletCharacter ℂ V,
      ∑ ρ ∈ S ψ, ((analyticOrderAt ψ.LFunction ρ).toNat : ℝ) * ‖wW a' b' h ρ‖ ≤
        (b' - a') * Real.exp (1 / 2) *
          ∑ ρ ∈ S ψ, ((analyticOrderAt ψ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) := by
    intro ψ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun ρ hρ => ?_)
    have t := hS1 ψ ρ hρ
    have hre0 : 0 < ρ.re := by linarith [t.2.1]
    have hre1 : ρ.re ≤ 1 := t.2.2.1.le
    have hb1 := hwb ρ hre0 hre1
    have hXa : a' ^ (ρ.re - 1) ≤ (X : ℝ) ^ (ρ.re - 1) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hX) ha1 (by linarith)
    have hex : Real.exp (h ^ 2 / 2) ≤ Real.exp (1 / 2) := by
      apply Real.exp_le_exp.2; nlinarith
    have hnn' : (0 : ℝ) ≤ ((analyticOrderAt ψ.LFunction ρ).toNat : ℝ) := Nat.cast_nonneg _
    have hap : 0 ≤ a' ^ (ρ.re - 1) := Real.rpow_nonneg (by linarith) _
    calc ((analyticOrderAt ψ.LFunction ρ).toNat : ℝ) * ‖wW a' b' h ρ‖
        ≤ ((analyticOrderAt ψ.LFunction ρ).toNat : ℝ) *
            ((b' - a') * a' ^ (ρ.re - 1) * Real.exp (h ^ 2 / 2)) := by gcongr
      _ ≤ ((analyticOrderAt ψ.LFunction ρ).toNat : ℝ) *
            ((b' - a') * (X : ℝ) ^ (ρ.re - 1) * Real.exp (1 / 2)) := by gcongr
      _ = _ := by ring
  have hsumρ : ∑ ψ : DirichletCharacter ℂ V,
      ∑ ρ ∈ S ψ, ((analyticOrderAt ψ.LFunction ρ).toNat : ℝ) * ‖wW a' b' h ρ‖ ≤
        (b' - a') * Real.exp (1 / 2) * Real.log X ^ (-K) := by
    calc _ ≤ ∑ ψ : DirichletCharacter ℂ V, (b' - a') * Real.exp (1 / 2) *
            ∑ ρ ∈ S ψ, ((analyticOrderAt ψ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) :=
          Finset.sum_le_sum (fun ψ _ => hrho ψ)
      _ = (b' - a') * Real.exp (1 / 2) * ∑ ψ : DirichletCharacter ℂ V,
            ∑ ρ ∈ S ψ, ((analyticOrderAt ψ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) := by
          rw [Finset.mul_sum]
      _ ≤ _ := by gcongr
  have hcard := card_chars V
  have hkey2 : ‖(V.totient : ℂ) * ((thW (gW a' b' h) V a : ℝ) : ℂ) - (w1 : ℂ)‖ ≤
      (b' - a') * Real.exp (1 / 2) * Real.log X ^ (-K) +
        (V.totient : ℝ) * (C * (b' ^ (3 / 5 : ℝ) * Real.log (V * b' * T) ^ 4 / h +
              b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h)) := by
    refine key.trans ?_
    calc _ ≤ ∑ ψ : DirichletCharacter ℂ V,
          (∑ ρ ∈ S ψ, ((analyticOrderAt ψ.LFunction ρ).toNat : ℝ) * ‖wW a' b' h ρ‖ +
            C * (b' ^ (3 / 5 : ℝ) * Real.log (V * b' * T) ^ 4 / h +
              b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h)) :=
          Finset.sum_le_sum (fun ψ _ => hS2 ψ)
      _ = _ + _ := by rw [Finset.sum_add_distrib]
      _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
          linarith
  have hre : |(V.totient : ℝ) * thW (gW a' b' h) V a - w1| ≤
      (b' - a') * Real.exp (1 / 2) * Real.log X ^ (-K) +
        (V.totient : ℝ) * (C * (b' ^ (3 / 5 : ℝ) * Real.log (V * b' * T) ^ 4 / h +
              b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h)) := by
    have e : (V.totient : ℂ) * ((thW (gW a' b' h) V a : ℝ) : ℂ) - (w1 : ℂ) =
        (((V.totient : ℝ) * thW (gW a' b' h) V a - w1 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs] at hkey2
    exact hkey2
  have := (abs_le.1 hre).1
  rw [hw1def] at this
  linarith

lemma exp_hundredth_le : Real.exp (1 / 100) ≤ 1.0102 := by
  have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 100) (by norm_num) (by norm_num)
  have h2 : (1 : ℝ) / (1 - 1 / 100) ≤ 1.0102 := by norm_num
  linarith

lemma exp_neg_hundredth_ge : (0.99 : ℝ) ≤ Real.exp (-1 / 100) := by
  have := Real.add_one_le_exp (-1 / 100)
  linarith

lemma exp_neg_hundredth_le : Real.exp (-1 / 100) ≤ 1 := by
  apply Real.exp_le_one_iff.2; norm_num

lemma exp_hundredth_ge : 1 ≤ Real.exp (1 / 100) := Real.one_le_exp (by norm_num)

lemma par_facts (X s : ℕ) (hX : 8 ≤ X) (hs : s ≤ X) :
    (X : ℝ) ≤ ((X + s : ℕ) : ℝ) * Real.exp (1 / 100) ∧
    ((X + s : ℕ) : ℝ) * Real.exp (1 / 100) < ((2 * X + s : ℕ) : ℝ) * Real.exp (-1 / 100) ∧
    ((2 * X + s : ℕ) : ℝ) * Real.exp (-1 / 100) ≤ 3 * X ∧
    0.94 * (X : ℝ) ≤ ((2 * X + s : ℕ) : ℝ) * Real.exp (-1 / 100) -
      ((X + s : ℕ) : ℝ) * Real.exp (1 / 100) := by
  have e1 := exp_hundredth_le
  have e2 := exp_neg_hundredth_ge
  have e3 := exp_neg_hundredth_le
  have e4 := exp_hundredth_ge
  have hX' : (8 : ℝ) ≤ X := by exact_mod_cast hX
  have hs' : (s : ℝ) ≤ X := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

lemma h_facts (L h : ℝ) (hL : 1 ≤ L) (hh : h = (1 / 100) / (4 * Real.sqrt L)) :
    0 < h ∧ h ≤ 1 ∧ (∀ y : ℝ, -y ^ 2 / (2 * h ^ 2) = -(80000 * L * y ^ 2)) ∧
      (4 * Real.sqrt L) * h = 1 / 100 := by
  have hL0 : 0 < L := by linarith
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL0.le
  have hsq1 : 1 ≤ Real.sqrt L := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hL
  have hs0 : 0 < Real.sqrt L := by linarith
  refine ⟨by rw [hh]; positivity, ?_, ?_, ?_⟩
  · rw [hh, div_le_one (by positivity)]; nlinarith
  · intro y
    have : 2 * h ^ 2 = 1 / (80000 * L) := by
      rw [hh, div_pow, mul_pow, hsq]; field_simp; ring
    rw [this]; field_simp
  · rw [hh]; field_simp

set_option maxHeartbeats 1600000 in
lemma tail_out {wW : ℝ → ℝ → ℝ → ℂ → ℂ} [hwW : Fact (∀ a b h s, wW a b h s = (((b : ℂ) ^ s - (a : ℂ) ^ s) / s) * Complex.exp (s ^ 2 * (h : ℂ) ^ 2 / 2))] (X s : ℕ) (hX : 8 ≤ X) (hs : s ≤ X) (hL : 1 ≤ Real.log X)
    (a' b' h : ℝ) (ha' : a' = ((X + s : ℕ) : ℝ) * Real.exp (1 / 100))
    (hb' : b' = ((2 * X + s : ℕ) : ℝ) * Real.exp (-1 / 100))
    (hh : h = (1 / 100) / (4 * Real.sqrt (Real.log X))) :
    ∑' n : ℕ, (if n ∈ Finset.Ioc (X + s) (2 * X + s) then 0 else
        (ArithmeticFunction.vonMangoldt n : ℝ) * gW a' b' h n) ≤ 1 / X := by
  obtain ⟨p1, p2, p3, p4⟩ := par_facts X s hX hs
  have q1 : (X : ℝ) ≤ a' := by rw [ha']; exact p1
  have q2 : a' < b' := by rw [ha', hb']; exact p2
  have q3 : b' ≤ 3 * X := by rw [hb']; exact p3
  set L := Real.log X with hLdef
  obtain ⟨hpos, hh1, hexpo, hTh⟩ := h_facts L h hL hh
  have hX' : (8 : ℝ) ≤ X := by exact_mod_cast hX
  have hL0 : 0 < L := by linarith
  have ha2 : 2 ≤ a' := by linarith
  have hb0 : 0 < b' := by linarith
  obtain ⟨hnn, -, h3, h4, -, -, -⟩ := W7a.W7a_gauss (gW := gW) (wW := wW) a' b' h ha2 q2 hpos hh1
  set Q := Real.exp (-8 * L) with hQ
  have hQpos : 0 < Q := Real.exp_pos _
  have hexp3 : Real.exp (3 / 100) ≤ 3 := by
    have := Real.exp_bound_div_one_sub_of_interval' (x := 3 / 100) (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) / (1 - 3 / 100) ≤ 3 := by norm_num
    linarith
  have hterm : ∀ n : ℕ, 0 ≤ (if n ∈ Finset.Ioc (X + s) (2 * X + s) then 0 else
        (ArithmeticFunction.vonMangoldt n : ℝ) * gW a' b' h n) ∧
      (if n ∈ Finset.Ioc (X + s) (2 * X + s) then 0 else
        (ArithmeticFunction.vonMangoldt n : ℝ) * gW a' b' h n) ≤
        3 * Q * b' ^ 3 * (1 / (n : ℝ) ^ 2) := by
    intro n
    have hg0 : 0 ≤ 3 * Q * b' ^ 3 * (1 / (n : ℝ) ^ 2) := by positivity
    by_cases hn : n ∈ Finset.Ioc (X + s) (2 * X + s)
    · rw [if_pos hn]; exact ⟨le_rfl, hg0⟩
    rw [if_neg hn]
    have hΛ0 : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
    refine ⟨mul_nonneg hΛ0 (hnn n).1, ?_⟩
    rcases Nat.eq_zero_or_pos n with h0 | hn1
    · subst h0; simp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hΛ : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ n :=
      (ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_self hn0.le)
    have hmn : ¬ (X + s < n ∧ n ≤ 2 * X + s) := by
      intro h'; exact hn (Finset.mem_Ioc.2 h')
    have hg : (3 * Q * b' ^ 3 * (1 / (n : ℝ) ^ 2)) = (3 * Q * b' ^ 3) / (n : ℝ) ^ 2 := by
      rw [mul_one_div]
    rw [hg]
    by_cases hlo : n ≤ X + s
    · -- left side
      have hnX : (n : ℝ) ≤ ((X + s : ℕ) : ℝ) := by exact_mod_cast hlo
      have hna : (n : ℝ) ≤ a' := by
        rw [ha']; have := exp_hundredth_ge
        have hp : (0 : ℝ) ≤ ((X + s : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hW := h4 n hn1 hna
      have hla : Real.log a' = Real.log ((X + s : ℕ) : ℝ) + 1 / 100 := by
        rw [ha', Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      have hln : Real.log n ≤ Real.log ((X + s : ℕ) : ℝ) := Real.log_le_log hn0 hnX
      have hd : 1 / 100 ≤ Real.log a' - Real.log n := by linarith
      have hWQ : gW a' b' h n ≤ Q := by
        refine hW.trans (Real.exp_le_exp.2 ?_)
        rw [hexpo]
        have hsqd : (1 / 100 : ℝ) ^ 2 ≤ (Real.log a' - Real.log n) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hd 2
        nlinarith [mul_le_mul_of_nonneg_left hsqd (by positivity : (0 : ℝ) ≤ 80000 * L)]
      have hnb : (n : ℝ) ≤ b' := hna.trans q2.le
      rw [le_div_iff₀ (by positivity)]
      calc (ArithmeticFunction.vonMangoldt n : ℝ) * gW a' b' h n * (n : ℝ) ^ 2
          ≤ n * Q * (n : ℝ) ^ 2 := by
            gcongr
            · exact (hnn n).1
        _ = Q * (n : ℝ) ^ 3 := by ring
        _ ≤ Q * b' ^ 3 := by gcongr
        _ ≤ _ := by nlinarith [pow_pos hb0 3]
    · -- right side
      have hr : 2 * X + s < n := by
        by_contra hc; exact hmn ⟨by omega, by omega⟩
      have hbn : b' ≤ n := by
        have : b' ≤ ((2 * X + s : ℕ) : ℝ) := by
          rw [hb']
          have := exp_neg_hundredth_le
          have hp : (0 : ℝ) ≤ ((2 * X + s : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
        have h2 : ((2 * X + s : ℕ) : ℝ) < n := by exact_mod_cast hr
        linarith
      have hW := h3 n hbn
      have hlb : Real.log b' = Real.log ((2 * X + s : ℕ) : ℝ) - 1 / 100 := by
        rw [hb', Real.log_mul (by positivity) (Real.exp_pos _).ne']
        rw [show (-1 : ℝ) / 100 = -(1 / 100) by ring, Real.log_exp]; ring
      have hln : Real.log ((2 * X + s : ℕ) : ℝ) ≤ Real.log n := by
        apply Real.log_le_log (by positivity)
        have h2 : ((2 * X + s : ℕ) : ℝ) < n := by exact_mod_cast hr
        exact h2.le
      set L' := Real.log n - Real.log b' with hL'
      have hd : 1 / 100 ≤ L' := by rw [hL']; linarith
      have hineq : -L' ^ 2 / (2 * h ^ 2) ≤ -8 * L + 3 / 100 + (-3 * L') := by
        rw [hexpo]
        have hsqd : (1 / 100 : ℝ) ^ 2 ≤ L' ^ 2 := pow_le_pow_left₀ (by norm_num) hd 2
        have h1 : 0 ≤ 80000 * L' ^ 2 - 8 := by nlinarith
        have h2 : 0 ≤ (L' - 1 / 100) * (80000 * L' + 797) := by
          apply mul_nonneg <;> linarith
        have h3' := mul_le_mul_of_nonneg_right hL h1
        nlinarith
      have hexp : Real.exp (-3 * L') = (b' / n) ^ 3 := by
        have : Real.exp (-3 * L') = (Real.exp (-L')) ^ 3 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [this]
        congr 1
        rw [show -L' = Real.log b' - Real.log n by rw [hL']; ring, Real.exp_sub,
          Real.exp_log hb0, Real.exp_log hn0]
      have hW2 : gW a' b' h n ≤ Q * 3 * (b' / n) ^ 3 := by
        refine hW.trans ?_
        calc _ ≤ Real.exp (-8 * L + 3 / 100 + (-3 * L')) := Real.exp_le_exp.2 hineq
          _ = Q * Real.exp (3 / 100) * Real.exp (-3 * L') := by
            rw [Real.exp_add, Real.exp_add]
          _ ≤ Q * 3 * (b' / n) ^ 3 := by rw [hexp]; gcongr
      rw [le_div_iff₀ (by positivity)]
      calc (ArithmeticFunction.vonMangoldt n : ℝ) * gW a' b' h n * (n : ℝ) ^ 2
          ≤ n * (Q * 3 * (b' / n) ^ 3) * (n : ℝ) ^ 2 := by
            gcongr
            · exact (hnn n).1
        _ = 3 * Q * b' ^ 3 := by field_simp
  have hsumg : Summable (fun n : ℕ => 3 * Q * b' ^ 3 * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left _
  have hsumf := Summable.of_nonneg_of_le (fun n => (hterm n).1) (fun n => (hterm n).2) hsumg
  have h1 := hsumf.tsum_le_tsum (fun n => (hterm n).2) hsumg
  refine h1.trans ?_
  rw [tsum_mul_left, hasSum_zeta_two.tsum_eq]
  have hpi : Real.pi ^ 2 / 6 ≤ 2 := by
    have := Real.pi_lt_d2
    have := Real.pi_pos
    nlinarith
  have hXe : (X : ℝ) = Real.exp L := (Real.exp_log (by linarith)).symm
  have hQX : Q * (X : ℝ) ^ 8 = 1 := by
    rw [hQ, hXe, ← Real.exp_nat_mul, ← Real.exp_add]
    rw [show -8 * L + ((8 : ℕ) : ℝ) * L = 0 by push_cast; ring, Real.exp_zero]
  have hX4 : (4096 : ℝ) ≤ (X : ℝ) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hX' 4]
  have ht : Q * (X : ℝ) ^ 4 * 4096 ≤ 1 := by
    have : Q * (X : ℝ) ^ 4 * (X : ℝ) ^ 4 = 1 := by rw [← hQX]; ring
    have h0 : 0 ≤ Q * (X : ℝ) ^ 4 := by positivity
    nlinarith
  have hb3 : b' ^ 3 ≤ (3 * (X : ℝ)) ^ 3 := pow_le_pow_left₀ hb0.le q3 3
  have hXpos : (0 : ℝ) < X := by linarith
  rw [le_div_iff₀ hXpos]
  calc 3 * Q * b' ^ 3 * (Real.pi ^ 2 / 6) * X
      ≤ 3 * Q * (3 * (X : ℝ)) ^ 3 * 2 * X := by gcongr
    _ = 162 * (Q * (X : ℝ) ^ 4) := by ring
    _ ≤ 1 := by nlinarith

lemma thW_le (X s V a : ℕ) (W : ℕ → ℝ) (hW0 : ∀ n, 0 ≤ W n) (hW1 : ∀ n, W n ≤ 1)
    (hs : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * W n)) :
    thW W V a ≤
      ∑ n ∈ (Finset.Ioc (X + s) (2 * X + s)).filter (fun n => n % V = a % V),
        (ArithmeticFunction.vonMangoldt n : ℝ) +
      ∑' n : ℕ, (if n ∈ Finset.Ioc (X + s) (2 * X + s) then 0 else
        (ArithmeticFunction.vonMangoldt n : ℝ) * W n) := by
  have hΛ0 : ∀ n : ℕ, 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) :=
    fun n => ArithmeticFunction.vonMangoldt_nonneg
  set Jf := (Finset.Ioc (X + s) (2 * X + s)).filter (fun n => n % V = a % V) with hJf
  have hG : Summable (fun n : ℕ => (if n ∈ Finset.Ioc (X + s) (2 * X + s) then 0 else
        (ArithmeticFunction.vonMangoldt n : ℝ) * W n)) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (hΛ0 n) (hW0 n)
    · split_ifs
      · exact mul_nonneg (hΛ0 n) (hW0 n)
      · exact le_rfl
  have hF : Summable (fun n : ℕ => (if n ∈ Jf then (ArithmeticFunction.vonMangoldt n : ℝ) else 0)) :=
    summable_of_ne_finset_zero (s := Jf) (fun n hn => if_neg hn)
  have hF2 : ∑' n : ℕ, (if n ∈ Jf then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) =
      ∑ n ∈ Jf, (ArithmeticFunction.vonMangoldt n : ℝ) := by
    rw [tsum_eq_sum (s := Jf) (fun n hn => if_neg hn)]
    exact Finset.sum_congr rfl (fun n hn => if_pos hn)
  rw [← hF2, ← hF.tsum_add hG]
  simp only [hth.out]
  refine Summable.tsum_le_tsum (fun n => ?_) ?_ (hF.add hG)
  · by_cases hn : n ∈ Finset.Ioc (X + s) (2 * X + s)
    · by_cases hm : n % V = a % V
      · have : n ∈ Jf := by rw [hJf, Finset.mem_filter]; exact ⟨hn, hm⟩
        rw [if_pos hm, if_pos this, if_pos hn]
        have := mul_le_mul_of_nonneg_left (hW1 n) (hΛ0 n)
        linarith
      · have : n ∉ Jf := by rw [hJf, Finset.mem_filter]; tauto
        rw [if_neg hm, if_neg this, if_pos hn]; simp
    · have : n ∉ Jf := by
        rw [hJf, Finset.mem_filter]; tauto
      rw [if_neg this, if_neg hn, zero_add]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hΛ0 n) (hW0 n)
  · refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
    · by_cases hm : n % V = a % V
      · rw [if_pos hm]; exact mul_nonneg (hΛ0 n) (hW0 n)
      · rw [if_neg hm]
    · by_cases hm : n % V = a % V
      · rw [if_pos hm]
      · rw [if_neg hm]; exact mul_nonneg (hΛ0 n) (hW0 n)

lemma theta_le (X s V a : ℕ) (hX : 1 ≤ X) (hs : s ≤ X) :
    ∑ n ∈ (Finset.Ioc (X + s) (2 * X + s)).filter (fun n => n % V = a % V),
        (ArithmeticFunction.vonMangoldt n : ℝ) ≤
      Real.log (3 * X : ℕ) *
        (((Finset.Ioc (X + s) (2 * X + s)).filter
          (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) +
      2 * Real.sqrt (3 * X : ℕ) * Real.log (3 * X : ℕ) := by
  set Jf := (Finset.Ioc (X + s) (2 * X + s)).filter (fun n => n % V = a % V) with hJf
  rw [← Finset.sum_filter_add_sum_filter_not Jf (fun n => n.Prime)]
  have hΛ0 : ∀ n : ℕ, 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) :=
    fun n => ArithmeticFunction.vonMangoldt_nonneg
  have hmem : ∀ n ∈ Jf, n ≤ 3 * X := by
    intro n hn
    rw [hJf, Finset.mem_filter, Finset.mem_Ioc] at hn
    omega
  have hX3 : (1 : ℝ) ≤ ((3 * X : ℕ) : ℝ) := by
    have : 1 ≤ 3 * X := by omega
    exact_mod_cast this
  gcongr ?_ + ?_
  · have hc : (Jf.filter (fun n => n.Prime)) =
        (Finset.Ioc (X + s) (2 * X + s)).filter (fun p => p.Prime ∧ p % V = a % V) := by
      rw [hJf, Finset.filter_filter]
      apply Finset.filter_congr
      intro n _; tauto
    rw [hc]
    have hc' := hc
    calc _ ≤ ((Finset.Ioc (X + s) (2 * X + s)).filter
          (fun p => p.Prime ∧ p % V = a % V)).card • Real.log (3 * X : ℕ) := by
          refine Finset.sum_le_card_nsmul _ _ _ (fun p hp => ?_)
          rw [← hc'] at hp
          have hp' := (Finset.mem_filter.1 hp)
          rw [ArithmeticFunction.vonMangoldt_apply_prime hp'.2]
          have hle := hmem p hp'.1
          apply Real.log_le_log (by exact_mod_cast hp'.2.pos)
          exact_mod_cast hle
      _ = _ := by rw [nsmul_eq_mul, mul_comm]
  · calc _ ≤ ∑ n ∈ (Finset.Ioc 0 (3 * X)).filter (fun n => ¬ n.Prime),
          (ArithmeticFunction.vonMangoldt n : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            rw [Finset.mem_filter] at hn ⊢
            refine ⟨?_, hn.2⟩
            rw [Finset.mem_Ioc]
            have := hmem n hn.1
            have h2 := hn.1
            rw [hJf, Finset.mem_filter, Finset.mem_Ioc] at h2
            exact ⟨by omega, this⟩
          · intro n _ _; exact hΛ0 n
      _ = Chebyshev.psi ((3 * X : ℕ) : ℝ) - Chebyshev.theta ((3 * X : ℕ) : ℝ) := by
          rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
      _ ≤ _ := Chebyshev.psi_sub_theta_le hX3

lemma ev_real (C : ℝ) : ∀ᶠ X : ℕ in Filter.atTop,
    100 ≤ (X : ℝ) ∧ 1601 ≤ Real.log X ∧ 4800 * Real.log X ≤ X ∧
      Real.log X ^ 5 ≤ (X : ℝ) ^ (1 / 10 : ℝ) ∧
      4860000 * C ≤ (X : ℝ) ^ (7 / 25 : ℝ) ∧ 180000 * C ≤ X ∧ 90 ≤ (X : ℝ) ^ (19 / 50 : ℝ) := by
  have hnat : Filter.Tendsto (fun X : ℕ => (X : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have e1 : ∀ᶠ x : ℝ in Filter.atTop, 100 ≤ x := Filter.eventually_ge_atTop _
  have e2 : ∀ᶠ x : ℝ in Filter.atTop, 1601 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have e3 : ∀ᶠ x : ℝ in Filter.atTop, 4800 * Real.log x ≤ x := by
    have := (Real.isLittleO_log_id_atTop).def (c := 1 / 4800) (by norm_num)
    filter_upwards [this, Filter.eventually_ge_atTop (1 : ℝ)] with x hx h1
    have h0 : 0 ≤ Real.log x := Real.log_nonneg h1
    simp only [id] at hx
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (by linarith)] at hx
    linarith
  have e4 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ 5 ≤ x ^ (1 / 10 : ℝ) := by
    have := (isLittleO_log_rpow_rpow_atTop (5 : ℝ) (s := 1 / 10) (by norm_num)).def one_pos
    filter_upwards [this, Filter.eventually_ge_atTop (1 : ℝ)] with x hx h1
    have h0 : 0 ≤ Real.log x := Real.log_nonneg h1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx
    have : Real.log x ^ (5 : ℝ) = Real.log x ^ 5 := by exact_mod_cast Real.rpow_natCast _ 5
    rwa [this] at hx
  have e5 : ∀ᶠ x : ℝ in Filter.atTop, 4860000 * C ≤ x ^ (7 / 25 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 25)).eventually_ge_atTop _
  have e6 : ∀ᶠ x : ℝ in Filter.atTop, 180000 * C ≤ x := Filter.eventually_ge_atTop _
  have e7 : ∀ᶠ x : ℝ in Filter.atTop, 90 ≤ x ^ (19 / 50 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 19 / 50)).eventually_ge_atTop _
  have := hnat.eventually (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and e7))))))
  exact this

lemma expm8 (x : ℝ) (hx : 0 < x) : Real.exp (-8 * Real.log x) * x ^ 8 = 1 := by
  conv_lhs => rw [show x = Real.exp (Real.log x) from (Real.exp_log hx).symm]
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  rw [Real.exp_log hx]
  conv_lhs => rw [show Real.exp (-8 * Real.log x + ((8 : ℕ) : ℝ) * Real.log x) = 1 by
    rw [show -8 * Real.log x + ((8 : ℕ) : ℝ) * Real.log x = 0 by push_cast; ring, Real.exp_zero]]

set_option maxHeartbeats 1600000 in
lemma err_bound (C : ℝ) (hC : 0 < C) (x : ℝ) (hx : 100 ≤ x) (L : ℝ) (hLdef : L = Real.log x)
    (hL : 1601 ≤ L) (hc : 4800 * L ≤ x) (hd : L ^ 5 ≤ x ^ (1 / 10 : ℝ))
    (he : 4860000 * C ≤ x ^ (7 / 25 : ℝ)) (hf : 180000 * C ≤ x)
    (V : ℕ) (hV1 : 1 ≤ V) (hVx : (V : ℝ) ≤ x ^ (1 / 50 : ℝ))
    (b' h T : ℝ) (hb1 : 1 ≤ b') (hb3 : b' ≤ 3 * x)
    (hh : h = (1 / 100) / (4 * Real.sqrt L)) (hT : T = 1600 * L) :
    (V.totient : ℝ) * (C * (b' ^ (3 / 5 : ℝ) * Real.log (V * b' * T) ^ 4 / h +
      b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h)) ≤ 0.04 * x := by
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨hpos, hh1, hexpo, hTh⟩ := h_facts L h (by linarith) hh
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL0.le
  have hs1 : 1 ≤ Real.sqrt L := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hinvh : 1 / h = 400 * Real.sqrt L := by rw [hh]; field_simp; norm_num
  have hsL : Real.sqrt L ≤ L := by nlinarith
  have hTh2 : (T * h) ^ 2 = 16 * L := by
    have : T * h = 400 * Real.sqrt L * (4 * Real.sqrt L * h) := by
      rw [hT]; nlinarith [hsq]
    rw [this, hTh]
    nlinarith [hsq]
  have hQ : Real.exp (-(T * h) ^ 2 / 2) = Real.exp (-8 * L) := by
    congr 1; rw [hTh2]; ring
  have hQx := expm8 x hx0
  rw [← hLdef] at hQx
  set Q := Real.exp (-8 * L) with hQdef
  have hQpos : 0 < Q := Real.exp_pos _
  rw [hQ]
  -- bounds
  have hx1 : 1 ≤ x := by linarith
  have hxx : x ^ (1 / 50 : ℝ) ≤ x := by
    calc x ^ (1 / 50 : ℝ) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hLx : L ≤ x := by linarith
  have hΦ : (V.totient : ℝ) ≤ x ^ (1 / 50 : ℝ) := by
    have : V.totient ≤ V := Nat.totient_le V
    have : (V.totient : ℝ) ≤ V := by exact_mod_cast this
    linarith
  have hT2 : (1 : ℝ) ≤ T := by rw [hT]; linarith
  have hV1' : (1 : ℝ) ≤ V := by exact_mod_cast hV1
  have hVx1 : (V : ℝ) ≤ x := hVx.trans hxx
  have hprod1 : 1 ≤ (V : ℝ) * b' * T := by
    have : (1 : ℝ) ≤ (V : ℝ) * b' := by nlinarith
    nlinarith
  have hprod2 : (V : ℝ) * b' * T ≤ x ^ 3 := by
    have h1 : (V : ℝ) * b' ≤ x * (3 * x) := mul_le_mul hVx1 hb3 (by linarith) hx0.le
    have h2 : (V : ℝ) * b' * T ≤ x * (3 * x) * (1600 * L) := by
      rw [hT]; exact mul_le_mul h1 le_rfl (by linarith) (by positivity)
    nlinarith [mul_pos hx0 hx0]
  have hlog0 : 0 ≤ Real.log ((V : ℝ) * b' * T) := Real.log_nonneg hprod1
  have hlog3 : Real.log ((V : ℝ) * b' * T) ≤ 3 * L := by
    have := Real.log_le_log (by linarith) hprod2
    rw [Real.log_pow, hLdef] at *
    simpa using this
  have hlog4 : Real.log ((V : ℝ) * b' * T) ^ 4 ≤ 81 * L ^ 4 := by
    calc _ ≤ (3 * L) ^ 4 := pow_le_pow_left₀ hlog0 hlog3 4
      _ = 81 * L ^ 4 := by ring
  have hb35 : b' ^ (3 / 5 : ℝ) ≤ 3 * x ^ (3 / 5 : ℝ) := by
    calc b' ^ (3 / 5 : ℝ) ≤ (3 * x) ^ (3 / 5 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hb3 (by norm_num)
      _ = 3 ^ (3 / 5 : ℝ) * x ^ (3 / 5 : ℝ) := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ 3 * x ^ (3 / 5 : ℝ) := by
          gcongr
          calc (3 : ℝ) ^ (3 / 5 : ℝ) ≤ 3 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one 3
  have hb0 : 0 < b' := by linarith
  have hx35 : 0 ≤ x ^ (3 / 5 : ℝ) := Real.rpow_nonneg hx0.le _
  -- term 1
  have t1 : b' ^ (3 / 5 : ℝ) * Real.log ((V : ℝ) * b' * T) ^ 4 / h ≤
      97200 * (x ^ (3 / 5 : ℝ) * x ^ (1 / 10 : ℝ)) := by
    rw [div_eq_mul_one_div, hinvh]
    have hL4 : L ^ 4 * Real.sqrt L ≤ L ^ 5 := by
      have : L ^ 4 * Real.sqrt L ≤ L ^ 4 * L := mul_le_mul_of_nonneg_left hsL (by positivity)
      calc _ ≤ _ := this
        _ = L ^ 5 := by ring
    calc b' ^ (3 / 5 : ℝ) * Real.log ((V : ℝ) * b' * T) ^ 4 * (400 * Real.sqrt L)
        ≤ (3 * x ^ (3 / 5 : ℝ)) * (81 * L ^ 4) * (400 * Real.sqrt L) := by
          gcongr
      _ = 97200 * (x ^ (3 / 5 : ℝ) * (L ^ 4 * Real.sqrt L)) := by ring
      _ ≤ 97200 * (x ^ (3 / 5 : ℝ) * x ^ (1 / 10 : ℝ)) := by
          gcongr
          exact hL4.trans hd
  have t2 : b' ^ 2 * Q / h ≤ 3600 * (x ^ 2 * Q * x) := by
    rw [div_eq_mul_one_div, hinvh]
    calc b' ^ 2 * Q * (400 * Real.sqrt L) ≤ (3 * x) ^ 2 * Q * (400 * x) := by
          gcongr
          linarith
      _ = 3600 * (x ^ 2 * Q * x) := by ring
  have hxe : x ^ (1 / 50 : ℝ) * (x ^ (3 / 5 : ℝ) * x ^ (1 / 10 : ℝ)) = x ^ (18 / 25 : ℝ) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
  have hxf : x ^ (18 / 25 : ℝ) * x ^ (7 / 25 : ℝ) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have hx18 : 0 ≤ x ^ (18 / 25 : ℝ) := Real.rpow_nonneg hx0.le _
  have hQ4 : x ^ 4 * Q ≤ 1 := by
    have h1 : x ^ 4 * Q * x ^ 4 = 1 := by rw [← hQx]; ring
    have h2 : 1 ≤ x ^ 4 := one_le_pow₀ hx1
    have h0 : 0 ≤ x ^ 4 * Q := by positivity
    nlinarith
  have hΦ0 : 0 ≤ (V.totient : ℝ) := Nat.cast_nonneg _
  have hE1 : 0 ≤ b' ^ (3 / 5 : ℝ) * Real.log ((V : ℝ) * b' * T) ^ 4 / h := by positivity
  calc (V.totient : ℝ) * (C * (b' ^ (3 / 5 : ℝ) * Real.log ((V : ℝ) * b' * T) ^ 4 / h +
        b' ^ 2 * Q / h))
      ≤ x ^ (1 / 50 : ℝ) * (C * (97200 * (x ^ (3 / 5 : ℝ) * x ^ (1 / 10 : ℝ)) +
          3600 * (x ^ 2 * Q * x))) := by
        gcongr
    _ = 97200 * C * x ^ (18 / 25 : ℝ) + 3600 * C * (x ^ (1 / 50 : ℝ) * (x ^ 2 * Q * x)) := by
        rw [← hxe]; ring
    _ ≤ 0.02 * x + 0.02 * x := by
        have a1 : 97200 * C * x ^ (18 / 25 : ℝ) ≤ 0.02 * x := by
          have := mul_le_mul_of_nonneg_left he hx18
          nlinarith
        have a2 : 3600 * C * (x ^ (1 / 50 : ℝ) * (x ^ 2 * Q * x)) ≤ 0.02 * x := by
          have h1 : x ^ (1 / 50 : ℝ) * (x ^ 2 * Q * x) ≤ 1 * x ^ 4 * Q * 1 := by
            have : x ^ (1 / 50 : ℝ) * (x ^ 2 * Q * x) ≤ x * (x ^ 2 * Q * x) := by gcongr
            calc _ ≤ _ := this
              _ = x ^ 4 * Q := by ring
              _ = _ := by ring
          nlinarith
        linarith
    _ = 0.04 * x := by ring

set_option maxHeartbeats 3200000 in
/-- Part (i). -/
theorem part_i {thW : (ℕ → ℝ) → ℕ → ℕ → ℝ} [hth : Fact (∀ (W : ℕ → ℝ) (m b : ℕ), thW W m b =
  ∑' n : ℕ, if n % m = b % m then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0)] {chS : ∀ {d : ℕ}, DirichletCharacter ℂ d → (ℕ → ℝ) → ℂ} [hch : Fact (∀ {d : ℕ} (χ : DirichletCharacter ℂ d) (W : ℕ → ℝ), chS χ W =
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (W n : ℂ))] (hE : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
    (a b h T : ℝ), 2 ≤ a → a < b → 0 < h → h ≤ 1 → 2 ≤ T →
    ∃ S : Finset ℂ, (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T + 1) ∧
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (gW a b h n : ℂ)) -
          (if χ = 1 then wW a b h 1 else 0)‖ ≤
        ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * ‖wW a b h ρ‖ +
          C * (b ^ (3 / 5 : ℝ) * Real.log (d * b * T) ^ 4 / h +
            b ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h)) :
    ∀ (B E K ε₀ : ℝ), 2 ≤ B → 2 ≤ E → 2 ≤ K → 0 < ε₀ → ε₀ ≤ 1 / 100 →
      ∀ᶠ X : ℕ in Filter.atTop, ∀ p₀ : ℕ, (∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) → Squarefree d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
    ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Real.log X ^ E) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
        Real.log X ^ (-K)) →
        ∀ (V s a : ℕ), 1 ≤ V → Squarefree V → (V : ℝ) ≤ (X : ℝ) ^ (2 * ε₀) →
          (∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log (X : ℝ) ^ 2) →
          (p₀.Prime → ¬ p₀ ∣ V) → s ≤ X → Nat.Coprime a V →
          (X : ℝ) / (2 * (V.totient : ℝ) * Real.log (X : ℝ)) ≤
            (((Finset.Ioc (X + s) (2 * X + s)).filter
              (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) := by
  intro B E K ε₀ hB hE2 hK hε0 hε1
  obtain ⟨C, hC, hEC⟩ := hE
  filter_upwards [ev_real C] with X hev
  obtain ⟨hXa, hLb, hXc, hXd, hXe, hXf, hXg⟩ := hev
  intro p₀ hZ V s a hV hsq hV2 hpr hp₀ hs hcop
  have hX8 : 8 ≤ X := by
    have : (8 : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have hXpos : 0 < X := by omega
  have hx0 : (0 : ℝ) < X := by exact_mod_cast hXpos
  have hx1 : (1 : ℝ) ≤ X := by linarith
  obtain ⟨a', ha'⟩ : ∃ a', a' = ((X + s : ℕ) : ℝ) * Real.exp (1 / 100) := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = ((2 * X + s : ℕ) : ℝ) * Real.exp (-1 / 100) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = (1 / 100) / (4 * Real.sqrt (Real.log X)) := ⟨_, rfl⟩
  obtain ⟨p1, p2, p3, p4⟩ := par_facts X s hX8 hs
  have q1 : (X : ℝ) ≤ a' := by rw [ha']; exact p1
  have q2 : a' < b' := by rw [ha', hb']; exact p2
  have q3 : b' ≤ 3 * X := by rw [hb']; exact p3
  have q4 : 0.94 * (X : ℝ) ≤ b' - a' := by rw [ha', hb']; exact p4
  have ha2 : 2 ≤ a' := by linarith
  have hb1 : 1 ≤ b' := by linarith
  obtain ⟨hpos, hh1, hexpo, hTh⟩ := h_facts (Real.log X) h (by linarith) hh
  have hVpow : (V : ℝ) ≤ (X : ℝ) ^ (1 / 50 : ℝ) :=
    hV2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hV3 : (V : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) :=
    hV2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hL1 : (1 : ℝ) ≤ Real.log X := by linarith
  have hprB : ∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log X ^ B := by
    intro p hp hd
    refine (hpr p hp hd).trans ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hL1 hB
  have hTE : 1600 * Real.log X + 1 ≤ Real.log X ^ E := by
    have h1 : Real.log X ^ (2 : ℝ) ≤ Real.log X ^ E :=
      Real.rpow_le_rpow_of_exponent_le hL1 hE2
    rw [Real.rpow_two] at h1
    nlinarith
  have hT2 : (2 : ℝ) ≤ 1600 * Real.log X := by linarith
  have hlow := lowerW (chS := chS) (gW := gW) (thW := thW) (wW := wW) C hC hEC X p₀ B E K ε₀ hZ hXpos V a hV hsq hV3 hprB hp₀ hcop
    a' b' h (1600 * Real.log X) q1 ha2 q2 hpos hh1 hT2 hTE
  have herr := err_bound C hC X hXa (Real.log X) rfl hLb hXc hXd hXe hXf V hV hVpow b' h
    (1600 * Real.log X) hb1 q3 hh rfl
  obtain ⟨hnn, -, -, -, -, -, hsum⟩ := W7a.W7a_gauss (gW := gW) (wW := wW) a' b' h ha2 q2 hpos hh1
  have hthW := thW_le (thW := thW) X s V a (gW a' b' h) (fun n => (hnn n).1) (fun n => (hnn n).2) hsum
  have htail := tail_out (gW := gW) (wW := wW) X s hX8 hs hL1 a' b' h ha' hb' hh
  have htheta := theta_le X s V a hXpos hs
  -- numerics
  have hexph : 1 ≤ Real.exp (h ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hexp12 : Real.exp (1 / 2) ≤ 2 := by
    have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2) (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) / (1 - 1 / 2) ≤ 2 := by norm_num
    linarith
  have hexp12' : 0 ≤ Real.exp (1 / 2) := (Real.exp_pos _).le
  have hLK : Real.log X ^ (-K) ≤ 1 / 1601 := by
    calc Real.log X ^ (-K) ≤ Real.log X ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = (Real.log X)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 1601 := by
          rw [inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) hLb
  have hLK0 : 0 ≤ Real.log X ^ (-K) := Real.rpow_nonneg (by linarith) _
  have hba : b' - a' ≤ 2 * X := by linarith
  have hba0 : 0 ≤ b' - a' := by linarith
  have hmid : (b' - a') * Real.exp (1 / 2) * Real.log X ^ (-K) ≤ 0.003 * X := by
    have h1 : (b' - a') * Real.exp (1 / 2) ≤ (2 * X) * 2 := mul_le_mul hba hexp12 hexp12' (by linarith)
    calc _ ≤ ((2 * (X : ℝ)) * 2) * (1 / 1601) :=
          mul_le_mul h1 hLK hLK0 (by positivity)
      _ ≤ 0.003 * X := by nlinarith
  have hfirst : 0.94 * (X : ℝ) ≤ (b' - a') * Real.exp (h ^ 2 / 2) := by
    nlinarith
  have hΦth : 0.89 * (X : ℝ) ≤ (V.totient : ℝ) * thW (gW a' b' h) V a := by
    linarith
  -- remainder R
  set lg := Real.log ((3 * X : ℕ) : ℝ) with hlg
  set N : ℝ := (((Finset.Ioc (X + s) (2 * X + s)).filter
      (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hlg3 : lg ≤ 1.01 * Real.log X := by
    rw [hlg]; push_cast
    rw [Real.log_mul (by norm_num) hx0.ne']
    have : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    linarith
  have hlg0 : 0 ≤ lg := by
    rw [hlg]; apply Real.log_nonneg
    have : 1 ≤ 3 * X := by omega
    exact_mod_cast this
  have hΦ : (V.totient : ℝ) ≤ (X : ℝ) ^ (1 / 50 : ℝ) := by
    have : V.totient ≤ V := Nat.totient_le V
    have : (V.totient : ℝ) ≤ V := by exact_mod_cast this
    linarith
  have hΦ0 : 0 < (V.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 hV
  have hLx : Real.log X ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
    have : Real.log X ≤ Real.log X ^ 5 := by
      have : Real.log X ^ 1 ≤ Real.log X ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
      simpa using this
    exact this.trans hXd
  have hsq3 : Real.sqrt ((3 * X : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    push_cast
    have : Real.sqrt 3 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [Real.sqrt_mul (by norm_num)]
    nlinarith [Real.sqrt_nonneg (X : ℝ)]
  have hR : (V.totient : ℝ) * (2 * Real.sqrt ((3 * X : ℕ) : ℝ) * lg + 1 / X) ≤ 0.1 * X := by
    have hx12 : 0 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
    have hx110 : 0 ≤ (X : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_nonneg hx0.le _
    have hinv : 1 / (X : ℝ) ≤ (X : ℝ) ^ (3 / 5 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (X : ℝ) ^ (3 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
      have h2 : 1 / (X : ℝ) ≤ 1 := by rw [div_le_one hx0]; exact hx1
      linarith
    have hprod : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) = (X : ℝ) ^ (3 / 5 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    have hA : 2 * Real.sqrt ((3 * X : ℕ) : ℝ) * lg ≤ 8 * (X : ℝ) ^ (3 / 5 : ℝ) := by
      have h1 : lg ≤ 2 * (X : ℝ) ^ (1 / 10 : ℝ) := by linarith
      calc 2 * Real.sqrt ((3 * X : ℕ) : ℝ) * lg
          ≤ 2 * (2 * (X : ℝ) ^ (1 / 2 : ℝ)) * (2 * (X : ℝ) ^ (1 / 10 : ℝ)) := by
            gcongr
        _ = 8 * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ)) := by ring
        _ = _ := by rw [hprod]
    have hB9 : 2 * Real.sqrt ((3 * X : ℕ) : ℝ) * lg + 1 / X ≤ 9 * (X : ℝ) ^ (3 / 5 : ℝ) := by
      linarith
    have hfin : (X : ℝ) ^ (1 / 50 : ℝ) * (9 * (X : ℝ) ^ (3 / 5 : ℝ)) ≤ 0.1 * X := by
      have e1 : (X : ℝ) ^ (1 / 50 : ℝ) * (X : ℝ) ^ (3 / 5 : ℝ) = (X : ℝ) ^ (31 / 50 : ℝ) := by
        rw [← Real.rpow_add hx0]; norm_num
      have e2 : (X : ℝ) ^ (31 / 50 : ℝ) * (X : ℝ) ^ (19 / 50 : ℝ) = X := by
        rw [← Real.rpow_add hx0]; norm_num
      have e3 : 0 ≤ (X : ℝ) ^ (31 / 50 : ℝ) := Real.rpow_nonneg hx0.le _
      have := mul_le_mul_of_nonneg_left hXg e3
      nlinarith
    calc (V.totient : ℝ) * (2 * Real.sqrt ((3 * X : ℕ) : ℝ) * lg + 1 / X)
        ≤ (X : ℝ) ^ (1 / 50 : ℝ) * (9 * (X : ℝ) ^ (3 / 5 : ℝ)) := by
          apply mul_le_mul hΦ hB9 _ (Real.rpow_nonneg hx0.le _)
          have : 0 ≤ Real.sqrt ((3 * X : ℕ) : ℝ) := Real.sqrt_nonneg _
          positivity
      _ ≤ _ := hfin
  have hcomb : (V.totient : ℝ) * thW (gW a' b' h) V a ≤
      (V.totient : ℝ) * (lg * N) + 0.1 * X := by
    have : thW (gW a' b' h) V a ≤ lg * N + (2 * Real.sqrt ((3 * X : ℕ) : ℝ) * lg + 1 / X) := by
      have h1 : (1 : ℝ) / X = 1 / X := rfl
      linarith
    calc _ ≤ (V.totient : ℝ) * (lg * N + (2 * Real.sqrt ((3 * X : ℕ) : ℝ) * lg + 1 / X)) :=
          mul_le_mul_of_nonneg_left this hΦ0.le
      _ = (V.totient : ℝ) * (lg * N) + (V.totient : ℝ) * (2 * Real.sqrt ((3 * X : ℕ) : ℝ) * lg + 1 / X) := by ring
      _ ≤ _ := by linarith
  have hfinal : (X : ℝ) ≤ N * (2 * (V.totient : ℝ) * Real.log X) := by
    have h1 : 0.79 * (X : ℝ) ≤ (V.totient : ℝ) * (lg * N) := by linarith
    have h2 : (V.totient : ℝ) * (lg * N) ≤ (V.totient : ℝ) * ((1.01 * Real.log X) * N) := by
      apply mul_le_mul_of_nonneg_left _ hΦ0.le
      exact mul_le_mul_of_nonneg_right hlg3 hN0
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  exact hfinal

end
end Pi

end Qi

-- ===== part W7l =====
namespace Ql

open Classical

namespace Pl

section
variable {gW : ℝ → ℝ → ℝ → ℕ → ℝ} [hgW : Fact (∀ a b h n, gW a b h n = ∫ u in Real.log a..Real.log b,
    Real.exp (-(Real.log n - u) ^ 2 / (2 * h ^ 2)) / (h * Real.sqrt (2 * Real.pi)))]
variable {wW : ℝ → ℝ → ℝ → ℂ → ℂ} [hwW : Fact (∀ a b h s, wW a b h s = (((b : ℂ) ^ s - (a : ℂ) ^ s) / s) * Complex.exp (s ^ 2 * (h : ℂ) ^ 2 / 2))]
variable {thW : (ℕ → ℝ) → ℕ → ℕ → ℝ} [hth : Fact (∀ (W : ℕ → ℝ) (m b : ℕ), thW W m b =
  ∑' n : ℕ, if n % m = b % m then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0)]
variable {chS : ∀ {d : ℕ}, DirichletCharacter ℂ d → (ℕ → ℝ) → ℂ} [hch : Fact (∀ {d : ℕ} (χ : DirichletCharacter ℂ d) (W : ℕ → ℝ), chS χ W =
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (W n : ℂ))]
variable {pchar : ∀ (V c : ℕ), DirichletCharacter ℂ V → DirichletCharacter ℂ c → DirichletCharacter ℂ (V * c)}
  [hpc : Fact (∀ (V c : ℕ) (ψ : DirichletCharacter ℂ V) (χ : DirichletCharacter ℂ c), pchar V c ψ χ =
    ψ.changeLevel (Dvd.intro c rfl) * χ.changeLevel (Dvd.intro_left V rfl))]


section W7aPart
open MeasureTheory Set Real

lemma pchar_apply (V c : ℕ) (ψ : DirichletCharacter ℂ V) (χ : DirichletCharacter ℂ c) (n : ℕ) :
    pchar V c ψ χ (n : ZMod (V * c)) = ψ (n : ZMod V) * χ (n : ZMod c) := by
  by_cases h : Nat.Coprime n V ∧ Nat.Coprime n c
  · have h2 : Nat.Coprime n (V * c) := Nat.Coprime.mul_right h.1 h.2
    have e1 : IsCoprime (n : ℤ) ((V * c : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 h2
    simp only [hpc.out]
    rw [MulChar.mul_apply]
    have e2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ (Dvd.intro c rfl) e1
    have e3 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (Dvd.intro_left V rfl) e1
    simp only [Int.cast_natCast] at e2 e3
    rw [e2, e3]
  · have h2 : ¬ Nat.Coprime n (V * c) := fun h' =>
      h ⟨Nat.Coprime.coprime_mul_right_right h', Nat.Coprime.coprime_mul_left_right h'⟩
    have h3 : ¬ IsUnit ((n : ZMod (V * c))) := fun hu => h2 ((ZMod.isUnit_iff_coprime n _).1 hu)
    rw [MulChar.map_nonunit _ h3]
    by_cases h1 : Nat.Coprime n V
    · have : ¬ Nat.Coprime n c := fun h' => h ⟨h1, h'⟩
      rw [MulChar.map_nonunit χ (fun hu => this ((ZMod.isUnit_iff_coprime n _).1 hu))]; simp
    · rw [MulChar.map_nonunit ψ (fun hu => h1 ((ZMod.isUnit_iff_coprime n _).1 hu))]; simp

lemma logn_mono (n : ℕ) : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Real.log_le_log (by exact_mod_cast hn) (by push_cast; linarith)

lemma tv_Phi (P : ℝ → ℝ) (hd : ∀ x y, x ≤ y → 0 ≤ P y - P x ∧ P y - P x ≤ 1) (c : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, |P (c - Real.log ((n + 1 : ℕ) : ℝ)) - P (c - Real.log n)| ≤ 1 := by
  have hterm : ∀ n : ℕ, |P (c - Real.log ((n + 1 : ℕ) : ℝ)) - P (c - Real.log n)| =
      P (c - Real.log n) - P (c - Real.log ((n + 1 : ℕ) : ℝ)) := by
    intro n
    have := (hd (c - Real.log ((n + 1 : ℕ) : ℝ)) (c - Real.log n)
      (by linarith [logn_mono n])).1
    rw [abs_of_nonpos (by linarith)]; ring
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun n : ℕ => P (c - Real.log (n : ℝ)))]
  have h0 : Real.log ((0 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | hn
    · simp
    · simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast hn)
  exact (hd (c - Real.log (N : ℝ)) (c - Real.log ((0 : ℕ) : ℝ)) (by linarith)).2

lemma tv_W (a b h : ℝ) (hh : 0 < h) (N : ℕ) :
    ∑ n ∈ Finset.range N, |gW a b h (n + 1) - gW a b h n| ≤ 2 := by
  let G7 : ℝ → ℝ → ℝ := fun h w => Real.exp (-w ^ 2 / (2 * h ^ 2)) / (h * Real.sqrt (2 * Real.pi))
  have hG7 : Fact (∀ h w, G7 h w = Real.exp (-w ^ 2 / (2 * h ^ 2)) / (h * Real.sqrt (2 * Real.pi))) :=
    ⟨fun _ _ => rfl⟩
  let P : ℝ → ℝ := fun x => ∫ w in (0:ℝ)..x, G7 h w
  have hsub : ∀ x y : ℝ, P y - P x = ∫ w in x..y, G7 h w := by
    intro x y
    have hi : ∀ p q : ℝ, IntervalIntegrable (G7 h) volume p q := fun p q =>
      (W7a.G7_int G7 h hh).intervalIntegrable
    exact intervalIntegral.integral_interval_sub_left (hi 0 y) (hi 0 x)
  have hd : ∀ x y : ℝ, x ≤ y → 0 ≤ P y - P x ∧ P y - P x ≤ 1 := by
    intro x y hxy
    rw [hsub x y]
    refine ⟨intervalIntegral.integral_nonneg hxy (fun u _ => W7a.G7_nonneg G7 h u hh), ?_⟩
    rw [intervalIntegral.integral_of_le hxy]
    calc ∫ w in Ioc x y, G7 h w ≤ ∫ w, G7 h w :=
          setIntegral_le_integral (W7a.G7_int G7 h hh) (Filter.Eventually.of_forall fun w => W7a.G7_nonneg G7 h w hh)
      _ = 1 := W7a.G7_tot G7 h hh
  have hgP : ∀ (a b : ℝ) (n : ℕ), gW a b h n = P (Real.log b - Real.log n) - P (Real.log a - Real.log n) := by
    intro a b n
    rw [W7a.gW_eq G7 (gW := gW), hsub _ _]
    exact intervalIntegral.integral_comp_sub_right (fun w => G7 h w) (Real.log n)
  have : ∀ n : ℕ, |gW a b h (n + 1) - gW a b h n| ≤
      |P (Real.log b - Real.log ((n + 1 : ℕ) : ℝ)) - P (Real.log b - Real.log n)| +
      |P (Real.log a - Real.log ((n + 1 : ℕ) : ℝ)) - P (Real.log a - Real.log n)| := by
    intro n
    rw [hgP a b (n + 1), hgP a b n]
    have := abs_sub (P (Real.log b - Real.log ((n + 1 : ℕ) : ℝ)) - P (Real.log b - Real.log n))
      (P (Real.log a - Real.log ((n + 1 : ℕ) : ℝ)) - P (Real.log a - Real.log n))
    refine le_trans (le_of_eq ?_) this
    congr 1; ring
  calc ∑ n ∈ Finset.range N, |gW a b h (n + 1) - gW a b h n|
      ≤ ∑ n ∈ Finset.range N,
        (|P (Real.log b - Real.log ((n + 1 : ℕ) : ℝ)) - P (Real.log b - Real.log n)| +
        |P (Real.log a - Real.log ((n + 1 : ℕ) : ℝ)) - P (Real.log a - Real.log n)|) :=
        Finset.sum_le_sum fun n _ => this n
    _ ≤ 2 := by
        rw [Finset.sum_add_distrib]
        linarith [tv_Phi P hd (Real.log b) N, tv_Phi P hd (Real.log a) N]

lemma abel_id (a : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, a i * (w i : ℂ) =
      (∑ i ∈ Finset.Icc 1 N, a i) * (w N : ℂ) -
        ∑ n ∈ Finset.range N, (∑ i ∈ Finset.Icc 1 n, a i) * ((w (n + 1) : ℂ) - (w n : ℂ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
    push_cast
    ring

lemma abel_bound (a : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ) (M : ℝ)
    (hM : ∀ n ≤ N, ‖∑ i ∈ Finset.Icc 1 n, a i‖ ≤ M) :
    ‖∑ i ∈ Finset.Icc 1 N, a i * (w i : ℂ)‖ ≤
      M * (|w N| + ∑ n ∈ Finset.range N, |w (n + 1) - w n|) := by
  rw [abel_id]
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _))
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(∑ i ∈ Finset.Icc 1 N, a i) * (w N : ℂ)‖ ≤ M * |w N| := by
    rw [norm_mul]
    exact mul_le_mul (hM N le_rfl) (by simp) (norm_nonneg _) M0
  have h2 : ‖∑ n ∈ Finset.range N, (∑ i ∈ Finset.Icc 1 n, a i) * ((w (n + 1) : ℂ) - (w n : ℂ))‖ ≤
      M * ∑ n ∈ Finset.range N, |w (n + 1) - w n| := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [norm_mul]
    have : ‖((w (n + 1) : ℂ) - (w n : ℂ))‖ = |w (n + 1) - w n| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [this]
    exact mul_le_mul_of_nonneg_right (hM n (by have := Finset.mem_range.1 hn; omega)) (abs_nonneg _)
  linarith

lemma tail_bd {wW : ℝ → ℝ → ℝ → ℂ → ℂ} [hwW : Fact (∀ a b h s, wW a b h s = (((b : ℂ) ^ s - (a : ℂ) ^ s) / s) * Complex.exp (s ^ 2 * (h : ℂ) ^ 2 / 2))] (X : ℕ) (hX : 100 ≤ X) (a' b' h : ℝ) (ha : 2 ≤ a') (hab : a' < b') (hb : b' ≤ 3 * X)
    (hh : 0 < h) (hh1 : h ≤ 1 / (4 * Real.sqrt (Real.log X))) (n : ℕ) (hn : 16 * X < n) :
    (ArithmeticFunction.vonMangoldt n : ℝ) * gW a' b' h n ≤ 27 / (n : ℝ) ^ 2 := by
  have hb0 : 0 < b' := by linarith
  have hX0 : (100 : ℝ) ≤ X := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < X := by linarith
  have hnR : (16 : ℝ) * X < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hbn : b' ≤ n := by linarith
  have hh1' : h ≤ 1 := by
    have : 0 < Real.sqrt (Real.log X) := Real.sqrt_pos.2 (Real.log_pos (by linarith))
    have : 0 < 4 * Real.sqrt (Real.log X) := by linarith
    calc h ≤ 1 / (4 * Real.sqrt (Real.log X)) := hh1
      _ ≤ 1 := by
        have : 1 ≤ Real.sqrt (Real.log X) := by
          rw [Real.one_le_sqrt]
          rw [Real.le_log_iff_exp_le hXpos]
          have := Real.exp_one_lt_d9; linarith
        rw [div_le_one (by linarith)]; linarith
  have hg := (W7a.W7a_gauss (gW := gW) (wW := wW) a' b' h ha hab hh hh1').2.2.1 n hbn
  have hlX : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    have := Real.exp_one_lt_d9; linarith
  have hL : 1 ≤ Real.log n - Real.log b' := by
    have e1 : b' * Real.exp 1 ≤ n := by
      have := Real.exp_one_lt_d9; nlinarith
    have := Real.log_le_log (by positivity) e1
    rw [Real.log_mul hb0.ne' (Real.exp_pos 1).ne', Real.log_exp] at this
    linarith
  set L := Real.log n - Real.log b' with hLdef
  set lX := Real.log X with hlXdef
  have hs : 0 < Real.sqrt lX := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt lX ^ 2 = lX := Real.sq_sqrt (by linarith)
  have hh2 : 16 * lX * h ^ 2 ≤ 1 := by
    have : h * (4 * Real.sqrt lX) ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0:ℝ) < 4 * Real.sqrt lX)).1 hh1
      linarith
    have h0 : 0 ≤ h * (4 * Real.sqrt lX) := by positivity
    have := mul_le_mul this this h0 (by norm_num)
    nlinarith
  have hexp1 : -L ^ 2 / (2 * h ^ 2) ≤ -(3 * L + 3 * lX) := by
    have hL2 : L ≤ L ^ 2 := by nlinarith
    have hL3 : L ^ 2 ≤ lX * L ^ 2 := by nlinarith [sq_nonneg L]
    have hcmp : 8 * lX * L ^ 2 ≤ L ^ 2 / (2 * h ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hh2 (sq_nonneg L)]
    have : 3 * L + 3 * lX ≤ 8 * lX * L ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hlX) (sq_nonneg L)]
    have e : -L ^ 2 / (2 * h ^ 2) = -(L ^ 2 / (2 * h ^ 2)) := by ring
    rw [e]; linarith
  have hW : gW a' b' h n ≤ (b' / (n * X)) ^ 3 := by
    refine hg.trans ((Real.exp_le_exp.2 hexp1).trans ?_)
    have e : Real.exp (-(3 * L + 3 * lX)) = (Real.exp (-L)) ^ 3 * (Real.exp (-lX)) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [e]
    have e1 : Real.exp (-L) = b' / n := by
      rw [show -L = Real.log b' - Real.log n by rw [hLdef]; ring, Real.exp_sub, Real.exp_log hb0,
        Real.exp_log hn0]
    have e2 : Real.exp (-lX) = 1 / X := by
      rw [hlXdef, Real.exp_neg, Real.exp_log hXpos]; simp
    rw [e1, e2, ← mul_pow]
    apply le_of_eq; congr 1; field_simp
  have hΛ : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ n :=
    (ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_self hn0.le)
  have hΛ0 : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
  have hr : b' / (n * X) ≤ 3 / n := by
    rw [div_le_div_iff₀ (by positivity) hn0]
    nlinarith
  have hr0 : 0 ≤ b' / (n * X) := by positivity
  have hW0 : 0 ≤ gW a' b' h n := ((W7a.W7a_gauss (gW := gW) (wW := wW) a' b' h ha hab hh hh1').1 n).1
  calc (ArithmeticFunction.vonMangoldt n : ℝ) * gW a' b' h n
      ≤ n * (3 / n) ^ 3 :=
        mul_le_mul hΛ (hW.trans (pow_le_pow_left₀ hr0 hr 3)) hW0 hn0.le
    _ = 27 / (n : ℝ) ^ 2 := by field_simp; ring

lemma Icc_range_eq (f : ℕ → ℂ) (hf : f 0 = 0) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), f i = ∑ i ∈ Finset.Icc 1 N, f i := by
  induction N with
  | zero => simp [hf]
  | succ N ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

end W7aPart

lemma char_bd {wW : ℝ → ℝ → ℝ → ℂ → ℂ} [hwW : Fact (∀ a b h s, wW a b h s = (((b : ℂ) ^ s - (a : ℂ) ^ s) / s) * Complex.exp (s ^ 2 * (h : ℂ) ^ 2 / 2))] (X V c : ℕ) (hX : 100 ≤ X) (ψ : DirichletCharacter ℂ V) (χ : DirichletCharacter ℂ c)
    (a' b' h : ℝ) (ha : 2 ≤ a') (hab : a' < b') (hb : b' ≤ 3 * X) (hh : 0 < h)
    (hh1 : h ≤ 1 / (4 * Real.sqrt (Real.log X))) (M : ℝ)
    (hM : ∀ y ≤ 16 * X, ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) *
      ψ (n : ZMod V) * χ (n : ZMod c)‖ ≤ M) :
    ‖chS (pchar V c ψ χ) (gW a' b' h)‖ ≤ 3 * M + 27 * ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2 := by
  have hX0 : (100 : ℝ) ≤ X := by exact_mod_cast hX
  have hh1' : h ≤ 1 := by
    have : 0 < Real.sqrt (Real.log X) := Real.sqrt_pos.2 (Real.log_pos (by linarith))
    calc h ≤ 1 / (4 * Real.sqrt (Real.log X)) := hh1
      _ ≤ 1 := by
        have : 1 ≤ Real.sqrt (Real.log X) := by
          rw [Real.one_le_sqrt, Real.le_log_iff_exp_le (by linarith)]
          have := Real.exp_one_lt_d9; linarith
        rw [div_le_one (by linarith)]; linarith
  have hG := W7a.W7a_gauss (gW := gW) (wW := wW) a' b' h ha hab hh hh1'
  have hS : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa using this
  set N := 16 * X with hN
  set f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) *
    pchar V c ψ χ (n : ZMod (V * c)) * (gW a' b' h n : ℂ) with hf
  have hf0 : f 0 = 0 := by simp [hf]
  have hfn : ∀ n, ‖f n‖ ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * gW a' b' h n := by
    intro n
    have h0 : (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
    have h1 := (hG.1 n).1
    simp only [hf, norm_mul]
    have hc : ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ = (ArithmeticFunction.vonMangoldt n : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    have hw : ‖(gW a' b' h n : ℂ)‖ = gW a' b' h n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1]
    rw [hc, hw]
    have := DirichletCharacter.norm_le_one (pchar V c ψ χ) (n : ZMod (V * c))
    calc _ ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * 1 * gW a' b' h n := by gcongr
      _ = _ := by ring
  have hsum : Summable f := Summable.of_norm_bounded hG.2.2.2.2.2.2 hfn
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  have hchE : chS (pchar V c ψ χ) (gW a' b' h) = ∑' n, f n := hch.out _ _
  rw [hchE, ← hsplit]
  refine (norm_add_le _ _).trans ?_
  have hmain : ‖∑ i ∈ Finset.range (N + 1), f i‖ ≤ 3 * M := by
    rw [Icc_range_eq f hf0 N]
    have hfa : ∀ i, f i = ((ArithmeticFunction.vonMangoldt i : ℂ) * ψ (i : ZMod V) *
        χ (i : ZMod c)) * (gW a' b' h i : ℂ) := by
      intro i; simp only [hf, pchar_apply (pchar := pchar)]; ring
    simp_rw [hfa]
    have hab' := abel_bound (fun i => (ArithmeticFunction.vonMangoldt i : ℂ) * ψ (i : ZMod V) *
      χ (i : ZMod c)) (gW a' b' h) N M (fun y hy => hM y hy)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _))
    have hWN : |gW a' b' h N| ≤ 1 := by
      rw [abs_of_nonneg (hG.1 N).1]; exact (hG.1 N).2
    have := tv_W (gW := gW) a' b' h hh N
    calc _ ≤ _ := hab'
      _ ≤ M * (1 + 2) := by gcongr
      _ = 3 * M := by ring
  have hS0 : 0 ≤ ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2 := tsum_nonneg fun m => by positivity
  have htail : ‖∑' m : ℕ, f (m + (N + 1))‖ ≤ 27 * ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2 := by
    have hg : HasSum (fun m : ℕ => 27 * (1 / ((m : ℝ) + 1) ^ 2)) (27 * ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2) :=
      by have := (hS.mul_left 27).hasSum; rwa [tsum_mul_left] at this
    refine tsum_of_norm_bounded hg (fun m => ?_)
    refine (hfn _).trans ?_
    have := tail_bd (gW := gW) (wW := wW) X hX a' b' h ha hab hb hh hh1 (m + (N + 1)) (by omega)
    refine this.trans ?_
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have : ((m + (N + 1) : ℕ) : ℝ) ≥ (m : ℝ) + 1 := by
      push_cast; have : (0:ℝ) ≤ N := by positivity
      linarith
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hm.le this 2)
  linarith

set_option maxHeartbeats 4000000 in
/-- Large conductors via the twisted Davenport bound. -/
theorem ii_large {wW : ℝ → ℝ → ℝ → ℂ → ℂ} [hwW : Fact (∀ a b h s, wW a b h s = (((b : ℂ) ^ s - (a : ℂ) ^ s) / s) * Complex.exp (s ^ 2 * (h : ℂ) ^ 2 / 2))] (hV : ∃ K : ℝ, 0 < K ∧ ∀ x V k : ℕ, 2 ≤ x → 1 ≤ V → 1 ≤ k →
    ∑ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
      ((c : ℝ) / (c.totient : ℝ)) *
        ∑ χ' ∈ Finset.univ.filter (fun χ' : DirichletCharacter ℂ c => χ'.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ V,
            (Finset.range (x + 1)).sup' (by simp) (fun y =>
              ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) *
                ψ (n : ZMod V) * χ' (n : ZMod c)‖) ≤
      K * Real.log ((x : ℝ) * V * k) ^ 5 *
        (x + (x : ℝ) ^ (5 / 6 : ℝ) * Real.sqrt V * k + (x : ℝ) ^ (1 / 2 : ℝ) * V * (k : ℝ) ^ 2 +
          (x : ℝ) ^ (1 / 3 : ℝ) * (V : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ))) :
    ∃ K₆ : ℝ, 0 < K₆ ∧ ∀ (X V k : ℕ), 100 ≤ X → 1 ≤ V → 1 ≤ k →
      ∀ (a' b' h : ℝ), 2 ≤ a' → a' < b' → b' ≤ 3 * X → 0 < h →
        h ≤ 1 / (4 * Real.sqrt (Real.log X)) →
        ∑ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
          ((c : ℝ) / (c.totient : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive),
              ∑ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) (gW a' b' h)‖ ≤
          K₆ * Real.log ((X : ℝ) * V * k) ^ 5 *
            (X + (X : ℝ) ^ (5 / 6 : ℝ) * Real.sqrt V * k + (X : ℝ) ^ (1 / 2 : ℝ) * V * (k : ℝ) ^ 2 +
              (X : ℝ) ^ (1 / 3 : ℝ) * (V : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ)) := by
  obtain ⟨K, hK, hV'⟩ := hV
  set S : ℝ := ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2 with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun m => by positivity
  refine ⟨1536 * K + 27 * S, by positivity, ?_⟩
  intro X V k hX hV1 hk a' b' h ha hab hb hh hh1
  have hX0 : (100 : ℝ) ≤ X := by exact_mod_cast hX
  have hV0 : (1 : ℝ) ≤ V := by exact_mod_cast hV1
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set Lg : ℝ := Real.log ((X : ℝ) * V * k) with hLg
  have hXVk : (100 : ℝ) ≤ X * V * k := by
    have h1 := mul_le_mul hX0 hV0 (by norm_num) (by positivity)
    have h2 := mul_le_mul h1 hk0 (by norm_num) (by positivity)
    linarith
  have hL1 : 1 ≤ Lg := by
    rw [hLg, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hVx := hV' (16 * X) V k (by omega) hV1 hk
  have hcast : ((16 * X : ℕ) : ℝ) = 16 * (X : ℝ) := by push_cast; ring
  rw [hcast] at hVx
  -- pointwise bound
  have hpt : ∀ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
      ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive),
      ∀ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) (gW a' b' h)‖ ≤
        3 * (Finset.range (16 * X + 1)).sup' (by simp) (fun y =>
              ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) *
                ψ (n : ZMod V) * χ (n : ZMod c)‖) + 27 * S := by
    intro c hc χ hχ ψ
    refine char_bd (chS := chS) (gW := gW) (pchar := pchar) (wW := wW) X V c hX ψ χ a' b' h ha hab hb hh hh1 _ (fun y hy => ?_)
    exact Finset.le_sup' (fun y => ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) *
                ψ (n : ZMod V) * χ (n : ZMod c)‖) (Finset.mem_range.2 (by omega))
  -- counting
  have hcnt : ∀ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
      ((c : ℝ) / (c.totient : ℝ)) *
        ((((Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive)).card : ℕ) : ℝ) *
          (Fintype.card (DirichletCharacter ℂ V) : ℝ)) ≤ k * V := by
    intro c hc
    have hc2 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hc).1)
    haveI : NeZero c := ⟨by omega⟩
    haveI : NeZero V := ⟨by omega⟩
    have hφc : (0 : ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
    have h1 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive)).card ≤ c.totient := by
      calc _ ≤ (Finset.univ : Finset (DirichletCharacter ℂ c)).card := Finset.card_filter_le _ _
        _ = c.totient := by
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
          exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ c
    have h2 : Fintype.card (DirichletCharacter ℂ V) = V.totient := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ V
    have h3 : V.totient ≤ V := Nat.totient_le V
    have h1' : (((Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive)).card : ℕ) : ℝ) ≤
        c.totient := by exact_mod_cast h1
    rw [h2]
    have h3' : (V.totient : ℝ) ≤ V := by exact_mod_cast h3
    have hck : (c : ℝ) ≤ k := by exact_mod_cast hc2.2
    calc ((c : ℝ) / (c.totient : ℝ)) * (_ * (V.totient : ℝ))
        ≤ ((c : ℝ) / (c.totient : ℝ)) * ((c.totient : ℝ) * (V : ℝ)) := by
          gcongr
      _ = c * V := by field_simp
      _ ≤ k * V := by gcongr
  set T : ℝ := 27 * S with hT
  have hsum : ∑ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
          ((c : ℝ) / (c.totient : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive),
              ∑ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) (gW a' b' h)‖ ≤
      3 * (∑ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
      ((c : ℝ) / (c.totient : ℝ)) *
        ∑ χ' ∈ Finset.univ.filter (fun χ' : DirichletCharacter ℂ c => χ'.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ V,
            (Finset.range (16 * X + 1)).sup' (by simp) (fun y =>
              ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) *
                ψ (n : ZMod V) * χ' (n : ZMod c)‖)) + T * ((k : ℝ) * ((k : ℝ) * V)) := by
    have hT0 : 0 ≤ T := by positivity
    have step : ∀ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
        ((c : ℝ) / (c.totient : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive),
              ∑ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) (gW a' b' h)‖ ≤
        3 * (((c : ℝ) / (c.totient : ℝ)) *
        ∑ χ' ∈ Finset.univ.filter (fun χ' : DirichletCharacter ℂ c => χ'.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ V,
            (Finset.range (16 * X + 1)).sup' (by simp) (fun y =>
              ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) *
                ψ (n : ZMod V) * χ' (n : ZMod c)‖)) + T * ((k : ℝ) * V) := by
      intro c hc
      have hw : 0 ≤ (c : ℝ) / (c.totient : ℝ) := by positivity
      calc _ ≤ ((c : ℝ) / (c.totient : ℝ)) * ∑ χ ∈ Finset.univ.filter
              (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive), ∑ ψ : DirichletCharacter ℂ V,
              (3 * (Finset.range (16 * X + 1)).sup' (by simp) (fun y =>
              ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) *
                ψ (n : ZMod V) * χ (n : ZMod c)‖) + T) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ hχ => Finset.sum_le_sum fun ψ _ =>
              hpt c hc χ hχ ψ) hw
        _ = 3 * (((c : ℝ) / (c.totient : ℝ)) *
        ∑ χ' ∈ Finset.univ.filter (fun χ' : DirichletCharacter ℂ c => χ'.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ V,
            (Finset.range (16 * X + 1)).sup' (by simp) (fun y =>
              ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) *
                ψ (n : ZMod V) * χ' (n : ZMod c)‖)) + T * (((c : ℝ) / (c.totient : ℝ)) *
        ((((Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive)).card : ℕ) : ℝ) *
          (Fintype.card (DirichletCharacter ℂ V) : ℝ))) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.card_univ]
            ring
        _ ≤ _ := by
            have := hcnt c hc
            have : T * (((c : ℝ) / (c.totient : ℝ)) *
        ((((Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive)).card : ℕ) : ℝ) *
          (Fintype.card (DirichletCharacter ℂ V) : ℝ))) ≤ T * (k * V) :=
              mul_le_mul_of_nonneg_left this hT0
            linarith
    calc _ ≤ ∑ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
          (3 * (((c : ℝ) / (c.totient : ℝ)) *
        ∑ χ' ∈ Finset.univ.filter (fun χ' : DirichletCharacter ℂ c => χ'.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ V,
            (Finset.range (16 * X + 1)).sup' (by simp) (fun y =>
              ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) *
                ψ (n : ZMod V) * χ' (n : ZMod c)‖)) + T * ((k : ℝ) * V)) := Finset.sum_le_sum step
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        have hcard : (((Finset.Icc 2 k).filter (fun c => Nat.Coprime c V)).card : ℝ) ≤ k := by
          have : ((Finset.Icc 2 k).filter (fun c => Nat.Coprime c V)).card ≤ k :=
            (Finset.card_filter_le _ _).trans (by simp)
          exact_mod_cast this
        have h := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ T * ((k : ℝ) * V))
        linarith
  -- real-analytic bookkeeping
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hlogpos : 0 ≤ Real.log ((16 * (X : ℝ)) * V * k) := by
    apply Real.log_nonneg; nlinarith
  have hlog : Real.log ((16 * (X : ℝ)) * V * k) ≤ 2 * Lg := by
    have e : (16 * (X : ℝ)) * V * k = 16 * ((X : ℝ) * V * k) := by ring
    rw [e, Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 16 ≤ Lg := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlog5 : Real.log ((16 * (X : ℝ)) * V * k) ^ 5 ≤ 32 * Lg ^ 5 := by
    calc _ ≤ (2 * Lg) ^ 5 := pow_le_pow_left₀ hlogpos hlog 5
      _ = 32 * Lg ^ 5 := by ring
  have hr : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (16 * (X : ℝ)) ^ θ ≤ 16 * (X : ℝ) ^ θ := by
    intro θ h0 h1
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    have : (16 : ℝ) ^ θ ≤ 16 ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    rw [Real.rpow_one] at this
    gcongr
  have r56 := hr (5 / 6) (by norm_num) (by norm_num)
  have r12 := hr (1 / 2) (by norm_num) (by norm_num)
  have r13 := hr (1 / 3) (by norm_num) (by norm_num)
  have hVsq : 0 ≤ Real.sqrt V := Real.sqrt_nonneg _
  have hVp : 0 ≤ (V : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hkp : 0 ≤ (k : ℝ) ^ (5 / 2 : ℝ) := by positivity
  have t2 : (16 * (X : ℝ)) ^ (5 / 6 : ℝ) * Real.sqrt V * k ≤ 16 * ((X : ℝ) ^ (5 / 6 : ℝ) * Real.sqrt V * k) := by
    calc _ ≤ (16 * (X : ℝ) ^ (5 / 6 : ℝ)) * Real.sqrt V * k := by gcongr
      _ = _ := by ring
  have t3 : (16 * (X : ℝ)) ^ (1 / 2 : ℝ) * V * (k : ℝ) ^ 2 ≤ 16 * ((X : ℝ) ^ (1 / 2 : ℝ) * V * (k : ℝ) ^ 2) := by
    calc _ ≤ (16 * (X : ℝ) ^ (1 / 2 : ℝ)) * V * (k : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  have t4 : (16 * (X : ℝ)) ^ (1 / 3 : ℝ) * (V : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ) ≤
      16 * ((X : ℝ) ^ (1 / 3 : ℝ) * (V : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ)) := by
    calc _ ≤ (16 * (X : ℝ) ^ (1 / 3 : ℝ)) * (V : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ) := by gcongr
      _ = _ := by ring
  set E : ℝ := X + (X : ℝ) ^ (5 / 6 : ℝ) * Real.sqrt V * k + (X : ℝ) ^ (1 / 2 : ℝ) * V * (k : ℝ) ^ 2 +
              (X : ℝ) ^ (1 / 3 : ℝ) * (V : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ) with hE
  have hX12 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  have hp2 : 0 ≤ (X : ℝ) ^ (5 / 6 : ℝ) * Real.sqrt V * k := by positivity
  have hp4 : 0 ≤ (X : ℝ) ^ (1 / 3 : ℝ) * (V : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ) := by positivity
  have hkkV : (k : ℝ) * ((k : ℝ) * V) ≤ (X : ℝ) ^ (1 / 2 : ℝ) * V * (k : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (k : ℝ) ^ 2 * V := by positivity
    nlinarith
  have hE3 : (k : ℝ) * ((k : ℝ) * V) ≤ E := by
    have : (0 : ℝ) ≤ X := by linarith
    rw [hE]; linarith
  have hE0 : 0 ≤ E := (by positivity : (0:ℝ) ≤ k * (k * V)).trans hE3
  have hL5 : (1 : ℝ) ≤ Lg ^ 5 := one_le_pow₀ hL1
  have hKpos := hK
  have hE16 : 16 * (X : ℝ) + (16 * (X : ℝ)) ^ (5 / 6 : ℝ) * Real.sqrt V * k +
      (16 * (X : ℝ)) ^ (1 / 2 : ℝ) * V * (k : ℝ) ^ 2 +
      (16 * (X : ℝ)) ^ (1 / 3 : ℝ) * (V : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ) ≤ 16 * E := by
    rw [hE]; linarith
  have hfin : 3 * (K * Real.log ((16 * (X : ℝ)) * V * k) ^ 5 * (16 * E)) ≤ 1536 * K * Lg ^ 5 * E := by
    have h1 : Real.log ((16 * (X : ℝ)) * V * k) ^ 5 * (16 * E) ≤ 32 * Lg ^ 5 * (16 * E) :=
      mul_le_mul_of_nonneg_right hlog5 (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hK.le
    linarith
  have hAnn : 0 ≤ K * Real.log ((16 * (X : ℝ)) * V * k) ^ 5 := by positivity
  have hT1 : T * ((k : ℝ) * ((k : ℝ) * V)) ≤ 27 * S * Lg ^ 5 * E := by
    have h1 : (k : ℝ) * ((k : ℝ) * V) ≤ Lg ^ 5 * E := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ T)
    rw [hT] at h2 ⊢; linarith
  calc _ ≤ _ := hsum
    _ ≤ 3 * (K * Real.log ((16 * (X : ℝ)) * V * k) ^ 5 * (16 * E)) + T * ((k : ℝ) * ((k : ℝ) * V)) := by
        have := hVx.trans (mul_le_mul_of_nonneg_left hE16 hAnn)
        linarith
    _ ≤ (1536 * K + 27 * S) * Lg ^ 5 * E := by linarith

end
end Pl

end Ql

-- ===== part W7s =====
namespace Qs



open Classical

namespace Ps

section
variable {gW : ℝ → ℝ → ℝ → ℕ → ℝ} [hgW : Fact (∀ a b h n, gW a b h n = ∫ u in Real.log a..Real.log b,
    Real.exp (-(Real.log n - u) ^ 2 / (2 * h ^ 2)) / (h * Real.sqrt (2 * Real.pi)))]
variable {wW : ℝ → ℝ → ℝ → ℂ → ℂ} [hwW : Fact (∀ a b h s, wW a b h s = (((b : ℂ) ^ s - (a : ℂ) ^ s) / s) * Complex.exp (s ^ 2 * (h : ℂ) ^ 2 / 2))]
variable {thW : (ℕ → ℝ) → ℕ → ℕ → ℝ} [hth : Fact (∀ (W : ℕ → ℝ) (m b : ℕ), thW W m b =
  ∑' n : ℕ, if n % m = b % m then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0)]
variable {chS : ∀ {d : ℕ}, DirichletCharacter ℂ d → (ℕ → ℝ) → ℂ} [hch : Fact (∀ {d : ℕ} (χ : DirichletCharacter ℂ d) (W : ℕ → ℝ), chS χ W =
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (W n : ℂ))]
variable {pchar : ∀ (V c : ℕ), DirichletCharacter ℂ V → DirichletCharacter ℂ c → DirichletCharacter ℂ (V * c)}
  [hpc : Fact (∀ (V c : ℕ) (ψ : DirichletCharacter ℂ V) (χ : DirichletCharacter ℂ c), pchar V c ψ χ =
    ψ.changeLevel (Dvd.intro c rfl) * χ.changeLevel (Dvd.intro_left V rfl))]




lemma tail_gW {wW : ℝ → ℝ → ℝ → ℂ → ℂ} [hwW : Fact (∀ a b h s, wW a b h s = (((b : ℂ) ^ s - (a : ℂ) ^ s) / s) * Complex.exp (s ^ 2 * (h : ℂ) ^ 2 / 2))] (X : ℕ) (hX : 100 ≤ X) (a b h : ℝ) (ha : 2 ≤ a) (hab : a < b) (hb : b ≤ 4 * X)
    (hh : 0 < h) (hh1 : h ≤ 1) (hh2 : h ≤ 1 / (4 * Real.sqrt (Real.log (2 * X)))) (n : ℕ)
    (hn : ⌈b * Real.exp 6⌉₊ ≤ n) :
    (ArithmeticFunction.vonMangoldt n : ℝ) * gW a b h n ≤ 1 / (n : ℝ) ^ 2 := by
  obtain ⟨hg0, -, h3, -, -, -, -⟩ := W7a.W7a_gauss (gW := gW) (wW := wW) a b h ha hab hh hh1
  have hb0 : 0 < b := by linarith
  have hnb : b * Real.exp 6 ≤ n := (Nat.ceil_le).1 hn
  have he6 : 1 ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  have hbn : b ≤ n := by nlinarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 6 ≤ Real.log n - Real.log b := by
    have : Real.log (b * Real.exp 6) ≤ Real.log n := Real.log_le_log (by positivity) hnb
    rw [Real.log_mul hb0.ne' (Real.exp_pos 6).ne', Real.log_exp] at this
    linarith
  set L := Real.log n - Real.log b with hLdef
  have hX1 : (100 : ℝ) ≤ X := by exact_mod_cast hX
  set s := Real.log (2 * X) with hsdef
  have hs1 : 1 ≤ s := by
    rw [hsdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlb : Real.log b ≤ 2 * s := by
    have : Real.log b ≤ Real.log ((2 * X) ^ 2) := Real.log_le_log hb0 (by nlinarith)
    rw [Real.log_pow] at this
    simpa using this
  have hh2' : 8 * s ≤ 1 / (2 * h ^ 2) := by
    have ht : 0 < Real.sqrt s := Real.sqrt_pos.2 (by linarith)
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (by linarith)
    have h4 : h * (4 * Real.sqrt s) ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0:ℝ) < 4 * Real.sqrt s)).1 hh2
      linarith
    have h5 : 16 * s * h ^ 2 ≤ 1 := by
      have : (h * (4 * Real.sqrt s)) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ h * (4 * Real.sqrt s) := by positivity
        nlinarith
      have e : (h * (4 * Real.sqrt s)) ^ 2 = 16 * h ^ 2 * Real.sqrt s ^ 2 := by ring
      rw [e, hsq] at this
      linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hlog3 : 3 * Real.log n ≤ L ^ 2 / (2 * h ^ 2) := by
    have e : L ^ 2 / (2 * h ^ 2) = L ^ 2 * (1 / (2 * h ^ 2)) := by ring
    rw [e]
    have : L ^ 2 * (8 * s) ≤ L ^ 2 * (1 / (2 * h ^ 2)) :=
      mul_le_mul_of_nonneg_left hh2' (sq_nonneg _)
    have hln : Real.log n = L + Real.log b := by rw [hLdef]; ring
    rw [hln]
    have hL2 : 36 ≤ L ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sq_nonneg L), mul_nonneg (by linarith : (0:ℝ) ≤ s) (sub_nonneg.2 hL2)]
  have hexp : Real.exp (-L ^ 2 / (2 * h ^ 2)) ≤ ((n : ℝ) ^ 3)⁻¹ := by
    have e1 : Real.exp (3 * Real.log n) = (n : ℝ) ^ 3 := by
      rw [show (3 : ℝ) * Real.log n = ((3 : ℕ) : ℝ) * Real.log n by norm_num, Real.exp_nat_mul,
        Real.exp_log hn0]
    rw [← e1, ← Real.exp_neg]
    apply Real.exp_le_exp.2
    have e : -L ^ 2 / (2 * h ^ 2) = -(L ^ 2 / (2 * h ^ 2)) := by ring
    rw [e]; linarith
  have hg := h3 n hbn
  have hΛ : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ n :=
    (ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_self hn0.le)
  have hΛ0 : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
  calc (ArithmeticFunction.vonMangoldt n : ℝ) * gW a b h n
      ≤ n * ((n : ℝ) ^ 3)⁻¹ := mul_le_mul hΛ (hg.trans hexp) (hg0 n).1 hn0.le
    _ = 1 / (n : ℝ) ^ 2 := by field_simp

lemma zeta_shift_le : ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 ≤ 3 := by
  have h := hasSum_zeta_two
  have h2 := (hasSum_nat_add_iff' 1).2 h
  have h3 : ∑' k : ℕ, 1 / (((k + 1 : ℕ) : ℝ)) ^ 2 = Real.pi ^ 2 / 6 := by
    have := h2.tsum_eq
    simpa using this
  have h4 : Real.pi ^ 2 ≤ 16 := by
    have := Real.pi_le_four
    nlinarith [Real.pi_pos]
  simp only [Nat.cast_add, Nat.cast_one] at h3
  rw [h3]; linarith

lemma gcd_tsum_le (W : ℕ → ℝ) (hW0 : ∀ n, 0 ≤ W n) (hW1 : ∀ n, W n ≤ 1)
    (hs : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * W n))
    (M q : ℕ) (hM : 2 ≤ M) (hq : 1 ≤ q)
    (htail : ∀ n, M ≤ n → (ArithmeticFunction.vonMangoldt n : ℝ) * W n ≤ 1 / (n : ℝ) ^ 2) :
    ∑' n : ℕ, (if Nat.gcd n q ≠ 1 then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0) ≤
      q * ((Nat.log 2 M : ℝ) + 1) * Real.log M + 3 := by
  set f : ℕ → ℝ := fun n => if Nat.gcd n q ≠ 1 then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0
    with hfdef
  have hΛ0 : ∀ n, 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := fun n => ArithmeticFunction.vonMangoldt_nonneg
  have hf0 : ∀ n, 0 ≤ f n := fun n => by
    simp only [hfdef]; split_ifs
    · exact mul_nonneg (hΛ0 n) (hW0 n)
    · exact le_rfl
  have hfle : ∀ n, f n ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * W n := fun n => by
    simp only [hfdef]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (hΛ0 n) (hW0 n)
  have hfs : Summable f := Summable.of_nonneg_of_le hf0 hfle hs
  rw [← hfs.sum_add_tsum_nat_add M]
  have hz : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa using this
  have htl : ∑' k : ℕ, f (k + M) ≤ 3 := by
    refine le_trans (Summable.tsum_le_tsum (g := fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) ?_
      (hfs.comp_injective (add_left_injective M)) hz) zeta_shift_le
    intro k
    have hk : M ≤ k + M := by omega
    refine (hfle _).trans ((htail _ hk).trans ?_)
    have h1 : ((k : ℝ) + 1) ≤ ((k + M : ℕ) : ℝ) := by
      push_cast; have : (2 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h1 2)
  -- head
  set S : Finset ℕ := (Finset.range M).filter
    (fun n => (ArithmeticFunction.vonMangoldt n : ℝ) ≠ 0 ∧ Nat.gcd n q ≠ 1) with hSdef
  have hhead1 : ∑ n ∈ Finset.range M, f n = ∑ n ∈ S, f n := by
    symm
    apply Finset.sum_filter_of_ne
    intro n _ hn
    by_contra hc
    apply hn
    simp only [hfdef]
    by_cases h1 : (ArithmeticFunction.vonMangoldt n : ℝ) = 0
    · simp [h1]
    · have : Nat.gcd n q = 1 := by
        by_contra h2; exact hc ⟨h1, h2⟩
      simp [this]
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hterm : ∀ n ∈ S, f n ≤ Real.log M := by
    intro n hn
    rw [hSdef, Finset.mem_filter, Finset.mem_range] at hn
    have hn0 : n ≠ 0 := by
      rintro rfl; apply hn.2.1; simp
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have h1 : (n : ℝ) ≤ M := by exact_mod_cast hn.1.le
    calc f n ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * W n := hfle n
      _ ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (hW1 n) (hΛ0 n)
      _ ≤ Real.log n := by rw [mul_one]; exact ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log M := Real.log_le_log hnpos h1
  have hSsub : S ⊆ Finset.image (fun x : ℕ × ℕ => x.1 ^ x.2)
      (q.primeFactors ×ˢ Finset.range (Nat.log 2 M + 1)) := by
    intro n hn
    rw [hSdef, Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnM, hΛ, hg⟩ := hn
    have hpp : IsPrimePow n := by
      rw [← ArithmeticFunction.vonMangoldt_ne_zero_iff]
      exact_mod_cast hΛ
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
    have hpq : p ∣ q := by
      by_contra hc
      apply hg
      have : Nat.Coprime p q := (Nat.Prime.coprime_iff_not_dvd hp).2 hc
      exact (Nat.Coprime.pow_left k this)
    rw [Finset.mem_image]
    refine ⟨(p, k), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Nat.mem_primeFactors]
    refine ⟨⟨hp, hpq, by omega⟩, ?_⟩
    have h2 : 2 ^ k ≤ M := by
      calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        _ ≤ M := hnM.le
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2
    omega
  have hcard : (S.card : ℝ) ≤ q * ((Nat.log 2 M : ℝ) + 1) := by
    have h1 : S.card ≤ q.primeFactors.card * (Nat.log 2 M + 1) := by
      calc S.card ≤ (Finset.image (fun x : ℕ × ℕ => x.1 ^ x.2)
              (q.primeFactors ×ˢ Finset.range (Nat.log 2 M + 1))).card := Finset.card_le_card hSsub
        _ ≤ (q.primeFactors ×ˢ Finset.range (Nat.log 2 M + 1)).card := Finset.card_image_le
        _ = _ := by rw [Finset.card_product, Finset.card_range]
    have h2 : q.primeFactors.card ≤ q := by
      calc q.primeFactors.card ≤ (Finset.Icc 1 q).card := by
            apply Finset.card_le_card
            intro p hp
            rw [Nat.mem_primeFactors] at hp
            rw [Finset.mem_Icc]
            exact ⟨hp.1.one_lt.le, Nat.le_of_dvd hq hp.2.1⟩
        _ = q := by simp
    have h3 : S.card ≤ q * (Nat.log 2 M + 1) := h1.trans (Nat.mul_le_mul_right _ h2)
    exact_mod_cast h3
  have hhead : ∑ n ∈ Finset.range M, f n ≤ q * ((Nat.log 2 M : ℝ) + 1) * Real.log M := by
    rw [hhead1]
    calc ∑ n ∈ S, f n ≤ S.card • Real.log M := Finset.sum_le_card_nsmul _ _ _ hterm
      _ = S.card * Real.log M := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.log_nonneg (by
            have : (2 : ℝ) ≤ M := by exact_mod_cast hM
            linarith))
  linarith

lemma swap_sum {pchar : ∀ (V c : ℕ), DirichletCharacter ℂ V → DirichletCharacter ℂ c → DirichletCharacter ℂ (V * c)}
  [hpc : Fact (∀ (V c : ℕ) (ψ : DirichletCharacter ℂ V) (χ : DirichletCharacter ℂ c), pchar V c ψ χ =
    ψ.changeLevel (Dvd.intro c rfl) * χ.changeLevel (Dvd.intro_left V rfl))] (V N p₀ : ℕ) (G : ℕ → ℝ) (hG : ∀ c, 0 ≤ G c) :
    ∑ q ∈ (Finset.Icc 1 N).filter (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)),
        (1 / (q.totient : ℝ)) * ∑ c ∈ q.divisors.erase 1, G c ≤
      (∑ c ∈ (Finset.Icc 2 N).filter
          (fun c => Squarefree c ∧ Nat.Coprime c V ∧ (p₀.Prime → ¬ p₀ ∣ c)),
        G c / (c.totient : ℝ)) *
      ∑ m ∈ (Finset.Icc 1 N).filter Squarefree, 1 / (m.totient : ℝ) := by
  set Qs := (Finset.Icc 1 N).filter (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q))
    with hQs
  set Cs := (Finset.Icc 2 N).filter
    (fun c => Squarefree c ∧ Nat.Coprime c V ∧ (p₀.Prime → ¬ p₀ ∣ c)) with hCs
  set Ms := (Finset.Icc 1 N).filter Squarefree with hMs
  have step1 : ∑ q ∈ Qs, (1 / (q.totient : ℝ)) * ∑ c ∈ q.divisors.erase 1, G c =
      ∑ c ∈ Cs, ∑ q ∈ Qs.filter (fun q => c ∣ q), (1 / (q.totient : ℝ)) * G c := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_comm'
    intro q c
    simp only [hQs, hCs, Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨hq1, hqN⟩, hsq, hco, hp⟩, hc1, hcq, hq0⟩
      have hcpos : 0 < c := Nat.pos_of_dvd_of_pos hcq (by omega)
      have hcle : c ≤ q := Nat.le_of_dvd (by omega) hcq
      exact ⟨⟨⟨⟨hq1, hqN⟩, hsq, hco, hp⟩, hcq⟩, ⟨by omega, by omega⟩, hsq.squarefree_of_dvd hcq,
        Nat.Coprime.coprime_dvd_left hcq hco, fun h hd => hp h (hd.trans hcq)⟩
    · rintro ⟨⟨⟨⟨hq1, hqN⟩, hsq, hco, hp⟩, hcq⟩, ⟨hc2, hcN⟩, hsc, hcc, hpc⟩
      exact ⟨⟨⟨hq1, hqN⟩, hsq, hco, hp⟩, by omega, hcq, by omega⟩
  rw [step1, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro c hc
  have hc' := hc
  rw [hCs, Finset.mem_filter, Finset.mem_Icc] at hc'
  obtain ⟨⟨hc2, hcN⟩, hsc, hcc, hpc⟩ := hc'
  have hcpos : (0 : ℝ) < (c.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hT : ∀ q ∈ Qs.filter (fun q => c ∣ q), (1 / (q.totient : ℝ)) * G c =
      (G c / (c.totient : ℝ)) * (1 / ((q / c).totient : ℝ)) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hq, hcq⟩ := hq
    obtain ⟨m, rfl⟩ := hcq
    have hsq : Squarefree (c * m) := by
      rw [hQs, Finset.mem_filter] at hq; exact hq.2.1
    have hcop : Nat.Coprime c m := Nat.coprime_of_squarefree_mul hsq
    rw [Nat.totient_mul hcop, Nat.mul_div_cancel_left _ (by omega : 0 < c)]
    have hmpos : 0 < m := by
      have := hq
      rw [hQs, Finset.mem_filter, Finset.mem_Icc] at this
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at this
      · exact h
    have hm : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 hmpos
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hT, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (hG c) hcpos.le)
  have hinj : Set.InjOn (fun q => q / c) (↑(Qs.filter (fun q => c ∣ q)) : Set ℕ) := by
    intro q1 h1 q2 h2 h12
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at h1 h2
    exact (Nat.div_left_inj h1.2 h2.2).1 h12
  rw [← Finset.sum_image (f := fun m => 1 / (m.totient : ℝ)) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨q, hq, rfl⟩ := hm
    rw [Finset.mem_filter] at hq
    obtain ⟨hq, hcq⟩ := hq
    rw [hQs, Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨hq1, hqN⟩, hsq, -, -⟩ := hq
    have hdv : q / c ∣ q := Nat.div_dvd_of_dvd hcq
    rw [hMs, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, (Nat.div_le_self _ _).trans hqN⟩, hsq.squarefree_of_dvd hdv⟩
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hcq) (by omega)
  · intro m _ _
    positivity

lemma dyadic (Y : ℕ → ℝ) (hY : ∀ c, 0 ≤ Y c) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (N J : ℕ) (hJ : N ≤ 2 ^ J)
    (s : Finset ℕ) (hs : ∀ c ∈ s, C₀ < c ∧ c ≤ N ∧ 2 ≤ c) :
    ∑ c ∈ s, Y c / c ≤ 2 * ∑ j ∈ Finset.Ico (Nat.log 2 ⌊C₀⌋₊ + 1) (J + 1),
      (1 / (2 : ℝ) ^ j) * ∑ c ∈ s.filter (fun c => c ≤ 2 ^ j), Y c := by
  set T : ℕ → Finset ℕ := fun c => (Finset.Ico (Nat.log 2 ⌊C₀⌋₊ + 1) (J + 1)).filter
    (fun j => c ≤ 2 ^ j) with hT
  have step : ∀ c ∈ s, Y c / c ≤ 2 * ∑ j ∈ T c, (1 / (2 : ℝ) ^ j) * Y c := by
    intro c hc
    obtain ⟨hCc, hcN, hc2⟩ := hs c hc
    have hc1 : c - 1 ≠ 0 := by omega
    set j₀ := Nat.log 2 (c - 1) + 1 with hj₀
    have h1 : 2 ^ Nat.log 2 (c - 1) ≤ c - 1 := Nat.pow_log_le_self 2 hc1
    have h2 : c - 1 < 2 ^ j₀ := Nat.lt_pow_succ_log_self (by norm_num) _
    have h3 : j₀ ∈ T c := by
      rw [hT]
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨?_, ?_⟩, by omega⟩
      · have : ⌊C₀⌋₊ < c := (Nat.floor_lt hC₀).2 hCc
        have := Nat.log_mono_right (b := 2) (show ⌊C₀⌋₊ ≤ c - 1 by omega)
        omega
      · have : Nat.log 2 (c - 1) < J :=
          Nat.log_lt_of_lt_pow hc1 (by omega)
        omega
    have h4 : (2 : ℝ) ^ j₀ ≤ 2 * c := by
      have : 2 ^ j₀ = 2 * 2 ^ Nat.log 2 (c - 1) := by rw [hj₀, pow_succ]; ring
      have h5 : 2 ^ j₀ ≤ 2 * c := by omega
      exact_mod_cast h5
    have hcpos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
    have h7 : 1 / (c : ℝ) ≤ 2 * (1 / (2 : ℝ) ^ j₀) := by
      have h2pos : (0 : ℝ) < 2 ^ j₀ := by positivity
      rw [← mul_one_div, mul_one_div, mul_one_div, div_le_div_iff₀ hcpos h2pos]
      linarith
    have h6 : Y c / c ≤ 2 * ((1 / (2 : ℝ) ^ j₀) * Y c) := by
      calc Y c / c = (1 / (c : ℝ)) * Y c := by ring
        _ ≤ (2 * (1 / (2 : ℝ) ^ j₀)) * Y c := mul_le_mul_of_nonneg_right h7 (hY c)
        _ = _ := by ring
    refine h6.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact Finset.single_le_sum (f := fun j => (1 / (2 : ℝ) ^ j) * Y c)
      (fun j _ => mul_nonneg (by positivity) (hY c)) h3
  calc ∑ c ∈ s, Y c / c ≤ ∑ c ∈ s, 2 * ∑ j ∈ T c, (1 / (2 : ℝ) ^ j) * Y c :=
        Finset.sum_le_sum step
    _ = 2 * ∑ c ∈ s, ∑ j ∈ T c, (1 / (2 : ℝ) ^ j) * Y c := by rw [Finset.mul_sum]
    _ = 2 * ∑ j ∈ Finset.Ico (Nat.log 2 ⌊C₀⌋₊ + 1) (J + 1),
          ∑ c ∈ s.filter (fun c => c ≤ 2 ^ j), (1 / (2 : ℝ) ^ j) * Y c := by
        congr 1
        apply Finset.sum_comm'
        intro c j
        simp only [hT, Finset.mem_filter]
        tauto
    _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]

lemma evt_log_pow (s ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop, Real.log (X : ℝ) ^ s ≤ (X : ℝ) ^ ε := by
  have h1 := (isLittleO_log_rpow_rpow_atTop s hε).bound (by norm_num : (0 : ℝ) < 1)
  have h2 : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [h2.eventually h1, h2.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn hn1
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hn0 : (0 : ℝ) ≤ n := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl s), one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hn0 ε)] at hn
  exact hn

lemma err_bound (x : ℝ) (hx : 2000 ≤ x) (hL4 : Real.log x ^ 4 ≤ x ^ (1 / 50 : ℝ))
    (Vc b' T h : ℝ) (hVc1 : 1 ≤ Vc) (hVc : Vc ≤ x) (hT1 : 2 ≤ T) (hTx : T ≤ x)
    (hb1 : 1 ≤ b') (hb' : b' ≤ 4 * x) (hh : x ^ (-(1 / 20 : ℝ)) ≤ h)
    (hTh : 16 * Real.log x ≤ (T * h) ^ 2) :
    b' ^ (3 / 5 : ℝ) * Real.log (Vc * b' * T) ^ 4 / h +
      b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h ≤ 1025 * x ^ (7 / 10 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    linarith
  have hxp : 0 < x ^ (-(1 / 20 : ℝ)) := Real.rpow_pos_of_pos hx0 _
  have hh0 : 0 < h := lt_of_lt_of_le hxp hh
  have hinv : 1 / h ≤ x ^ (1 / 20 : ℝ) := by
    rw [div_le_iff₀ hh0]
    have e : x ^ (1 / 20 : ℝ) * x ^ (-(1 / 20 : ℝ)) = 1 := by
      rw [← Real.rpow_add hx0]; simp
    calc (1 : ℝ) = x ^ (1 / 20 : ℝ) * x ^ (-(1 / 20 : ℝ)) := e.symm
      _ ≤ x ^ (1 / 20 : ℝ) * h :=
        mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hx0.le _)
  have hlog : Real.log (Vc * b' * T) ≤ 4 * Real.log x := by
    have h1 : Vc * b' * T ≤ x ^ 4 := by
      have : Vc * b' * T ≤ x * (4 * x) * x := by
        have h2 : Vc * b' ≤ x * (4 * x) := mul_le_mul hVc hb' (by linarith) hx0.le
        exact mul_le_mul h2 hTx (by linarith) (by positivity)
      have h3 : x * (4 * x) * x ≤ x ^ 4 := by
        have : x * (4 * x) * x = 4 * x ^ 3 := by ring
        rw [this]
        have h4 : x ^ 4 = x * x ^ 3 := by ring
        rw [h4]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h0 : 0 < Vc * b' * T := by positivity
    calc Real.log (Vc * b' * T) ≤ Real.log (x ^ 4) := Real.log_le_log h0 h1
      _ = 4 * Real.log x := by rw [Real.log_pow]; norm_num
  have hlog0 : 0 ≤ Real.log (Vc * b' * T) := by
    apply Real.log_nonneg
    have : 1 ≤ Vc * b' := by nlinarith
    nlinarith
  have hlog4 : Real.log (Vc * b' * T) ^ 4 ≤ 256 * x ^ (1 / 50 : ℝ) := by
    calc Real.log (Vc * b' * T) ^ 4 ≤ (4 * Real.log x) ^ 4 := pow_le_pow_left₀ hlog0 hlog 4
      _ = 256 * Real.log x ^ 4 := by ring
      _ ≤ 256 * x ^ (1 / 50 : ℝ) := by linarith
  have hb34 : b' ^ (3 / 5 : ℝ) ≤ 4 * x ^ (3 / 5 : ℝ) := by
    have h1 : b' ^ (3 / 5 : ℝ) ≤ (4 * x) ^ (3 / 5 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hb' (by norm_num)
    rw [Real.mul_rpow (by norm_num) hx0.le] at h1
    have h2 : (4 : ℝ) ^ (3 / 5 : ℝ) ≤ 4 ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h2
    calc b' ^ (3 / 5 : ℝ) ≤ 4 ^ (3 / 5 : ℝ) * x ^ (3 / 5 : ℝ) := h1
      _ ≤ 4 * x ^ (3 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _)
  have hx1 : (1 : ℝ) ≤ x ^ (7 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have t1 : b' ^ (3 / 5 : ℝ) * Real.log (Vc * b' * T) ^ 4 / h ≤ 1024 * x ^ (7 / 10 : ℝ) := by
    have e : b' ^ (3 / 5 : ℝ) * Real.log (Vc * b' * T) ^ 4 / h =
        b' ^ (3 / 5 : ℝ) * Real.log (Vc * b' * T) ^ 4 * (1 / h) := by ring
    rw [e]
    have hA : 0 ≤ b' ^ (3 / 5 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hB : 0 ≤ Real.log (Vc * b' * T) ^ 4 := by positivity
    calc b' ^ (3 / 5 : ℝ) * Real.log (Vc * b' * T) ^ 4 * (1 / h)
        ≤ (4 * x ^ (3 / 5 : ℝ)) * (256 * x ^ (1 / 50 : ℝ)) * x ^ (1 / 20 : ℝ) := by
          apply mul_le_mul (mul_le_mul hb34 hlog4 hB (by positivity)) hinv (by positivity)
          positivity
      _ = 1024 * x ^ (3 / 5 + 1 / 50 + 1 / 20 : ℝ) := by
          rw [Real.rpow_add hx0, Real.rpow_add hx0]; ring
      _ ≤ 1024 * x ^ (7 / 10 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have t2 : b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h ≤ 1 := by
    have e8 : Real.exp (-(T * h) ^ 2 / 2) ≤ (x ^ 8)⁻¹ := by
      have e1 : Real.exp (8 * Real.log x) = x ^ 8 := by
        rw [show (8 : ℝ) * Real.log x = ((8 : ℕ) : ℝ) * Real.log x by norm_num, Real.exp_nat_mul,
          Real.exp_log hx0]
      rw [← e1, ← Real.exp_neg]
      apply Real.exp_le_exp.2
      linarith
    have hb2 : b' ^ 2 ≤ 16 * x ^ 2 := by nlinarith
    have hxh : x ^ (1 / 20 : ℝ) ≤ x := by
      calc x ^ (1 / 20 : ℝ) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = x := Real.rpow_one x
    have : b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h ≤ 16 * x ^ 2 * (x ^ 8)⁻¹ * x := by
      have e : b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h =
          b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) * (1 / h) := by ring
      rw [e]
      have hE0 := Real.exp_pos (-(T * h) ^ 2 / 2)
      calc b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) * (1 / h)
          ≤ (16 * x ^ 2) * (x ^ 8)⁻¹ * x := by
            apply mul_le_mul (mul_le_mul hb2 e8 hE0.le (by positivity)) (hinv.trans hxh)
              (by positivity) (by positivity)
        _ = _ := by ring
    refine this.trans ?_
    have e : 16 * x ^ 2 * (x ^ 8)⁻¹ * x = 16 / x ^ 5 := by field_simp
    rw [e, div_le_one (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ x) 5,
      one_le_pow₀ (by linarith : (1 : ℝ) ≤ x) (n := 4), mul_le_mul_of_nonneg_right
        (one_le_pow₀ (by linarith : (1 : ℝ) ≤ x) (n := 4)) (by linarith : (0 : ℝ) ≤ x)]
  linarith

lemma card_chars' (V : ℕ) [NeZero V] : Fintype.card (DirichletCharacter ℂ V) = V.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ V

lemma small_c (hS : (∃ C : ℝ, 0 < C ∧ ∀ (X p₀ : ℕ) (B E K ε₀ : ℝ), (∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) → Squarefree d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
    ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Real.log X ^ E) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
        Real.log X ^ (-K)) → 3 ≤ X →
      ∀ (V c : ℕ), 1 ≤ V → 2 ≤ c → Squarefree (V * c) →
        ((V * c : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) →
        (∀ p : ℕ, p.Prime → p ∣ V * c → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ V * c) →
        ∀ χ : DirichletCharacter ℂ c, χ.IsPrimitive →
        ∀ (a' b' h T : ℝ), (X : ℝ) ≤ a' → a' < b' → b' ≤ 4 * X → 0 < h → h ≤ 1 → 2 ≤ T →
          T + 1 ≤ Real.log X ^ E →
          ∑ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) (gW a' b' h)‖ ≤
            3 * (b' - a') * Real.log X ^ (-K) +
              V * C * (b' ^ (3 / 5 : ℝ) * Real.log (V * c * b' * T) ^ 4 / h +
                b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h))) : ∃ C : ℝ, 0 < C ∧
    ∀ (X p₀ : ℕ) (B E K ε₀ : ℝ), (∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) → Squarefree d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
    ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Real.log X ^ E) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
        Real.log X ^ (-K)) → 2000 ≤ X → 2 ≤ B → 0 < ε₀ → ε₀ ≤ 1 / 100 →
      Real.log (X : ℝ) ^ B ≤ (X : ℝ) ^ ε₀ → Real.log (X : ℝ) ^ E ≤ (X : ℝ) →
      Real.log (X : ℝ) ^ 4 ≤ (X : ℝ) ^ (1 / 50 : ℝ) →
      ∀ (V c : ℕ), 1 ≤ V → 2 ≤ c → Squarefree (V * c) → (V : ℝ) ≤ (X : ℝ) ^ (2 * ε₀) →
        (c : ℝ) ≤ Real.log (X : ℝ) ^ B →
        (∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log (X : ℝ) ^ 2) →
        (p₀.Prime → ¬ p₀ ∣ V * c) →
        ∀ (a' b' h T : ℝ), (X : ℝ) ≤ a' → a' < b' → b' ≤ 4 * X → (X : ℝ) ^ (-(1 / 20 : ℝ)) ≤ h →
          h ≤ 1 → 2 ≤ T → 16 * Real.log X ≤ (T * h) ^ 2 → T + 1 ≤ Real.log (X : ℝ) ^ E →
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive),
              ∑ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) (gW a' b' h)‖) / (c.totient : ℝ) ≤
            3 * (b' - a') * Real.log (X : ℝ) ^ (-K) +
              V * (C * (1025 * (X : ℝ) ^ (7 / 10 : ℝ))) := by
  obtain ⟨C, hC0, hSm⟩ := hS
  refine ⟨C, hC0, ?_⟩
  intro X p₀ B E K ε₀ hZ hX hB hε0 hε1 hLB hLE hL4 V c hV1 hc2 hsq hVle hcL hVp hp₀ a' b' h T
    ha' hab hb' hh hh1 hT2 hTh hTE
  have hx : (2000 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by linarith
  have hL1 : 1 ≤ Real.log (X : ℝ) := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    linarith
  have hh0 : 0 < h := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hh
  have hcε : (c : ℝ) ≤ (X : ℝ) ^ ε₀ := hcL.trans hLB
  have hVc3 : (((V * c : ℕ)) : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) := by
    push_cast
    calc (V : ℝ) * c ≤ (X : ℝ) ^ (2 * ε₀) * (X : ℝ) ^ ε₀ :=
          mul_le_mul hVle hcε (by positivity) (Real.rpow_nonneg hx0.le _)
      _ = (X : ℝ) ^ (3 * ε₀) := by rw [← Real.rpow_add hx0]; ring_nf
  have hprimes : ∀ p : ℕ, p.Prime → p ∣ V * c → (p : ℝ) ≤ Real.log (X : ℝ) ^ B := by
    intro p hp hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h1 | h1
    · calc (p : ℝ) ≤ Real.log (X : ℝ) ^ 2 := hVp p hp h1
        _ = Real.log (X : ℝ) ^ (2 : ℝ) := (Real.rpow_two _).symm
        _ ≤ Real.log (X : ℝ) ^ B := Real.rpow_le_rpow_of_exponent_le hL1 hB
    · exact (by exact_mod_cast Nat.le_of_dvd (by omega) h1 : (p : ℝ) ≤ c).trans hcL
  haveI : NeZero c := ⟨by omega⟩
  have hX3 : 3 ≤ X := by omega
  have hVc1 : (1 : ℝ) ≤ (V : ℝ) * c := by
    have : (1 : ℝ) ≤ V := by exact_mod_cast hV1
    have : (2 : ℝ) ≤ c := by exact_mod_cast hc2
    nlinarith
  have hVcx : (V : ℝ) * c ≤ (X : ℝ) := by
    push_cast at hVc3
    refine hVc3.trans ?_
    calc (X : ℝ) ^ (3 * ε₀) ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = X := Real.rpow_one _
  have hTx : T ≤ (X : ℝ) := by linarith
  have hb1 : 1 ≤ b' := by linarith
  have herr := err_bound (X : ℝ) hx hL4 ((V : ℝ) * c) b' T h hVc1 hVcx hT2 hTx hb1 hb' hh hTh
  have hM : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive),
      ∑ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) (gW a' b' h)‖ ≤
        3 * (b' - a') * Real.log (X : ℝ) ^ (-K) + V * (C * (1025 * (X : ℝ) ^ (7 / 10 : ℝ))) := by
    intro χ hχ
    rw [Finset.mem_filter] at hχ
    have := hSm X p₀ B E K ε₀ hZ hX3 V c hV1 hc2 hsq hVc3 hprimes hp₀ χ hχ.2 a' b' h T ha' hab hb'
      hh0 hh1 hT2 hTE
    refine this.trans ?_
    have hVn : (0 : ℝ) ≤ V := by positivity
    have : (V : ℝ) * C * (b' ^ (3 / 5 : ℝ) * Real.log ((V : ℝ) * c * b' * T) ^ 4 / h +
        b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h) ≤ V * (C * (1025 * (X : ℝ) ^ (7 / 10 : ℝ))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herr hC0.le) hVn
    linarith
  have hcard : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive)).card : ℝ) ≤
      (c.totient : ℝ) := by
    have h1 := Finset.card_filter_le (Finset.univ : Finset (DirichletCharacter ℂ c))
      (fun χ => χ.IsPrimitive)
    rw [Finset.card_univ, card_chars'] at h1
    exact_mod_cast h1
  have hcpos : (0 : ℝ) < (c.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (by omega)
  rw [div_le_iff₀ hcpos]
  set M := 3 * (b' - a') * Real.log (X : ℝ) ^ (-K) + V * (C * (1025 * (X : ℝ) ^ (7 / 10 : ℝ)))
    with hMdef
  have hMnn : 0 ≤ M := by
    have h1 : 0 ≤ Real.log (X : ℝ) ^ (-K) := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ (X : ℝ) ^ (7 / 10 : ℝ) := Real.rpow_nonneg hx0.le _
    have : (0 : ℝ) ≤ V := by positivity
    rw [hMdef]
    have : 0 ≤ 3 * (b' - a') * Real.log (X : ℝ) ^ (-K) :=
      mul_nonneg (by linarith) h1
    positivity
  calc _ ≤ ((Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive)).card : ℝ) * M := by
        calc _ ≤ ((Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive)).card) • M :=
              Finset.sum_le_card_nsmul _ _ _ hM
          _ = _ := by simp
    _ ≤ M * (c.totient : ℝ) := by nlinarith

lemma two_mul_rpow_le (y s : ℝ) (hy : 0 ≤ y) (hs1 : s ≤ 1) : (2 * y) ^ s ≤ 2 * y ^ s := by
  rw [Real.mul_rpow (by norm_num) hy]
  have : (2 : ℝ) ^ s ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
  rw [Real.rpow_one] at this
  exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hy s)

lemma Ubound (y V k : ℝ) (hy : 1 ≤ y) (hV1 : 1 ≤ V) (hV : V ≤ y ^ (1 / 50 : ℝ)) (hk1 : 1 ≤ k)
    (hk : k ≤ 2 * y ^ (1 / 4 : ℝ)) :
    (1 / k) * ((2 * y) + (2 * y) ^ (5 / 6 : ℝ) * Real.sqrt V * k +
      (2 * y) ^ (1 / 2 : ℝ) * V * k ^ 2 + (2 * y) ^ (1 / 3 : ℝ) * V ^ (3 / 2 : ℝ) * k ^ (5 / 2 : ℝ)) ≤
      2 * y / k + 14 * y ^ (22 / 25 : ℝ) := by
  have hy0 : 0 < y := by linarith
  have hk0 : 0 < k := by linarith
  have hsV : Real.sqrt V ≤ V := by
    have h1 : 1 ≤ Real.sqrt V := by
      rw [Real.one_le_sqrt]; exact hV1
    have h2 := Real.mul_self_sqrt (by linarith : 0 ≤ V)
    nlinarith
  have hV32 : V ^ (3 / 2 : ℝ) ≤ V ^ 2 := by
    calc V ^ (3 / 2 : ℝ) ≤ V ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
      _ = V ^ 2 := Real.rpow_two V
  have hk32 : k ^ (3 / 2 : ℝ) ≤ k ^ 2 := by
    calc k ^ (3 / 2 : ℝ) ≤ k ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
      _ = k ^ 2 := Real.rpow_two k
  have hk52 : k ^ (5 / 2 : ℝ) = k * k ^ (3 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hk0, Real.rpow_one]
  have e1 := two_mul_rpow_le y (5 / 6) hy0.le (by norm_num)
  have e2 := two_mul_rpow_le y (1 / 2) hy0.le (by norm_num)
  have e3 := two_mul_rpow_le y (1 / 3) hy0.le (by norm_num)
  have hV2 : V ^ 2 ≤ y ^ (1 / 25 : ℝ) := by
    calc V ^ 2 ≤ (y ^ (1 / 50 : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) hV 2
      _ = y ^ (1 / 25 : ℝ) := by
          rw [sq, ← Real.rpow_add hy0]; norm_num
  have hk2 : k ^ 2 ≤ 4 * y ^ (1 / 2 : ℝ) := by
    calc k ^ 2 ≤ (2 * y ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) hk 2
      _ = 4 * y ^ (1 / 2 : ℝ) := by
          rw [mul_pow, sq (y ^ (1 / 4 : ℝ)), ← Real.rpow_add hy0]; norm_num
  have hpos1 : 0 ≤ y ^ (5 / 6 : ℝ) := Real.rpow_nonneg hy0.le _
  have hpos2 : 0 ≤ y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
  have hpos3 : 0 ≤ y ^ (1 / 3 : ℝ) := Real.rpow_nonneg hy0.le _
  have hpV : 0 ≤ y ^ (1 / 50 : ℝ) := Real.rpow_nonneg hy0.le _
  have hpk : 0 ≤ y ^ (1 / 4 : ℝ) := Real.rpow_nonneg hy0.le _
  have hp25 : 0 ≤ y ^ (1 / 25 : ℝ) := Real.rpow_nonneg hy0.le _
  have hV0 : 0 ≤ V := by linarith
  have hsV0 : 0 ≤ Real.sqrt V := Real.sqrt_nonneg _
  have b2 : (2 * y) ^ (5 / 6 : ℝ) * Real.sqrt V ≤ 2 * y ^ (22 / 25 : ℝ) := by
    calc (2 * y) ^ (5 / 6 : ℝ) * Real.sqrt V ≤ (2 * y ^ (5 / 6 : ℝ)) * y ^ (1 / 50 : ℝ) := by
          gcongr
          exact hsV.trans hV
      _ = 2 * y ^ (5 / 6 + 1 / 50 : ℝ) := by rw [Real.rpow_add hy0]; ring
      _ ≤ 2 * y ^ (22 / 25 : ℝ) := by
          gcongr
          norm_num
  have b3 : (2 * y) ^ (1 / 2 : ℝ) * V * k ≤ 4 * y ^ (22 / 25 : ℝ) := by
    calc (2 * y) ^ (1 / 2 : ℝ) * V * k ≤ (2 * y ^ (1 / 2 : ℝ)) * y ^ (1 / 50 : ℝ) *
          (2 * y ^ (1 / 4 : ℝ)) := by gcongr
      _ = 4 * y ^ (1 / 2 + 1 / 50 + 1 / 4 : ℝ) := by
          rw [Real.rpow_add hy0, Real.rpow_add hy0]; ring
      _ ≤ 4 * y ^ (22 / 25 : ℝ) := by
          gcongr
          norm_num
  have b4 : (2 * y) ^ (1 / 3 : ℝ) * V ^ (3 / 2 : ℝ) * k ^ (3 / 2 : ℝ) ≤ 8 * y ^ (22 / 25 : ℝ) := by
    calc (2 * y) ^ (1 / 3 : ℝ) * V ^ (3 / 2 : ℝ) * k ^ (3 / 2 : ℝ)
        ≤ (2 * y ^ (1 / 3 : ℝ)) * y ^ (1 / 25 : ℝ) * (4 * y ^ (1 / 2 : ℝ)) := by
          gcongr
          · exact hV32.trans hV2
          · exact hk32.trans hk2
      _ = 8 * y ^ (1 / 3 + 1 / 25 + 1 / 2 : ℝ) := by
          rw [Real.rpow_add hy0, Real.rpow_add hy0]; ring
      _ ≤ 8 * y ^ (22 / 25 : ℝ) := by
          gcongr
          norm_num
  have expand : (1 / k) * ((2 * y) + (2 * y) ^ (5 / 6 : ℝ) * Real.sqrt V * k +
      (2 * y) ^ (1 / 2 : ℝ) * V * k ^ 2 + (2 * y) ^ (1 / 3 : ℝ) * V ^ (3 / 2 : ℝ) * k ^ (5 / 2 : ℝ)) =
      2 * y / k + (2 * y) ^ (5 / 6 : ℝ) * Real.sqrt V + (2 * y) ^ (1 / 2 : ℝ) * V * k +
        (2 * y) ^ (1 / 3 : ℝ) * V ^ (3 / 2 : ℝ) * k ^ (3 / 2 : ℝ) := by
    rw [hk52]; field_simp
  rw [expand]
  linarith

lemma geo_Ico (m n : ℕ) : ∑ j ∈ Finset.Ico m n, (1 / (2 : ℝ) ^ j) ≤ 2 / 2 ^ m := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h1 : ∀ k : ℕ, 1 / (2 : ℝ) ^ (m + k) = (1 / 2 ^ m) * (1 / 2) ^ k := by
    intro k
    rw [pow_add, one_div_pow]; field_simp
  simp_rw [h1]
  rw [← Finset.mul_sum]
  have := sum_geometric_two_le (n - m)
  calc (1 / (2 : ℝ) ^ m) * ∑ k ∈ Finset.range (n - m), (1 / 2 : ℝ) ^ k ≤ (1 / 2 ^ m) * 2 :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 2 / 2 ^ m := by ring

lemma J_facts (y : ℝ) (hy : 2000 ≤ y) :
    1 ≤ ⌊y ^ (1 / 4 : ℝ)⌋₊ ∧ (⌊y ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ y ^ (1 / 4 : ℝ) ∧
    ⌊y ^ (1 / 4 : ℝ)⌋₊ ≤ 2 ^ (Nat.log 2 ⌊y ^ (1 / 4 : ℝ)⌋₊ + 1) ∧
    ((2 : ℝ) ^ (Nat.log 2 ⌊y ^ (1 / 4 : ℝ)⌋₊ + 1) ≤ 2 * y ^ (1 / 4 : ℝ)) ∧
    ((Nat.log 2 ⌊y ^ (1 / 4 : ℝ)⌋₊ + 1 : ℕ) : ℝ) + 1 ≤ 4 * Real.log y := by
  have hy0 : 0 < y := by linarith
  have hP1 : (1 : ℝ) ≤ y ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hN1 : 1 ≤ ⌊y ^ (1 / 4 : ℝ)⌋₊ := Nat.le_floor (by simpa using hP1)
  have hNP : (⌊y ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ y ^ (1 / 4 : ℝ) := Nat.floor_le (by linarith)
  set N := ⌊y ^ (1 / 4 : ℝ)⌋₊ with hN
  have hlog := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  have hL1 : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨hN1, hNP, hlt.le, ?_, ?_⟩
  · have : (2 : ℝ) ^ (Nat.log 2 N) ≤ N := by exact_mod_cast hlog
    rw [pow_succ]
    nlinarith
  · have h1 : (2 : ℝ) ^ (Nat.log 2 N) ≤ y := by
      have : (2 : ℝ) ^ (Nat.log 2 N) ≤ N := by exact_mod_cast hlog
      have hPy : y ^ (1 / 4 : ℝ) ≤ y := by
        calc y ^ (1 / 4 : ℝ) ≤ y ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = y := Real.rpow_one y
      linarith
    have h2 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log y := by
      have := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at this
    have h3 := Real.log_two_gt_d9
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]

lemma large_part (hL : (∃ K₆ : ℝ, 0 < K₆ ∧ ∀ (X V k : ℕ), 100 ≤ X → 1 ≤ V → 1 ≤ k →
      ∀ (a' b' h : ℝ), 2 ≤ a' → a' < b' → b' ≤ 3 * X → 0 < h →
        h ≤ 1 / (4 * Real.sqrt (Real.log X)) →
        ∑ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
          ((c : ℝ) / (c.totient : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive),
              ∑ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) (gW a' b' h)‖ ≤
          K₆ * Real.log ((X : ℝ) * V * k) ^ 5 *
            (X + (X : ℝ) ^ (5 / 6 : ℝ) * Real.sqrt V * k + (X : ℝ) ^ (1 / 2 : ℝ) * V * (k : ℝ) ^ 2 +
              (X : ℝ) ^ (1 / 3 : ℝ) * (V : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ)))) : ∃ K6 : ℝ, 0 < K6 ∧
    ∀ (X : ℕ), 2000 ≤ X → ∀ (V p₀ : ℕ), 1 ≤ V → (V : ℝ) ≤ (X : ℝ) ^ (1 / 50 : ℝ) →
      ∀ (C₀ : ℝ), 2 ≤ C₀ → ∀ (a' b' h : ℝ), 2 ≤ a' → a' < b' → b' ≤ 4 * X → 0 < h →
        h ≤ 1 / (4 * Real.sqrt (Real.log (2 * X))) →
        ∑ c ∈ ((Finset.Icc 2 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter
            (fun c : ℕ => Squarefree c ∧ Nat.Coprime c V ∧ (p₀.Prime → ¬ p₀ ∣ c))).filter
            (fun c : ℕ => C₀ < (c : ℝ)),
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive),
              ∑ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) (gW a' b' h)‖) / (c.totient : ℝ) ≤
          256 * K6 * Real.log (X : ℝ) ^ 5 * ((X : ℝ) / C₀) +
            3584 * K6 * Real.log (X : ℝ) ^ 6 * (X : ℝ) ^ (22 / 25 : ℝ) := by
  obtain ⟨K6, hK0, hLg⟩ := hL
  refine ⟨K6, hK0, ?_⟩
  intro X hX V p₀ hV1 hV C₀ hC₀ a' b' h ha' hab hb' hh hh2
  have hy : (2000 : ℝ) ≤ X := by exact_mod_cast hX
  have hy0 : (0 : ℝ) < X := by linarith
  set y : ℝ := (X : ℝ) with hydef
  set L := Real.log y with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hy0]
    have := Real.exp_one_lt_d9
    linarith
  obtain ⟨hN1, hNP, hNJ, hJ2, hJL⟩ := J_facts y hy
  set N := ⌊y ^ (1 / 4 : ℝ)⌋₊ with hN
  set J := Nat.log 2 N + 1 with hJdef
  set Y : ℕ → ℝ := fun c => ((c : ℝ) / (c.totient : ℝ)) *
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive),
      ∑ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) (gW a' b' h)‖ with hYdef
  have hY : ∀ c, 0 ≤ Y c := fun c => by
    simp only [hYdef]
    positivity
  set s := ((Finset.Icc 2 N).filter
    (fun c : ℕ => Squarefree c ∧ Nat.Coprime c V ∧ (p₀.Prime → ¬ p₀ ∣ c))).filter
    (fun c : ℕ => C₀ < (c : ℝ)) with hs
  have hs' : ∀ c ∈ s, C₀ < (c : ℝ) ∧ c ≤ N ∧ 2 ≤ c := by
    intro c hc
    rw [hs, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hc
    exact ⟨hc.2, hc.1.1.2, hc.1.1.1⟩
  have step0 : ∑ c ∈ s, (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive),
      ∑ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) (gW a' b' h)‖) / (c.totient : ℝ) =
      ∑ c ∈ s, Y c / c := by
    apply Finset.sum_congr rfl
    intro c hc
    have h2 := (hs' c hc).2.2
    have hcpos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
    have hφ : (0 : ℝ) < (c.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (by omega)
    simp only [hYdef]
    field_simp
  rw [step0]
  refine (dyadic Y hY C₀ (by linarith) N J hNJ s hs').trans ?_
  -- bound each j
  set m := Nat.log 2 ⌊C₀⌋₊ + 1 with hm
  have hCm : C₀ < (2 : ℝ) ^ m := by
    have h1 : ⌊C₀⌋₊ < 2 ^ m := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : C₀ < (⌊C₀⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one C₀
    have h3 : ((⌊C₀⌋₊ : ℝ)) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast h1
    linarith
  have hperj : ∀ j ∈ Finset.Ico m (J + 1), (1 / (2 : ℝ) ^ j) * ∑ c ∈ s.filter (fun c => c ≤ 2 ^ j), Y c ≤
      K6 * (2 * L) ^ 5 * (2 * y * (1 / (2 : ℝ) ^ j) + 14 * y ^ (22 / 25 : ℝ)) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hjJ : j ≤ J := by omega
    have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hkJ : (2 : ℝ) ^ j ≤ 2 * y ^ (1 / 4 : ℝ) :=
      (pow_le_pow_right₀ (by norm_num) hjJ).trans hJ2
    have hsub : ∑ c ∈ s.filter (fun c => c ≤ 2 ^ j), Y c ≤
        ∑ c ∈ (Finset.Icc 2 (2 ^ j)).filter (fun c => Nat.Coprime c V), Y c := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro c hc
        rw [Finset.mem_filter, hs, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hc
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hc.1.1.1.1, hc.2⟩, hc.1.1.2.2.1⟩
      · intro c _ _; exact hY c
    have hLgj := hLg (2 * X) V (2 ^ j) (by omega) hV1 (Nat.one_le_two_pow) a' b' h ha' hab
      (by push_cast; linarith) hh (by push_cast; exact hh2)
    push_cast at hLgj
    -- log bound
    have hlogb : Real.log (2 * y * V * 2 ^ j) ≤ 2 * L := by
      have h0 : 0 < 2 * y * V * 2 ^ j := by
        have : (0 : ℝ) < V := by exact_mod_cast hV1
        positivity
      have hsq : (4 : ℝ) ≤ Real.sqrt y := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      have hsq2 : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
      have hP : y ^ (1 / 50 : ℝ) * y ^ (1 / 4 : ℝ) ≤ Real.sqrt y := by
        rw [← Real.rpow_add hy0, Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hVn : (V : ℝ) * 2 ^ j ≤ y ^ (1 / 50 : ℝ) * (2 * y ^ (1 / 4 : ℝ)) :=
        mul_le_mul hV hkJ (by positivity) (Real.rpow_nonneg hy0.le _)
      have hle : 2 * y * V * 2 ^ j ≤ y ^ 2 := by
        have hp1 : 0 ≤ y ^ (1 / 50 : ℝ) := Real.rpow_nonneg hy0.le _
        have hp2 : 0 ≤ y ^ (1 / 4 : ℝ) := Real.rpow_nonneg hy0.le _
        calc 2 * y * V * 2 ^ j = 2 * y * ((V : ℝ) * 2 ^ j) := by ring
          _ ≤ 2 * y * (y ^ (1 / 50 : ℝ) * (2 * y ^ (1 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_left hVn (by positivity)
          _ = 4 * y * (y ^ (1 / 50 : ℝ) * y ^ (1 / 4 : ℝ)) := by ring
          _ ≤ 4 * y * Real.sqrt y := by gcongr
          _ ≤ Real.sqrt y * y * Real.sqrt y := by gcongr
          _ = y ^ 2 := by nlinarith
      calc Real.log (2 * y * V * 2 ^ j) ≤ Real.log (y ^ 2) := Real.log_le_log h0 hle
        _ = 2 * L := by rw [Real.log_pow]; norm_num [hLdef]
    have hlogn : 0 ≤ Real.log (2 * y * V * 2 ^ j) := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ V := by exact_mod_cast hV1
      have h2 : (1 : ℝ) ≤ 2 * y := by linarith
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 h1) hk1
    have hlog5 : Real.log (2 * y * V * 2 ^ j) ^ 5 ≤ (2 * L) ^ 5 :=
      pow_le_pow_left₀ hlogn hlogb 5
    have hU := Ubound y V (2 ^ j) (by linarith) (by exact_mod_cast hV1) hV hk1 hkJ
    have hbr : 0 ≤ (2 * y) + (2 * y) ^ (5 / 6 : ℝ) * Real.sqrt V * (2 : ℝ) ^ j +
        (2 * y) ^ (1 / 2 : ℝ) * V * ((2 : ℝ) ^ j) ^ 2 +
        (2 * y) ^ (1 / 3 : ℝ) * (V : ℝ) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (5 / 2 : ℝ) := by positivity
    calc (1 / (2 : ℝ) ^ j) * ∑ c ∈ s.filter (fun c => c ≤ 2 ^ j), Y c
        ≤ (1 / (2 : ℝ) ^ j) * (K6 * Real.log (2 * y * V * 2 ^ j) ^ 5 *
            ((2 * y) + (2 * y) ^ (5 / 6 : ℝ) * Real.sqrt V * (2 : ℝ) ^ j +
        (2 * y) ^ (1 / 2 : ℝ) * V * ((2 : ℝ) ^ j) ^ 2 +
        (2 * y) ^ (1 / 3 : ℝ) * (V : ℝ) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (5 / 2 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hsub.trans hLgj
      _ ≤ (1 / (2 : ℝ) ^ j) * (K6 * (2 * L) ^ 5 *
            ((2 * y) + (2 * y) ^ (5 / 6 : ℝ) * Real.sqrt V * (2 : ℝ) ^ j +
        (2 * y) ^ (1 / 2 : ℝ) * V * ((2 : ℝ) ^ j) ^ 2 +
        (2 * y) ^ (1 / 3 : ℝ) * (V : ℝ) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (5 / 2 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog5 hK0.le) hbr
      _ = K6 * (2 * L) ^ 5 * ((1 / (2 : ℝ) ^ j) * ((2 * y) + (2 * y) ^ (5 / 6 : ℝ) * Real.sqrt V * (2 : ℝ) ^ j +
        (2 * y) ^ (1 / 2 : ℝ) * V * ((2 : ℝ) ^ j) ^ 2 +
        (2 * y) ^ (1 / 3 : ℝ) * (V : ℝ) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (5 / 2 : ℝ))) := by ring
      _ ≤ K6 * (2 * L) ^ 5 * (2 * y / (2 : ℝ) ^ j + 14 * y ^ (22 / 25 : ℝ)) :=
          mul_le_mul_of_nonneg_left hU (by positivity)
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hperj) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  have hsplit : ∑ j ∈ Finset.Ico m (J + 1), K6 * (2 * L) ^ 5 * (2 * y * (1 / (2 : ℝ) ^ j) + 14 * y ^ (22 / 25 : ℝ)) =
      K6 * (2 * L) ^ 5 * (∑ j ∈ Finset.Ico m (J + 1), 2 * y * (1 / (2 : ℝ) ^ j) +
        ((Finset.Ico m (J + 1)).card : ℝ) * (14 * y ^ (22 / 25 : ℝ))) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp
  rw [hsplit]
  have hgeo := geo_Ico m (J + 1)
  have hcard : (Finset.Ico m (J + 1)).card ≤ J + 1 := by simp
  have hcardR : ((Finset.Ico m (J + 1)).card : ℝ) ≤ 4 * L := by
    have : ((Finset.Ico m (J + 1)).card : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    push_cast at this
    have h5 := hJL
    simp only [hJdef] at *
    push_cast at h5
    linarith
  have hge : 2 / (2 : ℝ) ^ m ≤ 2 / C₀ := by
    apply div_le_div_of_nonneg_left (by norm_num) (by linarith) hCm.le
  have hyp : 0 ≤ y ^ (22 / 25 : ℝ) := Real.rpow_nonneg hy0.le _
  have hC0 : 0 < C₀ := by linarith
  have hsum : ∑ j ∈ Finset.Ico m (J + 1), 2 * y * (1 / (2 : ℝ) ^ j) ≤ 2 * y * (2 / C₀) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hgeo.trans hge) (by positivity)
  have hK : 0 ≤ K6 * (2 * L) ^ 5 := by positivity
  calc 2 * (K6 * (2 * L) ^ 5 * (∑ j ∈ Finset.Ico m (J + 1), 2 * y * (1 / (2 : ℝ) ^ j) +
        ((Finset.Ico m (J + 1)).card : ℝ) * (14 * y ^ (22 / 25 : ℝ))))
      ≤ 2 * (K6 * (2 * L) ^ 5 * (2 * y * (2 / C₀) + 4 * L * (14 * y ^ (22 / 25 : ℝ)))) := by
        gcongr
    _ = _ := by ring

lemma gcd_part {wW : ℝ → ℝ → ℝ → ℂ → ℂ} [hwW : Fact (∀ a b h s, wW a b h s = (((b : ℂ) ^ s - (a : ℂ) ^ s) / s) * Complex.exp (s ^ 2 * (h : ℂ) ^ 2 / 2))] (X : ℕ) (hX : 5000 ≤ X) (a' b' h : ℝ) (ha' : (X : ℝ) ≤ a') (hab : a' < b')
    (hb' : b' ≤ 4 * X) (hh : 0 < h) (hh1 : h ≤ 1)
    (hh2 : h ≤ 1 / (4 * Real.sqrt (Real.log (2 * X)))) (q : ℕ) (hq1 : 1 ≤ q) :
    ∑' n : ℕ, (if Nat.gcd n q ≠ 1 then
      (ArithmeticFunction.vonMangoldt n : ℝ) * gW a' b' h n else 0) ≤
      13 * q * Real.log (X : ℝ) ^ 2 := by
  have hy : (5000 : ℝ) ≤ X := by exact_mod_cast hX
  have hy0 : (0 : ℝ) < X := by linarith
  have hL1 : 1 ≤ Real.log (X : ℝ) := by
    rw [Real.le_log_iff_exp_le hy0]
    have := Real.exp_one_lt_d9
    linarith
  set L := Real.log (X : ℝ) with hLdef
  obtain ⟨hW01, -, -, -, -, -, hWs⟩ := W7a.W7a_gauss (gW := gW) (wW := wW) a' b' h (by linarith) hab hh hh1
  have hW0 : ∀ n, 0 ≤ gW a' b' h n := fun n => (hW01 n).1
  have hW1 : ∀ n, gW a' b' h n ≤ 1 := fun n => (hW01 n).2
  set M := ⌈b' * Real.exp 6⌉₊ with hMdef
  have he6 : Real.exp 6 ≤ 1000 := by
    have h1 : Real.exp 6 = Real.exp 1 ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2 := Real.exp_one_lt_d9
    have h3 : Real.exp 1 ^ 6 ≤ (2.72 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 6
    norm_num at h3 ⊢
    linarith
  have he1 : 1 ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  have hb2 : 2 ≤ b' := by linarith
  have hMge : b' * Real.exp 6 ≤ M := Nat.le_ceil _
  have hMlt : (M : ℝ) < b' * Real.exp 6 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM2 : 2 ≤ M := by
    have : (2 : ℝ) ≤ M := by nlinarith
    exact_mod_cast this
  have hMy : (M : ℝ) ≤ (X : ℝ) ^ 2 := by
    have : b' * Real.exp 6 ≤ 4 * X * 1000 := by
      apply mul_le_mul hb' he6 (by positivity) (by positivity)
    nlinarith
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hlogM : Real.log (M : ℝ) ≤ 2 * L := by
    calc Real.log (M : ℝ) ≤ Real.log ((X : ℝ) ^ 2) := Real.log_le_log hMpos hMy
      _ = 2 * L := by rw [Real.log_pow]; norm_num [hLdef]
  have hnatlog : ((Nat.log 2 M : ℕ) : ℝ) ≤ 4 * L := by
    have h1 : (2 : ℝ) ^ (Nat.log 2 M) ≤ M := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : M ≠ 0)
    have h2 : (Nat.log 2 M : ℝ) * Real.log 2 ≤ Real.log (M : ℝ) := by
      have := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at this
    have h3 := Real.log_two_gt_d9
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 M)]
  have hlogM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    linarith)
  have hmain := gcd_tsum_le (gW a' b' h) hW0 hW1 hWs M q hM2 hq1
    (fun n hn => tail_gW (gW := gW) (wW := wW) X (by omega) a' b' h (by linarith) hab hb' hh hh1 hh2 n hn)
  refine hmain.trans ?_
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have h1 : ((Nat.log 2 M : ℕ) : ℝ) + 1 ≤ 4 * L + 1 := by linarith
  have h2 : ((q : ℝ) * (((Nat.log 2 M : ℕ) : ℝ) + 1)) * Real.log (M : ℝ) ≤
      (q : ℝ) * (4 * L + 1) * (2 * L) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hlogM hlogM0 (by positivity)
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (q : ℝ) - 1) (sq_nonneg L), sq_nonneg L]

set_option maxHeartbeats 1600000 in
/-- smooth_sum. -/
theorem smooth_sum {wW : ℝ → ℝ → ℝ → ℂ → ℂ} [hwW : Fact (∀ a b h s, wW a b h s = (((b : ℂ) ^ s - (a : ℂ) ^ s) / s) * Complex.exp (s ^ 2 * (h : ℂ) ^ 2 / 2))] (hX : (∀ (V q f a : ℕ) (hV : 1 ≤ V) (hq : 1 ≤ q) (hVq : Nat.Coprime V q) (hsq : Squarefree q) (hfa : f % V = a % V) (hf : Nat.Coprime f (V * q)) (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n) (hs : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * W n)),
    |thW W (V * q) f - thW W V a / q.totient| ≤
      1 / ((V.totient : ℝ) * q.totient) *
        ∑ c ∈ q.divisors.erase 1,
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive),
            ∑ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) W‖ +
      2 * ∑' n : ℕ, (if Nat.gcd n q ≠ 1 then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0))) (hS : (∃ C : ℝ, 0 < C ∧ ∀ (X p₀ : ℕ) (B E K ε₀ : ℝ), (∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) → Squarefree d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
    ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Real.log X ^ E) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
        Real.log X ^ (-K)) → 3 ≤ X →
      ∀ (V c : ℕ), 1 ≤ V → 2 ≤ c → Squarefree (V * c) →
        ((V * c : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) →
        (∀ p : ℕ, p.Prime → p ∣ V * c → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ V * c) →
        ∀ χ : DirichletCharacter ℂ c, χ.IsPrimitive →
        ∀ (a' b' h T : ℝ), (X : ℝ) ≤ a' → a' < b' → b' ≤ 4 * X → 0 < h → h ≤ 1 → 2 ≤ T →
          T + 1 ≤ Real.log X ^ E →
          ∑ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) (gW a' b' h)‖ ≤
            3 * (b' - a') * Real.log X ^ (-K) +
              V * C * (b' ^ (3 / 5 : ℝ) * Real.log (V * c * b' * T) ^ 4 / h +
                b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h))) (hL : (∃ K₆ : ℝ, 0 < K₆ ∧ ∀ (X V k : ℕ), 100 ≤ X → 1 ≤ V → 1 ≤ k →
      ∀ (a' b' h : ℝ), 2 ≤ a' → a' < b' → b' ≤ 3 * X → 0 < h →
        h ≤ 1 / (4 * Real.sqrt (Real.log X)) →
        ∑ c ∈ (Finset.Icc 2 k).filter (fun c => Nat.Coprime c V),
          ((c : ℝ) / (c.totient : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive),
              ∑ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) (gW a' b' h)‖ ≤
          K₆ * Real.log ((X : ℝ) * V * k) ^ 5 *
            (X + (X : ℝ) ^ (5 / 6 : ℝ) * Real.sqrt V * k + (X : ℝ) ^ (1 / 2 : ℝ) * V * (k : ℝ) ^ 2 +
              (X : ℝ) ^ (1 / 3 : ℝ) * (V : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (5 / 2 : ℝ)))) (hC : (∀ (r : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 3 ≤ x →
    ∑ q ∈ (Finset.Icc 1 x).filter Squarefree, ((r : ℝ) ^ (2 * q.primeFactors.card)) / q.totient ≤
      C * Real.log x ^ (r ^ 2))) : (∃ C : ℝ, 0 < C ∧ ∀ (B E K ε₀ : ℝ), 2 ≤ B → 0 < ε₀ → ε₀ ≤ 1 / 100 →
    ∀ᶠ X : ℕ in Filter.atTop, ∀ p₀ : ℕ, (∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) → Squarefree d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
    ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Real.log X ^ E) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
        Real.log X ^ (-K)) →
      ∀ (V a : ℕ) (f : ℕ → ℕ), 1 ≤ V → Squarefree V → (V : ℝ) ≤ (X : ℝ) ^ (2 * ε₀) →
        (∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log (X : ℝ) ^ 2) →
        (p₀.Prime → ¬ p₀ ∣ V) → Nat.Coprime a V →
        (∀ q : ℕ, 1 ≤ q → f q % V = a % V ∧ Nat.Coprime (f q) (V * q)) →
        ∀ (C₀ a' b' h T : ℝ), 2 ≤ C₀ → C₀ ≤ Real.log X ^ B → (X : ℝ) ≤ a' → a' < b' →
          b' ≤ 4 * X → (X : ℝ) ^ (-(1 / 20 : ℝ)) ≤ h → h ≤ 1 / (4 * Real.sqrt (Real.log (2 * X))) →
          2 ≤ T → 16 * Real.log X ≤ (T * h) ^ 2 → T + 1 ≤ Real.log X ^ E →
          ∑ q ∈ (Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter
              (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)),
            |thW (gW a' b' h) (V * q) (f q) - thW (gW a' b' h) V a / q.totient| ≤
            C * ((b' - a') * C₀ * Real.log X ^ (2 - K) + X * Real.log X ^ (7 : ℝ) / C₀ +
              (X : ℝ) ^ (9 / 10 : ℝ)) / V.totient) := by
  obtain ⟨Cs, hCs0, hsc⟩ := small_c (chS := chS) (gW := gW) (pchar := pchar) hS
  obtain ⟨K6, hK60, hlp⟩ := large_part (chS := chS) (gW := gW) (pchar := pchar) hL
  obtain ⟨C1, hC10, hC1⟩ := hC 1
  refine ⟨3 * C1 + 256 * C1 * K6 + 1025 * C1 * Cs + 3584 * C1 * K6 + 26, by positivity, ?_⟩
  intro B E K ε₀ hB hε0 hε1
  have ev1 := evt_log_pow B ε₀ hε0
  have ev2 := evt_log_pow E 1 one_pos
  have ev3 := evt_log_pow 7 (1 / 50) (by norm_num)
  filter_upwards [ev1, ev2, ev3, Filter.eventually_ge_atTop 5000] with X h1 h2 h3 h5000
  intro p₀ hZ V a f hV1 hVsq hVle hVp hp₀ hcop hf C₀ a' b' h T hC₀2 hC₀B ha' hab hb' hh hh2 hT2 hTh hTE
  have hy : (5000 : ℝ) ≤ X := by exact_mod_cast h5000
  have hy0 : (0 : ℝ) < X := by linarith
  have hL1 : 1 ≤ Real.log (X : ℝ) := by
    rw [Real.le_log_iff_exp_le hy0]
    have := Real.exp_one_lt_d9
    linarith
  set L := Real.log (X : ℝ) with hLdef
  have hLE : L ^ E ≤ (X : ℝ) := by
    have := h2; rwa [Real.rpow_one] at this
  have hL7 : L ^ 7 ≤ (X : ℝ) ^ (1 / 50 : ℝ) := by
    have e : L ^ (7 : ℝ) = L ^ 7 := by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← e]; exact h3
  have hL4 : L ^ 4 ≤ (X : ℝ) ^ (1 / 50 : ℝ) :=
    (pow_le_pow_right₀ hL1 (by norm_num)).trans hL7
  have hL1' : L ≤ (X : ℝ) ^ (1 / 50 : ℝ) := by
    have : L ≤ L ^ 7 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 7 := pow_le_pow_right₀ hL1 (by norm_num)
    exact this.trans hL7
  have hL2 : L ^ 2 ≤ (X : ℝ) ^ (1 / 50 : ℝ) :=
    (pow_le_pow_right₀ hL1 (by norm_num)).trans hL7
  have hh0 : 0 < h := lt_of_lt_of_le (Real.rpow_pos_of_pos hy0 _) hh
  have hh1 : h ≤ 1 := by
    refine hh2.trans ?_
    have h1' : 1 ≤ Real.log (2 * (X : ℝ)) := by
      refine hL1.trans (Real.log_le_log hy0 (by linarith))
    have : 1 ≤ Real.sqrt (Real.log (2 * (X : ℝ))) := by
      rw [Real.one_le_sqrt]; exact h1'
    rw [div_le_one (by positivity)]
    linarith
  have hy1 : (1 : ℝ) ≤ X := by linarith
  have hV' : (V : ℝ) ≤ (X : ℝ) ^ (1 / 50 : ℝ) :=
    hVle.trans (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith))
  have hC₀y : C₀ ≤ (X : ℝ) ^ (1 / 100 : ℝ) :=
    (hC₀B.trans h1).trans (Real.rpow_le_rpow_of_exponent_le hy1 hε1)
  have hVpos : (0 : ℝ) < V := by exact_mod_cast hV1
  have hφV : (1 : ℝ) ≤ (V.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 hV1
  have hφVV : (V.totient : ℝ) ≤ V := by exact_mod_cast Nat.totient_le V
  -- the truncation N
  obtain ⟨hN1, hNP, -, -, -⟩ := J_facts (X : ℝ) (by linarith)
  set N := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ with hNdef
  have hN3 : 3 ≤ N := by
    apply Nat.le_floor
    have hP : (3 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
      by_contra hcon
      push_neg at hcon
      have h0 : 0 ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hy0.le _
      have h4 : ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = X := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
      have : ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ hcon h0 (by norm_num)
      rw [h4] at this
      norm_num at this
      linarith
    exact_mod_cast hP
  have hNX : (N : ℝ) ≤ X := hNP.trans (by
    calc (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
      _ = X := Real.rpow_one _)
  -- smoothing weight
  obtain ⟨hW01, -, -, -, -, -, hWs⟩ := W7a.W7a_gauss (gW := gW) (wW := wW) a' b' h (by linarith) hab hh0 hh1
  have hW0 : ∀ n, 0 ≤ gW a' b' h n := fun n => (hW01 n).1
  set Gf : ℕ → ℝ := fun c => ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ c => χ.IsPrimitive),
    ∑ ψ : DirichletCharacter ℂ V, ‖chS (pchar V c ψ χ) (gW a' b' h)‖ with hGf
  have hG0 : ∀ c, 0 ≤ Gf c := fun c => by
    simp only [hGf]; positivity
  set Qset := (Finset.Icc 1 N).filter
    (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)) with hQset
  set Cset := (Finset.Icc 2 N).filter
    (fun c : ℕ => Squarefree c ∧ Nat.Coprime c V ∧ (p₀.Prime → ¬ p₀ ∣ c)) with hCset
  -- step 1: per q
  have hq : ∀ q ∈ Qset, |thW (gW a' b' h) (V * q) (f q) - thW (gW a' b' h) V a / q.totient| ≤
      (1 / (V.totient : ℝ)) * ((1 / (q.totient : ℝ)) * ∑ c ∈ q.divisors.erase 1, Gf c) +
        2 * ∑' n : ℕ, (if Nat.gcd n q ≠ 1 then
          (ArithmeticFunction.vonMangoldt n : ℝ) * gW a' b' h n else 0) := by
    intro q hqm
    rw [hQset, Finset.mem_filter, Finset.mem_Icc] at hqm
    obtain ⟨⟨hq1, hqN⟩, hsq, hcq, hpq⟩ := hqm
    have := hX V q (f q) a hV1 hq1 hcq.symm hsq (hf q hq1).1 (hf q hq1).2 (gW a' b' h) hW0 hWs
    refine this.trans (le_of_eq ?_)
    rw [one_div, one_div, one_div, mul_inv]
    simp only [hGf]
    ring
  have hsum1 : ∑ q ∈ Qset, |thW (gW a' b' h) (V * q) (f q) - thW (gW a' b' h) V a / q.totient| ≤
      (1 / (V.totient : ℝ)) * ∑ q ∈ Qset, (1 / (q.totient : ℝ)) * ∑ c ∈ q.divisors.erase 1, Gf c +
        ∑ q ∈ Qset, 2 * ∑' n : ℕ, (if Nat.gcd n q ≠ 1 then
          (ArithmeticFunction.vonMangoldt n : ℝ) * gW a' b' h n else 0) := by
    refine (Finset.sum_le_sum hq).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  -- step 2: gcd sum
  have hgsum : ∑ q ∈ Qset, 2 * ∑' n : ℕ, (if Nat.gcd n q ≠ 1 then
          (ArithmeticFunction.vonMangoldt n : ℝ) * gW a' b' h n else 0) ≤
        26 * L ^ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    have hterm : ∀ q ∈ Qset, 2 * ∑' n : ℕ, (if Nat.gcd n q ≠ 1 then
          (ArithmeticFunction.vonMangoldt n : ℝ) * gW a' b' h n else 0) ≤ 26 * L ^ 2 * N := by
      intro q hqm
      rw [hQset, Finset.mem_filter, Finset.mem_Icc] at hqm
      have hg := gcd_part (gW := gW) (wW := wW) X h5000 a' b' h ha' hab hb' hh0 hh1 hh2 q hqm.1.1
      have hqN : (q : ℝ) ≤ N := by exact_mod_cast hqm.1.2
      calc _ ≤ 2 * (13 * (q : ℝ) * L ^ 2) := by linarith
        _ ≤ 26 * L ^ 2 * N := by nlinarith [sq_nonneg L]
    have hcard : (Qset.card : ℝ) ≤ N := by
      have : Qset.card ≤ N := by
        calc Qset.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = N := by simp
      exact_mod_cast this
    calc _ ≤ Qset.card • (26 * L ^ 2 * (N : ℝ)) := Finset.sum_le_card_nsmul _ _ _ hterm
      _ = (Qset.card : ℝ) * (26 * L ^ 2 * N) := by simp
      _ ≤ (N : ℝ) * (26 * L ^ 2 * N) := by
          apply mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 26 * L ^ 2 * ((N : ℝ) * N) := by ring
      _ ≤ 26 * L ^ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (N : ℝ) * N ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) :=
                mul_le_mul hNP hNP (by positivity) (Real.rpow_nonneg hy0.le _)
            _ = (X : ℝ) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_add hy0]; norm_num
  -- step 3: swap and the cs bound
  have hswap := swap_sum (pchar := pchar) V N p₀ Gf hG0
  have hBQ : ∑ m ∈ (Finset.Icc 1 N).filter Squarefree, 1 / (m.totient : ℝ) ≤ C1 * L := by
    have := hC1 N hN3
    simp only [one_pow, Nat.one_pow, pow_zero, Nat.cast_one] at this
    have hlog : Real.log (N : ℝ) ≤ L := Real.log_le_log (by positivity) hNX
    have hC1L : C1 * Real.log (N : ℝ) ≤ C1 * L := mul_le_mul_of_nonneg_left hlog hC10.le
    simp only [pow_one] at this
    linarith
  have hBQ0 : 0 ≤ ∑ m ∈ (Finset.Icc 1 N).filter Squarefree, 1 / (m.totient : ℝ) :=
    Finset.sum_nonneg (fun m _ => by positivity)
  have hScs0 : 0 ≤ ∑ c ∈ Cset, Gf c / (c.totient : ℝ) :=
    Finset.sum_nonneg (fun c _ => div_nonneg (hG0 c) (by positivity))
  -- step 4: small and large
  set M1 : ℝ := 3 * (b' - a') * L ^ (-K) + V * (Cs * (1025 * (X : ℝ) ^ (7 / 10 : ℝ))) with hM1
  have hM1nn : 0 ≤ M1 := by
    have h1' : 0 ≤ L ^ (-K) := Real.rpow_nonneg (by linarith) _
    have h2' : 0 ≤ (X : ℝ) ^ (7 / 10 : ℝ) := Real.rpow_nonneg hy0.le _
    have : 0 ≤ 3 * (b' - a') * L ^ (-K) := mul_nonneg (by linarith) h1'
    rw [hM1]; positivity
  have hsmall : ∑ c ∈ Cset.filter (fun c : ℕ => (c : ℝ) ≤ C₀), Gf c / (c.totient : ℝ) ≤ C₀ * M1 := by
    have hterm : ∀ c ∈ Cset.filter (fun c : ℕ => (c : ℝ) ≤ C₀), Gf c / (c.totient : ℝ) ≤ M1 := by
      intro c hc
      rw [Finset.mem_filter, hCset, Finset.mem_filter, Finset.mem_Icc] at hc
      obtain ⟨⟨⟨hc2, hcN⟩, hsqc, hcopc, hpc⟩, hcC⟩ := hc
      have hsqVc : Squarefree (V * c) :=
        (Nat.squarefree_mul_iff.2 ⟨hcopc.symm, hVsq, hsqc⟩)
      have hpVc : p₀.Prime → ¬ p₀ ∣ V * c := by
        intro hp hd
        rcases (Nat.Prime.dvd_mul hp).1 hd with h' | h'
        · exact hp₀ hp h'
        · exact hpc hp h'
      exact hsc X p₀ B E K ε₀ hZ (by omega) hB hε0 hε1 h1 hLE hL4 V c hV1 hc2 hsqVc hVle
        (hcC.trans hC₀B) hVp hpVc a' b' h T ha' hab hb' hh hh1 hT2 hTh hTE
    have hcard : ((Cset.filter (fun c : ℕ => (c : ℝ) ≤ C₀)).card : ℝ) ≤ C₀ := by
      have h1' : (Cset.filter (fun c : ℕ => (c : ℝ) ≤ C₀)).card ≤ ⌊C₀⌋₊ := by
        calc _ ≤ (Finset.Icc 1 ⌊C₀⌋₊).card := by
              apply Finset.card_le_card
              intro c hc
              rw [Finset.mem_filter, hCset, Finset.mem_filter, Finset.mem_Icc] at hc
              rw [Finset.mem_Icc]
              exact ⟨by omega, Nat.le_floor hc.2⟩
          _ = ⌊C₀⌋₊ := by simp
      have h2' : (⌊C₀⌋₊ : ℝ) ≤ C₀ := Nat.floor_le (by linarith)
      have : ((Cset.filter (fun c : ℕ => (c : ℝ) ≤ C₀)).card : ℝ) ≤ (⌊C₀⌋₊ : ℝ) := by
        exact_mod_cast h1'
      linarith
    calc _ ≤ (Cset.filter (fun c : ℕ => (c : ℝ) ≤ C₀)).card • M1 :=
          Finset.sum_le_card_nsmul _ _ _ hterm
      _ = ((Cset.filter (fun c : ℕ => (c : ℝ) ≤ C₀)).card : ℝ) * M1 := by simp
      _ ≤ C₀ * M1 := mul_le_mul_of_nonneg_right hcard hM1nn
  have hlarge := hlp X (by omega) V p₀ hV1 hV' C₀ hC₀2 a' b' h (by linarith) hab hb' hh0 hh2
  have hlarge' : ∑ c ∈ Cset.filter (fun c : ℕ => ¬ (c : ℝ) ≤ C₀), Gf c / (c.totient : ℝ) ≤
      256 * K6 * L ^ 5 * ((X : ℝ) / C₀) + 3584 * K6 * L ^ 6 * (X : ℝ) ^ (22 / 25 : ℝ) := by
    have e : Cset.filter (fun c : ℕ => ¬ (c : ℝ) ≤ C₀) = Cset.filter (fun c : ℕ => C₀ < (c : ℝ)) := by
      apply Finset.filter_congr; intro c _; exact not_le
    rw [e]
    exact hlarge
  have hScs : ∑ c ∈ Cset, Gf c / (c.totient : ℝ) ≤
      C₀ * M1 + (256 * K6 * L ^ 5 * ((X : ℝ) / C₀) + 3584 * K6 * L ^ 6 * (X : ℝ) ^ (22 / 25 : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Cset (fun c : ℕ => (c : ℝ) ≤ C₀)]
    linarith
  -- assemble
  have hLpos : 0 < L := by linarith
  have hφpos : (0 : ℝ) < (V.totient : ℝ) := by linarith
  have hswap' : ∑ q ∈ Qset, (1 / (q.totient : ℝ)) * ∑ c ∈ q.divisors.erase 1, Gf c ≤
      (∑ c ∈ Cset, Gf c / (c.totient : ℝ)) *
        ∑ m ∈ (Finset.Icc 1 N).filter Squarefree, 1 / (m.totient : ℝ) := hswap
  set Lg : ℝ := 256 * K6 * L ^ 5 * ((X : ℝ) / C₀) + 3584 * K6 * L ^ 6 * (X : ℝ) ^ (22 / 25 : ℝ) with hLg
  have hbound0 : 0 ≤ C₀ * M1 + Lg := hScs0.trans hScs
  have hAB : (∑ c ∈ Cset, Gf c / (c.totient : ℝ)) *
        ∑ m ∈ (Finset.Icc 1 N).filter Squarefree, 1 / (m.totient : ℝ) ≤ (C₀ * M1 + Lg) * (C1 * L) :=
    mul_le_mul hScs hBQ hBQ0 hbound0
  have hfin : ∑ q ∈ Qset, |thW (gW a' b' h) (V * q) (f q) - thW (gW a' b' h) V a / q.totient| ≤
      (1 / (V.totient : ℝ)) * ((C₀ * M1 + Lg) * (C1 * L)) + 26 * L ^ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    have := mul_le_mul_of_nonneg_left (hswap'.trans hAB) (by positivity : (0 : ℝ) ≤ 1 / (V.totient : ℝ))
    linarith
  set P1 : ℝ := (b' - a') * C₀ * L ^ (2 - K) with hP1d
  set P2 : ℝ := (X : ℝ) * L ^ (7 : ℝ) / C₀ with hP2d
  set P3 : ℝ := (X : ℝ) ^ (9 / 10 : ℝ) with hP3d
  have hC0pos : 0 < C₀ := by linarith
  have hba : 0 < b' - a' := by linarith
  have hP1 : 0 ≤ P1 := by
    have : 0 ≤ L ^ (2 - K) := Real.rpow_nonneg hLpos.le _
    rw [hP1d]; positivity
  have hP2 : 0 ≤ P2 := by
    have : 0 ≤ L ^ (7 : ℝ) := Real.rpow_nonneg hLpos.le _
    rw [hP2d]; positivity
  have hP3 : 0 ≤ P3 := Real.rpow_nonneg hy0.le _
  have e7 : L ^ (7 : ℝ) = L ^ 7 := by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hLK : L ^ (-K) * L ≤ L ^ (2 - K) := by
    have e : L ^ (2 - K) = L ^ (-K) * L ^ 2 := by
      rw [show (2 - K) = (-K) + (2 : ℝ) by ring, Real.rpow_add hLpos, Real.rpow_two]
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hLpos.le _)
    nlinarith
  have t1 : C₀ * (3 * (b' - a') * L ^ (-K)) * (C1 * L) ≤ 3 * C1 * P1 := by
    calc C₀ * (3 * (b' - a') * L ^ (-K)) * (C1 * L) =
          (3 * C1 * ((b' - a') * C₀)) * (L ^ (-K) * L) := by ring
      _ ≤ (3 * C1 * ((b' - a') * C₀)) * L ^ (2 - K) :=
          mul_le_mul_of_nonneg_left hLK (by positivity)
      _ = 3 * C1 * P1 := by rw [hP1d]; ring
  have hy1' : (1 : ℝ) ≤ (X : ℝ) := hy1
  have t2a : C₀ * V * L * (X : ℝ) ^ (7 / 10 : ℝ) ≤ P3 := by
    have hp7 : 0 ≤ (X : ℝ) ^ (7 / 10 : ℝ) := Real.rpow_nonneg hy0.le _
    calc C₀ * V * L * (X : ℝ) ^ (7 / 10 : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (1 / 50 : ℝ) *
          (X : ℝ) ^ (1 / 50 : ℝ) * (X : ℝ) ^ (7 / 10 : ℝ) := by
          gcongr
      _ = (X : ℝ) ^ (1 / 100 + 1 / 50 + 1 / 50 + 7 / 10 : ℝ) := by
          rw [Real.rpow_add hy0, Real.rpow_add hy0, Real.rpow_add hy0]
      _ ≤ P3 := by
          rw [hP3d]
          exact Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
  have t2 : C₀ * (V * (Cs * (1025 * (X : ℝ) ^ (7 / 10 : ℝ)))) * (C1 * L) ≤ 1025 * C1 * Cs * P3 := by
    calc C₀ * (V * (Cs * (1025 * (X : ℝ) ^ (7 / 10 : ℝ)))) * (C1 * L) =
          (1025 * C1 * Cs) * (C₀ * V * L * (X : ℝ) ^ (7 / 10 : ℝ)) := by ring
      _ ≤ (1025 * C1 * Cs) * P3 := mul_le_mul_of_nonneg_left t2a (by positivity)
  have t3 : 256 * K6 * L ^ 5 * ((X : ℝ) / C₀) * (C1 * L) ≤ 256 * C1 * K6 * P2 := by
    have hL67 : L ^ 6 ≤ L ^ 7 := pow_le_pow_right₀ hL1 (by norm_num)
    calc 256 * K6 * L ^ 5 * ((X : ℝ) / C₀) * (C1 * L) =
          (256 * C1 * K6 * ((X : ℝ) / C₀)) * L ^ 6 := by ring
      _ ≤ (256 * C1 * K6 * ((X : ℝ) / C₀)) * L ^ 7 :=
          mul_le_mul_of_nonneg_left hL67 (by positivity)
      _ = 256 * C1 * K6 * P2 := by rw [hP2d, e7]; ring
  have t4 : 3584 * K6 * L ^ 6 * (X : ℝ) ^ (22 / 25 : ℝ) * (C1 * L) ≤ 3584 * C1 * K6 * P3 := by
    have hp : 0 ≤ (X : ℝ) ^ (22 / 25 : ℝ) := Real.rpow_nonneg hy0.le _
    calc 3584 * K6 * L ^ 6 * (X : ℝ) ^ (22 / 25 : ℝ) * (C1 * L) =
          (3584 * C1 * K6) * (L ^ 7 * (X : ℝ) ^ (22 / 25 : ℝ)) := by ring
      _ ≤ (3584 * C1 * K6) * ((X : ℝ) ^ (1 / 50 : ℝ) * (X : ℝ) ^ (22 / 25 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hL7 hp
      _ = (3584 * C1 * K6) * P3 := by
          rw [← Real.rpow_add hy0, hP3d]; norm_num
  have t5 : (V.totient : ℝ) * (26 * L ^ 2 * (X : ℝ) ^ (1 / 2 : ℝ)) ≤ 26 * P3 := by
    have hp : 0 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
    calc (V.totient : ℝ) * (26 * L ^ 2 * (X : ℝ) ^ (1 / 2 : ℝ)) ≤
          (X : ℝ) ^ (1 / 50 : ℝ) * (26 * (X : ℝ) ^ (1 / 50 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) := by
          apply mul_le_mul (hφVV.trans hV') _ (by positivity) (Real.rpow_nonneg hy0.le _)
          have : 26 * L ^ 2 ≤ 26 * (X : ℝ) ^ (1 / 50 : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_right this hp
      _ = 26 * (X : ℝ) ^ (1 / 50 + 1 / 50 + 1 / 2 : ℝ) := by
          rw [Real.rpow_add hy0, Real.rpow_add hy0]; ring
      _ ≤ 26 * P3 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [hP3d]
          exact Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
  have hexpand : (C₀ * M1 + Lg) * (C1 * L) =
      C₀ * (3 * (b' - a') * L ^ (-K)) * (C1 * L) +
      C₀ * (V * (Cs * (1025 * (X : ℝ) ^ (7 / 10 : ℝ)))) * (C1 * L) +
      256 * K6 * L ^ 5 * ((X : ℝ) / C₀) * (C1 * L) +
      3584 * K6 * L ^ 6 * (X : ℝ) ^ (22 / 25 : ℝ) * (C1 * L) := by
    rw [hM1, hLg]; ring
  have hk1 := mul_pos hC10 hK60
  have hk2 := mul_pos hC10 hCs0
  have hinner : (C₀ * M1 + Lg) * (C1 * L) + 26 * P3 ≤
      (3 * C1 + 256 * C1 * K6 + 1025 * C1 * Cs + 3584 * C1 * K6 + 26) * (P1 + P2 + P3) := by
    rw [hexpand]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 256 * C1 * K6 + 1025 * C1 * Cs + 3584 * C1 * K6 + 26) hP1,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * C1 + 1025 * C1 * Cs + 3584 * C1 * K6 + 26) hP2,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * C1 + 256 * C1 * K6 + 26) hP3]
  have hG' : 26 * L ^ 2 * (X : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / (V.totient : ℝ)) * (26 * P3) := by
    have : 26 * L ^ 2 * (X : ℝ) ^ (1 / 2 : ℝ) ≤ 26 * P3 / (V.totient : ℝ) := by
      rw [le_div_iff₀ hφpos]; linarith
    calc _ ≤ 26 * P3 / (V.totient : ℝ) := this
      _ = _ := by ring
  calc _ ≤ (1 / (V.totient : ℝ)) * ((C₀ * M1 + Lg) * (C1 * L)) + 26 * L ^ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := hfin
    _ ≤ (1 / (V.totient : ℝ)) * ((C₀ * M1 + Lg) * (C1 * L)) + (1 / (V.totient : ℝ)) * (26 * P3) := by
        linarith
    _ = (1 / (V.totient : ℝ)) * ((C₀ * M1 + Lg) * (C1 * L) + 26 * P3) := by ring
    _ ≤ (1 / (V.totient : ℝ)) * ((3 * C1 + 256 * C1 * K6 + 1025 * C1 * Cs + 3584 * C1 * K6 + 26) *
          (P1 + P2 + P3)) := mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = _ := by ring

end
end Ps

end Qs

-- ===== part W7g =====
namespace Qg

open Classical

namespace Pg

section
variable {gNP : ℕ → ℝ} [hgNP : Fact (∀ n : ℕ, gNP n = if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ))]
variable {psiI : ℕ → ℕ → ℕ → ℕ → ℝ} [hpsiI : Fact (∀ y y' m b : ℕ, psiI y y' m b =
  ∑ n ∈ Finset.Ioc y y', if n % m = b % m then (ArithmeticFunction.vonMangoldt n : ℝ) else 0)]


lemma abel_id (u : ℕ → ℝ) (N0 : ℕ) (hN0 : 2 ≤ N0) (M : ℕ) (hM : N0 ≤ M) :
    ∑ n ∈ Finset.Ioc N0 M, u n =
      (∑ n ∈ Finset.Ioc N0 M, u n * Real.log n) / Real.log M +
      ∑ t ∈ Finset.Ico N0 M, (∑ n ∈ Finset.Ioc N0 t, u n * Real.log n) *
        (1 / Real.log t - 1 / Real.log ((t + 1 : ℕ) : ℝ)) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.sum_Ioc_succ_top hM, Finset.sum_Ioc_succ_top hM, Finset.sum_Ico_succ_top hM, ih]
    have h2 : (2 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
      have : 2 ≤ M + 1 := by omega
      exact_mod_cast this
    have hl : 0 < Real.log ((M + 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
    field_simp
    ring

lemma tele (N0 : ℕ) (M : ℕ) (hM : N0 ≤ M) :
    ∑ t ∈ Finset.Ico N0 M, (1 / Real.log t - 1 / Real.log ((t + 1 : ℕ) : ℝ)) =
      1 / Real.log N0 - 1 / Real.log M := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.sum_Ico_succ_top hM, ih]
    push_cast
    ring

lemma abel_sum {ι : Type*} (Q : Finset ι) (u : ι → ℕ → ℝ) (N0 N1 : ℕ) (hN0 : 2 ≤ N0)
    (h01 : N0 ≤ N1) (Mθ : ℝ)
    (hM : ∀ t, N0 ≤ t → t ≤ N1 →
      ∑ q ∈ Q, |∑ n ∈ Finset.Ioc N0 t, u q n * Real.log n| ≤ Mθ) :
    ∑ q ∈ Q, |∑ n ∈ Finset.Ioc N0 N1, u q n| ≤ Mθ / Real.log N0 := by
  have hd : ∀ t ∈ Finset.Ico N0 N1,
      0 ≤ 1 / Real.log t - 1 / Real.log ((t + 1 : ℕ) : ℝ) := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    have h2 : (2 : ℝ) ≤ t := by exact_mod_cast (le_trans hN0 ht.1)
    have hl : 0 < Real.log t := Real.log_pos (by linarith)
    have : Real.log t ≤ Real.log ((t + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have hl' : 0 < Real.log ((t + 1 : ℕ) : ℝ) := lt_of_lt_of_le hl this
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hl this
  have hN1 : (2 : ℝ) ≤ N1 := by exact_mod_cast le_trans hN0 h01
  have hlN1 : 0 < Real.log N1 := Real.log_pos (by linarith)
  have hN0' : (2 : ℝ) ≤ N0 := by exact_mod_cast hN0
  have hlN0 : 0 < Real.log N0 := Real.log_pos (by linarith)
  have step : ∀ q ∈ Q, |∑ n ∈ Finset.Ioc N0 N1, u q n| ≤
      |∑ n ∈ Finset.Ioc N0 N1, u q n * Real.log n| / Real.log N1 +
      ∑ t ∈ Finset.Ico N0 N1, |∑ n ∈ Finset.Ioc N0 t, u q n * Real.log n| *
        (1 / Real.log t - 1 / Real.log ((t + 1 : ℕ) : ℝ)) := by
    intro q _
    rw [abel_id (u q) N0 hN0 N1 h01]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hlN1]
    · refine Finset.abs_sum_le_sum_abs _ _ |>.trans (Finset.sum_le_sum fun t ht => ?_)
      rw [abs_mul, abs_of_nonneg (hd t ht)]
  refine (Finset.sum_le_sum step).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_comm]
  have e1 : (∑ q ∈ Q, |∑ n ∈ Finset.Ioc N0 N1, u q n * Real.log n|) / Real.log N1 ≤ Mθ / Real.log N1 :=
    div_le_div_of_nonneg_right (hM N1 h01 le_rfl) hlN1.le
  have e2 : ∑ t ∈ Finset.Ico N0 N1, ∑ q ∈ Q, |∑ n ∈ Finset.Ioc N0 t, u q n * Real.log n| *
        (1 / Real.log t - 1 / Real.log ((t + 1 : ℕ) : ℝ)) ≤
      Mθ * (1 / Real.log N0 - 1 / Real.log N1) := by
    rw [← tele N0 N1 h01, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [← Finset.sum_mul]
    have ht' := Finset.mem_Ico.mp ht
    exact mul_le_mul_of_nonneg_right (hM t ht'.1 ht'.2.le) (hd t ht)
  have : Mθ / Real.log N1 + Mθ * (1 / Real.log N0 - 1 / Real.log N1) = Mθ / Real.log N0 := by
    ring
  linarith

lemma gNP_nonneg (n : ℕ) : 0 ≤ gNP n := by
  simp only [hgNP.out]; split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

lemma G_bound (N0 t T m b : ℕ) (ht : t ≤ T) (hT : 1 ≤ T) :
    0 ≤ ∑ n ∈ Finset.Ioc N0 t, (if n % m = b % m then gNP n else 0) ∧
    ∑ n ∈ Finset.Ioc N0 t, (if n % m = b % m then gNP n else 0) ≤
      2 * Real.sqrt T * Real.log T := by
  refine ⟨Finset.sum_nonneg fun n _ => ?_, ?_⟩
  · split_ifs
    · exact gNP_nonneg (gNP := gNP) n
    · exact le_rfl
  · have h1 : ∑ n ∈ Finset.Ioc N0 t, (if n % m = b % m then gNP n else 0) ≤
        ∑ n ∈ Finset.Ioc 0 T, gNP n := by
      calc _ ≤ ∑ n ∈ Finset.Ioc N0 t, gNP n :=
            Finset.sum_le_sum fun n _ => by
              split_ifs
              · exact le_rfl
              · exact gNP_nonneg (gNP := gNP) n
        _ ≤ ∑ n ∈ Finset.Ioc 0 T, gNP n := by
            by_cases hN : N0 ≤ t
            · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => gNP_nonneg (gNP := gNP) n
              intro n hn
              simp only [Finset.mem_Ioc] at hn ⊢
              omega
            · rw [Finset.Ioc_eq_empty (by omega)]
              exact Finset.sum_nonneg fun n _ => gNP_nonneg (gNP := gNP) n
    have h2 : ∑ n ∈ Finset.Ioc 0 T, gNP n =
        Chebyshev.psi (T : ℝ) - Chebyshev.theta (T : ℝ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hgNP.out]
      split_ifs <;> rfl
    rw [h2] at h1
    exact h1.trans (Chebyshev.psi_sub_theta_le (by exact_mod_cast hT))

lemma card_mod_le (a X m v : ℕ) (hm : 0 < m) :
    (((Finset.Ioc a (a + X)).filter (fun n => n % m = v % m)).card : ℝ) ≤ (X : ℝ) / m + 1 := by
  have h := Nat.Ioc_filter_modEq_card (r := m) a (a + X) hm v
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have h1 : (((a + X : ℕ) : ℚ) - v) / (m : ℚ) = ((a : ℚ) - v) / (m : ℚ) + (X : ℚ) / m := by
    push_cast; ring
  have f1 := Int.floor_le ((((a + X : ℕ) : ℚ) - v) / (m : ℚ))
  have f2 := Int.lt_floor_add_one (((a : ℚ) - v) / (m : ℚ))
  have hd : ((⌊(((a + X : ℕ) : ℚ) - v) / (m : ℚ)⌋ - ⌊((a : ℚ) - v) / (m : ℚ)⌋ : ℤ) : ℚ) ≤
      (X : ℚ) / m + 1 := by
    rw [h1] at f1
    push_cast
    rw [show ((a : ℚ) + X - v) / (m : ℚ) = ((a : ℚ) - v) / (m : ℚ) + (X : ℚ) / m by ring]
    linarith
  have hc : ((((Finset.Ioc a (a + X)).filter (fun n => n % m = v % m)).card : ℤ) : ℚ) ≤
      (X : ℚ) / m + 1 := by
    have : (((Finset.Ioc a (a + X)).filter (fun n => n % m = v % m)).card : ℤ) =
      max (⌊(((a + X : ℕ) : ℚ) - v) / (m : ℚ)⌋ - ⌊((a : ℚ) - v) / (m : ℚ)⌋) 0 := by
      rw [← h]; rfl
    rw [this]
    rcases le_total (⌊(((a + X : ℕ) : ℚ) - v) / (m : ℚ)⌋ - ⌊((a : ℚ) - v) / (m : ℚ)⌋) 0 with h0 | h0
    · rw [max_eq_right h0]
      have : (0 : ℚ) ≤ (X : ℚ) / m + 1 := by positivity
      simpa using this
    · rw [max_eq_left h0]; exact hd
  have hq : (((Finset.Ioc a (a + X)).filter (fun n => n % m = v % m)).card : ℚ) ≤
      (X : ℚ) / m + 1 := by exact_mod_cast hc
  have hr := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hr
  exact hr

lemma theta_q {gNP : ℕ → ℝ} [hgNP : Fact (∀ n : ℕ, gNP n = if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ))] (N0 t T V a fq q : ℕ) (ht : t ≤ T) (hT : 1 ≤ T) (hq : 1 ≤ q) :
    |∑ n ∈ Finset.Ioc N0 t,
        ((if n.Prime ∧ n % (V * q) = fq % (V * q) then (1 : ℝ) else 0) -
          (if n.Prime ∧ n % V = a % V then (1 : ℝ) else 0) / (q.totient : ℝ)) * Real.log n| ≤
      |psiI N0 t (V * q) fq - psiI N0 t V a / q.totient| +
        2 * (2 * Real.sqrt T * Real.log T) := by
  have hpt : ∀ n : ℕ,
      ((if n.Prime ∧ n % (V * q) = fq % (V * q) then (1 : ℝ) else 0) -
          (if n.Prime ∧ n % V = a % V then (1 : ℝ) else 0) / (q.totient : ℝ)) * Real.log n =
      ((if n % (V * q) = fq % (V * q) then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) -
        (if n % V = a % V then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) / (q.totient : ℝ)) -
      ((if n % (V * q) = fq % (V * q) then gNP n else 0) -
        (if n % V = a % V then gNP n else 0) / (q.totient : ℝ)) := by
    intro n
    by_cases hp : n.Prime
    · have hl : (ArithmeticFunction.vonMangoldt n : ℝ) = Real.log n :=
        ArithmeticFunction.vonMangoldt_apply_prime hp
      simp only [hp, true_and, hgNP.out, if_true, hl]
      split_ifs <;> ring
    · simp only [hp, false_and, hgNP.out, if_false]
      split_ifs <;> simp
  simp_rw [hpt]
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  obtain ⟨h1, h1'⟩ := G_bound (gNP := gNP) N0 t T (V * q) fq ht hT
  obtain ⟨h2, h2'⟩ := G_bound (gNP := gNP) N0 t T V a ht hT
  have e : ∑ n ∈ Finset.Ioc N0 t,
      (((if n % (V * q) = fq % (V * q) then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) -
        (if n % V = a % V then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) / (q.totient : ℝ)) -
      ((if n % (V * q) = fq % (V * q) then gNP n else 0) -
        (if n % V = a % V then gNP n else 0) / (q.totient : ℝ))) =
      (psiI N0 t (V * q) fq - psiI N0 t V a / q.totient) -
      ((∑ n ∈ Finset.Ioc N0 t, if n % (V * q) = fq % (V * q) then gNP n else 0) -
        (∑ n ∈ Finset.Ioc N0 t, if n % V = a % V then gNP n else 0) / (q.totient : ℝ)) := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, hpsiI.out]
  rw [e]
  set G1 := ∑ n ∈ Finset.Ioc N0 t, if n % (V * q) = fq % (V * q) then gNP n else 0
  set G2 := ∑ n ∈ Finset.Ioc N0 t, if n % V = a % V then gNP n else 0
  have h3 : G2 / q.totient ≤ G2 := div_le_self h2 hφ
  have h4 : 0 ≤ G2 / q.totient := div_nonneg h2 (by linarith)
  have h5 : |G1 - G2 / q.totient| ≤ 2 * (2 * Real.sqrt T * Real.log T) := by
    rw [abs_le]; constructor <;> linarith
  exact (abs_sub _ _).trans (add_le_add le_rfl h5)

lemma delta_eq (X s V a q : ℕ) (f : ℕ → ℕ) :
    ∑ n ∈ Finset.Ioc (X + s) (2 * X + s),
        ((if n.Prime ∧ n % (V * q) = f q % (V * q) then (1 : ℝ) else 0) -
          (if n.Prime ∧ n % V = a % V then (1 : ℝ) else 0) / (q.totient : ℝ)) =
      (((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % (V * q) = f q % (V * q))).card : ℝ) -
        (((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) / (q.totient : ℝ) := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.natCast_card_filter,
    Finset.natCast_card_filter]

lemma sum_dpi {gNP : ℕ → ℝ} [hgNP : Fact (∀ n : ℕ, gNP n = if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ))] (X s V a : ℕ) (f : ℕ → ℕ) (Q : Finset ℕ) (hX : 2 ≤ X) (hs : s ≤ X)
    (hQ : ∀ q ∈ Q, 1 ≤ q) (Mψ : ℝ)
    (hψ : ∀ t, X + s ≤ t → t ≤ 2 * X + s →
      ∑ q ∈ Q, |psiI (X + s) t (V * q) (f q) - psiI (X + s) t V a / q.totient| ≤ Mψ) :
    ∑ q ∈ Q, |(((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % (V * q) = f q % (V * q))).card : ℝ) -
        (((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) / (q.totient : ℝ)| ≤
      (Mψ + Q.card * (2 * (2 * Real.sqrt ((3 * X : ℕ) : ℝ) * Real.log ((3 * X : ℕ) : ℝ)))) /
        Real.log ((X + s : ℕ) : ℝ) := by
  have key := abel_sum Q (fun q n =>
      ((if n.Prime ∧ n % (V * q) = f q % (V * q) then (1 : ℝ) else 0) -
          (if n.Prime ∧ n % V = a % V then (1 : ℝ) else 0) / (q.totient : ℝ)))
    (X + s) (2 * X + s) (by omega) (by omega)
    (Mψ + Q.card * (2 * (2 * Real.sqrt ((3 * X : ℕ) : ℝ) * Real.log ((3 * X : ℕ) : ℝ))))
    (by
      intro t h1 h2
      calc _ ≤ ∑ q ∈ Q, (|psiI (X + s) t (V * q) (f q) - psiI (X + s) t V a / q.totient| +
              2 * (2 * Real.sqrt ((3 * X : ℕ) : ℝ) * Real.log ((3 * X : ℕ) : ℝ))) :=
            Finset.sum_le_sum fun q hq =>
              theta_q (gNP := gNP) (psiI := psiI) (X + s) t (3 * X) V a (f q) q (by omega) (by omega) (hQ q hq)
        _ ≤ _ := by
            rw [Finset.sum_add_distrib]
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact add_le_add (hψ t h1 h2) le_rfl)
  simp only [delta_eq] at key
  exact key

lemma card_prime_le (X s m b : ℕ) (hm : 0 < m) :
    (((Finset.Ioc (X + s) (2 * X + s)).filter
      (fun p => p.Prime ∧ p % m = b % m)).card : ℝ) ≤ (X : ℝ) / m + 1 := by
  refine le_trans ?_ (card_mod_le (X + s) X m b hm)
  have : 2 * X + s = X + s + X := by ring
  rw [this]
  have hc := Finset.card_le_card (s := (Finset.Ioc (X + s) (X + s + X)).filter
      (fun p => p.Prime ∧ p % m = b % m)) (t := (Finset.Ioc (X + s) (X + s + X)).filter
      (fun n => n % m = b % m)) (by
        intro p hp
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, hp.2.2⟩)
  exact_mod_cast hc

lemma triv_bound (X s V a q : ℕ) (f : ℕ → ℕ) (hV : 1 ≤ V) (hq : 1 ≤ q) (hVq : V * q ≤ X) :
    |(((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % (V * q) = f q % (V * q))).card : ℝ) -
        (((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) / (q.totient : ℝ)| ≤
      4 * X / ((V.totient : ℝ) * q.totient) := by
  have hφV : (1 : ℝ) ≤ V.totient := by exact_mod_cast Nat.totient_pos.mpr hV
  have hφq : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφV' : (V.totient : ℝ) ≤ V := by exact_mod_cast Nat.totient_le V
  have hφq' : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hV' : (1 : ℝ) ≤ V := by exact_mod_cast hV
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hVq' : (V : ℝ) * q ≤ X := by exact_mod_cast hVq
  have hm : 0 < V * q := Nat.mul_pos hV hq
  have hX0 : (0 : ℝ) ≤ X := by positivity
  have p1 := card_prime_le X s (V * q) (f q) hm
  have p2 := card_prime_le X s V a (by omega)
  set P1 := (((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % (V * q) = f q % (V * q))).card : ℝ)
  set P2 := (((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % V = a % V)).card : ℝ)
  have P1n : 0 ≤ P1 := by positivity
  have P2n : 0 ≤ P2 := by positivity
  have hD : 0 < (V.totient : ℝ) * q.totient := by positivity
  have hD1 : (V.totient : ℝ) * q.totient ≤ X := by
    calc _ ≤ (V : ℝ) * q := mul_le_mul hφV' hφq' (by linarith) (by linarith)
      _ ≤ X := hVq'
  have e1 : (1 : ℝ) ≤ X / ((V.totient : ℝ) * q.totient) := by
    rw [le_div_iff₀ hD]; linarith
  have e2 : (X : ℝ) / ((V : ℝ) * q) ≤ X / ((V.totient : ℝ) * q.totient) :=
    div_le_div_of_nonneg_left hX0 hD (mul_le_mul hφV' hφq' (by linarith) (by linarith))
  rw [Nat.cast_mul] at p1
  have hP1 : P1 ≤ 2 * X / ((V.totient : ℝ) * q.totient) := by
    have : 2 * (X : ℝ) / ((V.totient : ℝ) * q.totient) =
        X / ((V.totient : ℝ) * q.totient) + X / ((V.totient : ℝ) * q.totient) := by ring
    rw [this]; linarith
  have hP2 : P2 / q.totient ≤ 2 * X / ((V.totient : ℝ) * q.totient) := by
    have hVX : (V : ℝ) ≤ X := by nlinarith
    have a1 : (X : ℝ) / V ≤ X / V.totient :=
      div_le_div_of_nonneg_left hX0 (by linarith) hφV'
    have a2 : (1 : ℝ) ≤ X / V.totient := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have : P2 ≤ 2 * X / V.totient := by
      have : 2 * (X : ℝ) / V.totient = X / V.totient + X / V.totient := by ring
      rw [this]; linarith
    calc P2 / q.totient ≤ (2 * X / V.totient) / q.totient :=
          div_le_div_of_nonneg_right this (by linarith)
      _ = _ := by rw [div_div]
  have : 4 * (X : ℝ) / ((V.totient : ℝ) * q.totient) =
      2 * X / ((V.totient : ℝ) * q.totient) + 2 * X / ((V.totient : ℝ) * q.totient) := by ring
  rw [this, abs_le]
  have : 0 ≤ P2 / q.totient := by positivity
  constructor <;> linarith

lemma one_le_logX (X : ℕ) (hX : 3 ≤ X) : 1 ≤ Real.log (X : ℝ) := by
  have h3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

lemma Eterm_bound (X : ℕ) (L c φ : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ (X : ℝ) ^ (1 / 4 : ℝ))
    (hφ1 : 1 ≤ φ) (hφ : φ ≤ (X : ℝ) ^ (1 / 50 : ℝ)) (hX : 3 ≤ X)
    (h : 16 * Real.log (X : ℝ) ^ (L + 1) ≤ (X : ℝ) ^ (1 / 5 : ℝ)) :
    c * (2 * (2 * Real.sqrt ((3 * X : ℕ) : ℝ) * Real.log ((3 * X : ℕ) : ℝ))) ≤
      X * Real.log (X : ℝ) ^ (-L) / φ := by
  have hl1 := one_le_logX X hX
  set ℓ := Real.log (X : ℝ) with hℓ
  have h3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hs : Real.sqrt ((3 * X : ℕ) : ℝ) ≤ 2 * Real.sqrt X := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hX0.le]
    push_cast; nlinarith
  have hlg : Real.log ((3 * X : ℕ) : ℝ) ≤ 2 * ℓ := by
    push_cast
    rw [Real.log_mul (by norm_num) hX0.ne']
    have : Real.log 3 ≤ ℓ := Real.log_le_log (by norm_num) h3
    linarith
  have hsq : Real.sqrt X = (X : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow X
  have hsn : 0 ≤ Real.sqrt ((3 * X : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hlgn : 0 ≤ Real.log ((3 * X : ℕ) : ℝ) := Real.log_nonneg (by
    push_cast; linarith)
  have hp1 : c * (2 * (2 * Real.sqrt ((3 * X : ℕ) : ℝ) * Real.log ((3 * X : ℕ) : ℝ))) ≤
      (X : ℝ) ^ (1 / 4 : ℝ) * (2 * (2 * (2 * (X : ℝ) ^ (1 / 2 : ℝ)) * (2 * ℓ))) := by
    rw [← hsq]
    have : 2 * Real.sqrt ((3 * X : ℕ) : ℝ) * Real.log ((3 * X : ℕ) : ℝ) ≤
        2 * (2 * Real.sqrt X) * (2 * ℓ) :=
      mul_le_mul (by linarith) hlg hlgn (by positivity)
    calc _ ≤ c * (2 * (2 * (2 * Real.sqrt X) * (2 * ℓ))) := by
          apply mul_le_mul_of_nonneg_left _ hc0; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  rw [le_div_iff₀ (by linarith)]
  have hLpos : 0 < ℓ ^ L := Real.rpow_pos_of_pos (by linarith) L
  have h16 : 16 * ℓ ≤ (X : ℝ) ^ (1 / 5 : ℝ) * ℓ ^ (-L) := by
    rw [Real.rpow_add_one (by linarith)] at h
    rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ hLpos]
    nlinarith
  have hexp : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 50 : ℝ) *
      (X : ℝ) ^ (1 / 5 : ℝ) ≤ X := by
    rw [← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
    calc _ ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = X := Real.rpow_one _
  have hnn : 0 ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 50 : ℝ) := by positivity
  have hnl : 0 < ℓ ^ (-L) := Real.rpow_pos_of_pos (by linarith) _
  calc _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (2 * (2 * (2 * (X : ℝ) ^ (1 / 2 : ℝ)) * (2 * ℓ))) * φ :=
        mul_le_mul_of_nonneg_right hp1 (by linarith)
    _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (2 * (2 * (2 * (X : ℝ) ^ (1 / 2 : ℝ)) * (2 * ℓ))) *
          (X : ℝ) ^ (1 / 50 : ℝ) :=
        mul_le_mul_of_nonneg_left hφ (by positivity)
    _ = ((X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 50 : ℝ)) * (16 * ℓ) := by
        ring
    _ ≤ ((X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 50 : ℝ)) *
          ((X : ℝ) ^ (1 / 5 : ℝ) * ℓ ^ (-L)) := mul_le_mul_of_nonneg_left h16 hnn
    _ = ((X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 50 : ℝ) *
          (X : ℝ) ^ (1 / 5 : ℝ)) * ℓ ^ (-L) := by ring
    _ ≤ X * ℓ ^ (-L) := mul_le_mul_of_nonneg_right hexp hnl.le

lemma ev_E (L : ℝ) : ∀ᶠ X : ℕ in Filter.atTop,
    16 * Real.log (X : ℝ) ^ (L + 1) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (L + 1) (by norm_num : (0 : ℝ) < 1 / 5)).bound
    (by norm_num : (0 : ℝ) < 1 / 16)
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  filter_upwards [h2, Filter.eventually_ge_atTop 3] with X hX hX3
  have hl := one_le_logX X hX3
  have hX0 : (0 : ℝ) < X := by
    have : (3 : ℝ) ≤ X := by exact_mod_cast hX3
    linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hX
  linarith

lemma ev_log (c : ℝ) : ∀ᶠ X : ℕ in Filter.atTop, c ≤ Real.log (X : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

theorem part_ii {gNP : ℕ → ℝ} [hgNP : Fact (∀ n : ℕ, gNP n = if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ))] (hC : (∀ (r : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 3 ≤ x →
    ∑ q ∈ (Finset.Icc 1 x).filter Squarefree, ((r : ℝ) ^ (2 * q.primeFactors.card)) / q.totient ≤
      C * Real.log x ^ (r ^ 2))) :
    ∀ (r : ℕ) (A L B E K ε₀ : ℝ), 2 * A + r ^ 2 + 4 ≤ L → 0 < ε₀ → ε₀ ≤ 1 / 100 →
      (∀ᶠ X : ℕ in Filter.atTop, ∀ p₀ : ℕ, (∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) → Squarefree d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
    ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Real.log X ^ E) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
        Real.log X ^ (-K)) →
    ∀ (V a : ℕ) (f : ℕ → ℕ), 1 ≤ V → Squarefree V → (V : ℝ) ≤ (X : ℝ) ^ (2 * ε₀) →
        (∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log (X : ℝ) ^ 2) →
        (p₀.Prime → ¬ p₀ ∣ V) → Nat.Coprime a V →
        (∀ q : ℕ, 1 ≤ q → f q % V = a % V ∧ Nat.Coprime (f q) (V * q)) →
      ∀ y y' : ℕ, X ≤ y → y ≤ y' → y' ≤ 3 * X →
        ∑ q ∈ (Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter
              (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)),
          |psiI y y' (V * q) (f q) - psiI y y' V a / q.totient| ≤
          X * Real.log X ^ (-L) / V.totient) →
      ∀ᶠ X : ℕ in Filter.atTop, ∀ p₀ : ℕ, (∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) → Squarefree d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
    ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Real.log X ^ E) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
        Real.log X ^ (-K)) →
        ∀ (V s a : ℕ), 1 ≤ V → Squarefree V → (V : ℝ) ≤ (X : ℝ) ^ (2 * ε₀) →
          (∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log (X : ℝ) ^ 2) →
          (p₀.Prime → ¬ p₀ ∣ V) → s ≤ X → Nat.Coprime a V →
          ∀ f : ℕ → ℕ, (∀ q : ℕ, 1 ≤ q → f q % V = a % V ∧ Nat.Coprime (f q) (V * q)) →
            ∑ q ∈ (Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter
              (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)),
              (r : ℝ) ^ q.primeFactors.card *
                |(((Finset.Ioc (X + s) (2 * X + s)).filter
                    (fun p => p.Prime ∧ p % (V * q) = f q % (V * q))).card : ℝ) -
                  (((Finset.Ioc (X + s) (2 * X + s)).filter
                    (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) / (q.totient : ℝ)| ≤
              (X : ℝ) / ((V.totient : ℝ) * Real.log (X : ℝ) ^ A) := by
  intro r A L B E K ε₀ hL hε0 hε1 hPt
  obtain ⟨Cc, hC0, hCb⟩ := hC r
  filter_upwards [hPt, ev_E L, ev_log (8 * Cc), Filter.eventually_ge_atTop 81] with
    X hP h2 h3 h81
  intro p₀ hZ V s a hV1 hVsq hVle hVp hp₀ hs ha f hf
  have hX3 : 3 ≤ X := by omega
  have hl1 := one_le_logX X hX3
  set ℓ := Real.log (X : ℝ) with hℓ
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hX0 : (0 : ℝ) < X := by linarith
  set xx := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ with hxx
  have hx3 : 3 ≤ xx := by
    rw [hxx, Nat.le_floor_iff (by positivity)]
    have : (81 : ℝ) ≤ X := by exact_mod_cast h81
    calc ((3 : ℕ) : ℝ) = (81 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [show (81 : ℝ) = 3 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) this (by norm_num)
  have hxle : (xx : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  set Q := (Finset.Icc 1 xx).filter
    (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)) with hQ
  have hQ1 : ∀ q ∈ Q, 1 ≤ q := fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hQx : ∀ q ∈ Q, q ≤ xx := fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
  have hcard : (Q.card : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    refine le_trans ?_ hxle
    have : Q.card ≤ xx := by
      have := Finset.card_le_card (Finset.filter_subset
        (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)) (Finset.Icc 1 xx))
      simpa using this
    exact_mod_cast this
  have hV50 : (V : ℝ) ≤ (X : ℝ) ^ (1 / 50 : ℝ) :=
    hVle.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  have hφ1 : (1 : ℝ) ≤ V.totient := by exact_mod_cast Nat.totient_pos.mpr hV1
  have hφle : (V.totient : ℝ) ≤ V := by exact_mod_cast Nat.totient_le V
  have hφpos : (0 : ℝ) < V.totient := by linarith
  -- S1
  have S1 : ∑ q ∈ Q, |(((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % (V * q) = f q % (V * q))).card : ℝ) -
        (((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) / (q.totient : ℝ)| ≤
      2 * (X * ℓ ^ (-L) / V.totient) / ℓ := by
    have e1 := sum_dpi (gNP := gNP) (psiI := psiI) X s V a f Q (by omega) hs hQ1 (X * ℓ ^ (-L) / V.totient) (by
      intro t ht1 ht2
      exact hP p₀ hZ V a f hV1 hVsq hVle hVp hp₀ ha hf (X + s) t (by omega) ht1 (by omega))
    have e2 := Eterm_bound X L Q.card V.totient (by positivity) hcard hφ1 (hφle.trans hV50)
      hX3 h2
    have hlogN : ℓ ≤ Real.log ((X + s : ℕ) : ℝ) :=
      Real.log_le_log hX0 (by push_cast; have : (0 : ℝ) ≤ s := by positivity
                              linarith)
    refine e1.trans ?_
    calc _ ≤ (X * ℓ ^ (-L) / V.totient + X * ℓ ^ (-L) / V.totient) / Real.log ((X + s : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (add_le_add le_rfl e2) (by linarith)
      _ ≤ (X * ℓ ^ (-L) / V.totient + X * ℓ ^ (-L) / V.totient) / ℓ :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hlogN
      _ = _ := by ring
  set Δ : ℕ → ℝ := fun q => |(((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % (V * q) = f q % (V * q))).card : ℝ) -
        (((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) / (q.totient : ℝ)| with hΔ
  have hΔ0 : ∀ q, 0 ≤ Δ q := fun q => abs_nonneg _
  -- S2
  have hVq : ∀ q ∈ Q, V * q ≤ X := by
    intro q hq
    have h1 : (q : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := (by exact_mod_cast hQx q hq : (q : ℝ) ≤ xx).trans hxle
    have : (V : ℝ) * q ≤ X := by
      calc (V : ℝ) * q ≤ (X : ℝ) ^ (1 / 50 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul hV50 h1 (by positivity) (by positivity)
        _ = (X : ℝ) ^ (1 / 50 + 1 / 4 : ℝ) := (Real.rpow_add hX0 _ _).symm
        _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = X := Real.rpow_one _
    exact_mod_cast this
  have S2 : ∑ q ∈ Q, (r : ℝ) ^ (2 * q.primeFactors.card) * Δ q ≤
      4 * X / V.totient * (Cc * ℓ ^ (r ^ 2)) := by
    have step : ∀ q ∈ Q, (r : ℝ) ^ (2 * q.primeFactors.card) * Δ q ≤
        4 * X / V.totient * ((r : ℝ) ^ (2 * q.primeFactors.card) / q.totient) := by
      intro q hq
      have := triv_bound X s V a q f hV1 (hQ1 q hq) (hVq q hq)
      have h0 : 0 ≤ (r : ℝ) ^ (2 * q.primeFactors.card) := by positivity
      calc _ ≤ (r : ℝ) ^ (2 * q.primeFactors.card) * (4 * X / ((V.totient : ℝ) * q.totient)) :=
            mul_le_mul_of_nonneg_left this h0
        _ = _ := by rw [div_mul_div_comm]; ring
    refine (Finset.sum_le_sum step).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : ∑ q ∈ Q, (r : ℝ) ^ (2 * q.primeFactors.card) / q.totient ≤
        ∑ q ∈ (Finset.Icc 1 xx).filter Squarefree,
          (r : ℝ) ^ (2 * q.primeFactors.card) / q.totient := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => by positivity)
      intro q hq
      rw [hQ, Finset.mem_filter] at hq
      rw [Finset.mem_filter]
      exact ⟨hq.1, hq.2.1⟩
    refine hsub.trans ((hCb xx hx3).trans ?_)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (by
      have : (3 : ℝ) ≤ xx := by exact_mod_cast hx3
      linarith)) ?_ _) hC0.le
    rw [hℓ]
    exact Real.log_le_log (by have : (3 : ℝ) ≤ xx := by exact_mod_cast hx3
                              linarith) (hxle.trans (by
      calc (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = X := Real.rpow_one _))
  -- Cauchy-Schwarz
  have CS := Finset.sum_mul_sq_le_sq_mul_sq Q (fun q => (r : ℝ) ^ q.primeFactors.card * Real.sqrt (Δ q))
    (fun q => Real.sqrt (Δ q))
  have hl : ∑ q ∈ Q, (r : ℝ) ^ q.primeFactors.card * Δ q =
      ∑ q ∈ Q, ((r : ℝ) ^ q.primeFactors.card * Real.sqrt (Δ q)) * Real.sqrt (Δ q) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_assoc, Real.mul_self_sqrt (hΔ0 q)]
  have hm : ∑ q ∈ Q, ((r : ℝ) ^ q.primeFactors.card * Real.sqrt (Δ q)) ^ 2 =
      ∑ q ∈ Q, (r : ℝ) ^ (2 * q.primeFactors.card) * Δ q := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_pow, Real.sq_sqrt (hΔ0 q), pow_mul']
  have hn : ∑ q ∈ Q, Real.sqrt (Δ q) ^ 2 = ∑ q ∈ Q, Δ q := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Real.sq_sqrt (hΔ0 q)]
  rw [← hl, hm, hn] at CS
  -- final
  set S := ∑ q ∈ Q, (r : ℝ) ^ q.primeFactors.card * Δ q with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun q _ => by have := hΔ0 q; positivity
  have hS1n : 0 ≤ ∑ q ∈ Q, Δ q := Finset.sum_nonneg fun q _ => hΔ0 q
  have hS2n : 0 ≤ ∑ q ∈ Q, (r : ℝ) ^ (2 * q.primeFactors.card) * Δ q :=
    Finset.sum_nonneg fun q _ => by have := hΔ0 q; positivity
  have hlpos : 0 < ℓ := by linarith
  have hpow : ℓ ^ (r ^ 2) * ℓ ^ (-L) * (ℓ ^ A) ^ 2 ≤ 1 := by
    rw [← Real.rpow_natCast ℓ (r ^ 2), ← Real.rpow_natCast (ℓ ^ A) 2, ← Real.rpow_mul hlpos.le,
      ← Real.rpow_add hlpos, ← Real.rpow_add hlpos]
    apply Real.rpow_le_one_of_one_le_of_nonpos hl1
    push_cast
    linarith
  have hT0 : 0 ≤ (X : ℝ) / ((V.totient : ℝ) * ℓ ^ A) := by
    have := Real.rpow_pos_of_pos hlpos A
    positivity
  have hSS : S ^ 2 ≤ ((X : ℝ) / ((V.totient : ℝ) * ℓ ^ A)) ^ 2 := by
    refine CS.trans ?_
    have hAp := Real.rpow_pos_of_pos hlpos A
    have hLp := Real.rpow_pos_of_pos hlpos (-L)
    have hrp : 0 < ℓ ^ (r ^ 2) := by positivity
    calc _ ≤ (4 * X / V.totient * (Cc * ℓ ^ (r ^ 2))) * (2 * (X * ℓ ^ (-L) / V.totient) / ℓ) :=
          mul_le_mul S2 S1 hS1n (by positivity)
      _ = ((X : ℝ) / V.totient) ^ 2 * (8 * Cc * (ℓ ^ (r ^ 2) * ℓ ^ (-L)) / ℓ) := by ring
      _ ≤ ((X : ℝ) / V.totient) ^ 2 * (1 / (ℓ ^ A) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ hlpos (by positivity)]
          have : 8 * Cc * (ℓ ^ (r ^ 2) * ℓ ^ (-L)) * (ℓ ^ A) ^ 2 ≤ 8 * Cc * 1 := by
            have := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 8 * Cc)
            nlinarith [this]
          nlinarith
      _ = _ := by field_simp
  exact le_of_sq_le_sq hSS hT0

/-- Final glue: (∀ (r : ℕ) (A : ℝ), ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 100 ∧
    ∀ᶠ X : ℕ in Filter.atTop, ∃ p₀ : ℕ,
      ∀ (V s a : ℕ), 1 ≤ V → Squarefree V → (V : ℝ) ≤ (X : ℝ) ^ (2 * ε₀) →
        (∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log (X : ℝ) ^ 2) →
        (p₀.Prime → ¬ p₀ ∣ V) → s ≤ X → Nat.Coprime a V →
        (X : ℝ) / (2 * (V.totient : ℝ) * Real.log (X : ℝ)) ≤
          (((Finset.Ioc (X + s) (2 * X + s)).filter
            (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) ∧
        ∀ f : ℕ → ℕ, (∀ q : ℕ, 1 ≤ q → f q % V = a % V ∧ Nat.Coprime (f q) (V * q)) →
          ∑ q ∈ (Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter
              (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)),
            (r : ℝ) ^ q.primeFactors.card *
              |(((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % (V * q) = f q % (V * q))).card : ℝ) -
                (((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) / (q.totient : ℝ)| ≤
            (X : ℝ) / ((V.totient : ℝ) * Real.log (X : ℝ) ^ A)) from ZS, part (i), P_theta and part (ii). -/
theorem HA_glue {gNP : ℕ → ℝ} [hgNP : Fact (∀ n : ℕ, gNP n = if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ))] (hZS : (∀ B E : ℝ, 1 ≤ B → 1 ≤ E → ∃ c D : ℝ, 0 < c ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 / 100 →
      ∀ᶠ X : ℕ in Filter.atTop, ∃ p₀ : ℕ, (∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) → Squarefree d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
    ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Real.log X ^ E) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
        Real.log X ^ (-(c / ε₀ - D))))) (hPi : (∀ (B E K ε₀ : ℝ), 2 ≤ B → 2 ≤ E → 2 ≤ K → 0 < ε₀ → ε₀ ≤ 1 / 100 →
      ∀ᶠ X : ℕ in Filter.atTop, ∀ p₀ : ℕ, (∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) → Squarefree d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
    ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Real.log X ^ E) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
        Real.log X ^ (-K)) →
        ∀ (V s a : ℕ), 1 ≤ V → Squarefree V → (V : ℝ) ≤ (X : ℝ) ^ (2 * ε₀) →
          (∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log (X : ℝ) ^ 2) →
          (p₀.Prime → ¬ p₀ ∣ V) → s ≤ X → Nat.Coprime a V →
          (X : ℝ) / (2 * (V.totient : ℝ) * Real.log (X : ℝ)) ≤
            (((Finset.Ioc (X + s) (2 * X + s)).filter
              (fun p => p.Prime ∧ p % V = a % V)).card : ℝ))) (hC : (∀ (r : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 3 ≤ x →
    ∑ q ∈ (Finset.Icc 1 x).filter Squarefree, ((r : ℝ) ^ (2 * q.primeFactors.card)) / q.totient ≤
      C * Real.log x ^ (r ^ 2)))
    (hPt : ∀ L B E K ε₀ : ℝ, 1 ≤ L → L + 9 ≤ B → L + 6 ≤ E → 2 * L + 16 ≤ K → 0 < ε₀ → ε₀ ≤ 1 / 100 →
      (∀ᶠ X : ℕ in Filter.atTop, ∀ p₀ : ℕ, (∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) → Squarefree d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
    ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Real.log X ^ E) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
        Real.log X ^ (-K)) →
    ∀ (V a : ℕ) (f : ℕ → ℕ), 1 ≤ V → Squarefree V → (V : ℝ) ≤ (X : ℝ) ^ (2 * ε₀) →
        (∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log (X : ℝ) ^ 2) →
        (p₀.Prime → ¬ p₀ ∣ V) → Nat.Coprime a V →
        (∀ q : ℕ, 1 ≤ q → f q % V = a % V ∧ Nat.Coprime (f q) (V * q)) →
      ∀ y y' : ℕ, X ≤ y → y ≤ y' → y' ≤ 3 * X →
        ∑ q ∈ (Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter
              (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)),
          |psiI y y' (V * q) (f q) - psiI y y' V a / q.totient| ≤
          X * Real.log X ^ (-L) / V.totient)) : (∀ (r : ℕ) (A : ℝ), ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 100 ∧
    ∀ᶠ X : ℕ in Filter.atTop, ∃ p₀ : ℕ,
      ∀ (V s a : ℕ), 1 ≤ V → Squarefree V → (V : ℝ) ≤ (X : ℝ) ^ (2 * ε₀) →
        (∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log (X : ℝ) ^ 2) →
        (p₀.Prime → ¬ p₀ ∣ V) → s ≤ X → Nat.Coprime a V →
        (X : ℝ) / (2 * (V.totient : ℝ) * Real.log (X : ℝ)) ≤
          (((Finset.Ioc (X + s) (2 * X + s)).filter
            (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) ∧
        ∀ f : ℕ → ℕ, (∀ q : ℕ, 1 ≤ q → f q % V = a % V ∧ Nat.Coprime (f q) (V * q)) →
          ∑ q ∈ (Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter
              (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)),
            (r : ℝ) ^ q.primeFactors.card *
              |(((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % (V * q) = f q % (V * q))).card : ℝ) -
                (((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) / (q.totient : ℝ)| ≤
            (X : ℝ) / ((V.totient : ℝ) * Real.log (X : ℝ) ^ A)) := by
  intro r A
  obtain ⟨Cc, hC0, _⟩ := hC r
  have hr0 : (0 : ℝ) ≤ (r : ℝ) ^ 2 := by positivity
  set L : ℝ := 2 * |A| + (r : ℝ) ^ 2 + 4 with hLdef
  have hAabs : A ≤ |A| := le_abs_self A
  have hAabs0 : 0 ≤ |A| := abs_nonneg A
  have hL1 : 1 ≤ L := by rw [hLdef]; linarith
  have hLA : 2 * A + (r : ℝ) ^ 2 + 4 ≤ L := by rw [hLdef]; linarith
  obtain ⟨c, D, hc, hzs⟩ := hZS (L + 9) (L + 6) (by linarith) (by linarith)
  set K : ℝ := 2 * L + 16 with hK
  have hK2 : 2 ≤ K := by rw [hK]; linarith
  have hM : 0 < K + |D| + 1 := by have := abs_nonneg D; linarith
  set ε₀ : ℝ := min (1 / 100) (c / (K + |D| + 1)) with hε
  have hε0 : 0 < ε₀ := lt_min (by norm_num) (div_pos hc hM)
  have hε1 : ε₀ ≤ 1 / 100 := min_le_left _ _
  have hε2 : ε₀ ≤ c / (K + |D| + 1) := min_le_right _ _
  have hcK : K ≤ c / ε₀ - D := by
    have h1 : K + |D| + 1 ≤ c / ε₀ := by
      rw [le_div_iff₀ hε0]
      have := (le_div_iff₀ hM).mp (by simpa using hε2 : ε₀ ≤ c / (K + |D| + 1))
      linarith
    have := le_abs_self D
    linarith
  refine ⟨ε₀, hε0, hε1, ?_⟩
  have h1 := hzs ε₀ hε0 hε1
  have h2 := hPi (L + 9) (L + 6) K ε₀ (by linarith) (by linarith) hK2 hε0 hε1
  have h3 := part_ii (gNP := gNP) (psiI := psiI) hC r A L (L + 9) (L + 6) K ε₀ hLA hε0 hε1
    (hPt L (L + 9) (L + 6) K ε₀ hL1 le_rfl le_rfl le_rfl hε0 hε1)
  filter_upwards [h1, h2, h3, Filter.eventually_ge_atTop 3] with X hX1 hX2 hX3 hXge
  obtain ⟨p₀, hz⟩ := hX1
  have hl1 := one_le_logX X hXge
  have hz' : (∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) → Squarefree d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log X ^ (L + 9)) → (p₀.Prime → ¬ p₀ ∣ d) →
    ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Real.log X ^ (L + 6)) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
        Real.log X ^ (-K)) := by
    intro d inst hd hsq hpr hp S hS
    refine (hz d hd hsq hpr hp S hS).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
  refine ⟨p₀, ?_⟩
  intro V s a hV1 hVsq hVle hVp hp₀ hs ha
  exact ⟨hX2 p₀ hz' V s a hV1 hVsq hVle hVp hp₀ hs ha,
    fun f hf => hX3 p₀ hz' V s a hV1 hVsq hVle hVp hp₀ hs ha f hf⟩

end
end Pg

end Qg

-- ===== part W7p =====
namespace Qp

open Classical

namespace Pp

section
variable {psiI : ℕ → ℕ → ℕ → ℕ → ℝ} [hpsiI : Fact (∀ y y' m b : ℕ, psiI y y' m b =
  ∑ n ∈ Finset.Ioc y y', if n % m = b % m then (ArithmeticFunction.vonMangoldt n : ℝ) else 0)]
variable {thW : (ℕ → ℝ) → ℕ → ℕ → ℝ} [hth : Fact (∀ (W : ℕ → ℝ) (m b : ℕ), thW W m b =
  ∑' n : ℕ, if n % m = b % m then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0)]

variable {gW : ℝ → ℝ → ℝ → ℕ → ℝ} {wW : ℝ → ℝ → ℝ → ℂ → ℂ}


lemma psiI_nonneg (y y' m b : ℕ) : 0 ≤ psiI y y' m b := by
  simp only [hpsiI.out]
  apply Finset.sum_nonneg
  intro n _
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

lemma psiI_add (y z y' m b : ℕ) (h1 : y ≤ z) (h2 : z ≤ y') :
    psiI y y' m b = psiI y z m b + psiI z y' m b := by
  simp only [hpsiI.out]
  rw [Finset.sum_Ioc_consecutive _ h1 h2]

lemma vm_le_self (n : ℕ) : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_self (by positivity))

lemma psiI_le_sq (y y' m b : ℕ) : psiI y y' m b ≤ (y' : ℝ) * y' := by
  simp only [hpsiI.out]
  calc (∑ n ∈ Finset.Ioc y y', if n % m = b % m then (ArithmeticFunction.vonMangoldt n : ℝ) else 0)
      ≤ ∑ n ∈ Finset.Ioc y y', (y' : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_Ioc] at hn
        split_ifs
        · exact (vm_le_self n).trans (by exact_mod_cast hn.2)
        · positivity
    _ = ((y' - y : ℕ) : ℝ) * y' := by simp
    _ ≤ (y' : ℝ) * y' := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le _ _

lemma card_prog (y y' m b : ℕ) (hm : 0 < m) (hyy : y ≤ y') :
    (((Finset.Ioc y y').filter (fun n => n % m = b % m)).card : ℝ) ≤ ((y' : ℝ) - y) / m + 2 := by
  have hcard : ((Finset.Ioc y y').filter (fun n => n % m = b % m)).card ≤
      (Finset.Icc (y / m) (y' / m)).card := by
    apply Finset.card_le_card_of_injOn (fun n => n / m)
    · intro n hn
      simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hn
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨Nat.div_le_div_right hn.1.1.le, Nat.div_le_div_right hn.1.2⟩
    · intro n1 hn1 n2 hn2 h12
      simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hn1 hn2
      have e1 := Nat.div_add_mod n1 m
      have e2 := Nat.div_add_mod n2 m
      simp only at h12
      rw [h12, hn1.2, ← hn2.2] at e1
      omega
  have hle : y / m ≤ y' / m := Nat.div_le_div_right hyy
  rw [Nat.card_Icc] at hcard
  have h2 : (((Finset.Ioc y y').filter (fun n => n % m = b % m)).card : ℝ) ≤ ((y' / m + 1 - y / m : ℕ) : ℝ) := by
    exact_mod_cast hcard
  refine h2.trans ?_
  rw [Nat.cast_sub (by omega)]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have a1 : ((y' / m : ℕ) : ℝ) ≤ (y' : ℝ) / m := Nat.cast_div_le
  have a2 : (y : ℝ) / m < ((y / m : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hm']
    have e := Nat.div_add_mod y m
    have e3 := Nat.mod_lt y hm
    have : (y : ℝ) < m * ((y / m : ℕ) : ℝ) + m := by
      have : y < m * (y / m) + m := by omega
      exact_mod_cast this
    nlinarith
  push_cast
  have : ((y' : ℝ) - y) / m = (y' : ℝ) / m - (y : ℝ) / m := by ring
  rw [this]
  linarith

lemma psiI_trivial (y y' m b : ℕ) (hm : 0 < m) (hyy : y ≤ y') :
    psiI y y' m b ≤ Real.log y' * (((y' : ℝ) - y) / m + 2) := by
  simp only [hpsiI.out]
  rw [← Finset.sum_filter]
  have : ∀ n ∈ (Finset.Ioc y y').filter (fun n => n % m = b % m),
      (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log y' := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
    · exact_mod_cast (by omega : 0 < n)
    · exact_mod_cast hn.1.2
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hl : 0 ≤ Real.log y' := by
    rcases Nat.eq_zero_or_pos y' with h | h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast h)
  rw [mul_comm (Real.log (y' : ℝ))]
  exact mul_le_mul_of_nonneg_right (card_prog y y' m b hm hyy) hl

lemma thW_summ (W : ℕ → ℝ) (h0 : ∀ n, 0 ≤ W n)
    (hs : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * W n)) (m b : ℕ) :
    Summable (fun n : ℕ => if n % m = b % m then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · split_ifs
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (h0 n)
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (h0 n)

lemma thW_up (y y' m b : ℕ) (W : ℕ → ℝ) (ε : ℝ) (h0 : ∀ n, 0 ≤ W n)
    (hs : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * W n))
    (hI : ∀ n ∈ Finset.Ioc y y', 1 - ε ≤ W n) :
    (1 - ε) * psiI y y' m b ≤ thW W m b := by
  simp only [hpsiI.out, hth.out]
  rw [Finset.mul_sum]
  refine le_trans ?_ (Summable.sum_le_tsum (Finset.Ioc y y') (fun n _ => ?_) (thW_summ W h0 hs m b))
  · apply Finset.sum_le_sum
    intro n hn
    split_ifs
    · rw [mul_comm (1 - ε)]
      exact mul_le_mul_of_nonneg_left (hI n hn) ArithmeticFunction.vonMangoldt_nonneg
    · simp
  · split_ifs
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (h0 n)
    · exact le_rfl

lemma thW_low (y y' m b : ℕ) (W : ℕ → ℝ) (h0 : ∀ n, 0 ≤ W n) (h1 : ∀ n, W n ≤ 1)
    (hs : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * W n))
    (D : ℝ) (hD : 0 ≤ D)
    (hout : ∀ n : ℕ, 1 ≤ n → n ∉ Finset.Ioc y y' →
      (ArithmeticFunction.vonMangoldt n : ℝ) * W n ≤ D / (n : ℝ) ^ 2) :
    thW W m b ≤ psiI y y' m b + 3 * D := by
  set g1 : ℕ → ℝ := fun n => if n ∈ Finset.Ioc y y' then
      (if n % m = b % m then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) else 0 with hg1
  have hg1s : Summable g1 := by
    apply summable_of_ne_finset_zero (s := Finset.Ioc y y')
    intro n hn
    simp only [hg1]; rw [if_neg hn]
  have hg1t : ∑' n, g1 n = psiI y y' m b := by
    rw [tsum_eq_sum (s := Finset.Ioc y y') (fun n hn => by simp only [hg1]; rw [if_neg hn])]
    simp only [hpsiI.out]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [hg1]; rw [if_pos hn]
  have hz : Summable (fun n : ℕ => D * (1 / (n : ℝ) ^ 2)) :=
    hasSum_zeta_two.summable.mul_left D
  have hzt : ∑' n : ℕ, D * (1 / (n : ℝ) ^ 2) = D * (Real.pi ^ 2 / 6) := by
    rw [tsum_mul_left, hasSum_zeta_two.tsum_eq]
  have hpt : ∀ n : ℕ, (if n % m = b % m then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0)
      ≤ g1 n + D * (1 / (n : ℝ) ^ 2) := by
    intro n
    have hd : 0 ≤ D * (1 / (n : ℝ) ^ 2) := by positivity
    have hg0 : 0 ≤ g1 n := by
      simp only [hg1]; split_ifs
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
      · exact le_rfl
    by_cases hc : n % m = b % m
    · rw [if_pos hc]
      by_cases hn : n ∈ Finset.Ioc y y'
      · have : g1 n = (ArithmeticFunction.vonMangoldt n : ℝ) := by simp only [hg1]; rw [if_pos hn, if_pos hc]
        rw [this]
        have := mul_le_mul_of_nonneg_left (h1 n) (ArithmeticFunction.vonMangoldt_nonneg (n := n))
        linarith
      · rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simpa using hg0
        · have := hout n h hn
          have e : D * (1 / (n : ℝ) ^ 2) = D / (n : ℝ) ^ 2 := by ring
          rw [e]; linarith
    · rw [if_neg hc]; linarith
  have hfs := thW_summ W h0 hs m b
  have := Summable.tsum_le_tsum hpt hfs (hg1s.add hz)
  rw [Summable.tsum_add hg1s hz, hg1t, hzt] at this
  simp only [hth.out]
  have hp : Real.pi ^ 2 / 6 ≤ 3 := by
    have := Real.pi_le_four; have := Real.pi_pos; nlinarith
  have : D * (Real.pi ^ 2 / 6) ≤ 3 * D := by nlinarith
  linarith

lemma abs_E_le (P1 P0 Tp1 Tp0 Tm1 Tm0 r e1 e2 : ℝ) (hr : 1 ≤ r) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (h1 : Tm1 ≤ P1 + e2) (h2 : P1 ≤ Tp1 + e1) (h3 : Tm0 ≤ P0 + e2) (h4 : P0 ≤ Tp0 + e1) :
    |P1 - P0 / r| ≤ |Tp1 - Tp0 / r| + |Tm1 - Tm0 / r| + |Tp0 - Tm0| / r + e1 + e2 := by
  have hr0 : 0 < r := by linarith
  have a1 : (Tm0 - e2) / r ≤ P0 / r := div_le_div_of_nonneg_right (by linarith) hr0.le
  have a2 : P0 / r ≤ (Tp0 + e1) / r := div_le_div_of_nonneg_right (by linarith) hr0.le
  have b1 : e2 / r ≤ e2 := div_le_self he2 hr
  have b2 : e1 / r ≤ e1 := div_le_self he1 hr
  have c1 : (Tp0 - Tm0) / r ≤ |Tp0 - Tm0| / r := div_le_div_of_nonneg_right (le_abs_self _) hr0.le
  have c2 : -(Tp0 - Tm0) / r ≤ |Tp0 - Tm0| / r := div_le_div_of_nonneg_right (neg_le_abs _) hr0.le
  have s1 : (Tm0 - e2) / r = Tm0 / r - e2 / r := sub_div _ _ _
  have s2 : (Tp0 + e1) / r = Tp0 / r + e1 / r := add_div _ _ _
  have s3 : (Tp0 - Tm0) / r = Tp0 / r - Tm0 / r := sub_div _ _ _
  have s4 : -(Tp0 - Tm0) / r = -(Tp0 / r - Tm0 / r) := by rw [neg_div, s3]
  have d1 := le_abs_self (Tp1 - Tp0 / r)
  have d2 := neg_abs_le (Tp1 - Tp0 / r)
  have d3 := le_abs_self (Tm1 - Tm0 / r)
  have d4 := neg_abs_le (Tm1 - Tm0 / r)
  rw [abs_le]
  constructor <;> linarith

lemma minus_out (X y y' : ℕ) (Δ h : ℝ) (W : ℕ → ℝ) (hX : 2 ≤ X) (hy3 : y' ≤ 3 * X) (hyy : y ≤ y')
    (hΔ0 : 0 < Δ) (hΔl : Δ ≤ Real.log X) (hh : 0 < h)
    (hhd : Δ ^ 2 / (2 * h ^ 2) = 8 * Real.log X)
    (hy0 : 0 < y)
    (hW3 : ∀ n : ℕ, y' * Real.exp (-Δ) ≤ n →
      W n ≤ Real.exp (-(Real.log n - Real.log (y' * Real.exp (-Δ))) ^ 2 / (2 * h ^ 2)))
    (hW4 : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y * Real.exp Δ →
      W n ≤ Real.exp (-(Real.log (y * Real.exp Δ) - Real.log n) ^ 2 / (2 * h ^ 2)))
    (hW0 : ∀ n, 0 ≤ W n) :
    ∀ n : ℕ, 1 ≤ n → n ∉ Finset.Ioc y y' →
      (ArithmeticFunction.vonMangoldt n : ℝ) * W n ≤ (64 * ((X : ℝ) ^ 2)⁻¹) / (n : ℝ) ^ 2 := by
  intro n hn1 hn
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hlg : 0 < Real.log X := Real.log_pos (by linarith)
  have hexp8 : Real.exp (8 * Real.log X) = (X : ℝ) ^ 8 := by
    rw [show 8 * Real.log X = ((8 : ℕ) : ℝ) * Real.log X by norm_num, Real.exp_nat_mul, Real.exp_log hX0]
  have hexp5 : Real.exp (5 * Real.log X) = (X : ℝ) ^ 5 := by
    rw [show 5 * Real.log X = ((5 : ℕ) : ℝ) * Real.log X by norm_num, Real.exp_nat_mul, Real.exp_log hX0]
  -- reduce to n^3 * W n ≤ D
  suffices hmain : (n : ℝ) ^ 3 * W n ≤ 64 * ((X : ℝ) ^ 2)⁻¹ by
    have h1 : (ArithmeticFunction.vonMangoldt n : ℝ) * W n ≤ (n : ℝ) * W n :=
      mul_le_mul_of_nonneg_right (vm_le_self n) (hW0 n)
    refine h1.trans ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
  rcases hn with hn | hn
  · -- n ≤ y
    have hny : (n : ℝ) ≤ y := by exact_mod_cast hn
    have hya : (n : ℝ) ≤ y * Real.exp Δ := by
      have : (1 : ℝ) ≤ Real.exp Δ := Real.one_le_exp hΔ0.le
      have hy : (0 : ℝ) ≤ y := by positivity
      nlinarith
    have h4 := hW4 n hn1 hya
    have hlog : Δ ≤ Real.log (y * Real.exp Δ) - Real.log n := by
      have hy' : (0 : ℝ) < y := by exact_mod_cast hy0
      rw [Real.log_mul hy'.ne' (Real.exp_pos _).ne', Real.log_exp]
      have : Real.log n ≤ Real.log y := Real.log_le_log hn0 hny
      linarith
    have hsq : Δ ^ 2 ≤ (Real.log (y * Real.exp Δ) - Real.log n) ^ 2 := by
      nlinarith
    have hexp : W n ≤ Real.exp (-(8 * Real.log X)) := by
      refine h4.trans (Real.exp_le_exp.mpr ?_)
      rw [neg_div, neg_le_neg_iff, ← hhd]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    have hn3 : (n : ℝ) ^ 3 ≤ 27 * (X : ℝ) ^ 3 := by
      have hy3' : (y : ℝ) ≤ 3 * X := by
        have : (y : ℝ) ≤ y' := by exact_mod_cast hyy
        have : (y' : ℝ) ≤ 3 * X := by exact_mod_cast hy3
        linarith
      have : (n : ℝ) ≤ 3 * X := hny.trans hy3'
      calc (n : ℝ) ^ 3 ≤ (3 * (X : ℝ)) ^ 3 := by gcongr
        _ = 27 * (X : ℝ) ^ 3 := by ring
    have hε : Real.exp (-(8 * Real.log X)) = ((X : ℝ) ^ 8)⁻¹ := by
      rw [Real.exp_neg, hexp8]
    rw [hε] at hexp
    calc (n : ℝ) ^ 3 * W n ≤ (27 * (X : ℝ) ^ 3) * ((X : ℝ) ^ 8)⁻¹ := by
          apply mul_le_mul hn3 hexp (hW0 n) (by positivity)
      _ ≤ 64 * ((X : ℝ) ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : (1 : ℝ) ≤ (X : ℝ) ^ 3 := one_le_pow₀ (by linarith)
          nlinarith [pow_pos hX0 3, pow_pos hX0 8, pow_pos hX0 5, pow_pos hX0 2]
  · -- y' < n
    have hny : (y' : ℝ) < n := by exact_mod_cast hn
    have hy'0 : (0 : ℝ) < y' := by
      have : (0 : ℝ) < y := by exact_mod_cast hy0
      have : (y : ℝ) ≤ y' := by exact_mod_cast hyy
      linarith
    set b := (y' : ℝ) * Real.exp (-Δ) with hb
    have hbpos : 0 < b := by positivity
    have hble : b ≤ y' := by
      have : Real.exp (-Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
    have hbn : b ≤ n := hble.trans hny.le
    have h3 := hW3 n hbn
    set s := Real.log n - Real.log b with hs
    have hslog : Δ ≤ s := by
      rw [hs, hb, Real.log_mul hy'0.ne' (Real.exp_pos _).ne', Real.log_exp]
      have : Real.log y' ≤ Real.log n := Real.log_le_log hy'0 hny.le
      linarith
    have hsΔ : 0 < s := by linarith
    have hnb : (n : ℝ) = b * Real.exp s := by
      rw [hs, Real.exp_sub, Real.exp_log hn0, Real.exp_log hbpos]; field_simp
    have hb3 : b ≤ 3 * X := by
      have : (y' : ℝ) ≤ 3 * X := by exact_mod_cast hy3
      linarith
    have hn3 : (n : ℝ) ^ 3 ≤ 27 * (X : ℝ) ^ 3 * Real.exp (3 * s) := by
      rw [hnb, mul_pow, ← Real.exp_nat_mul]
      have : b ^ 3 ≤ (3 * (X : ℝ)) ^ 3 := by gcongr
      calc b ^ 3 * Real.exp (((3 : ℕ) : ℝ) * s) ≤ (3 * (X : ℝ)) ^ 3 * Real.exp (3 * s) := by
            apply mul_le_mul_of_nonneg_right this (Real.exp_pos _).le |>.trans_eq
            norm_num
        _ = 27 * (X : ℝ) ^ 3 * Real.exp (3 * s) := by ring
    -- exponent estimate
    set σ := s / Δ with hσ
    have hσ1 : 1 ≤ σ := by rw [hσ, le_div_iff₀ hΔ0]; linarith
    have hsσ : s = σ * Δ := by rw [hσ]; field_simp
    have hs2 : s ^ 2 / (2 * h ^ 2) = σ ^ 2 * (8 * Real.log X) := by
      rw [← hhd, hsσ]; field_simp
    have hexpo : 3 * s - s ^ 2 / (2 * h ^ 2) ≤ -(5 * Real.log X) := by
      rw [hs2, hsσ]
      nlinarith [mul_nonneg (sub_nonneg.mpr hσ1) hlg.le, mul_nonneg (mul_nonneg (sub_nonneg.mpr hσ1) (by linarith : (0:ℝ) ≤ σ)) hlg.le,
        mul_nonneg (by linarith : (0:ℝ) ≤ σ) (sub_nonneg.mpr hΔl)]
    have hW3' : W n ≤ Real.exp (-(s ^ 2 / (2 * h ^ 2))) := by
      refine h3.trans (le_of_eq ?_)
      rw [neg_div]
    have hprod : Real.exp (3 * s) * W n ≤ ((X : ℝ) ^ 5)⁻¹ := by
      calc Real.exp (3 * s) * W n ≤ Real.exp (3 * s) * Real.exp (-(s ^ 2 / (2 * h ^ 2))) :=
            mul_le_mul_of_nonneg_left hW3' (Real.exp_pos _).le
        _ = Real.exp (3 * s - s ^ 2 / (2 * h ^ 2)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-(5 * Real.log X)) := Real.exp_le_exp.mpr hexpo
        _ = ((X : ℝ) ^ 5)⁻¹ := by rw [Real.exp_neg, hexp5]
    calc (n : ℝ) ^ 3 * W n ≤ (27 * (X : ℝ) ^ 3 * Real.exp (3 * s)) * W n :=
          mul_le_mul_of_nonneg_right hn3 (hW0 n)
      _ = 27 * (X : ℝ) ^ 3 * (Real.exp (3 * s) * W n) := by ring
      _ ≤ 27 * (X : ℝ) ^ 3 * ((X : ℝ) ^ 5)⁻¹ := by gcongr
      _ ≤ 64 * ((X : ℝ) ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_pos hX0 3, pow_pos hX0 5, pow_pos hX0 2, pow_pos hX0 8]

lemma caseA (V a : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) (y y' : ℕ) (ℓ Ch lg Nb : ℝ)
    (hV : 1 ≤ V) (hS : ∀ q ∈ S, 1 ≤ q) (hyy : y ≤ y') (hlen : (y' : ℝ) - y ≤ ℓ)
    (hlog : Real.log y' ≤ 2 * lg) (hlg : 0 ≤ lg) (hℓ : 0 ≤ ℓ)
    (hI : ∑ q ∈ S, 1 / (q.totient : ℝ) ≤ Ch * lg) (hN : (S.card : ℝ) ≤ Nb) :
    ∑ q ∈ S, |psiI y y' (V * q) (f q) - psiI y y' V a / q.totient| ≤
      2 * lg * (2 * (ℓ / V) * (Ch * lg) + 2 * Nb + 2 * (Ch * lg)) := by
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV
  have hl0 : 0 ≤ Real.log y' := by
    rcases Nat.eq_zero_or_pos y' with h | h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast h)
  have key : ∀ q ∈ S, |psiI y y' (V * q) (f q) - psiI y y' V a / q.totient| ≤
      2 * lg * (2 * (ℓ / V) * (1 / (q.totient : ℝ)) + 2 + 2 * (1 / (q.totient : ℝ))) := by
    intro q hq
    have hq1 := hS q hq
    have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 hq1
    have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hm : 0 < V * q := Nat.mul_pos hV hq1
    have hA := psiI_trivial (psiI := psiI) y y' (V * q) (f q) hm hyy
    have hB := psiI_trivial (psiI := psiI) y y' V a hV hyy
    have hA0 := psiI_nonneg (psiI := psiI) y y' (V * q) (f q)
    have hB0 := psiI_nonneg (psiI := psiI) y y' V a
    have e1 : ((y' : ℝ) - y) / ((V * q : ℕ) : ℝ) ≤ (ℓ / V) * (1 / (q.totient : ℝ)) := by
      push_cast
      have : ((y' : ℝ) - y) / (V * q) ≤ ℓ / (V * q) :=
        div_le_div_of_nonneg_right hlen (by positivity)
      refine this.trans ?_
      rw [show ℓ / (V * q) = (ℓ / V) * (1 / q) by field_simp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact one_div_le_one_div_of_le (by linarith) hφq
    have e2 : ((y' : ℝ) - y) / V ≤ ℓ / V := div_le_div_of_nonneg_right hlen hV0.le
    have hyyr : (y : ℝ) ≤ y' := by exact_mod_cast hyy
    have hc0 : 0 ≤ ((y' : ℝ) - y) / ((V * q : ℕ) : ℝ) + 2 := by
      have : 0 ≤ ((y' : ℝ) - y) / ((V * q : ℕ) : ℝ) := div_nonneg (by linarith) (by positivity)
      linarith
    have hc1 : 0 ≤ ((y' : ℝ) - y) / V + 2 := by
      have : 0 ≤ ((y' : ℝ) - y) / V := div_nonneg (by linarith) (by positivity)
      linarith
    have hA' : psiI y y' (V * q) (f q) ≤ 2 * lg * ((ℓ / V) * (1 / (q.totient : ℝ)) + 2) := by
      refine hA.trans ?_
      calc Real.log y' * (((y' : ℝ) - y) / ((V * q : ℕ) : ℝ) + 2)
          ≤ (2 * lg) * ((ℓ / V) * (1 / (q.totient : ℝ)) + 2) := by
            apply mul_le_mul hlog (by linarith) hc0 (by linarith)
        _ = _ := by ring
    have hB' : psiI y y' V a / q.totient ≤ 2 * lg * ((ℓ / V) * (1 / (q.totient : ℝ)) + 2 * (1 / (q.totient : ℝ))) := by
      have : psiI y y' V a ≤ 2 * lg * (ℓ / V + 2) := by
        refine hB.trans ?_
        have e2' : ((y' : ℝ) - y) / V + 2 ≤ ℓ / V + 2 := by linarith
        apply mul_le_mul hlog e2' hc1 (by linarith)
      calc psiI y y' V a / q.totient ≤ 2 * lg * (ℓ / V + 2) / q.totient :=
            div_le_div_of_nonneg_right this (by linarith)
        _ = _ := by field_simp
    have hBn : 0 ≤ psiI y y' V a / q.totient := div_nonneg hB0 (by linarith)
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hlg (div_nonneg hℓ hV0.le)]
  calc ∑ q ∈ S, |psiI y y' (V * q) (f q) - psiI y y' V a / q.totient|
      ≤ ∑ q ∈ S, 2 * lg * (2 * (ℓ / V) * (1 / (q.totient : ℝ)) + 2 + 2 * (1 / (q.totient : ℝ))) :=
        Finset.sum_le_sum key
    _ = 2 * lg * (2 * (ℓ / V) * ∑ q ∈ S, 1 / (q.totient : ℝ) + 2 * S.card + 2 * ∑ q ∈ S, 1 / (q.totient : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ _ := by
        gcongr

lemma rpow_nat_add (lg L : ℝ) (k : ℕ) (hlg : 0 < lg) : lg ^ (L + k) = lg ^ L * lg ^ k := by
  rw [Real.rpow_add hlg, Real.rpow_natCast]

lemma rpow_negK (lg L K : ℝ) (k : ℕ) (hlg : 1 ≤ lg) (hK : 2 * L + k ≤ K) :
    lg ^ (-K) ≤ (lg ^ L * lg ^ L * lg ^ k)⁻¹ := by
  have h0 : 0 < lg := by linarith
  calc lg ^ (-K) ≤ lg ^ (-(2 * L + k)) :=
        Real.rpow_le_rpow_of_exponent_le hlg (by linarith)
    _ = (lg ^ (2 * L + k))⁻¹ := Real.rpow_neg h0.le _
    _ = _ := by
        congr 1
        rw [show 2 * L + (k : ℝ) = L + L + k by ring, Real.rpow_add h0, Real.rpow_add h0, Real.rpow_natCast]

lemma smooth_num (X lg L K P ρ bd : ℝ) (hX : 0 ≤ X) (hlg : 1 ≤ lg) (hL : 0 ≤ L) (hP : P = lg ^ L)
    (hK : 2 * L + 16 ≤ K) (hbd : bd ≤ 4 * X) (hbd0 : 0 ≤ bd) (hρ : X ^ (9 / 10 : ℝ) ≤ ρ ^ 18) :
    bd * (P * lg ^ 9) * lg ^ (2 - K) + X * lg ^ (7 : ℝ) / (P * lg ^ 9) + X ^ (9 / 10 : ℝ) ≤
      5 * X / (P * lg ^ 2) + ρ ^ 18 := by
  have h0 : 0 < lg := by linarith
  have hP0 : 0 < P := by rw [hP]; positivity
  have hA : lg ^ (2 - K) ≤ (P * P * lg ^ 14)⁻¹ := by
    have : (2 : ℝ) - K = -(K - 2) := by ring
    rw [this, hP]
    exact rpow_negK lg L (K - 2) 14 hlg (by push_cast; linarith)
  have h7 : lg ^ (7 : ℝ) = lg ^ 7 := by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlgpos : 0 < lg ^ 2 := by positivity
  have t1 : bd * (P * lg ^ 9) * lg ^ (2 - K) ≤ 4 * X / (P * lg ^ 2) := by
    calc bd * (P * lg ^ 9) * lg ^ (2 - K) ≤ (4 * X) * (P * lg ^ 9) * (P * P * lg ^ 14)⁻¹ := by
          gcongr
      _ = 4 * X / (P * lg ^ 5) := by field_simp
      _ ≤ 4 * X / (P * lg ^ 2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          have : lg ^ 2 ≤ lg ^ 5 := pow_le_pow_right₀ hlg (by norm_num)
          nlinarith
  have t2 : X * lg ^ (7 : ℝ) / (P * lg ^ 9) = X / (P * lg ^ 2) := by
    rw [h7]; field_simp
  rw [t2]
  have : 5 * X / (P * lg ^ 2) = 4 * X / (P * lg ^ 2) + X / (P * lg ^ 2) := by ring
  linarith

lemma rho_facts (X : ℕ) (ρ : ℝ) (hX : 1 ≤ X) (hρ : ρ = (X : ℝ) ^ (1 / 20 : ℝ)) :
    1 ≤ ρ ∧ ρ ≤ X ∧ (X : ℝ) = ρ ^ 20 ∧ (X : ℝ) ^ (3 / 5 : ℝ) = ρ ^ 12 ∧ (X : ℝ) ^ (9 / 10 : ℝ) = ρ ^ 18 ∧
      (X : ℝ) ^ (1 / 4 : ℝ) = ρ ^ 5 ∧ (X : ℝ) ^ (1 / 50 : ℝ) ≤ ρ := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hpow : ∀ (k : ℕ) (r : ℝ), r = (k : ℝ) / 20 → (X : ℝ) ^ r = ρ ^ k := by
    intro k r hr
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    rw [hr]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hρ]; exact Real.one_le_rpow hX1 (by norm_num)
  · rw [hρ]
    calc (X : ℝ) ^ (1 / 20 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = X := Real.rpow_one _
  · have := hpow 20 1 (by norm_num)
    rw [Real.rpow_one] at this; exact this
  · exact hpow 12 _ (by norm_num)
  · exact hpow 18 _ (by norm_num)
  · exact hpow 5 _ (by norm_num)
  · rw [hρ]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)

lemma err_bound (X V : ℕ) (b' h T lg ρ : ℝ) (hX : 4 ≤ X) (hlg : lg = Real.log X)
    (hρ : ρ = (X : ℝ) ^ (1 / 20 : ℝ))
    (hV1 : 1 ≤ V) (hVρ : (V : ℝ) ≤ ρ) (hb1 : (X : ℝ) ≤ b') (hb : b' ≤ 4 * X) (hT2 : 2 ≤ T)
    (hTρ : T ≤ ρ) (hh0 : 0 < h) (hhρ : 1 ≤ ρ * h) (hTh : (T * h) ^ 2 = 16 * lg) (hlg1 : 1 ≤ lg) :
    b' ^ (3 / 5 : ℝ) * Real.log ((V : ℝ) * b' * T) ^ 4 / h + b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h
      ≤ 1040 * lg ^ 4 * ρ ^ 13 := by
  have hX1 : 1 ≤ X := by omega
  obtain ⟨hρ1, hρX, hXρ, h35, -, -, -⟩ := rho_facts X ρ hX1 hρ
  have hXr : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hb0 : 0 < b' := by linarith
  have hV0 : (1 : ℝ) ≤ V := by exact_mod_cast hV1
  -- 1/h ≤ ρ
  have hdiv : ∀ x : ℝ, 0 ≤ x → x / h ≤ x * ρ := by
    intro x hx
    rw [div_le_iff₀ hh0]
    nlinarith
  -- b'^(3/5)
  have hb35 : b' ^ (3 / 5 : ℝ) ≤ 4 * ρ ^ 12 := by
    calc b' ^ (3 / 5 : ℝ) ≤ (4 * (X : ℝ)) ^ (3 / 5 : ℝ) :=
          Real.rpow_le_rpow hb0.le hb (by norm_num)
      _ = (4 : ℝ) ^ (3 / 5 : ℝ) * (X : ℝ) ^ (3 / 5 : ℝ) := Real.mul_rpow (by norm_num) hX0.le
      _ ≤ 4 * ρ ^ 12 := by
          rw [h35]
          have : (4 : ℝ) ^ (3 / 5 : ℝ) ≤ 4 := by
            calc (4 : ℝ) ^ (3 / 5 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 4 := Real.rpow_one _
          gcongr
  -- log
  have hlogpos : 0 ≤ Real.log ((V : ℝ) * b' * T) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ V * b' := by nlinarith
    nlinarith
  have hlog4 : Real.log ((V : ℝ) * b' * T) ≤ 4 * lg := by
    have hle : (V : ℝ) * b' * T ≤ (X : ℝ) ^ 4 := by
      have hVX : (V : ℝ) ≤ X := hVρ.trans hρX
      have hTX : T ≤ X := hTρ.trans hρX
      have hb2 : b' ≤ (X : ℝ) ^ 2 := by nlinarith
      calc (V : ℝ) * b' * T ≤ (X : ℝ) * (X : ℝ) ^ 2 * X := by
            gcongr
        _ = (X : ℝ) ^ 4 := by ring
    calc Real.log ((V : ℝ) * b' * T) ≤ Real.log ((X : ℝ) ^ 4) :=
          Real.log_le_log (by positivity) hle
      _ = 4 * lg := by rw [Real.log_pow, hlg]; norm_num
  have hlog44 : Real.log ((V : ℝ) * b' * T) ^ 4 ≤ 256 * lg ^ 4 := by
    calc Real.log ((V : ℝ) * b' * T) ^ 4 ≤ (4 * lg) ^ 4 := pow_le_pow_left₀ hlogpos hlog4 4
      _ = 256 * lg ^ 4 := by ring
  have t1 : b' ^ (3 / 5 : ℝ) * Real.log ((V : ℝ) * b' * T) ^ 4 / h ≤ 1024 * lg ^ 4 * ρ ^ 13 := by
    refine (hdiv _ (by positivity)).trans ?_
    calc b' ^ (3 / 5 : ℝ) * Real.log ((V : ℝ) * b' * T) ^ 4 * ρ
        ≤ (4 * ρ ^ 12) * (256 * lg ^ 4) * ρ := by gcongr
      _ = 1024 * lg ^ 4 * ρ ^ 13 := by ring
  have hexp : Real.exp (-(T * h) ^ 2 / 2) = ((X : ℝ) ^ 8)⁻¹ := by
    rw [hTh, show -(16 * lg) / 2 = -(((8 : ℕ) : ℝ) * lg) by push_cast; ring, Real.exp_neg,
      Real.exp_nat_mul, hlg, Real.exp_log hX0]
  have t2 : b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h ≤ 16 := by
    refine (hdiv _ (by positivity)).trans ?_
    rw [hexp]
    have hb2 : b' ^ 2 ≤ 16 * (X : ℝ) ^ 2 := by nlinarith
    calc b' ^ 2 * ((X : ℝ) ^ 8)⁻¹ * ρ ≤ (16 * (X : ℝ) ^ 2) * ((X : ℝ) ^ 8)⁻¹ * X := by
          gcongr
      _ = 16 / (X : ℝ) ^ 5 := by field_simp
      _ ≤ 16 := by
          rw [div_le_iff₀ (by positivity)]
          have : (1 : ℝ) ≤ (X : ℝ) ^ 5 := one_le_pow₀ (by linarith)
          nlinarith
  have hbig : 1 ≤ lg ^ 4 * ρ ^ 13 := by
    have := one_le_pow₀ (n := 4) hlg1
    have := one_le_pow₀ (n := 13) hρ1
    nlinarith
  nlinarith

lemma exp_bds (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ : Δ ≤ 1 / 6) :
    1 - Δ ≤ Real.exp (-Δ) ∧ Real.exp Δ * (1 - Δ) ≤ 1 ∧ Real.exp Δ - Real.exp (-Δ) ≤ 3 * Δ ∧
    Real.exp Δ ≤ 1 + 2 * Δ ∧ 1 ≤ Real.exp Δ ∧ Real.exp (-Δ) ≤ 1 ∧ Real.exp (-Δ) < Real.exp Δ := by
  have h1 : 1 - Δ ≤ Real.exp (-Δ) := by linarith [Real.add_one_le_exp (-Δ)]
  have h2 : Real.exp Δ * (1 - Δ) ≤ 1 := by
    have := Real.exp_bound_div_one_sub_of_interval' hΔ0 (by linarith)
    rw [lt_div_iff₀ (by linarith)] at this
    linarith
  have h3 : Real.exp Δ ≤ 1 + 2 * Δ := by
    by_contra hcon
    push Not at hcon
    nlinarith
  refine ⟨h1, h2, by linarith, h3, Real.one_le_exp hΔ0.le, Real.exp_le_one_iff.mpr (by linarith),
    Real.exp_lt_exp.mpr (by linarith)⟩

lemma exp_h_bds (h : ℝ) (hh0 : 0 < h) (hh1 : h ≤ 1) : 1 ≤ Real.exp (h ^ 2 / 2) ∧ Real.exp (h ^ 2 / 2) ≤ 2 := by
  refine ⟨Real.one_le_exp (by positivity), ?_⟩
  have hx : 0 < h ^ 2 / 2 := by positivity
  have hx1 : h ^ 2 / 2 < 1 := by nlinarith
  have := Real.exp_bound_div_one_sub_of_interval' hx hx1
  have h2 : 1 / (1 - h ^ 2 / 2) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

lemma G_bound (X y y' : ℕ) (Δ h κ Cd Erp Erm Em φ Tp Tm : ℝ) (hy : X ≤ y) (hyy : y ≤ y') (hy3 : y' ≤ 3 * X)
    (hΔ0 : 0 < Δ) (hΔ : Δ ≤ 1 / 6) (hh1 : h ≤ 1) (hh0 : 0 < h) (hφ : 1 ≤ φ) (hκ : 0 ≤ κ)
    (hκΔ : κ ≤ Δ) (hCd : 0 ≤ Cd) (hEp : Erp ≤ Em) (hEm : Erm ≤ Em)
    (hp : |Tp - (y' * Real.exp Δ - y * Real.exp (-Δ)) * Real.exp (h ^ 2 / 2) / φ| ≤
      3 * (y' * Real.exp Δ - y * Real.exp (-Δ)) * κ / φ + Cd * Erp)
    (hm : |Tm - (y' * Real.exp (-Δ) - y * Real.exp Δ) * Real.exp (h ^ 2 / 2) / φ| ≤
      3 * (y' * Real.exp (-Δ) - y * Real.exp Δ) * κ / φ + Cd * Erm) :
    |Tp - Tm| ≤ 60 * X * Δ / φ + 2 * Cd * Em := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := exp_bds Δ hΔ0 hΔ
  obtain ⟨f1, f2⟩ := exp_h_bds h hh0 hh1
  have hφ0 : 0 < φ := by linarith
  have hyr : (X : ℝ) ≤ y := by exact_mod_cast hy
  have hyyr : (y : ℝ) ≤ y' := by exact_mod_cast hyy
  have hy3r : (y' : ℝ) ≤ 3 * X := by exact_mod_cast hy3
  have hX0 : (0 : ℝ) ≤ X := by positivity
  set ex := Real.exp Δ with hex
  set en := Real.exp (-Δ) with hen
  set e := Real.exp (h ^ 2 / 2) with he
  have hbp : y' * ex - y * en ≤ 4 * X := by nlinarith
  have hbm : y' * en - y * ex ≤ 4 * X := by nlinarith
  have hbp0 : 0 ≤ y' * ex - y * en := by nlinarith
  have hbm0 : -(4 * (X : ℝ)) ≤ y' * en - y * ex := by nlinarith
  have hbmm : 0 ≤ 4 * (X : ℝ) := by positivity
  -- diagonal terms
  have p1 : 3 * (y' * ex - y * en) * κ / φ ≤ 12 * X * Δ / φ := by
    apply div_le_div_of_nonneg_right _ hφ0.le
    have : (y' * ex - y * en) * κ ≤ (4 * X) * Δ := mul_le_mul hbp hκΔ hκ hbmm
    linarith
  have p2 : 3 * (y' * en - y * ex) * κ / φ ≤ 12 * X * Δ / φ := by
    apply div_le_div_of_nonneg_right _ hφ0.le
    have : (y' * en - y * ex) * κ ≤ (4 * X) * Δ := by
      rcases le_total 0 (y' * en - y * ex) with h0 | h0
      · exact mul_le_mul hbm hκΔ hκ hbmm
      · nlinarith [mul_nonneg hκ hbmm]
    linarith
  have hMd : (y' * ex - y * en) * e - (y' * en - y * ex) * e ≤ 36 * X * Δ := by
    have : (y' * ex - y * en) - (y' * en - y * ex) = (y + y') * (ex - en) := by ring
    have h1 : (y + y') * (ex - en) ≤ (6 * X) * (3 * Δ) := by
      apply mul_le_mul (by linarith) e3 (by linarith) (by positivity)
    have h2 : 0 ≤ (y + y') * (ex - en) := by
      apply mul_nonneg (by linarith) (by linarith)
    calc (y' * ex - y * en) * e - (y' * en - y * ex) * e = ((y + y') * (ex - en)) * e := by
          rw [← this]; ring
      _ ≤ ((6 * X) * (3 * Δ)) * 2 := by
          apply mul_le_mul h1 f2 (by linarith) (by positivity)
      _ = 36 * X * Δ := by ring
  have hMd0 : 0 ≤ (y' * ex - y * en) * e - (y' * en - y * ex) * e := by
    have : (y' * ex - y * en) - (y' * en - y * ex) = (y + y') * (ex - en) := by ring
    have h2 : 0 ≤ (y + y') * (ex - en) := by
      apply mul_nonneg (by linarith) (by linarith)
    calc (0:ℝ) ≤ ((y + y') * (ex - en)) * e := mul_nonneg h2 (by linarith)
      _ = _ := by rw [← this]; ring
  have tri : |Tp - Tm| ≤ |Tp - (y' * ex - y * en) * e / φ| + |Tm - (y' * en - y * ex) * e / φ| +
      ((y' * ex - y * en) * e - (y' * en - y * ex) * e) / φ := by
    have a : |((y' * ex - y * en) * e - (y' * en - y * ex) * e) / φ| =
        ((y' * ex - y * en) * e - (y' * en - y * ex) * e) / φ :=
      abs_of_nonneg (div_nonneg hMd0 hφ0.le)
    have : Tp - Tm = (Tp - (y' * ex - y * en) * e / φ) - (Tm - (y' * en - y * ex) * e / φ) +
        ((y' * ex - y * en) * e - (y' * en - y * ex) * e) / φ := by ring
    rw [this]
    calc _ ≤ |(Tp - (y' * ex - y * en) * e / φ) - (Tm - (y' * en - y * ex) * e / φ)| +
          |((y' * ex - y * en) * e - (y' * en - y * ex) * e) / φ| := abs_add_le _ _
      _ ≤ (|Tp - (y' * ex - y * en) * e / φ| + |Tm - (y' * en - y * ex) * e / φ|) +
          |((y' * ex - y * en) * e - (y' * en - y * ex) * e) / φ| := by
          gcongr; exact abs_sub _ _
      _ = _ := by rw [a]
  have q3 : ((y' * ex - y * en) * e - (y' * en - y * ex) * e) / φ ≤ 36 * X * Δ / φ :=
    div_le_div_of_nonneg_right hMd hφ0.le
  have hCE : Cd * Erp ≤ Cd * Em := mul_le_mul_of_nonneg_left hEp hCd
  have hCE2 : Cd * Erm ≤ Cd * Em := mul_le_mul_of_nonneg_left hEm hCd
  have : 12 * (X : ℝ) * Δ / φ + 12 * X * Δ / φ + 36 * X * Δ / φ = 60 * X * Δ / φ := by ring
  linarith

lemma caseB_sum (S : Finset ℕ) (V a : ℕ) (f : ℕ → ℕ) (y y' : ℕ) (Wp Wm : ℕ → ℝ) (e1 e2 : ℝ)
    (hS : ∀ q ∈ S, 1 ≤ q) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (hlow : ∀ m b, thW Wm m b ≤ psiI y y' m b + e2)
    (hup : ∀ m b, psiI y y' m b ≤ thW Wp m b + e1) :
    ∑ q ∈ S, |psiI y y' (V * q) (f q) - psiI y y' V a / q.totient| ≤
      ∑ q ∈ S, |thW Wp (V * q) (f q) - thW Wp V a / q.totient| +
      ∑ q ∈ S, |thW Wm (V * q) (f q) - thW Wm V a / q.totient| +
      |thW Wp V a - thW Wm V a| * ∑ q ∈ S, 1 / (q.totient : ℝ) + S.card * (e1 + e2) := by
  calc ∑ q ∈ S, |psiI y y' (V * q) (f q) - psiI y y' V a / q.totient|
      ≤ ∑ q ∈ S, (|thW Wp (V * q) (f q) - thW Wp V a / q.totient| +
        |thW Wm (V * q) (f q) - thW Wm V a / q.totient| +
        |thW Wp V a - thW Wm V a| * (1 / (q.totient : ℝ)) + (e1 + e2)) := by
        apply Finset.sum_le_sum
        intro q hq
        have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 (hS q hq)
        have := abs_E_le (psiI y y' (V * q) (f q)) (psiI y y' V a) (thW Wp (V * q) (f q))
          (thW Wp V a) (thW Wm (V * q) (f q)) (thW Wm V a) (q.totient : ℝ) e1 e2 hφ1 he1 he2
          (hlow _ _) (hup _ _) (hlow _ _) (hup _ _)
        rw [mul_one_div]
        linarith
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]

set_option maxHeartbeats 1600000 in
lemma final_num (Cs Cd Ch lg P ρ φ X : ℝ) (hCs : 0 < Cs) (hCd : 0 < Cd) (hCh : 0 < Ch)
    (hlg : 1000 * (Cs + Ch + 1) ≤ lg) (hP : 1 ≤ P)
    (hρK : 100000 * (Cs + 1) * (Cd + 1) * (Ch + 1) * (P * lg ^ 5) ≤ ρ) (hφ1 : 1 ≤ φ) (hφρ : φ ≤ ρ)
    (hX : X = ρ ^ 20) :
    2 * (Cs * (5 * X / (P * lg ^ 2) + ρ ^ 18) / φ) +
      (60 * X * (1 / (P * lg ^ 4)) / φ + 2 * Cd * (1040 * lg ^ 4 * ρ ^ 13)) * (Ch * lg) +
      ρ ^ 5 * (9 * X ^ 2 * (X ^ 8)⁻¹ + 3 * (64 * (X ^ 2)⁻¹)) ≤ X / (2 * P * φ) := by
  have hlg1 : 1000 ≤ lg := by nlinarith
  have hlg0 : 0 < lg := by linarith
  have hP0 : 0 < P := by linarith
  have hφ0 : 0 < φ := by linarith
  have hw : 1 ≤ P * lg ^ 5 := by
    have : 1 ≤ lg ^ 5 := one_le_pow₀ (by linarith)
    nlinarith
  have hKc : 100000 * (Cs + 1) * (Cd + 1) * (Ch + 1) ≥ 100000 := by
    have : 1 ≤ (Cs + 1) * (Cd + 1) * (Ch + 1) := by
      have a1 : 1 ≤ Cs + 1 := by linarith
      have a2 : 1 ≤ Cd + 1 := by linarith
      have a3 : 1 ≤ Ch + 1 := by linarith
      have := mul_le_mul a1 a2 zero_le_one (by linarith)
      have := mul_le_mul this a3 zero_le_one (by nlinarith)
      nlinarith
    nlinarith
  have hρ1 : 100000 * (P * lg ^ 5) ≤ ρ := by nlinarith
  have hMs : Cs ≤ (Cs + 1) * (Cd + 1) * (Ch + 1) := by
    have h1 : 1 ≤ (Cd + 1) * (Ch + 1) := by nlinarith
    nlinarith
  have hMd : Cd * Ch ≤ (Cs + 1) * (Cd + 1) * (Ch + 1) := by
    have h1 : Cd * Ch ≤ (Cd + 1) * (Ch + 1) := by nlinarith
    have h2 : 1 ≤ Cs + 1 := by linarith
    nlinarith [mul_pos hCd hCh]
  have hρM : 100000 * ((Cs + 1) * (Cd + 1) * (Ch + 1)) * (P * lg ^ 5) ≤ ρ := by
    calc _ = 100000 * (Cs + 1) * (Cd + 1) * (Ch + 1) * (P * lg ^ 5) := by ring
      _ ≤ ρ := hρK
  have hρbig : 100000 ≤ ρ := by nlinarith
  have hρ0 : 0 < ρ := by linarith
  have hX0 : 0 < X := by rw [hX]; positivity
  set Q := X / (P * φ) with hQ
  have hQ0 : 0 < Q := by positivity
  -- term 1
  have c1 : 2 * (Cs * (5 * X / (P * lg ^ 2)) / φ) = Q * (10 * Cs / lg ^ 2) := by
    rw [hQ]; field_simp; ring
  have c1b : 10 * Cs / lg ^ 2 ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- term 2
  have c2 : 2 * (Cs * ρ ^ 18 / φ) ≤ Q / 8 := by
    have h16 : 16 * Cs * P ≤ ρ ^ 2 := by
      have : 16 * Cs * P ≤ ρ := by
        have h5 : P ≤ P * lg ^ 5 := by
          have : 1 ≤ lg ^ 5 := one_le_pow₀ (by linarith)
          nlinarith
        have hMw : 0 ≤ (Cs + 1) * (Cd + 1) * (Ch + 1) := by positivity
        have h6 : Cs * P ≤ ((Cs + 1) * (Cd + 1) * (Ch + 1)) * (P * lg ^ 5) :=
          mul_le_mul hMs h5 hP0.le hMw
        nlinarith [mul_nonneg hMw (by positivity : (0:ℝ) ≤ P * lg ^ 5)]
      nlinarith
    have e : 2 * (Cs * ρ ^ 18 / φ) = (16 * Cs * P * ρ ^ 18) / (8 * P * φ) := by
      field_simp <;> ring
    have e' : Q / 8 = ρ ^ 20 / (8 * P * φ) := by rw [hQ, hX]; field_simp
    rw [e, e']
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 16 * Cs * P * ρ ^ 18 ≤ ρ ^ 2 * ρ ^ 18 := mul_le_mul_of_nonneg_right h16 (by positivity)
    nlinarith
  -- term 3
  have c3 : 60 * X * (1 / (P * lg ^ 4)) / φ * (Ch * lg) = Q * (60 * Ch / lg ^ 3) := by
    rw [hQ]; field_simp <;> ring
  have c3b : 60 * Ch / lg ^ 3 ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity)]
    have : lg ^ 3 = lg * lg * lg := by ring
    nlinarith [mul_pos hlg0 hlg0]
  -- term 4
  have c4 : 2 * Cd * (1040 * lg ^ 4 * ρ ^ 13) * (Ch * lg) ≤ Q / 16 := by
    rw [hQ, hX]
    rw [show ρ ^ 20 / (P * φ) / 16 = ρ ^ 20 / (16 * P * φ) by field_simp, le_div_iff₀ (by positivity)]
    have h1 : 33280 * Cd * Ch * (P * lg ^ 5) ≤ ρ := by
      have hMw : 0 ≤ (Cs + 1) * (Cd + 1) * (Ch + 1) := by positivity
      have h6 : Cd * Ch * (P * lg ^ 5) ≤ ((Cs + 1) * (Cd + 1) * (Ch + 1)) * (P * lg ^ 5) :=
        mul_le_mul_of_nonneg_right hMd (by positivity)
      nlinarith
    calc 2 * Cd * (1040 * lg ^ 4 * ρ ^ 13) * (Ch * lg) * (16 * P * φ)
        = (33280 * Cd * Ch * (P * lg ^ 5)) * ρ ^ 13 * φ := by ring
      _ ≤ (33280 * Cd * Ch * (P * lg ^ 5)) * ρ ^ 13 * ρ := by gcongr
      _ = (33280 * Cd * Ch * (P * lg ^ 5)) * ρ ^ 14 := by ring
      _ ≤ ρ * ρ ^ 14 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ρ ^ 15 := by ring
      _ ≤ ρ ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  -- term 5
  have c5 : ρ ^ 5 * (9 * X ^ 2 * (X ^ 8)⁻¹ + 3 * (64 * (X ^ 2)⁻¹)) ≤ Q / 16 := by
    have hX1 : 1 ≤ X := by
      rw [hX]; exact one_le_pow₀ (by linarith)
    have a1 : 9 * X ^ 2 * (X ^ 8)⁻¹ ≤ 9 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have : X ^ 2 ≤ X ^ 8 := pow_le_pow_right₀ hX1 (by norm_num)
      nlinarith
    have a2 : 3 * (64 * (X ^ 2)⁻¹) ≤ 192 := by
      have : (X ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hX1)
      nlinarith
    have a3 : 9 * X ^ 2 * (X ^ 8)⁻¹ + 3 * (64 * (X ^ 2)⁻¹) ≤ 201 := by linarith
    have a4 : ρ ^ 5 * (9 * X ^ 2 * (X ^ 8)⁻¹ + 3 * (64 * (X ^ 2)⁻¹)) ≤ ρ ^ 5 * 201 :=
      mul_le_mul_of_nonneg_left a3 (by positivity)
    have a5 : 16 * (ρ ^ 5 * 201) ≤ Q := by
      rw [hQ, hX, le_div_iff₀ (by positivity)]
      have hPw : P ≤ P * lg ^ 5 := by
        have : 1 ≤ lg ^ 5 := one_le_pow₀ (by linarith)
        nlinarith
      have : P ≤ ρ := by linarith
      have h5 : 16 * (ρ ^ 5 * 201) * (P * φ) ≤ 16 * (ρ ^ 5 * 201) * (ρ * ρ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul this hφρ hφ0.le hρ0.le
      have h6 : 16 * (ρ ^ 5 * 201) * (ρ * ρ) ≤ ρ ^ 20 := by
        have : 16 * (ρ ^ 5 * 201) * (ρ * ρ) = 3216 * ρ ^ 7 := by ring
        rw [this]
        have h7 : ρ ^ 7 * ρ ^ 13 = ρ ^ 20 := by ring
        have h8 : 3216 ≤ ρ ^ 13 := by
          calc (3216 : ℝ) ≤ ρ := by linarith
            _ = ρ ^ 1 := (pow_one ρ).symm
            _ ≤ ρ ^ 13 := pow_le_pow_right₀ (by linarith) (by norm_num)
        nlinarith [pow_pos hρ0 7]
      linarith
    linarith
  -- combine
  have hg : 2 * (Cs * (5 * X / (P * lg ^ 2) + ρ ^ 18) / φ) =
      2 * (Cs * (5 * X / (P * lg ^ 2)) / φ) + 2 * (Cs * ρ ^ 18 / φ) := by ring
  have : 2 * Cd * (1040 * lg ^ 4 * ρ ^ 13) * (Ch * lg) = 2 * Cd * (1040 * lg ^ 4 * ρ ^ 13) * (Ch * lg) := rfl
  have hexp : (60 * X * (1 / (P * lg ^ 4)) / φ + 2 * Cd * (1040 * lg ^ 4 * ρ ^ 13)) * (Ch * lg) =
      60 * X * (1 / (P * lg ^ 4)) / φ * (Ch * lg) + 2 * Cd * (1040 * lg ^ 4 * ρ ^ 13) * (Ch * lg) := by ring
  have hfin : X / (2 * P * φ) = Q / 2 := by rw [hQ]; field_simp
  rw [hg, hexp, hfin, c1, c3]
  have e1 : Q * (10 * Cs / lg ^ 2) ≤ Q * (1 / 8) := mul_le_mul_of_nonneg_left c1b hQ0.le
  have e3 : Q * (60 * Ch / lg ^ 3) ≤ Q * (1 / 16) := mul_le_mul_of_nonneg_left c3b hQ0.le
  nlinarith

lemma interval_reals (X y y' Δ u lg ex en : ℝ) (hX : 4 ≤ X) (hyy : y ≤ y') (hy3 : y' ≤ 3 * X)
    (hyX : X * (1 + u) ≤ y) (hyy' : X * u ≤ y' - y) (hu : u = lg * Δ) (hΔ0 : 0 < Δ)
    (hΔs : Δ ≤ 1 / 1000) (hlg : 1000 ≤ lg) (hlgΔ : lg * Δ ≤ 1)
    (e1 : 1 - Δ ≤ en) (e2 : ex * (1 - Δ) ≤ 1) (e4 : ex ≤ 1 + 2 * Δ) (e5 : 1 ≤ ex) (e6 : en ≤ 1)
    (e7 : en < ex) :
    X ≤ y * en ∧ y' * ex ≤ 4 * X ∧ y * en < y' * ex ∧ X ≤ y * ex ∧ y' * en ≤ 4 * X ∧
      y * ex < y' * en := by
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u ≤ 1 := by rw [hu]; exact hlgΔ
  have hX0 : 0 < X := by linarith
  have hyX' : X ≤ y := by nlinarith
  have hy0 : 0 < y := by linarith
  have hy'0 : 0 < y' := by linarith
  have h1 : (1 + u) * (1 - Δ) ≥ 1 := by
    have : u - Δ - u * Δ = Δ * (lg - 1 - lg * Δ) := by rw [hu]; ring
    nlinarith [mul_nonneg hΔ0.le (by linarith : (0:ℝ) ≤ lg - 1 - lg * Δ)]
  have haP : X ≤ y * en := by
    have h2 : y * (1 - Δ) ≤ y * en := mul_le_mul_of_nonneg_left e1 hy0.le
    have h3 : X * ((1 + u) * (1 - Δ)) ≤ y * (1 - Δ) := by
      have : X * (1 + u) * (1 - Δ) ≤ y * (1 - Δ) := mul_le_mul_of_nonneg_right hyX (by linarith)
      linarith
    nlinarith
  have hbP : y' * ex ≤ 4 * X := by
    have : y' * ex ≤ y' * (1 + 2 * Δ) := mul_le_mul_of_nonneg_left e4 hy'0.le
    nlinarith
  have habP : y * en < y' * ex := by
    have : y * en < y * ex := mul_lt_mul_of_pos_left e7 hy0
    have : y * ex ≤ y' * ex := mul_le_mul_of_nonneg_right hyy (by linarith)
    linarith
  have haM : X ≤ y * ex := by
    have : y ≤ y * ex := by nlinarith
    linarith
  have hbM : y' * en ≤ 4 * X := by
    have : y' * en ≤ y' * 1 := mul_le_mul_of_nonneg_left e6 hy'0.le
    linarith
  have habM : y * ex < y' * en := by
    have h1 : y * ex ≤ y * (1 + 2 * Δ) := mul_le_mul_of_nonneg_left e4 hy0.le
    have h2 : y' * (1 - Δ) ≤ y' * en := mul_le_mul_of_nonneg_left e1 hy'0.le
    have h3 : X * u = X * lg * Δ := by rw [hu]; ring
    have h4 : y ≤ 3 * X := by linarith
    have h5 : 1000 * X * Δ ≤ X * lg * Δ := by
      have : 1000 * X ≤ X * lg := by nlinarith
      exact mul_le_mul_of_nonneg_right this hΔ0.le
    have h6 : y * Δ ≤ 3 * X * Δ := mul_le_mul_of_nonneg_right h4 hΔ0.le
    have h7 : y' * Δ ≤ 3 * X * Δ := mul_le_mul_of_nonneg_right hy3 hΔ0.le
    have h8 : 0 < X * Δ := mul_pos hX0 hΔ0
    linarith
  exact ⟨haP, hbP, habP, haM, hbM, habM⟩

lemma polylog_ev (c L s : ℝ) (k : ℕ) (hs : 0 < s) :
    ∀ᶠ X : ℕ in Filter.atTop, c * (Real.log (X : ℝ) ^ L * Real.log (X : ℝ) ^ k) ≤ (X : ℝ) ^ s := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (L + k) hs).bound (c := 1 / (|c| + 1)) (by positivity)
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ x := Filter.eventually_ge_atTop 2
  have h3 := (h1.and h2)
  have h4 : ∀ᶠ X : ℕ in Filter.atTop, (fun x : ℝ =>
      ‖Real.log x ^ (L + (k : ℝ))‖ ≤ 1 / (|c| + 1) * ‖x ^ s‖) (X : ℝ) ∧ 2 ≤ (X : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually h3
  filter_upwards [h4] with X hX
  obtain ⟨hb, h2X⟩ := hX
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hX0 : 0 < (X : ℝ) := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le _), Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _),
    rpow_nat_add _ _ _ hlog] at hb
  have hc : c * (Real.log (X : ℝ) ^ L * Real.log (X : ℝ) ^ k) ≤ |c| * (Real.log (X : ℝ) ^ L * Real.log (X : ℝ) ^ k) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
  have hc2 : |c| * (1 / (|c| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  calc c * (Real.log (X : ℝ) ^ L * Real.log (X : ℝ) ^ k)
      ≤ |c| * (Real.log (X : ℝ) ^ L * Real.log (X : ℝ) ^ k) := hc
    _ ≤ |c| * (1 / (|c| + 1) * (X : ℝ) ^ s) := mul_le_mul_of_nonneg_left hb (abs_nonneg c)
    _ = (|c| * (1 / (|c| + 1))) * (X : ℝ) ^ s := by ring
    _ ≤ 1 * (X : ℝ) ^ s := mul_le_mul_of_nonneg_right hc2 (Real.rpow_nonneg hX0.le _)
    _ = _ := one_mul _

lemma log_ev (c : ℝ) : ∀ᶠ X : ℕ in Filter.atTop, c ≤ Real.log (X : ℝ) := by
  have h1 : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact h1.eventually_ge_atTop c

lemma S_facts (X V p₀ : ℕ) (Ch : ℝ)
    (hCh : ∀ x : ℕ, 3 ≤ x → ∑ q ∈ (Finset.Icc 1 x).filter Squarefree,
      (((1 : ℕ) : ℝ) ^ (2 * q.primeFactors.card)) / q.totient ≤ Ch * Real.log x ^ (1 ^ 2))
    (hX : 1 ≤ X) (h3 : (3 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ)) :
    (∀ q ∈ (Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter
        (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)), 1 ≤ q) ∧
    ∑ q ∈ (Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter
        (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)), 1 / (q.totient : ℝ) ≤
      Ch * Real.log X ∧
    (((Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter
        (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q))).card : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
  set x := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ with hx
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx3 : 3 ≤ x := Nat.le_floor (by exact_mod_cast h3)
  have hxle : (x : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    exact hq.1.1
  · have hsub : (Finset.Icc 1 x).filter (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)) ⊆
        (Finset.Icc 1 x).filter Squarefree := by
      intro q hq
      simp only [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, hq.2.1⟩
    calc ∑ q ∈ (Finset.Icc 1 x).filter (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)),
          1 / (q.totient : ℝ)
        ≤ ∑ q ∈ (Finset.Icc 1 x).filter Squarefree, (((1 : ℕ) : ℝ) ^ (2 * q.primeFactors.card)) / q.totient := by
          calc _ ≤ ∑ q ∈ (Finset.Icc 1 x).filter Squarefree, 1 / (q.totient : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
            _ = _ := by simp
      _ ≤ Ch * Real.log x ^ (1 ^ 2) := hCh x hx3
      _ ≤ Ch * Real.log X := by
          have hCh0 : 0 ≤ Ch := by
            have := hCh 3 le_rfl
            have h0 : 0 ≤ ∑ q ∈ (Finset.Icc 1 3).filter Squarefree,
                (((1 : ℕ) : ℝ) ^ (2 * q.primeFactors.card)) / (q.totient : ℝ) :=
              Finset.sum_nonneg (fun q _ => by positivity)
            have h1 : 0 < Real.log (3 : ℕ) := Real.log_pos (by norm_num)
            have h2 : 0 ≤ Ch * Real.log (3 : ℕ) ^ (1 ^ 2) := h0.trans this
            simp only [one_pow, pow_one] at h2
            exact nonneg_of_mul_nonneg_left h2 h1
          apply mul_le_mul_of_nonneg_left _ hCh0
          simp only [one_pow, pow_one]
          apply Real.log_le_log (by positivity)
          exact hxle.trans (by
            calc (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
              _ = X := Real.rpow_one _)
  · calc (((Finset.Icc 1 x).filter (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q))).card : ℝ)
        ≤ ((Finset.Icc 1 x).card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
      _ = x := by simp
      _ ≤ _ := hxle

set_option maxHeartbeats 1600000 in
lemma caseA_num (Cs Cd Ch lg P ρ φ V X : ℝ) (hCs : 0 < Cs) (hCd : 0 < Cd) (hCh : 0 < Ch)
    (hlg : 1000 * (Cs + Ch + 1) ≤ lg) (hP : 1 ≤ P)
    (hρK : 100000 * (Cs + 1) * (Cd + 1) * (Ch + 1) * (P * lg ^ 5) ≤ ρ) (hφ1 : 1 ≤ φ) (hφV : φ ≤ V)
    (hVρ : V ≤ ρ) (hX : X = ρ ^ 20) :
    2 * lg * (2 * ((X * (1 / (P * lg ^ 3)) + 1) / V) * (Ch * lg) + 2 * ρ ^ 5 + 2 * (Ch * lg)) ≤
      X / (2 * P * φ) := by
  have hlg1 : 1000 ≤ lg := by nlinarith
  have hlg0 : 0 < lg := by linarith
  have hP0 : 0 < P := by linarith
  have hφ0 : 0 < φ := by linarith
  have hV0 : 0 < V := by linarith
  have hKc : 100000 * (Cs + 1) * (Cd + 1) * (Ch + 1) ≥ 100000 := by
    have a1 : 1 ≤ Cs + 1 := by linarith
    have a2 : 1 ≤ Cd + 1 := by linarith
    have a3 : 1 ≤ Ch + 1 := by linarith
    have h1 := mul_le_mul a1 a2 zero_le_one (by linarith)
    have h2 := mul_le_mul h1 a3 zero_le_one (by nlinarith)
    nlinarith
  have hw : 1 ≤ P * lg ^ 5 := by
    have : 1 ≤ lg ^ 5 := one_le_pow₀ (by linarith)
    nlinarith
  have hρ1 : 100000 * (P * lg ^ 5) ≤ ρ := by nlinarith
  have hρbig : 100000 ≤ ρ := by nlinarith
  have hρ0 : 0 < ρ := by linarith
  have hPw : P ≤ P * lg ^ 5 := by
    have : 1 ≤ lg ^ 5 := one_le_pow₀ (by linarith)
    nlinarith
  have hlgw : lg ≤ P * lg ^ 5 := by
    have h1 : lg ≤ lg ^ 5 := by
      calc lg = lg ^ 1 := (pow_one lg).symm
        _ ≤ lg ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hPρ : P ≤ ρ := by linarith
  have hlgρ : lg ≤ ρ := by linarith
  have hChρ : Ch ≤ ρ := by linarith
  have hX0 : 0 < X := by rw [hX]; positivity
  set Q := X / (P * φ) with hQ
  have hQ0 : 0 < Q := by positivity
  have hVφ : 1 / V ≤ 1 / φ := one_div_le_one_div_of_le hφ0 hφV
  -- main piece
  have m1 : 2 * lg * (2 * ((X * (1 / (P * lg ^ 3)) + 1) / V) * (Ch * lg)) ≤
      Q * (4 * Ch / lg) + 4 * Ch * lg ^ 2 := by
    have e : 2 * lg * (2 * ((X * (1 / (P * lg ^ 3)) + 1) / V) * (Ch * lg)) =
        4 * Ch * lg ^ 2 * (X * (1 / (P * lg ^ 3)) + 1) * (1 / V) := by ring
    rw [e]
    have hpos : 0 ≤ 4 * Ch * lg ^ 2 * (X * (1 / (P * lg ^ 3)) + 1) := by positivity
    calc 4 * Ch * lg ^ 2 * (X * (1 / (P * lg ^ 3)) + 1) * (1 / V)
        ≤ 4 * Ch * lg ^ 2 * (X * (1 / (P * lg ^ 3)) + 1) * (1 / φ) := mul_le_mul_of_nonneg_left hVφ hpos
      _ = Q * (4 * Ch / lg) + 4 * Ch * lg ^ 2 / φ := by rw [hQ]; field_simp
      _ ≤ Q * (4 * Ch / lg) + 4 * Ch * lg ^ 2 := by
          have : 4 * Ch * lg ^ 2 / φ ≤ 4 * Ch * lg ^ 2 := div_le_self (by positivity) hφ1
          linarith
  have m2 : 4 * Ch / lg ≤ 1 / 4 := by
    rw [div_le_iff₀ hlg0]; linarith
  have hQlow : ρ ^ 18 ≤ Q := by
    rw [hQ, hX, le_div_iff₀ (by positivity)]
    have : P * φ ≤ ρ * ρ := mul_le_mul hPρ (hφV.trans hVρ) hφ0.le hρ0.le
    calc ρ ^ 18 * (P * φ) ≤ ρ ^ 18 * (ρ * ρ) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = ρ ^ 20 := by ring
  have m3 : 4 * Ch * lg ^ 2 + 2 * lg * (2 * ρ ^ 5) + 2 * lg * (2 * (Ch * lg)) ≤ Q / 4 := by
    have a1 : Ch * lg ^ 2 ≤ ρ ^ 3 := by
      calc Ch * lg ^ 2 ≤ ρ * (ρ * ρ) := by gcongr; nlinarith
        _ = ρ ^ 3 := by ring
    have a2 : lg * ρ ^ 5 ≤ ρ ^ 6 := by
      calc lg * ρ ^ 5 ≤ ρ * ρ ^ 5 := by gcongr
        _ = ρ ^ 6 := by ring
    have a3 : ρ ^ 3 ≤ ρ ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have a4 : 48 * ρ ^ 6 ≤ ρ ^ 18 := by
      have : (48 : ℝ) ≤ ρ ^ 12 := by
        calc (48 : ℝ) ≤ ρ := by linarith
          _ = ρ ^ 1 := (pow_one ρ).symm
          _ ≤ ρ ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc 48 * ρ ^ 6 ≤ ρ ^ 12 * ρ ^ 6 := by gcongr
        _ = ρ ^ 18 := by ring
    nlinarith
  have hfin : X / (2 * P * φ) = Q / 2 := by rw [hQ]; field_simp
  rw [hfin]
  have e1 : Q * (4 * Ch / lg) ≤ Q * (1 / 4) := mul_le_mul_of_nonneg_left m2 hQ0.le
  nlinarith

set_option maxHeartbeats 800000 in
lemma params (lg P ρ Cs Cd Ch Δ s h T u : ℝ) (hCs : 0 < Cs) (hCd : 0 < Cd) (hCh : 0 < Ch)
    (hlg : 1000 * (Cs + Ch + 1) ≤ lg) (hP : lg ≤ P)
    (hρK : 100000 * (Cs + 1) * (Cd + 1) * (Ch + 1) * (P * lg ^ 5) ≤ ρ)
    (hs0 : 0 < s) (hs2 : s ^ 2 = lg) (hΔ : Δ = 1 / (P * lg ^ 4)) (hh : h = Δ / (4 * s))
    (hT : T = 16 * P * lg ^ 5) (hu : u = 1 / (P * lg ^ 3)) :
    0 < Δ ∧ Δ ≤ 1 / 1000 ∧ 0 < h ∧ h ≤ 1 ∧ Δ ^ 2 / (2 * h ^ 2) = 8 * lg ∧ (T * h) ^ 2 = 16 * lg ∧
      2 ≤ T ∧ T ≤ ρ ∧ 1 ≤ ρ * h ∧ u = lg * Δ ∧ lg * Δ ≤ 1 ∧ Δ ≤ lg ∧ 0 < u := by
  have hlg1000 : 1000 ≤ lg := by nlinarith
  have hlg0 : 0 < lg := by linarith
  have hP0 : 0 < P := by linarith
  have hΔ0 : 0 < Δ := by rw [hΔ]; positivity
  have hlg4 : 1 ≤ lg ^ 4 := one_le_pow₀ (by linarith)
  have hlg5 : 1 ≤ lg ^ 5 := one_le_pow₀ (by linarith)
  have hlg3 : 1 ≤ lg ^ 3 := one_le_pow₀ (by linarith)
  have hΔsmall : Δ ≤ 1 / 1000 := by
    rw [hΔ]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have hs1 : 1 ≤ s := by nlinarith
  have hsle : s ≤ lg := by nlinarith
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh1 : h ≤ 1 := by
    rw [hh, div_le_one (by positivity)]
    linarith
  have hΔl : Δ ≤ lg := by linarith
  have hhd : Δ ^ 2 / (2 * h ^ 2) = 8 * lg := by
    have : Δ ^ 2 / (2 * h ^ 2) = 8 * s ^ 2 := by
      rw [hh]; field_simp; ring
    rw [this, hs2]
  have hTh : T * h = 4 * s := by
    rw [hT, hh, hΔ]
    field_simp
    rw [← hs2]; ring
  have hTh2 : (T * h) ^ 2 = 16 * lg := by
    rw [hTh, ← hs2]; ring
  have hKc : (100000 : ℝ) ≤ 100000 * (Cs + 1) * (Cd + 1) * (Ch + 1) := by
    have a1 : 1 ≤ Cs + 1 := by linarith
    have a2 : 1 ≤ Cd + 1 := by linarith
    have a3 : 1 ≤ Ch + 1 := by linarith
    have h1 := mul_le_mul a1 a2 zero_le_one (by linarith)
    have h2 := mul_le_mul h1 a3 zero_le_one (by nlinarith)
    nlinarith
  have hw : 1 ≤ P * lg ^ 5 := by nlinarith
  have hρw : 100000 * (P * lg ^ 5) ≤ ρ := by nlinarith
  have hTρ : T ≤ ρ := by rw [hT]; nlinarith
  have hT2 : 2 ≤ T := by rw [hT]; nlinarith
  have hhρ : 1 ≤ ρ * h := by
    have h1 : 100000 * (P * lg ^ 5) * h ≤ ρ * h := mul_le_mul_of_nonneg_right hρw hh0.le
    have h2 : 100000 * (P * lg ^ 5) * h = 25000 * lg / s := by
      rw [hh, hΔ]; field_simp; ring
    have h3 : 1 ≤ 25000 * lg / s := by
      rw [le_div_iff₀ hs0]; linarith
    linarith
  have hu' : u = lg * Δ := by rw [hu, hΔ]; field_simp
  have hlgΔ : lg * Δ ≤ 1 := by
    rw [← hu', hu, div_le_one (by positivity)]
    nlinarith
  have hu0 : 0 < u := by rw [hu]; positivity
  exact ⟨hΔ0, hΔsmall, hh0, hh1, hhd, hTh2, hT2, hTρ, hhρ, hu', hlgΔ, hΔl, hu0⟩

set_option maxHeartbeats 800000 in
lemma rpow_misc (lg P L B E K : ℝ) (hlg : 1000 ≤ lg) (hP : P = lg ^ L) (hL : 1 ≤ L) (hB : L + 9 ≤ B)
    (hE : L + 6 ≤ E) (hK : 2 * L + 16 ≤ K) :
    2 ≤ P * lg ^ 9 ∧ P * lg ^ 9 ≤ lg ^ B ∧ 16 * P * lg ^ 5 + 1 ≤ lg ^ E ∧
      lg ^ (-K) ≤ 1 / (P * lg ^ 4) := by
  have hlg0 : 0 < lg := by linarith
  have hP1 : lg ≤ P := by
    rw [hP]
    calc lg = lg ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ lg ^ L := Real.rpow_le_rpow_of_exponent_le (by linarith) hL
  have hP0 : 0 < P := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 1 ≤ lg ^ 9 := one_le_pow₀ (by linarith)
    nlinarith
  · calc P * lg ^ 9 = lg ^ (L + ((9 : ℕ) : ℝ)) := by rw [hP]; exact (rpow_nat_add lg L 9 hlg0).symm
      _ ≤ lg ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  · have h1 : 16 * P * lg ^ 5 + 1 ≤ P * lg ^ 6 := by
      have h2 : P * lg ^ 6 = (P * lg ^ 5) * lg := by ring
      have h3 : (P * lg ^ 5) * 17 ≤ (P * lg ^ 5) * lg :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have : 1 ≤ P * lg ^ 5 := by
        have : 1 ≤ lg ^ 5 := one_le_pow₀ (by linarith)
        nlinarith
      rw [h2]; linarith
    calc 16 * P * lg ^ 5 + 1 ≤ P * lg ^ 6 := h1
      _ = lg ^ (L + ((6 : ℕ) : ℝ)) := by rw [hP]; exact (rpow_nat_add lg L 6 hlg0).symm
      _ ≤ lg ^ E := Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  · have h1 := rpow_negK lg L K 16 (by linarith) hK
    refine h1.trans ?_
    rw [one_div, ← hP]
    apply inv_anti₀ (by positivity)
    have h4 : lg ^ 4 ≤ lg ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h5 : P * lg ^ 4 ≤ P * lg ^ 16 := mul_le_mul_of_nonneg_left h4 hP0.le
    have h6 : 0 ≤ P * lg ^ 16 := by positivity
    have h7 : P * lg ^ 16 ≤ P * P * lg ^ 16 := by nlinarith
    calc P * lg ^ 4 ≤ P * lg ^ 16 := h5
      _ ≤ P * P * lg ^ 16 := h7

set_option maxHeartbeats 800000 in
lemma h_le_lemma (X : ℕ) (lg s Δ h : ℝ) (hX : 4 ≤ X) (hlgdef : lg = Real.log X) (hs0 : 0 < s)
    (hs2 : s ^ 2 = lg) (hΔ0 : 0 < Δ) (hΔs : Δ ≤ 1 / 1000) (hh : h = Δ / (4 * s)) (hlg : 1000 ≤ lg) :
    h ≤ 1 / (4 * Real.sqrt (Real.log (2 * X))) := by
  have hXr : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hl2 : Real.log (2 * (X : ℝ)) ≤ 4 * lg := by
    rw [Real.log_mul (by norm_num) hX0.ne', ← hlgdef]
    have := Real.log_two_lt_d9
    linarith
  have hl2pos : 0 < Real.log (2 * (X : ℝ)) := Real.log_pos (by linarith)
  have ht : Real.sqrt (Real.log (2 * (X : ℝ))) ≤ 2 * s := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    have : (2 * s) ^ 2 = 4 * lg := by rw [← hs2]; ring
    linarith
  have htpos : 0 < Real.sqrt (Real.log (2 * (X : ℝ))) := Real.sqrt_pos.2 hl2pos
  rw [hh, div_le_div_iff₀ (by positivity) (by positivity)]
  have h8 : Δ * (8 * s) ≤ (1 / 2) * (8 * s) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h9 : Δ * (4 * Real.sqrt (Real.log (2 * (X : ℝ)))) ≤ Δ * (4 * (2 * s)) :=
    mul_le_mul_of_nonneg_left (by linarith) hΔ0.le
  linarith

set_option maxHeartbeats 800000 in
lemma up_sand (y y' X : ℕ) (W : ℕ → ℝ) (ε : ℝ) (h0 : ∀ n, 0 ≤ W n)
    (hs : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * W n))
    (hI : ∀ n ∈ Finset.Ioc y y', 1 - ε ≤ W n) (hε : ε = ((X : ℝ) ^ 8)⁻¹) (hε1 : ε ≤ 1)
    (hy3 : y' ≤ 3 * X) (hε0 : 0 ≤ ε) :
    ∀ m b, psiI y y' m b ≤ thW W m b + 9 * (X : ℝ) ^ 2 * ((X : ℝ) ^ 8)⁻¹ := by
  intro m b
  have h1 := thW_up (psiI := psiI) (thW := thW) y y' m b W ε h0 hs hI
  have hP2 := psiI_le_sq (psiI := psiI) y y' m b
  have hy3r : (y' : ℝ) ≤ 3 * X := by exact_mod_cast hy3
  have hy'sq : (y' : ℝ) * y' ≤ 9 * (X : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ y' := by positivity
    nlinarith
  have h2 : psiI y y' m b ≤ thW W m b + ε * psiI y y' m b := by linarith
  have h3 : ε * psiI y y' m b ≤ ε * (9 * (X : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left (hP2.trans hy'sq) hε0
  rw [hε] at h2 h3
  linarith

set_option maxHeartbeats 4000000 in
lemma caseB
    (hW : ∀ a b h : ℝ, 2 ≤ a → a < b → 0 < h → h ≤ 1 →
    (∀ n : ℕ, 0 ≤ gW a b h n ∧ gW a b h n ≤ 1) ∧
    (∀ (Δ : ℝ) (n : ℕ), 0 < Δ → a * Real.exp Δ ≤ n → (n : ℝ) ≤ b * Real.exp (-Δ) →
      1 - Real.exp (-Δ ^ 2 / (2 * h ^ 2)) ≤ gW a b h n) ∧
    (∀ n : ℕ, b ≤ n → gW a b h n ≤ Real.exp (-(Real.log n - Real.log b) ^ 2 / (2 * h ^ 2))) ∧
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ a →
      gW a b h n ≤ Real.exp (-(Real.log a - Real.log n) ^ 2 / (2 * h ^ 2))) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re ≤ 1 →
      ‖wW a b h ρ‖ ≤ (b - a) * a ^ (ρ.re - 1) * Real.exp (h ^ 2 / 2)) ∧
    wW a b h 1 = ((b - a) * Real.exp (h ^ 2 / 2) : ℝ) ∧
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * gW a b h n))
    (X : ℕ) (L B E K Cs Cd Ch : ℝ) (V a : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) (y y' : ℕ)
    (hL : 1 ≤ L) (hB : L + 9 ≤ B) (hE : L + 6 ≤ E) (hK : 2 * L + 16 ≤ K)
    (hCs : 0 < Cs) (hCd : 0 < Cd) (hCh : 0 < Ch) (hX : 4 ≤ X)
    (hlg : 1000 * (Cs + Ch + 1) ≤ Real.log X)
    (hρK : 100000 * (Cs + 1) * (Cd + 1) * (Ch + 1) * (Real.log X ^ L * Real.log X ^ 5) ≤
      (X : ℝ) ^ (1 / 20 : ℝ))
    (hV1 : 1 ≤ V) (hVle : (V : ℝ) ≤ (X : ℝ) ^ (1 / 50 : ℝ))
    (hS : ∀ q ∈ S, 1 ≤ q)
    (hI : ∑ q ∈ S, 1 / (q.totient : ℝ) ≤ Ch * Real.log X) (hN : (S.card : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ))
    (hSmX : ∀ (C₀ a' b' h T : ℝ), 2 ≤ C₀ → C₀ ≤ Real.log X ^ B → (X : ℝ) ≤ a' → a' < b' →
      b' ≤ 4 * X → (X : ℝ) ^ (-(1 / 20 : ℝ)) ≤ h → h ≤ 1 / (4 * Real.sqrt (Real.log (2 * X))) →
      2 ≤ T → 16 * Real.log X ≤ (T * h) ^ 2 → T + 1 ≤ Real.log X ^ E →
      ∑ q ∈ S, |thW (gW a' b' h) (V * q) (f q) - thW (gW a' b' h) V a / q.totient| ≤
        Cs * ((b' - a') * C₀ * Real.log X ^ (2 - K) + X * Real.log X ^ (7 : ℝ) / C₀ +
          (X : ℝ) ^ (9 / 10 : ℝ)) / V.totient)
    (hDX : ∀ (a' b' h T : ℝ), (X : ℝ) ≤ a' → a' < b' → b' ≤ 4 * X → 0 < h → h ≤ 1 → 2 ≤ T →
      T + 1 ≤ Real.log X ^ E →
      |thW (gW a' b' h) V a - (b' - a') * Real.exp (h ^ 2 / 2) / V.totient| ≤
        3 * (b' - a') * Real.log X ^ (-K) / V.totient +
          Cd * (b' ^ (3 / 5 : ℝ) * Real.log (V * b' * T) ^ 4 / h +
            b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h))
    (hXy : (X : ℝ) * (1 + 1 / (Real.log X ^ L * Real.log X ^ 3)) ≤ y)
    (hyy' : (X : ℝ) * (1 / (Real.log X ^ L * Real.log X ^ 3)) ≤ y' - y)
    (hyy : y ≤ y') (hy3 : y' ≤ 3 * X) :
    ∑ q ∈ S, |psiI y y' (V * q) (f q) - psiI y y' V a / q.totient| ≤
      (X : ℝ) / (2 * Real.log X ^ L * (V.totient : ℝ)) := by
  have hX1 : 1 ≤ X := by omega
  have hXr : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  set lg := Real.log (X : ℝ) with hlgdef
  have hlg1000 : 1000 ≤ lg := by linarith
  have hlg0 : 0 < lg := by linarith
  set P := lg ^ L with hPdef
  have hP1 : lg ≤ P := by
    calc lg = lg ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ lg ^ L := Real.rpow_le_rpow_of_exponent_le (by linarith) hL
  have hP0 : 0 < P := by linarith
  set ρ := (X : ℝ) ^ (1 / 20 : ℝ) with hρdef
  obtain ⟨hρ1, hρX, hXρ, h35, h910, h14, hV50⟩ := rho_facts X ρ hX1 hρdef
  obtain ⟨s, hs0, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = lg :=
    ⟨Real.sqrt lg, Real.sqrt_pos.2 hlg0, Real.sq_sqrt hlg0.le⟩
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : ℝ, Δ = 1 / (P * lg ^ 4) := ⟨_, rfl⟩
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = Δ / (4 * s) := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 16 * P * lg ^ 5 := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = 1 / (P * lg ^ 3) := ⟨_, rfl⟩
  obtain ⟨hΔ0, hΔsmall, hh0, hh1, hhd, hTh2, hT2, hTρ, hhρ, hu, hlgΔ, hΔl, hu0⟩ :=
    params lg P ρ Cs Cd Ch Δ s h T u hCs hCd hCh hlg hP1 hρK hs0 hs2 hΔdef hhdef hTdef hudef
  obtain ⟨hC0, hC0B, hTE', hlgK'⟩ := rpow_misc lg P L B E K hlg1000 hPdef hL hB hE hK
  have hTE : T + 1 ≤ lg ^ E := by rw [hTdef]; exact hTE'
  have hlgK : lg ^ (-K) ≤ Δ := by rw [hΔdef]; exact hlgK'
  have hhle := h_le_lemma X lg s Δ h hX hlgdef hs0 hs2 hΔ0 hΔsmall hhdef hlg1000
  have hφ1 : (1 : ℝ) ≤ (V.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 hV1
  have hφV : (V.totient : ℝ) ≤ V := by exact_mod_cast Nat.totient_le V
  have hφ0 : (0 : ℝ) < (V.totient : ℝ) := by linarith
  have hVρ : (V : ℝ) ≤ ρ := hVle.trans hV50
  have hΔ6 : Δ ≤ 1 / 6 := by linarith
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := exp_bds Δ hΔ0 hΔ6
  set ex := Real.exp Δ with hex
  set en := Real.exp (-Δ) with hen
  rw [← hudef] at hXy hyy'
  have hyy'r : (y : ℝ) ≤ y' := by exact_mod_cast hyy
  have hy3r : (y' : ℝ) ≤ 3 * X := by exact_mod_cast hy3
  have hXyr : (X : ℝ) ≤ y := by nlinarith [mul_pos hX0 hu0]
  have hXyN : X ≤ y := by exact_mod_cast hXyr
  have hy0 : (0 : ℝ) < y := by linarith
  have hy'0 : (0 : ℝ) < y' := by linarith
  obtain ⟨haP, hbP, habP, haM, hbM, habM⟩ := interval_reals X y y' Δ u lg ex en hXr hyy'r hy3r hXy
    hyy' hu hΔ0 hΔsmall hlg1000 hlgΔ e1 e2 e4 e5 e6 e7
  have hay : 2 ≤ (y : ℝ) * en := by linarith
  have hay' : 2 ≤ (y : ℝ) * ex := by linarith
  obtain ⟨hp01, hp2, hp3, hp4, -, -, hpsum⟩ := hW ((y : ℝ) * en) ((y' : ℝ) * ex) h hay habP hh0 hh1
  obtain ⟨hm01, hm2, hm3, hm4, -, -, hmsum⟩ := hW ((y : ℝ) * ex) ((y' : ℝ) * en) h hay' habM hh0 hh1
  have hε : Real.exp (-(8 * lg)) = ((X : ℝ) ^ 8)⁻¹ := by
    rw [show 8 * lg = ((8 : ℕ) : ℝ) * lg by norm_num, Real.exp_neg, Real.exp_nat_mul, hlgdef,
      Real.exp_log hX0]
  have hI' : ∀ n ∈ Finset.Ioc y y', 1 - Real.exp (-(8 * lg)) ≤
      gW ((y : ℝ) * en) ((y' : ℝ) * ex) h n := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn1 : (y : ℝ) ≤ n := by exact_mod_cast hn.1.le
    have hn2 : (n : ℝ) ≤ y' := by exact_mod_cast hn.2
    have := hp2 Δ n hΔ0 (by
      have : (y : ℝ) * en * Real.exp Δ = y := by
        rw [mul_assoc, hen, ← Real.exp_add]; simp
      rw [this]; exact hn1) (by
      have : (y' : ℝ) * ex * Real.exp (-Δ) = y' := by
        rw [mul_assoc, hex, ← Real.exp_add]; simp
      rw [this]; exact hn2)
    rw [neg_div, hhd] at this
    exact this
  have hε0 : 0 ≤ Real.exp (-(8 * lg)) := (Real.exp_pos _).le
  have hε1 : Real.exp (-(8 * lg)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hupX := up_sand (psiI := psiI) (thW := thW) y y' X _ _ (fun n => (hp01 n).1) hpsum hI' hε hε1 hy3 hε0
  have hlowX : ∀ m b, thW (gW ((y : ℝ) * ex) ((y' : ℝ) * en) h) m b ≤
      psiI y y' m b + 3 * (64 * ((X : ℝ) ^ 2)⁻¹) := by
    intro m b
    have hyN : 0 < y := by exact_mod_cast hy0
    have hXN : 2 ≤ X := by omega
    have hout := minus_out X y y' Δ h (gW ((y : ℝ) * ex) ((y' : ℝ) * en) h) hXN hy3 hyy hΔ0 hΔl hh0
      hhd hyN hm3 hm4 (fun n => (hm01 n).1)
    exact thW_low (psiI := psiI) (thW := thW) y y' m b _ (fun n => (hm01 n).1) (fun n => (hm01 n).2) hmsum _ (by positivity) hout
  have he1 : (0 : ℝ) ≤ 9 * (X : ℝ) ^ 2 * ((X : ℝ) ^ 8)⁻¹ := by positivity
  have he2 : (0 : ℝ) ≤ 3 * (64 * ((X : ℝ) ^ 2)⁻¹) := by positivity
  have hsum := caseB_sum (psiI := psiI) (thW := thW) S V a f y y' _ _ _ _ hS he1 he2 hlowX hupX
  have hρinv : (X : ℝ) ^ (-(1 / 20 : ℝ)) ≤ h := by
    rw [Real.rpow_neg hX0.le]
    change ρ⁻¹ ≤ h
    have hρ0 : 0 < ρ := by linarith
    rw [← one_div, div_le_iff₀ hρ0]
    linarith
  have hbdp : (y' : ℝ) * ex - y * en ≤ 4 * X := by linarith
  have hbdp0 : 0 ≤ (y' : ℝ) * ex - y * en := by linarith
  have hbdm : (y' : ℝ) * en - y * ex ≤ 4 * X := by linarith
  have hbdm0 : 0 ≤ (y' : ℝ) * en - y * ex := by linarith
  have hSp := hSmX (P * lg ^ 9) ((y : ℝ) * en) ((y' : ℝ) * ex) h T hC0 hC0B haP habP hbP hρinv hhle hT2
    hTh2.ge hTE
  have hSm := hSmX (P * lg ^ 9) ((y : ℝ) * ex) ((y' : ℝ) * en) h T hC0 hC0B haM habM (by linarith) hρinv
    hhle hT2 hTh2.ge hTE
  have hsn1 := smooth_num X lg L K P ρ ((y' : ℝ) * ex - y * en) hX0.le (by linarith) (by linarith) hPdef hK
    hbdp hbdp0 (by rw [h910])
  have hsn2 := smooth_num X lg L K P ρ ((y' : ℝ) * en - y * ex) hX0.le (by linarith) (by linarith) hPdef hK
    hbdm hbdm0 (by rw [h910])
  have hSp' : ∑ q ∈ S, |thW (gW ((y : ℝ) * en) ((y' : ℝ) * ex) h) (V * q) (f q) -
      thW (gW ((y : ℝ) * en) ((y' : ℝ) * ex) h) V a / q.totient| ≤
      Cs * (5 * X / (P * lg ^ 2) + ρ ^ 18) / (V.totient : ℝ) := by
    refine hSp.trans ?_
    apply div_le_div_of_nonneg_right _ hφ0.le
    exact mul_le_mul_of_nonneg_left hsn1 hCs.le
  have hSm' : ∑ q ∈ S, |thW (gW ((y : ℝ) * ex) ((y' : ℝ) * en) h) (V * q) (f q) -
      thW (gW ((y : ℝ) * ex) ((y' : ℝ) * en) h) V a / q.totient| ≤
      Cs * (5 * X / (P * lg ^ 2) + ρ ^ 18) / (V.totient : ℝ) := by
    refine hSm.trans ?_
    apply div_le_div_of_nonneg_right _ hφ0.le
    exact mul_le_mul_of_nonneg_left hsn2 hCs.le
  -- diagonal
  have hDp := hDX ((y : ℝ) * en) ((y' : ℝ) * ex) h T haP habP hbP hh0 hh1 hT2 hTE
  have hDm := hDX ((y : ℝ) * ex) ((y' : ℝ) * en) h T haM habM hbM hh0 hh1 hT2 hTE
  have hκ0 : 0 ≤ lg ^ (-K) := Real.rpow_nonneg hlg0.le _
  have hErr := fun (a' b' : ℝ) (ha : (X : ℝ) ≤ a') (hb : b' ≤ 4 * X) (hab : a' < b') =>
    err_bound X V b' h T lg ρ hX hlgdef hρdef hV1 hVρ (by linarith) hb hT2 hTρ hh0 hhρ hTh2 (by linarith)
  have hG := G_bound X y y' Δ h (lg ^ (-K)) Cd _ _ (1040 * lg ^ 4 * ρ ^ 13) (V.totient : ℝ)
    (thW (gW ((y : ℝ) * en) ((y' : ℝ) * ex) h) V a) (thW (gW ((y : ℝ) * ex) ((y' : ℝ) * en) h) V a)
    hXyN hyy hy3 hΔ0 hΔ6 hh1 hh0 hφ1 hκ0 hlgK hCd.le
    (hErr _ _ haP hbP habP) (hErr _ _ haM hbM habM) hDp hDm
  have hρ0 : 0 < ρ := by linarith
  have hI0 : 0 ≤ ∑ q ∈ S, 1 / (q.totient : ℝ) := Finset.sum_nonneg (fun q _ => by positivity)
  have hGI := mul_le_mul hG hI hI0 (by positivity)
  have hNN : (S.card : ℝ) * (9 * (X : ℝ) ^ 2 * ((X : ℝ) ^ 8)⁻¹ + 3 * (64 * ((X : ℝ) ^ 2)⁻¹)) ≤
      ρ ^ 5 * (9 * (X : ℝ) ^ 2 * ((X : ℝ) ^ 8)⁻¹ + 3 * (64 * ((X : ℝ) ^ 2)⁻¹)) :=
    mul_le_mul_of_nonneg_right (by rw [← h14]; exact hN) (by positivity)
  have hP1' : 1 ≤ P := by linarith
  have hfin := final_num Cs Cd Ch lg P ρ (V.totient : ℝ) X hCs hCd hCh hlg hP1' hρK hφ1
    (hφV.trans hVρ) hXρ
  rw [← hΔdef] at hfin
  linarith [hsum, hSp', hSm', hGI, hNN, hfin]

set_option maxHeartbeats 6400000 in
theorem P_theta (hSm : (∃ C : ℝ, 0 < C ∧ ∀ (B E K ε₀ : ℝ), 2 ≤ B → 0 < ε₀ → ε₀ ≤ 1 / 100 →
    ∀ᶠ X : ℕ in Filter.atTop, ∀ p₀ : ℕ, (∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) → Squarefree d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
    ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Real.log X ^ E) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
        Real.log X ^ (-K)) →
      ∀ (V a : ℕ) (f : ℕ → ℕ), 1 ≤ V → Squarefree V → (V : ℝ) ≤ (X : ℝ) ^ (2 * ε₀) →
        (∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log (X : ℝ) ^ 2) →
        (p₀.Prime → ¬ p₀ ∣ V) → Nat.Coprime a V →
        (∀ q : ℕ, 1 ≤ q → f q % V = a % V ∧ Nat.Coprime (f q) (V * q)) →
        ∀ (C₀ a' b' h T : ℝ), 2 ≤ C₀ → C₀ ≤ Real.log X ^ B → (X : ℝ) ≤ a' → a' < b' →
          b' ≤ 4 * X → (X : ℝ) ^ (-(1 / 20 : ℝ)) ≤ h → h ≤ 1 / (4 * Real.sqrt (Real.log (2 * X))) →
          2 ≤ T → 16 * Real.log X ≤ (T * h) ^ 2 → T + 1 ≤ Real.log X ^ E →
          ∑ q ∈ (Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter
              (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)),
            |thW (gW a' b' h) (V * q) (f q) - thW (gW a' b' h) V a / q.totient| ≤
            C * ((b' - a') * C₀ * Real.log X ^ (2 - K) + X * Real.log X ^ (7 : ℝ) / C₀ +
              (X : ℝ) ^ (9 / 10 : ℝ)) / V.totient)) (hD : (∃ C : ℝ, 0 < C ∧ ∀ (X p₀ : ℕ) (B E K ε₀ : ℝ), (∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) → Squarefree d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
    ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Real.log X ^ E) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
        Real.log X ^ (-K)) → 3 ≤ X →
      ∀ (V a : ℕ), 1 ≤ V → Squarefree V → (V : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) →
        (∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ V) →
        Nat.Coprime a V →
        ∀ (a' b' h T : ℝ), (X : ℝ) ≤ a' → a' < b' → b' ≤ 4 * X → 0 < h → h ≤ 1 → 2 ≤ T →
          T + 1 ≤ Real.log X ^ E →
          |thW (gW a' b' h) V a - (b' - a') * Real.exp (h ^ 2 / 2) / V.totient| ≤
            3 * (b' - a') * Real.log X ^ (-K) / V.totient +
              C * (b' ^ (3 / 5 : ℝ) * Real.log (V * b' * T) ^ 4 / h +
                b' ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h))) (hC : (∀ (r : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 3 ≤ x →
    ∑ q ∈ (Finset.Icc 1 x).filter Squarefree, ((r : ℝ) ^ (2 * q.primeFactors.card)) / q.totient ≤
      C * Real.log x ^ (r ^ 2))) (hW : ∀ a b h : ℝ, 2 ≤ a → a < b → 0 < h → h ≤ 1 →
    (∀ n : ℕ, 0 ≤ gW a b h n ∧ gW a b h n ≤ 1) ∧
    (∀ (Δ : ℝ) (n : ℕ), 0 < Δ → a * Real.exp Δ ≤ n → (n : ℝ) ≤ b * Real.exp (-Δ) →
      1 - Real.exp (-Δ ^ 2 / (2 * h ^ 2)) ≤ gW a b h n) ∧
    (∀ n : ℕ, b ≤ n → gW a b h n ≤ Real.exp (-(Real.log n - Real.log b) ^ 2 / (2 * h ^ 2))) ∧
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ a →
      gW a b h n ≤ Real.exp (-(Real.log a - Real.log n) ^ 2 / (2 * h ^ 2))) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re ≤ 1 →
      ‖wW a b h ρ‖ ≤ (b - a) * a ^ (ρ.re - 1) * Real.exp (h ^ 2 / 2)) ∧
    wW a b h 1 = ((b - a) * Real.exp (h ^ 2 / 2) : ℝ) ∧
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * gW a b h n)) :
    ∀ L B E K ε₀ : ℝ, 1 ≤ L → L + 9 ≤ B → L + 6 ≤ E → 2 * L + 16 ≤ K → 0 < ε₀ → ε₀ ≤ 1 / 100 →
      (∀ᶠ X : ℕ in Filter.atTop, ∀ p₀ : ℕ, (∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) → Squarefree d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
    ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Real.log X ^ E) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
        Real.log X ^ (-K)) →
    ∀ (V a : ℕ) (f : ℕ → ℕ), 1 ≤ V → Squarefree V → (V : ℝ) ≤ (X : ℝ) ^ (2 * ε₀) →
        (∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log (X : ℝ) ^ 2) →
        (p₀.Prime → ¬ p₀ ∣ V) → Nat.Coprime a V →
        (∀ q : ℕ, 1 ≤ q → f q % V = a % V ∧ Nat.Coprime (f q) (V * q)) →
      ∀ y y' : ℕ, X ≤ y → y ≤ y' → y' ≤ 3 * X →
        ∑ q ∈ (Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter
              (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)),
          |psiI y y' (V * q) (f q) - psiI y y' V a / q.totient| ≤
          X * Real.log X ^ (-L) / V.totient) := by
  intro L B E K ε₀ hL hB hE hK hε hε1
  obtain ⟨Cs, hCs, hCsX⟩ := hSm
  obtain ⟨Cd, hCd, hCdX⟩ := hD
  obtain ⟨Ch, hCh, hChX⟩ := hC 1
  have ev0 := hCsX B E K ε₀ (by linarith) hε hε1
  have ev1 := log_ev (1000 * (Cs + Ch + 1))
  have ev2 := polylog_ev (100000 * (Cs + 1) * (Cd + 1) * (Ch + 1)) L (1 / 20) 5 (by norm_num)
  have ev3 : ∀ᶠ X : ℕ in Filter.atTop, 4 ≤ X := Filter.eventually_ge_atTop 4
  filter_upwards [ev0, ev1, ev2, ev3] with X h0 h1 h2 h3
  intro p₀ hZ V a f hV1 hVsq hVle hVp hp₀ hcop hf y y' hXy hyy' hy3
  have hX1 : 1 ≤ X := by omega
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hX0 : (0 : ℝ) < X := by linarith
  have hlg1000 : 1000 ≤ Real.log (X : ℝ) := by nlinarith
  have hlg0 : 0 < Real.log (X : ℝ) := by linarith
  have hP1 : Real.log (X : ℝ) ≤ Real.log (X : ℝ) ^ L := by
    calc Real.log (X : ℝ) = Real.log (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.log (X : ℝ) ^ L := Real.rpow_le_rpow_of_exponent_le (by linarith) hL
  set lg := Real.log (X : ℝ) with hlgdef
  set P := lg ^ L with hPdef
  set ρ := (X : ℝ) ^ (1 / 20 : ℝ) with hρdef
  obtain ⟨hρ1, hρX, hXρ, h35, h910, h14, hV50⟩ := rho_facts X ρ hX1 hρdef
  have hKc : (100000 : ℝ) ≤ 100000 * (Cs + 1) * (Cd + 1) * (Ch + 1) := by
    have a1 : 1 ≤ Cs + 1 := by linarith
    have a2 : 1 ≤ Cd + 1 := by linarith
    have a3 : 1 ≤ Ch + 1 := by linarith
    have h1 := mul_le_mul a1 a2 zero_le_one (by linarith)
    have h2 := mul_le_mul h1 a3 zero_le_one (by nlinarith)
    nlinarith
  have hP1' : 1 ≤ P := by linarith
  have hρbig : 100000 ≤ ρ := by
    have hw : 1 ≤ P * lg ^ 5 := by
      have : 1 ≤ lg ^ 5 := one_le_pow₀ (by linarith)
      nlinarith
    nlinarith
  have h3' : (3 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    rw [h14]
    have : ρ ≤ ρ ^ 5 := by
      calc _ = ρ ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hρ1 (by norm_num)
    linarith
  obtain ⟨hS, hI, hN⟩ := S_facts X V p₀ Ch hChX hX1 h3'
  set S := (Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter
    (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)) with hSdef
  have hN' : (S.card : ℝ) ≤ ρ ^ 5 := by rw [← h14]; exact hN
  have hVleX : (V : ℝ) ≤ (X : ℝ) ^ (1 / 50 : ℝ) :=
    hVle.trans (Real.rpow_le_rpow_of_exponent_le hXr (by linarith))
  have hSmX := h0 p₀ hZ V a f hV1 hVsq hVle hVp hp₀ hcop hf
  have hDX := hCdX X p₀ B E K ε₀ hZ (by omega) V a hV1 hVsq
    (hVle.trans (Real.rpow_le_rpow_of_exponent_le hXr (by linarith)))
    (fun p hp hpV => (hVp p hp hpV).trans (by
      calc lg ^ 2 = lg ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ lg ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)))
    hp₀ hcop
  have hφ1 : (1 : ℝ) ≤ (V.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 hV1
  have hφV : (V.totient : ℝ) ≤ V := by exact_mod_cast Nat.totient_le V
  have hφ0 : (0 : ℝ) < (V.totient : ℝ) := by linarith
  have hVρ : (V : ℝ) ≤ ρ := hVleX.trans hV50
  have hP0 : 0 < P := by linarith
  set u := 1 / (P * lg ^ 3) with hudef
  have hu0 : 0 < u := by rw [hudef]; positivity
  -- the easy pieces
  have easy : ∀ y1 y2 : ℕ, X ≤ y1 → y1 ≤ y2 → y2 ≤ 3 * X →
      ((X : ℝ) * (1 + u) ≤ y1 ∨ (y2 : ℝ) - y1 ≤ (X : ℝ) * u + 1) →
      ∑ q ∈ S, |psiI y1 y2 (V * q) (f q) - psiI y1 y2 V a / q.totient| ≤
        (X : ℝ) / (2 * P * (V.totient : ℝ)) := by
    intro y1 y2 h1y h12 h2y hcond
    have hy1r : (X : ℝ) ≤ y1 := by exact_mod_cast h1y
    have hy2r : (y2 : ℝ) ≤ 3 * X := by exact_mod_cast h2y
    have hy1y2 : (y1 : ℝ) ≤ y2 := by exact_mod_cast h12
    by_cases hlen : (y2 : ℝ) - y1 ≤ (X : ℝ) * u + 1
    · have hlog : Real.log (y2 : ℝ) ≤ 2 * lg := by
        calc Real.log (y2 : ℝ) ≤ Real.log ((X : ℝ) ^ 2) := by
              apply Real.log_le_log (by linarith)
              nlinarith
          _ = 2 * lg := by rw [Real.log_pow, hlgdef]; norm_num
      have hℓ : 0 ≤ (X : ℝ) * u + 1 := by positivity
      have hA := caseA (psiI := psiI) V a f S y1 y2 ((X : ℝ) * u + 1) Ch lg (ρ ^ 5) hV1 hS h12 hlen hlog hlg0.le hℓ hI hN'
      refine hA.trans ?_
      exact caseA_num Cs Cd Ch lg P ρ (V.totient : ℝ) V X hCs hCd hCh h1 hP1' h2 hφ1 hφV hVρ hXρ
    · have hXy' : (X : ℝ) * (1 + u) ≤ y1 := by
        rcases hcond with h | h
        · exact h
        · exact absurd h hlen
      have hyy' : (X : ℝ) * u ≤ (y2 : ℝ) - y1 := by linarith [not_le.mp hlen]
      have h3X : 4 ≤ X := h3
      exact caseB (gW := gW) (psiI := psiI) (thW := thW) (wW := wW) hW X L B E K Cs Cd Ch V a f S y1 y2 hL hB hE hK hCs hCd hCh h3 h1 h2 hV1 hVleX hS hI hN
        hSmX hDX hXy' hyy' h12 h2y
  have hfinal : (X : ℝ) * lg ^ (-L) / (V.totient : ℝ) = 2 * ((X : ℝ) / (2 * P * (V.totient : ℝ))) := by
    rw [Real.rpow_neg hlg0.le, ← hPdef]
    field_simp
  rw [hfinal]
  by_cases hc : (X : ℝ) * (1 + u) ≤ y ∨ (y' : ℝ) - y ≤ (X : ℝ) * u + 1
  · have := easy y y' hXy hyy' hy3 hc
    have hpos : 0 ≤ (X : ℝ) / (2 * P * (V.totient : ℝ)) := by positivity
    linarith
  · rw [not_or] at hc
    obtain ⟨hc1, hc2⟩ := hc
    rw [not_le] at hc1 hc2
    have hyr : (X : ℝ) ≤ y := by exact_mod_cast hXy
    have hy'r : (y' : ℝ) ≤ 3 * X := by exact_mod_cast hy3
    set z := ⌈(X : ℝ) * (1 + u)⌉₊ with hz
    have hz1 : (X : ℝ) * (1 + u) ≤ z := Nat.le_ceil _
    have hz2 : (z : ℝ) < (X : ℝ) * (1 + u) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hyz : y ≤ z := by
      have : (y : ℝ) < z := by linarith
      exact_mod_cast this.le
    have hzy' : z ≤ y' := by
      have : (z : ℝ) < y' := by nlinarith
      exact_mod_cast this.le
    have hz3 : z ≤ 3 * X := hzy'.trans hy3
    have hXz : X ≤ z := by
      have : (X : ℝ) ≤ z := by nlinarith
      exact_mod_cast this
    have e1 := easy y z hXy hyz hz3 (Or.inr (by nlinarith))
    have e2 := easy z y' hXz hzy' hy3 (Or.inl hz1)
    have hsplit : ∀ q ∈ S, |psiI y y' (V * q) (f q) - psiI y y' V a / q.totient| ≤
        |psiI y z (V * q) (f q) - psiI y z V a / q.totient| +
          |psiI z y' (V * q) (f q) - psiI z y' V a / q.totient| := by
      intro q _
      rw [psiI_add (psiI := psiI) y z y' (V * q) (f q) hyz hzy', psiI_add (psiI := psiI) y z y' V a hyz hzy']
      have : psiI y z (V * q) (f q) + psiI z y' (V * q) (f q) -
          (psiI y z V a + psiI z y' V a) / (q.totient : ℝ) =
          (psiI y z (V * q) (f q) - psiI y z V a / q.totient) +
            (psiI z y' (V * q) (f q) - psiI z y' V a / q.totient) := by ring
      rw [this]
      exact abs_add_le _ _
    calc ∑ q ∈ S, |psiI y y' (V * q) (f q) - psiI y y' V a / q.totient|
        ≤ ∑ q ∈ S, (|psiI y z (V * q) (f q) - psiI y z V a / q.totient| +
          |psiI z y' (V * q) (f q) - psiI z y' V a / q.totient|) := Finset.sum_le_sum hsplit
      _ = _ := Finset.sum_add_distrib
      _ ≤ _ := add_le_add e1 e2
      _ = _ := by ring

end
end Pp

end Qp

-- ===== part ZS =====
namespace Qz

open Classical

namespace ZSm

theorem zs_rpow_aux (a B : ℝ) (ha : 0 < a) (hB : 0 ≤ B) :
    ∀ᶠ u : ℝ in Filter.atTop, u ^ B ≤ (a * u) ^ (B + 1) := by
  filter_upwards [Filter.eventually_ge_atTop (max 1 (1 / a ^ (B + 1)))] with u hu
  have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu
  have hu0 : 0 < u := by linarith
  have hu2 : 1 / a ^ (B + 1) ≤ u := le_trans (le_max_right _ _) hu
  have hapos : 0 < a ^ (B + 1) := Real.rpow_pos_of_pos ha _
  have h1 : 1 ≤ a ^ (B + 1) * u := by
    rw [div_le_iff₀ hapos] at hu2; linarith
  rw [Real.mul_rpow ha.le hu0.le, Real.rpow_add hu0, Real.rpow_one]
  have : 0 < u ^ B := Real.rpow_pos_of_pos hu0 _
  nlinarith


theorem zs_core (d : ℕ) [NeZero d] (x T η C Dd : ℝ) (hx : 1 < x) (hC : 0 < C)
    (hT : 3 ≤ T) (hd1 : 1 ≤ (d : ℝ)) (hη : 0 < η)
    (hdT : ((d : ℝ) * T) ^ 6 ≤ x ^ (1 / 2 : ℝ))
    (hlogle : Real.log ((d : ℝ) * T) ≤ Real.log x)
    (hlog1 : 1 ≤ Real.log ((d : ℝ) * T))
    (hDens : ∀ (T σ : ℝ), 2 ≤ T → 1 / 2 ≤ σ → ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
        C * ((d : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((d : ℝ) * T) ^ Dd)
    (S : DirichletCharacter ℂ d → Finset ℂ)
    (hS : ∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T)
    (hβ : ∀ χ, ∀ ρ ∈ S χ, ρ.re < 1 - η) :
    ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * x ^ (ρ.re - 1) ≤
      (Real.log x + 2) * (Real.exp 1 * C * Real.log x ^ |Dd| * x ^ (-(η / 2))) := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx
  set L := Real.log x with hLdef
  set N : ℕ := ⌈L⌉₊ + 1 with hN
  set σ : ℕ → ℝ := fun j => 1 / 2 + (j : ℝ) / L with hσ
  set m : DirichletCharacter ℂ d → ℂ → ℝ :=
    fun χ ρ => ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) with hm
  have hm0 : ∀ χ ρ, 0 ≤ m χ ρ := fun χ ρ => Nat.cast_nonneg _
  have hxL : x ^ (1 / L) = Real.exp 1 := by
    have h1 : Real.log x * (1 / L) = 1 := by rw [← hLdef]; field_simp
    rw [Real.rpow_def_of_pos hx0, h1]
  have pt : ∀ β : ℝ, 1 / 2 ≤ β → β < 1 → x ^ (β - 1) ≤
      ∑ j ∈ Finset.range N, if σ j ≤ β then Real.exp 1 * x ^ (σ j - 1) else 0 := by
    intro β hβ1 hβ2
    have hnn : 0 ≤ (β - 1 / 2) * L := by nlinarith
    set j := ⌊(β - 1 / 2) * L⌋₊ with hj
    have hjle : (j : ℝ) ≤ (β - 1 / 2) * L := Nat.floor_le hnn
    have hjlt : (β - 1 / 2) * L < j + 1 := Nat.lt_floor_add_one _
    have hjN : j < N := by
      have h1 := Nat.le_ceil L
      have : (j : ℝ) < (⌈L⌉₊ : ℝ) + 1 := by nlinarith
      rw [hN]
      exact_mod_cast this
    have hσj : σ j ≤ β := by
      simp only [hσ]
      have : (j : ℝ) / L ≤ β - 1 / 2 := by rw [div_le_iff₀ hL]; exact hjle
      linarith
    have hβσ : β - σ j ≤ 1 / L := by
      simp only [hσ]
      have : β - 1 / 2 ≤ ((j : ℝ) + 1) / L := by rw [le_div_iff₀ hL]; linarith
      have h2 : ((j : ℝ) + 1) / L = (j : ℝ) / L + 1 / L := by ring
      linarith
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j => if σ j ≤ β then Real.exp 1 * x ^ (σ j - 1) else 0)
      (fun i _ => by split_ifs <;> positivity) (Finset.mem_range.2 hjN))
    show x ^ (β - 1) ≤ if σ j ≤ β then Real.exp 1 * x ^ (σ j - 1) else 0
    rw [if_pos hσj]
    have e1 : x ^ (β - 1) = x ^ (σ j - 1) * x ^ (β - σ j) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have e2 : x ^ (β - σ j) ≤ x ^ (1 / L) :=
      Real.rpow_le_rpow_of_exponent_le hx.le hβσ
    rw [e1]
    calc x ^ (σ j - 1) * x ^ (β - σ j) ≤ x ^ (σ j - 1) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (e2.trans hxL.le) (by positivity)
      _ = Real.exp 1 * x ^ (σ j - 1) := by ring
  have step1 : ∑ χ, ∑ ρ ∈ S χ, m χ ρ * x ^ (ρ.re - 1) ≤
      ∑ χ, ∑ ρ ∈ S χ, m χ ρ *
        ∑ j ∈ Finset.range N, (if σ j ≤ ρ.re then Real.exp 1 * x ^ (σ j - 1) else 0) := by
    refine Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun ρ hρ => ?_
    exact mul_le_mul_of_nonneg_left (pt ρ.re (hS χ ρ hρ).2.1 (hS χ ρ hρ).2.2.1) (hm0 χ ρ)
  have step2 : ∑ χ, ∑ ρ ∈ S χ, m χ ρ *
        ∑ j ∈ Finset.range N, (if σ j ≤ ρ.re then Real.exp 1 * x ^ (σ j - 1) else 0) =
      ∑ j ∈ Finset.range N, Real.exp 1 * x ^ (σ j - 1) *
        ∑ χ, ∑ ρ ∈ (S χ).filter (fun ρ => σ j ≤ ρ.re), m χ ρ := by
    have hj : ∀ j, ∑ χ, ∑ ρ ∈ S χ, m χ ρ * (if σ j ≤ ρ.re then Real.exp 1 * x ^ (σ j - 1) else 0)
        = Real.exp 1 * x ^ (σ j - 1) *
          ∑ χ, ∑ ρ ∈ (S χ).filter (fun ρ => σ j ≤ ρ.re), m χ ρ := by
      intro j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      split_ifs <;> simp [mul_comm]
    calc _ = ∑ χ, ∑ j ∈ Finset.range N, ∑ ρ ∈ S χ,
            m χ ρ * (if σ j ≤ ρ.re then Real.exp 1 * x ^ (σ j - 1) else 0) :=
          Finset.sum_congr rfl fun χ _ => by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ j ∈ Finset.range N, ∑ χ, ∑ ρ ∈ S χ,
            m χ ρ * (if σ j ≤ ρ.re then Real.exp 1 * x ^ (σ j - 1) else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => by
          rw [hj j]
  have hbd : ∀ j ∈ Finset.range N, Real.exp 1 * x ^ (σ j - 1) *
        ∑ χ, ∑ ρ ∈ (S χ).filter (fun ρ => σ j ≤ ρ.re), m χ ρ ≤
      Real.exp 1 * C * L ^ |Dd| * x ^ (-(η / 2)) := by
    intro j _
    have hσ0 : 1 / 2 ≤ σ j := by
      simp only [hσ]; have : 0 ≤ (j : ℝ) / L := by positivity
      linarith
    have hpos : 0 ≤ Real.exp 1 * C * L ^ |Dd| * x ^ (-(η / 2)) := by positivity
    by_cases hc : σ j < 1 - η
    · have hA := hDens T (σ j) (by linarith) hσ0 (fun χ => (S χ).filter (fun ρ => σ j ≤ ρ.re))
        (fun χ ρ hρ => by
          rw [Finset.mem_filter] at hρ
          exact ⟨(hS χ ρ hρ.1).1, hρ.2, (hS χ ρ hρ.1).2.2.2⟩)
      set a := 1 - σ j with ha
      have ha0 : η < a := by linarith
      have hdT0 : 0 ≤ (d : ℝ) * T := by positivity
      have hP : ((d : ℝ) * T) ^ (6 * a) ≤ x ^ (1 / 2 * a) := by
        have e1 : ((d : ℝ) * T) ^ (6 * a) = (((d : ℝ) * T) ^ (6 : ℕ)) ^ a := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hdT0]; norm_num
        rw [e1, Real.rpow_mul hx0.le]
        exact Real.rpow_le_rpow (by positivity) hdT (by linarith)
      have hX : x ^ (σ j - 1) * x ^ (1 / 2 * a) ≤ x ^ (-(η / 2)) := by
        rw [← Real.rpow_add hx0]
        exact Real.rpow_le_rpow_of_exponent_le hx.le (by rw [ha]; linarith)
      have hlg : Real.log ((d : ℝ) * T) ^ Dd ≤ L ^ |Dd| := by
        rcases le_or_gt 0 Dd with h | h
        · rw [abs_of_nonneg h]; exact Real.rpow_le_rpow (by linarith) hlogle h
        · rw [abs_of_neg h]
          calc Real.log ((d : ℝ) * T) ^ Dd ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos hlog1 h.le
            _ ≤ L ^ (-Dd) := Real.one_le_rpow (by linarith) (by linarith)
      have hlg0 : 0 ≤ Real.log ((d : ℝ) * T) ^ Dd := by positivity
      have hP0 : 0 ≤ ((d : ℝ) * T) ^ (6 * a) := by positivity
      calc Real.exp 1 * x ^ (σ j - 1) *
            ∑ χ, ∑ ρ ∈ (S χ).filter (fun ρ => σ j ≤ ρ.re), m χ ρ
          ≤ Real.exp 1 * x ^ (σ j - 1) *
            (C * ((d : ℝ) * T) ^ (6 * a) * Real.log ((d : ℝ) * T) ^ Dd) :=
            mul_le_mul_of_nonneg_left hA (by positivity)
        _ = (Real.exp 1 * C * Real.log ((d : ℝ) * T) ^ Dd) *
            (x ^ (σ j - 1) * ((d : ℝ) * T) ^ (6 * a)) := by ring
        _ ≤ (Real.exp 1 * C * L ^ |Dd|) * (x ^ (σ j - 1) * x ^ (1 / 2 * a)) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hlg (by positivity)
            · exact mul_le_mul_of_nonneg_left hP (by positivity)
            · positivity
            · positivity
        _ ≤ (Real.exp 1 * C * L ^ |Dd|) * x ^ (-(η / 2)) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ = _ := by ring
    · have hc := not_lt.1 hc
      have : ∑ χ, ∑ ρ ∈ (S χ).filter (fun ρ => σ j ≤ ρ.re), m χ ρ = 0 :=
        Finset.sum_eq_zero fun χ _ => Finset.sum_eq_zero fun ρ hρ => by
          rw [Finset.mem_filter] at hρ
          have := hβ χ ρ hρ.1
          linarith [hρ.2]
      rw [this, mul_zero]; exact hpos
  have hN2 : (N : ℝ) ≤ L + 2 := by
    have := Nat.ceil_lt_add_one hL.le
    rw [hN]; push_cast; linarith
  have hpos : 0 ≤ Real.exp 1 * C * L ^ |Dd| * x ^ (-(η / 2)) := by positivity
  calc ∑ χ, ∑ ρ ∈ S χ, m χ ρ * x ^ (ρ.re - 1)
      ≤ _ := step1
    _ = _ := step2
    _ ≤ ∑ j ∈ Finset.range N, Real.exp 1 * C * L ^ |Dd| * x ^ (-(η / 2)) :=
        Finset.sum_le_sum hbd
    _ = N * (Real.exp 1 * C * L ^ |Dd| * x ^ (-(η / 2))) := by simp
    _ ≤ (L + 2) * (Real.exp 1 * C * L ^ |Dd| * x ^ (-(η / 2))) :=
        mul_le_mul_of_nonneg_right hN2 hpos

set_option maxHeartbeats 2000000 in
/-- ZS: zero sums from ZFR and zero density. -/
theorem ZS_of (hZ : ∀ B C : ℝ, 1 ≤ B → ∃ c : ℝ, 0 < c ∧ ∀ᶠ Q : ℕ in Filter.atTop, ∃ p₀ : ℕ,
    ∀ (d : ℕ) [NeZero d], d ≤ Q → Squarefree d →
      (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log Q ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
      ∀ χ : DirichletCharacter ℂ d, ∀ s : ℂ, s ≠ 1 →
        1 - c * Real.log (Real.log Q) / Real.log Q ≤ s.re → |s.im| ≤ Real.log Q ^ C →
        χ.LFunction s ≠ 0)
    (hD : ∃ C D : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T σ : ℝ), 2 ≤ T → 1 / 2 ≤ σ →
    ∀ S : DirichletCharacter ℂ q → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
        C * ((q : ℝ) * T) ^ (6 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ D) :
    ∀ B E : ℝ, 1 ≤ B → 1 ≤ E → ∃ c D : ℝ, 0 < c ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ 1 / 100 →
      ∀ᶠ X : ℕ in Filter.atTop, ∃ p₀ : ℕ, (∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (X : ℝ) ^ (3 * ε₀) → Squarefree d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log X ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
    ∀ S : DirichletCharacter ℂ d → Finset ℂ,
      (∀ χ, ∀ ρ ∈ S χ, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ Real.log X ^ E) →
      ∑ χ, ∑ ρ ∈ S χ, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (X : ℝ) ^ (ρ.re - 1) ≤
        Real.log X ^ (-(c / ε₀ - D))) := by
  intro B E hB hE
  obtain ⟨c₁, hc₁, hZev⟩ := hZ (B + 1) (E + 1) (by linarith)
  obtain ⟨C, Dd, hC, hDens⟩ := hD
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.1 hZev
  refine ⟨c₁ / 12, |Dd| + 2, by positivity, ?_⟩
  intro ε₀ hε hε1
  have hU : ∀ᶠ u : ℝ in Filter.atTop, 3 ≤ u ∧ 9 * C ≤ u ∧ Real.log 2 ≤ 2 * ε₀ * u ∧
      u ^ B ≤ (ε₀ * u) ^ (B + 1) ∧ u ^ E ≤ (ε₀ * u) ^ (E + 1) ∧
      -2 * Real.log ε₀ ≤ Real.log u := by
    filter_upwards [Filter.eventually_ge_atTop (max 3 (max (9 * C) (Real.log 2 / (2 * ε₀)))),
      zs_rpow_aux ε₀ B hε (by linarith), zs_rpow_aux ε₀ E hε (by linarith),
      Real.tendsto_log_atTop.eventually_ge_atTop (-2 * Real.log ε₀)] with u hu h1 h2 h3
    refine ⟨le_trans (le_max_left _ _) hu,
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu, ?_, h1, h2, h3⟩
    have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hV : ∀ᶠ x : ℝ in Filter.atTop, 3 ≤ x ∧ (((Q₀ + 1 : ℕ) : ℝ) ≤ x ^ (3 * ε₀)) ∧
      Real.log x ^ (6 * E) ≤ x ^ (3 / 10 : ℝ) := by
    have hlo := (isLittleO_log_rpow_rpow_atTop (6 * E) (by norm_num : (0 : ℝ) < 3 / 10)).bound
      one_pos
    filter_upwards [Filter.eventually_ge_atTop 3, hlo,
      (tendsto_rpow_atTop (by linarith : 0 < 3 * ε₀)).eventually_ge_atTop (((Q₀ + 1 : ℕ) : ℝ))]
      with x hx h1 h2
    refine ⟨hx, h2, ?_⟩
    have hx0 : 0 < x := by linarith
    have hlg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at h1
    linarith
  have hUX := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually hU
  have hVX := tendsto_natCast_atTop_atTop.eventually hV
  filter_upwards [hUX, hVX] with X hUX hVX
  obtain ⟨hL3, hL9, hL2, hLB, hLE, hLeps⟩ := hUX
  obtain ⟨hx3, hQ, hLx⟩ := hVX
  simp only [Function.comp] at hL3 hL9 hL2 hLB hLE hLeps
  set x : ℝ := (X : ℝ) with hxdef
  set L : ℝ := Real.log x with hLdef
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by linarith
  set t : ℝ := x ^ (3 * ε₀) with htdef
  set Q : ℕ := ⌊t⌋₊ with hQdef
  have hQ0 : Q₀ + 1 ≤ Q := Nat.le_floor hQ
  have hQpos : (0 : ℝ) < Q := by
    have : 1 ≤ Q := by omega
    exact_mod_cast this
  have ht0 : 0 ≤ t := by positivity
  have hQt : (Q : ℝ) ≤ t := Nat.floor_le ht0
  have ht1 : (1 : ℝ) ≤ t := by
    have : ((Q₀ + 1 : ℕ) : ℝ) ≥ 1 := by exact_mod_cast Nat.succ_pos Q₀
    linarith
  have htQ : t ≤ 2 * Q := by
    have h1 : t < Q + 1 := Nat.lt_floor_add_one t
    have h2 : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
    linarith
  have hlogt : Real.log t = 3 * ε₀ * L := by
    rw [htdef, Real.log_rpow hx0]
  have hlogQle : Real.log Q ≤ 3 * ε₀ * L := by
    rw [← hlogt]; exact Real.log_le_log hQpos hQt
  have hlogQge : ε₀ * L ≤ Real.log Q := by
    have h1 : Real.log (t / 2) ≤ Real.log Q :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_div (by positivity) (by norm_num), hlogt] at h1
    linarith
  have hεL : 0 < ε₀ * L := by positivity
  have hlogQpos : 0 < Real.log Q := lt_of_lt_of_le hεL hlogQge
  have hloglog : 1 / 2 * Real.log L ≤ Real.log (Real.log Q) := by
    have h1 : Real.log (ε₀ * L) ≤ Real.log (Real.log Q) := Real.log_le_log hεL hlogQge
    rw [Real.log_mul hε.ne' hL0.ne'] at h1
    linarith
  obtain ⟨p₀, hp₀⟩ := hQ₀ Q (by omega)
  refine ⟨p₀, ?_⟩
  intro d inst hdle hsq hpr hp0 S hS
  have hdQ : d ≤ Q := Nat.le_floor hdle
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hLB' : L ^ B ≤ Real.log Q ^ (B + 1) :=
    hLB.trans (Real.rpow_le_rpow hεL.le hlogQge (by linarith))
  have hLE' : L ^ E ≤ Real.log Q ^ (E + 1) :=
    hLE.trans (Real.rpow_le_rpow hεL.le hlogQge (by linarith))
  set T : ℝ := L ^ E with hTdef
  have hT3 : 3 ≤ T := by
    have : L ^ (1 : ℝ) ≤ L ^ E := Real.rpow_le_rpow_of_exponent_le (by linarith) hE
    rw [Real.rpow_one] at this
    linarith
  set η : ℝ := c₁ * Real.log L / (6 * ε₀ * L) with hηdef
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hη0 : 0 < η := by positivity
  have hηle : η ≤ c₁ * Real.log (Real.log Q) / Real.log Q := by
    have e1 : η = c₁ * (1 / 2 * Real.log L) / (3 * ε₀ * L) := by
      rw [hηdef]; field_simp; ring
    rw [e1]
    apply div_le_div₀ (mul_nonneg hc₁.le (by linarith)) _ hlogQpos hlogQle
    exact mul_le_mul_of_nonneg_left hloglog hc₁.le
  have hβ : ∀ χ, ∀ ρ ∈ S χ, ρ.re < 1 - η := by
    intro χ ρ hρ
    by_contra hcon
    have hcon := not_lt.1 hcon
    obtain ⟨h1, h2, h3, h4⟩ := hS χ ρ hρ
    refine hp₀ d hdQ hsq (fun p hp hpd => ?_) hp0 χ ρ ?_ ?_ ?_ h1
    · exact (hpr p hp hpd).trans hLB'
    · intro h; rw [h] at h3; simp at h3
    · have : 1 - c₁ * Real.log (Real.log Q) / Real.log Q ≤ 1 - η := by linarith
      linarith
    · exact h4.trans hLE'
  -- numerical facts for the core
  have hd_le : (d : ℝ) ≤ x ^ (3 / 100 : ℝ) :=
    hdle.trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith))
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hdT : ((d : ℝ) * T) ^ 6 ≤ x ^ (1 / 2 : ℝ) := by
    have e1 : (x ^ (3 / 100 : ℝ)) ^ 6 = x ^ (18 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    have e2 : T ^ 6 = L ^ (6 * E) := by
      rw [hTdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num; ring_nf
    calc ((d : ℝ) * T) ^ 6 = (d : ℝ) ^ 6 * T ^ 6 := mul_pow _ _ _
      _ ≤ x ^ (18 / 100 : ℝ) * x ^ (3 / 10 : ℝ) := by
          apply mul_le_mul
          · rw [← e1]; exact pow_le_pow_left₀ hd0 hd_le 6
          · rw [e2]; exact hLx
          · positivity
          · positivity
      _ = x ^ (48 / 100 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
      _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
  have hdT1 : (3 : ℝ) ≤ (d : ℝ) * T := by nlinarith
  have hlog1 : 1 ≤ Real.log ((d : ℝ) * T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogle : Real.log ((d : ℝ) * T) ≤ L := by
    apply Real.log_le_log (by linarith)
    calc (d : ℝ) * T ≤ ((d : ℝ) * T) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
      _ ≤ x ^ (1 / 2 : ℝ) := hdT
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
      _ = x := Real.rpow_one x
  have hcore := zs_core d x T η C Dd hx1 hC hT3 hd1 hη0 hdT hlogle hlog1
    (fun T σ => hDens d T σ) S hS hβ
  -- final arithmetic
  have hxη : x ^ (-(η / 2)) = L ^ (-(c₁ / 12 / ε₀)) := by
    rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hL0, ← hLdef]
    congr 1
    rw [hηdef]; field_simp
    first | done | norm_num
  have hkey : (L + 2) * Real.exp 1 * C ≤ L ^ 2 := by
    have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have h1 : (L + 2) * Real.exp 1 * C ≤ (3 * L) * 3 * C := by
      have : L + 2 ≤ 3 * L := by linarith
      have h0 : 0 < Real.exp 1 := Real.exp_pos 1
      calc (L + 2) * Real.exp 1 * C ≤ (3 * L) * Real.exp 1 * C := by gcongr
        _ ≤ (3 * L) * 3 * C := by gcongr
    calc (L + 2) * Real.exp 1 * C ≤ (3 * L) * 3 * C := h1
      _ = L * (9 * C) := by ring
      _ ≤ L * L := mul_le_mul_of_nonneg_left hL9 hL0.le
      _ = L ^ 2 := by ring
  show _ ≤ L ^ (-(c₁ / 12 / ε₀ - (|Dd| + 2)))
  have hLz : (0 : ℝ) < L := hL0
  have hR : L ^ (-(c₁ / 12 / ε₀ - (|Dd| + 2))) =
      L ^ (-(c₁ / 12 / ε₀)) * L ^ |Dd| * L ^ 2 := by
    rw [show -(c₁ / 12 / ε₀ - (|Dd| + 2)) = -(c₁ / 12 / ε₀) + |Dd| + 2 by ring,
      Real.rpow_add hLz, Real.rpow_add hLz]
    have : L ^ (2 : ℝ) = L ^ 2 := by exact_mod_cast Real.rpow_natCast L 2
    rw [this]
  rw [hR]
  refine hcore.trans ?_
  rw [hxη]
  have hW : 0 ≤ L ^ (-(c₁ / 12 / ε₀)) * L ^ |Dd| := by positivity
  calc (L + 2) * (Real.exp 1 * C * L ^ |Dd| * L ^ (-(c₁ / 12 / ε₀)))
      = ((L + 2) * Real.exp 1 * C) * (L ^ (-(c₁ / 12 / ε₀)) * L ^ |Dd|) := by ring
    _ ≤ L ^ 2 * (L ^ (-(c₁ / 12 / ε₀)) * L ^ |Dd|) :=
        mul_le_mul_of_nonneg_right hkey hW
    _ = _ := by ring

end ZSm

end Qz

lemma H4_conv (gW : ℝ → ℝ → ℝ → ℕ → ℝ) (wW : ℝ → ℝ → ℝ → ℂ → ℂ)
    (hgW : ∀ a b h n, gW a b h n = ∫ u in Real.log a..Real.log b,
      Real.exp (-(Real.log n - u) ^ 2 / (2 * h ^ 2)) / (h * Real.sqrt (2 * Real.pi)))
    (hwW : ∀ a b h s, wW a b h s = (((b : ℂ) ^ s - (a : ℂ) ^ s) / s) * Complex.exp (s ^ 2 * (h : ℂ) ^ 2 / 2))
    (h4 : H4) : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
    (a b h T : ℝ), 2 ≤ a → a < b → 0 < h → h ≤ 1 → 2 ≤ T →
    ∃ S : Finset ℂ, (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T + 1) ∧
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (gW a b h n : ℂ)) -
          (if χ = 1 then wW a b h 1 else 0)‖ ≤
        ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * ‖wW a b h ρ‖ +
          C * (b ^ (3 / 5 : ℝ) * Real.log (d * b * T) ^ 4 / h +
            b ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h) := by
  obtain ⟨C, hC, H⟩ := h4
  refine ⟨C, hC, fun d _ χ a b h T ha hab hh hh1 hT => ?_⟩
  obtain ⟨S, hS, hle⟩ := H d χ a b h T ha hab hh hh1 hT
  refine ⟨S, hS, ?_⟩
  have hn : ∀ n : ℕ, ((gW a b h n : ℝ) : ℂ) = ∫ u in Real.log a..Real.log b,
      ((Real.exp (-(Real.log n - u) ^ 2 / (2 * h ^ 2)) : ℝ) : ℂ) / ((h : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) := by
    intro n
    rw [hgW, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    push_cast
    rfl
  simp only [hn, hwW, Complex.cpow_one]
  simp only [pow_one] at hle
  exact hle

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R3_H1_R1.H1 := by
  intro h1 h2 h3 h4
  let gW : ℝ → ℝ → ℝ → ℕ → ℝ := fun a b h n => ∫ u in Real.log a..Real.log b,
    Real.exp (-(Real.log n - u) ^ 2 / (2 * h ^ 2)) / (h * Real.sqrt (2 * Real.pi))
  let wW : ℝ → ℝ → ℝ → ℂ → ℂ := fun a b h s =>
    (((b : ℂ) ^ s - (a : ℂ) ^ s) / s) * Complex.exp (s ^ 2 * (h : ℂ) ^ 2 / 2)
  let thW : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun W m b =>
    ∑' n : ℕ, if n % m = b % m then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0
  let chS : ∀ {d : ℕ}, DirichletCharacter ℂ d → (ℕ → ℝ) → ℂ := fun {d} χ W =>
    ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (W n : ℂ)
  let pchar : ∀ (V c : ℕ), DirichletCharacter ℂ V → DirichletCharacter ℂ c → DirichletCharacter ℂ (V * c) :=
    fun V c ψ χ => ψ.changeLevel (Dvd.intro c rfl) * χ.changeLevel (Dvd.intro_left V rfl)
  let psiI : ℕ → ℕ → ℕ → ℕ → ℝ := fun y y' m b =>
    ∑ n ∈ Finset.Ioc y y', if n % m = b % m then (ArithmeticFunction.vonMangoldt n : ℝ) else 0
  let gNP : ℕ → ℝ := fun n => if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)
  have hgW : Fact (∀ a b h n, gW a b h n = ∫ u in Real.log a..Real.log b,
      Real.exp (-(Real.log n - u) ^ 2 / (2 * h ^ 2)) / (h * Real.sqrt (2 * Real.pi))) :=
    ⟨fun _ _ _ _ => rfl⟩
  have hwW : Fact (∀ a b h s, wW a b h s = (((b : ℂ) ^ s - (a : ℂ) ^ s) / s) *
      Complex.exp (s ^ 2 * (h : ℂ) ^ 2 / 2)) := ⟨fun _ _ _ _ => rfl⟩
  have hth : Fact (∀ (W : ℕ → ℝ) (m b : ℕ), thW W m b =
      ∑' n : ℕ, if n % m = b % m then (ArithmeticFunction.vonMangoldt n : ℝ) * W n else 0) :=
    ⟨fun _ _ _ => rfl⟩
  have hch : Fact (∀ {d : ℕ} (χ : DirichletCharacter ℂ d) (W : ℕ → ℝ), chS χ W =
      ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (W n : ℂ)) :=
    ⟨fun _ _ => rfl⟩
  have hpc : Fact (∀ (V c : ℕ) (ψ : DirichletCharacter ℂ V) (χ : DirichletCharacter ℂ c), pchar V c ψ χ =
      ψ.changeLevel (Dvd.intro c rfl) * χ.changeLevel (Dvd.intro_left V rfl)) :=
    ⟨fun _ _ _ _ => rfl⟩
  have hpsiI : Fact (∀ y y' m b : ℕ, psiI y y' m b =
      ∑ n ∈ Finset.Ioc y y', if n % m = b % m then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) :=
    ⟨fun _ _ _ _ => rfl⟩
  have hgNP : Fact (∀ n : ℕ, gNP n = if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) :=
    ⟨fun _ => rfl⟩
  have h4' := H4_conv gW wW (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) h4
  have hC := fun r : ℕ => Qc.ii_cs r
  have hZS := Qz.ZSm.ZS_of h1 h2
  have hPi := Qi.Pi.part_i (gW := gW) (wW := wW) (thW := thW) (chS := chS) h4'
  have hexp := fun V q f a hV hq hVq hsq hfa hf W hW hs =>
    Qe.ii_expand (thW := thW) (chS := chS) (pchar := pchar) V q f a hV hq hVq hsq hfa hf W hW hs
  have hS := Qd.Pd.ii_small (gW := gW) (wW := wW) (chS := chS) (pchar := pchar) h4'
  have hD := Qd.Pd.ii_diag (gW := gW) (wW := wW) (thW := thW) (chS := chS) h4'
  have hL := Ql.Pl.ii_large (gW := gW) (wW := wW) (chS := chS) (pchar := pchar) h3
  have hSm := Qs.Ps.smooth_sum (gW := gW) (wW := wW) (thW := thW) (chS := chS) (pchar := pchar) hexp hS hL hC
  have hW := fun a b h ha hab hh hh1 => W7a.W7a_gauss (gW := gW) (wW := wW) a b h ha hab hh hh1
  have hPt := Qp.Pp.P_theta (gW := gW) (wW := wW) (thW := thW) (psiI := psiI) hSm hD hC hW
  exact Qg.Pg.HA_glue (gNP := gNP) (psiI := psiI) hZS hPi hC hPt

end OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R3_H1_R1_H1_R1
