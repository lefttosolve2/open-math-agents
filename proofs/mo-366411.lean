import OMAStatements.S_mo_366411
import Mathlib

-- Credit: @treybeathard-jpg
namespace OMA.S_mo_366411
open MeasureTheory Set Filter
open scoped ContDiff Topology

lemma Test.prime {φ : ℝ → ℝ} (h : Test φ) : Test (deriv φ) :=
  ⟨(contDiff_infty_iff_deriv.mp h.1).2, h.2.deriv⟩

lemma Test.int_zero {φ : ℝ → ℝ} (h : Test φ) : ∫ x, deriv φ x = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => ((contDiff_infty_iff_deriv.mp h.1).1 x).hasDerivAt)
    (h.prime.1.continuous.integrable_of_hasCompactSupport h.prime.2)
    (h.1.continuous.integrable_of_hasCompactSupport h.2)

/-- A zero-mean test function has a compactly supported smooth primitive. -/
lemma primitive {φ : ℝ → ℝ} (h : Test φ) (hm : ∫ x, φ x = 0) :
    ∃ ψ, Test ψ ∧ deriv ψ = φ := by
  have ht : IsCompact (tsupport φ) := h.2
  obtain ⟨a, ha⟩ := ht.bddBelow
  obtain ⟨b, hb⟩ := ht.bddAbove
  let ψ := fun x : ℝ => ∫ y in (a - 1)..x, φ y
  have hd : ∀ x, HasDerivAt ψ (φ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right
      (h.1.continuous.intervalIntegrable _ _) (h.1.continuous.stronglyMeasurableAtFilter _ _)
      h.1.continuous.continuousAt
  have he : deriv ψ = φ := funext fun x => (hd x).deriv
  refine ⟨ψ, ⟨contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hd x).differentiableAt, he.symm ▸ h.1⟩, ?_⟩, he⟩
  apply HasCompactSupport.intro (isCompact_Icc (a := a - 1) (b := b))
  intro x hx
  have bounds : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ b := by
    intro y hy
    have hy' : y ∈ tsupport φ := subset_closure (show y ∈ Function.support φ from hy)
    exact ⟨ha hy', hb hy'⟩
  dsimp only [ψ]
  rcases le_total (a - 1) x with h₁|h₁
  · have h₂ : b < x := lt_of_not_ge fun h₃ => hx ⟨h₁, h₃⟩
    rw [intervalIntegral.integral_of_le h₁, setIntegral_eq_integral_of_forall_compl_eq_zero, hm]
    intro y hy
    by_contra hn
    exact hy ⟨(sub_lt_self a one_pos).trans_le (bounds y hn).1, (bounds y hn).2.trans h₂.le⟩
  · rw [intervalIntegral.integral_of_ge h₁, setIntegral_eq_zero_of_forall_eq_zero, neg_zero]
    intro y hy
    by_contra hn
    exact (not_lt.mpr (bounds y hn).1) (hy.2.trans_lt (sub_lt_self a one_pos))

lemma flux_iff (Φ u : ℝ → ℝ) : Distributional Φ u ↔ FluxWeak Φ u := by
  constructor
  · rintro ⟨hu, hf, hd⟩
    let T := fun φ : ℝ → ℝ => ∫ x, Φ (u x) * deriv φ x
    have van : ∀ φ, Test φ → (∫ x, φ x) = 0 → T φ = 0 := by
      intro φ hφ hm
      obtain ⟨ψ, hψ, rfl⟩ := primitive hφ hm
      exact hd ψ hψ
    have fac : ∃ c : ℝ, ∀ φ, Test φ → T φ = c * ∫ x, φ x := by
      by_cases h : ∀ ψ, Test ψ → ∫ x, ψ x = 0
      · exact ⟨0, fun φ hφ => by rw [van φ hφ (h φ hφ), zero_mul]⟩
      push Not at h
      obtain ⟨ψ, hψ, hn⟩ := h
      refine ⟨T ψ / (∫ x, ψ x), ?_⟩
      intro φ hφ
      let k := (∫ x, φ x) / (∫ x, ψ x)
      let θ := fun x => φ x - k * ψ x
      have hθ : Test θ :=
        ⟨hφ.1.sub (contDiff_const.mul hψ.1), hφ.2.sub (hψ.2.mul_left)⟩
      have hm : ∫ x, θ x = 0 := by
        dsimp only [θ]
        rw [integral_sub (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2)
          ((hψ.1.continuous.integrable_of_hasCompactSupport hψ.2).const_mul _),
          integral_const_mul, div_mul_cancel₀ _ hn, sub_self]
      have hv := van θ hθ hm
      have dθ : deriv θ = fun x => deriv φ x - k * deriv ψ x := by
        funext x
        exact (((contDiff_infty_iff_deriv.mp hφ.1).1 x).hasDerivAt.sub
          (((contDiff_infty_iff_deriv.mp hψ.1).1 x).hasDerivAt.const_mul k)).deriv
      have hi : ∀ η, Test η → Integrable (fun x => Φ (u x) * deriv η x) := fun η hη =>
        hf.integrable_smul_right_of_hasCompactSupport hη.prime.1.continuous hη.prime.2
      unfold T at hv
      rw [dθ] at hv
      simp only [mul_sub, show ∀ x, Φ (u x) * (k * deriv ψ x) = k * (Φ (u x) * deriv ψ x)
        from fun x => mul_left_comm _ _ _] at hv
      rw [integral_sub (hi φ hφ) ((hi ψ hψ).const_mul k), integral_const_mul,
        sub_eq_zero] at hv
      change T φ = k * T ψ at hv
      rw [hv]
      unfold k
      ring
    obtain ⟨c, hc⟩ := fac
    refine ⟨hu, hf, fun _ => -c, continuous_const.locallyIntegrable, ?_⟩
    intro φ hφ
    constructor
    · change T φ = _
      rw [hc φ hφ, integral_const_mul, neg_mul, neg_neg]
    · rw [integral_const_mul, hφ.int_zero, mul_zero]
  · rintro ⟨hu, hf, g, _, hg⟩
    refine ⟨hu, hf, fun φ hφ => ?_⟩
    rw [(hg _ hφ.prime).1, (hg _ hφ).2, neg_zero]

theorem no_energy {u : ℝ → ℝ} (hu : ∀ x : ℝ, u (x^3) = x) :
    ¬ ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Set.Icc 0 1)) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, u t - u 0 = ∫ x in (0:ℝ)..t, g x := by
  rintro ⟨g, hg, hgF⟩
  have hi : IntegrableOn g (Icc (0 : ℝ) 1) := hg.integrable (by norm_num)
  have hi₂ : IntegrableOn (fun x => g x ^ 2) (Icc (0 : ℝ) 1) := hg.integrable_sq
  have hi₂' : IntervalIntegrable (fun x => g x ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hi₂
  let C : ℝ := ∫ x in (0 : ℝ)..1, g x ^ 2
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg_of_forall zero_le_one fun x => sq_nonneg (g x)
  let r : ℝ := 1 / (C + 1)
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r ≤ 1 := by
    unfold r
    rw [div_le_one (by positivity)]
    linarith
  have h0 : 0 ≤ r ^ 3 := by positivity
  have h1 : r ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ hr.le hr₁ 3
  have hsub : Icc (0 : ℝ) (r ^ 3) ⊆ Icc 0 1 := Icc_subset_Icc_right h1
  have hi' : IntervalIntegrable g volume 0 (r ^ 3) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mpr (hi.mono_set hsub)
  have hi₂'' : IntervalIntegrable (fun x => g x ^ 2) volume 0 (r ^ 3) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mpr (hi₂.mono_set hsub)
  have hu0 : u 0 = 0 := by simpa using hu 0
  have hF : (∫ x in (0 : ℝ)..(r ^ 3), g x) = r := by
    rw [← hgF _ ⟨h0, h1⟩, hu r, hu0, sub_zero]
  let E : ℝ := ∫ x in (0 : ℝ)..(r ^ 3), g x ^ 2
  have hE : E ≤ C :=
    intervalIntegral.integral_mono_interval le_rfl h0 h1
      (ae_of_all _ fun x => sq_nonneg (g x)) hi₂'
  have hsq : 0 ≤ ∫ x in (0 : ℝ)..(r ^ 3), (1 : ℝ) - 2 * r ^ 2 * g x + r ^ 4 * g x ^ 2 := by
    apply intervalIntegral.integral_nonneg_of_forall h0
    intro x
    rw [show (1 : ℝ) - 2 * r ^ 2 * g x + r ^ 4 * g x ^ 2 = (1 - r ^ 2 * g x) ^ 2 by ring]
    exact sq_nonneg _
  rw [intervalIntegral.integral_add
      (intervalIntegrable_const.sub (hi'.const_mul _)) (hi₂''.const_mul _),
    intervalIntegral.integral_sub intervalIntegrable_const (hi'.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hF] at hsq
  change 0 ≤ (r ^ 3 - 0) • (1 : ℝ) - (2 * r ^ 2) * r + r ^ 4 * E at hsq
  simp only [smul_eq_mul, sub_zero, mul_one] at hsq
  have hrc : r * C < 1 := by
    unfold r
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  have hneg : r ^ 3 * (r * E - 1) < 0 :=
    mul_neg_of_pos_of_neg (pow_pos hr _) (sub_neg.mpr
      ((mul_le_mul_of_nonneg_left hE hr.le).trans_lt hrc))
  nlinarith only [hsq, hneg]

lemma cube_surj : Function.Surjective (fun x : ℝ => x ^ 3) := by
  have ht : Tendsto (fun x : ℝ => x ^ 3) atTop atTop := tendsto_pow_atTop (by decide)
  apply (continuous_id.pow 3 : Continuous (fun x : ℝ => x ^ 3)).surjective ht
  have hh := tendsto_neg_atTop_atBot.comp (ht.comp tendsto_neg_atBot_atTop)
  change Tendsto (fun x : ℝ => -((-x)^3)) atBot atBot at hh
  simp only [show ∀ x : ℝ, -((-x)^3) = x^3 from fun x => by ring] at hh
  exact hh

lemma affine {u : ℝ → ℝ} (h : Continuous u) (he : ∀ x, (u x) ^ 3 = x) :
    Distributional (fun y => y ^ 3) u := by
  refine ⟨h.locallyIntegrable, (h.pow 3).locallyIntegrable, ?_⟩
  intro φ hφ
  simp only [he]
  have hi : ∀ ψ, Test ψ → Integrable ((fun x : ℝ => x) * ψ) := by
    intro ψ hψ
    exact (continuous_id.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.mul_left
  have hep := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => x) (u' := fun _ => 1) (v := deriv φ) (v' := deriv (deriv φ))
    (fun x _ => hasDerivAt_id' x)
    (fun x _ => ((contDiff_infty_iff_deriv.mp hφ.prime.1).1 x).hasDerivAt)
    (hi _ hφ.prime.prime)
    (by simpa [Pi.mul_def] using hφ.prime.1.continuous.integrable_of_hasCompactSupport hφ.prime.2)
    (hi _ hφ.prime)
  simpa only [one_mul, hφ.int_zero, neg_zero] using hep

end OMA.S_mo_366411
open OMA.S_mo_366411

theorem OMA.solution : type_of% @OMA.S_mo_366411.main := by
  refine ⟨flux_iff, fun Φ u h => (flux_iff Φ u).mpr h.2, ?_⟩
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (fun x : ℝ => x ^ 3)
    (Odd.strictMono_pow (by decide : Odd 3)) cube_surj
  have he : ∀ x, (e.symm x) ^ 3 = x := e.apply_symm_apply
  refine ⟨e.symm, e.symm.continuous, he, affine e.symm.continuous he, ?_⟩
  rintro ⟨⟨_, g, hg⟩, _⟩
  exact no_energy (u := ⇑e.symm) e.symm_apply_apply ⟨g, hg 0 1 zero_le_one⟩
