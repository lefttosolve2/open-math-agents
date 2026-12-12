import OMAStatements.S_mo_481185
import Mathlib

-- Problem: mo-481185
-- Upstream: https://mathoverflow.net/questions/481185
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_481185

open OMA.S_mo_481185
open Filter Set
open scoped Topology

theorem hodge_involutive (F : Fin 6 → ℝ) : hodgeStar4 (hodgeStar4 F) = F := by
  funext i
  fin_cases i <;> rfl

theorem norm_identity (F : Fin 6 → ℝ) :
    formNormSq F - formInner F (hodgeStar4 F) = 2 * formNormSq (asdPart F) := by
  simp [formNormSq, formInner, asdPart, hodgeStar4, Fin.sum_univ_succ]
  ring

theorem asd_zero (F : Fin 6 → ℝ) (h : hodgeStar4 F = F) (i : Fin 6) :
    asdPart F i = 0 := by
  simp [asdPart, h]

theorem norm_zero_iff (F : Fin 6 → ℝ) :
    formNormSq (asdPart F) = 0 ↔ hodgeStar4 F = F := by
  constructor
  · intro h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun i : Fin 6 => asdPart F i ^ 2)
      (fun i _ => sq_nonneg (asdPart F i))).mp h
    funext i
    have hi := hz i (Finset.mem_univ i)
    simp only [pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0), asdPart, div_eq_zero_iff,
      OfNat.ofNat_ne_zero, or_false, sub_eq_zero] at hi
    exact hi.symm
  · intro h
    simp [formNormSq, asd_zero F h]

theorem asd_deriv (F F' : ℝ → Fin 6 → ℝ)
    (h : ∀ t i, HasDerivAt (fun s => F s i) (F' t i) t) (t : ℝ) (i : Fin 6) :
    HasDerivAt (fun s => asdPart (F s) i) (asdPart (F' t) i) t := by
  fin_cases i <;> exact ((h t _).sub (h t _)).div_const 2

theorem asd_continuous (G : ℝ → Fin 6 → ℝ)
    (h : ∀ i, ContinuousAt (fun s => G s i) 0) (i : Fin 6) :
    ContinuousAt (fun s => asdPart (G s) i) 0 := by
  fin_cases i <;> exact ((h _).sub (h _)).div_const 2

theorem deriv_mul_of_zero {f g : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivAt f a 0) (hf0 : f 0 = 0) (hg : ContinuousAt g 0) :
    HasDerivAt (fun t => f t * g t) (a * g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hh := hf.mul (hg.mono_left nhdsWithin_le_nhds)
  simpa [hf0, smul_eq_mul, mul_assoc] using hh

theorem energy_deriv (F F' : ℝ → Fin 6 → ℝ) (Q : ℝ)
    (h : ∀ t i, HasDerivAt (fun s => F s i) (F' t i) t)
    (hc : ∀ i, ContinuousAt (fun s => F' s i) 0)
    (hQ : ∀ t, formInner (F t) (hodgeStar4 (F t)) = Q)
    (h0 : hodgeStar4 (F 0) = F 0) :
    (∀ t : ℝ, HasDerivAt (fun s => formNormSq (F s))
      (4 * formInner (asdPart (F t)) (asdPart (F' t))) t) ∧
    HasDerivAt (fun t => formNormSq (F t)) 0 0 ∧
    HasDerivAt (fun t => 4 * formInner (asdPart (F t)) (asdPart (F' t)))
      (4 * formNormSq (asdPart (F' 0))) 0 ∧
    (4 * formNormSq (asdPart (F' 0)) = 0 ↔ hodgeStar4 (F' 0) = F' 0) := by
  have henergy (t : ℝ) : formNormSq (F t) = Q + 2 * formNormSq (asdPart (F t)) := by
    have ht := norm_identity (F t)
    rw [hQ] at ht
    linarith
  have hd (t : ℝ) : HasDerivAt (fun s => formNormSq (F s))
      (4 * formInner (asdPart (F t)) (asdPart (F' t))) t := by
    have hs := HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (asd_deriv F F' h t i).fun_pow 2)
    have he : (fun s => formNormSq (F s)) =
        (fun s => Q + 2 * formNormSq (asdPart (F s))) := funext henergy
    rw [he]
    apply ((hs.const_mul 2).const_add Q).congr_deriv
    simp only [formInner, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    norm_num
    ring
  refine ⟨hd, ?_, ?_, ?_⟩
  · simpa [formInner, asd_zero (F 0) h0] using hd 0
  · have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      deriv_mul_of_zero (asd_deriv F F' h 0 i) (asd_zero (F 0) h0 i)
        (asd_continuous F' hc i))
    simpa [formInner, formNormSq, pow_two] using hs.const_mul 4
  · simpa using norm_zero_iff (F' 0)

noncomputable def radialPrimitive (lam r : ℝ) : ℝ :=
  -(lam ^ 4) / (4 * (lam ^ 2 + r ^ 2) ^ 2) +
    lam ^ 6 / (6 * (lam ^ 2 + r ^ 2) ^ 3)

theorem radial_deriv (lam : ℝ) (hlam : 0 < lam) (r : ℝ) :
    HasDerivAt (radialPrimitive lam) (lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4) r := by
  have hd := ((hasDerivAt_id r).fun_pow 2).const_add (lam ^ 2)
  have hn : lam ^ 2 + r ^ 2 ≠ 0 := by positivity
  have h₂ : 4 * (lam ^ 2 + r ^ 2) ^ 2 ≠ 0 := by positivity
  have h₃ : 6 * (lam ^ 2 + r ^ 2) ^ 3 ≠ 0 := by positivity
  apply (((hasDerivAt_const r (-(lam ^ 4))).fun_div ((hd.fun_pow 2).const_mul 4) h₂).add
      ((hasDerivAt_const r (lam ^ 6)).fun_div ((hd.fun_pow 3).const_mul 6) h₃)).congr_deriv
  dsimp only [id_eq]
  field_simp [hn]
  ring

theorem radial_integral (lam : ℝ) (hlam : 0 < lam) (R : ℝ) :
    (∫ r in (0 : ℝ)..R, lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4) =
      radialPrimitive lam R + 1 / 12 := by
  have hc : Continuous (fun r : ℝ => lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4) :=
    (continuous_const.mul (continuous_id.pow 3)).div
      ((continuous_const.add (continuous_id.pow 2)).pow 4) (fun _ => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => radial_deriv lam hlam r) (hc.intervalIntegrable _ _)]
  have hn : lam ≠ 0 := ne_of_gt hlam
  have hzero : radialPrimitive lam 0 = -(1 / 12) := by
    simp only [radialPrimitive, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    field_simp
    ring
  rw [hzero, sub_neg_eq_add]

theorem radial_formula (lam : ℝ) (hlam : 0 < lam) (R : ℝ) :
    (∫ r in (0 : ℝ)..R, lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4) =
      1 / 12 - lam ^ 4 * (3 * R ^ 2 + lam ^ 2) / (12 * (lam ^ 2 + R ^ 2) ^ 3) := by
  rw [radial_integral lam hlam, radialPrimitive]
  have hn : lam ^ 2 + R ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem radial_limit (lam : ℝ) (hlam : 0 < lam) :
    Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, lam ^ 4 * r ^ 3 / (lam ^ 2 + r ^ 2) ^ 4)
      atTop (nhds (1 / 12 : ℝ)) := by
  have hden : Tendsto (fun r : ℝ => lam ^ 2 + r ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
  have h₂ : Tendsto (fun r : ℝ => 4 * (lam ^ 2 + r ^ 2) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hden).const_mul_atTop
      (by norm_num)
  have h₃ : Tendsto (fun r : ℝ => 6 * (lam ^ 2 + r ^ 2) ^ 3) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp hden).const_mul_atTop
      (by norm_num)
  simp_rw [radial_integral lam hlam]
  simpa [radialPrimitive] using
    ((tendsto_const_nhds (x := -(lam ^ 4))).div_atTop h₂ |>.add
      ((tendsto_const_nhds (x := lam ^ 6)).div_atTop h₃)).add_const (1 / 12 : ℝ)

theorem dist_ne_zero {x y : Fin 4 → ℝ} (h : x ≠ y) : distSq4 x y ≠ 0 := by
  intro hz
  apply h
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun j : Fin 4 => (x j - y j) ^ 2) (fun j _ => sq_nonneg (x j - y j))).mp
      hz i (Finset.mem_univ i)
  exact sub_eq_zero.mp ((pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hi)

theorem dist_update_deriv (x y : Fin 4 → ℝ) (μ : Fin 4) :
    HasDerivAt (fun s => distSq4 (Function.update x μ s) y)
      (2 * (x μ - y μ)) (x μ) := by
  have hs (i : Fin 4) :
      HasDerivAt (fun s => (Function.update x μ s i - y i) ^ 2)
        (if i = μ then 2 * (x μ - y μ) else 0) (x μ) := by
    by_cases hi : i = μ
    · subst i
      simpa using ((hasDerivAt_id (x μ)).sub_const (y μ)).fun_pow 2
    · simpa [Function.update_of_ne hi, hi] using
        hasDerivAt_const (x μ) ((x i - y i) ^ 2)
  simpa [distSq4] using
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hs i)

theorem potential_deriv {k : ℕ} (p : Fin k → Fin 4 → ℝ) (lam : Fin k → ℝ)
    (x : Fin 4 → ℝ) (hx : ∀ a, x ≠ p a) (μ : Fin 4) :
    HasDerivAt (fun s => tHooftPotential p lam (Function.update x μ s))
      (∑ a : Fin k, -(2 * lam a ^ 2 * (x μ - p a μ) / distSq4 x (p a) ^ 2)) (x μ) := by
  have hs (a : Fin k) :
      HasDerivAt (fun s => lam a ^ 2 / distSq4 (Function.update x μ s) (p a))
        (-(2 * lam a ^ 2 * (x μ - p a μ) / distSq4 x (p a) ^ 2)) (x μ) := by
    have hn : distSq4 (Function.update x μ (x μ)) (p a) ≠ 0 := by
      simpa using dist_ne_zero (hx a)
    apply ((hasDerivAt_const (x μ) (lam a ^ 2)).fun_div
      (dist_update_deriv x (p a) μ) hn).congr_deriv
    rw [Function.update_eq_self]
    ring
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => hs a)).const_add 1

theorem potential_second_deriv {k : ℕ} (p : Fin k → Fin 4 → ℝ) (lam : Fin k → ℝ)
    (x : Fin 4 → ℝ) (hx : ∀ a, x ≠ p a) (μ : Fin 4) :
    HasDerivAt
      (fun s => ∑ a : Fin k, -(2 * lam a ^ 2 * (Function.update x μ s μ - p a μ) /
        distSq4 (Function.update x μ s) (p a) ^ 2))
      (∑ a : Fin k, 2 * lam a ^ 2 * (4 * (x μ - p a μ) ^ 2 - distSq4 x (p a)) /
        distSq4 x (p a) ^ 3) (x μ) := by
  apply HasDerivAt.fun_sum
  intro a _
  have hn := dist_ne_zero (hx a)
  have hn' : distSq4 (Function.update x μ (x μ)) (p a) ^ 2 ≠ 0 := by
    simpa using pow_ne_zero 2 hn
  have hnum := ((hasDerivAt_id (x μ)).sub_const (p a μ)).const_mul (2 * lam a ^ 2)
  simp only [Function.update_self]
  apply (hnum.fun_div ((dist_update_deriv x (p a) μ).fun_pow 2) hn').fun_neg.congr_deriv
  simp only [id_eq, Function.update_eq_self]
  field_simp [hn]
  ring

theorem potential_laplacian {k : ℕ} (p : Fin k → Fin 4 → ℝ) (lam : Fin k → ℝ)
    (x : Fin 4 → ℝ) :
    (∑ μ : Fin 4, ∑ a : Fin k,
      2 * lam a ^ 2 * (4 * (x μ - p a μ) ^ 2 - distSq4 x (p a)) /
        distSq4 x (p a) ^ 3) = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  simp [distSq4, nsmul_eq_mul]

theorem isolate_coefficients {A B : ℝ} {rest : ℝ → ℝ}
    (hc : ContinuousAt rest 0)
    (h : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), A * t + B + t ^ 3 * rest t = 0) :
    A = 0 ∧ B = 0 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto rest (𝓝[≠] (0 : ℝ)) (𝓝 (rest 0)) :=
    hc.mono_left nhdsWithin_le_nhds
  have hB := ((ht.const_mul A).add_const B).add ((ht.pow 3).mul hr)
  have hB₀ : B = 0 := by
    simpa using tendsto_nhds_unique_of_eventuallyEq hB tendsto_const_nhds h
  have h' : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), A + t ^ 2 * rest t = 0 := by
    filter_upwards [h, eventually_mem_nhdsWithin] with t hh hne
    have ht₀ : t ≠ 0 := by simpa using hne
    apply (mul_eq_zero.mp (show t * (A + t ^ 2 * rest t) = 0 by
      linear_combination hh - hB₀)).resolve_left ht₀
  have hA := ((ht.pow 2).mul hr).const_add A
  exact ⟨by simpa using tendsto_nhds_unique_of_eventuallyEq hA tendsto_const_nhds h', hB₀⟩

theorem deformation_independent {k : ℕ} (p : Fin k → Fin 4 → ℝ) (lam : Fin k → ℝ)
    (hp : Function.Injective p) (hlam : ∀ a, 0 < lam a)
    (α : Fin k → ℝ) (β : Fin k → Fin 4 → ℝ)
    (h : ∀ x : Fin 4 → ℝ, (∀ a : Fin k, x ≠ p a) →
      (∑ a : Fin k, α a * tHooftScaleDef p lam a x) +
        (∑ a : Fin k, ∑ μ : Fin 4, β a μ * tHooftCenterDef p lam a μ x) = 0) :
    (∀ a, α a = 0) ∧ (∀ a μ, β a μ = 0) := by
  have hone (a : Fin k) (μ : Fin 4) : α a = 0 ∧ β a μ = 0 := by
    let x (t : ℝ) (i : Fin 4) : ℝ := p a i + if i = μ then t else 0
    have hx (i : Fin 4) : Continuous (fun t => x t i) := by
      by_cases hi : i = μ
      · simpa only [x, hi, if_true] using
          (show Continuous (fun t : ℝ => p a i + t) from continuous_const.add continuous_id)
      · simp [x, hi, continuous_const]
    have hx₀ : x 0 = p a := by
      funext i
      simp [x]
    have hdelta (t : ℝ) (i : Fin 4) : x t i - p a i = if i = μ then t else 0 := by
      dsimp [x]
      ring
    have hd (t : ℝ) : distSq4 (x t) (p a) = t ^ 2 := by
      simp only [distSq4, hdelta, ite_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
      simp
    have hdist (b : Fin k) : Continuous (fun t => distSq4 (x t) (p b)) := by
      unfold distSq4
      exact continuous_finsetSum _ (fun i _ => ((hx i).sub continuous_const).pow 2)
    let others := (Finset.univ : Finset (Fin k)).erase a
    have hother (b : Fin k) (hb : b ∈ others) : distSq4 (x 0) (p b) ≠ 0 := by
      rw [hx₀]
      exact dist_ne_zero (fun he => (Finset.mem_erase.mp hb).1 (hp he).symm)
    have hnear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ b ∈ others, distSq4 (x t) (p b) ≠ 0 := by
      exact (Filter.eventually_all_finset others).2
        (fun b hb => (hdist b).continuousAt.eventually_ne (hother b hb))
    let term (b : Fin k) (t : ℝ) : ℝ :=
      α b * tHooftScaleDef p lam b (x t) +
        ∑ i : Fin 4, β b i * tHooftCenterDef p lam b i (x t)
    let rest (t : ℝ) := ∑ b ∈ others, term b t
    have hr : ContinuousAt rest 0 := by
      show Tendsto rest (𝓝 0) (𝓝 (rest 0))
      apply tendsto_finsetSum
      intro b hb
      have hscale : ContinuousAt (fun t => tHooftScaleDef p lam b (x t)) 0 := by
        exact continuousAt_const.div (hdist b).continuousAt (hother b hb)
      have hcenter (i : Fin 4) :
          ContinuousAt (fun t => β b i * tHooftCenterDef p lam b i (x t)) 0 := by
        unfold tHooftCenterDef
        exact continuousAt_const.mul ((continuousAt_const.mul
          ((hx i).continuousAt.sub continuousAt_const)).div
          ((hdist b).continuousAt.pow 2) (pow_ne_zero 2 (hother b hb)))
      exact (continuousAt_const.mul hscale).add
        (tendsto_finsetSum _ (fun i _ => hcenter i))
    have hcenter (t : ℝ) :
        (∑ i : Fin 4, β a i * tHooftCenterDef p lam a i (x t)) =
          β a μ * (2 * lam a ^ 2 * t / (t ^ 2) ^ 2) := by
      simp only [tHooftCenterDef, hd, hdelta, mul_ite, ite_div, mul_zero, zero_div]
      simp
    have heq : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
        (α a * (2 * lam a)) * t + β a μ * (2 * lam a ^ 2) + t ^ 3 * rest t = 0 := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hnear, eventually_mem_nhdsWithin]
        with t ht ht₀
      have hz : t ≠ 0 := by simpa using ht₀
      have havoid (b : Fin k) : x t ≠ p b := by
        have hdist_ne : distSq4 (x t) (p b) ≠ 0 := by
          by_cases hb : b = a
          · subst b
            rw [hd]
            exact pow_ne_zero 2 hz
          · exact ht b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩)
        intro hb
        apply hdist_ne
        simp [hb, distSq4]
      have hsum : (∑ b : Fin k, term b t) = 0 := by
        simpa [term, Finset.sum_add_distrib] using h (x t) havoid
      rw [← Finset.sum_erase_add _ (fun b => term b t) (Finset.mem_univ a)] at hsum
      change rest t + (α a * tHooftScaleDef p lam a (x t) +
        ∑ i : Fin 4, β a i * tHooftCenterDef p lam a i (x t)) = 0 at hsum
      rw [hcenter, tHooftScaleDef, hd] at hsum
      calc
        _ = t ^ 3 * (rest t + (α a * (2 * lam a / t ^ 2) +
              β a μ * (2 * lam a ^ 2 * t / (t ^ 2) ^ 2))) := by
                field_simp [hz]
                ring
        _ = 0 := by rw [hsum, mul_zero]
    obtain ⟨ha, hb⟩ := isolate_coefficients hr heq
    have hl := hlam a
    exact ⟨(mul_eq_zero.mp ha).resolve_right (by positivity),
      (mul_eq_zero.mp hb).resolve_right (by positivity)⟩
  exact ⟨fun a => (hone a 0).1, fun a μ => (hone a μ).2⟩

end OMA.Aux_mo_481185

open OMA.Aux_mo_481185 in
theorem OMA.solution : type_of% @OMA.S_mo_481185.main := by
  refine ⟨⟨?_, energy_deriv⟩, ?_, ?_, fun _ => deformation_independent, ?_⟩
  · intro F
    refine ⟨hodge_involutive F, norm_identity F, ?_⟩
    rw [← sub_eq_zero, norm_identity, mul_eq_zero]
    simpa using norm_zero_iff F
  · exact fun lam hlam => ⟨fun R _ => radial_formula lam hlam R, radial_limit lam hlam⟩
  · exact fun _ p lam x hx =>
      ⟨potential_deriv p lam x hx, potential_second_deriv p lam x hx, potential_laplacian p lam x⟩
  · exact ⟨by omega, by omega, by omega⟩
