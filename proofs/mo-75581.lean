import OMAStatements.S_mo_75581

namespace OMA.X_mo_75581

open Filter Topology Asymptotics

abbrev E3 := Fin 3 → ℂ

/-- First-order Taylor expansion of an analytic function vanishing at `0`. -/
theorem taylor1 {g : E3 → ℂ} (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) :
    ∃ ℓ : E3 →L[ℂ] ℂ, (fun y => g y - ℓ y) =O[𝓝 0] (fun y => ‖y‖ ^ 2) := by
  obtain ⟨p, hp⟩ := hg
  refine ⟨continuousMultilinearCurryFin1 ℂ E3 ℂ (p 1), ?_⟩
  have := hp.isBigO_sub_partialSum_pow 2
  refine this.congr_left fun y => ?_
  simp only [zero_add, FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
    Finset.sum_range_zero]
  rw [hp.coeff_zero, h0]
  simp only [zero_add, continuousMultilinearCurryFin1_apply]
  congr 1

/-- Restriction to a line. -/
theorem line {g : E3 → ℂ} {ℓ : E3 →L[ℂ] ℂ} (h : (fun y => g y - ℓ y) =O[𝓝 0] (fun y => ‖y‖ ^ 2))
    (w : E3) : (fun t : ℂ => g (t • w) - t * ℓ w) =O[𝓝 0] (fun t => t ^ 2) := by
  have ht : Tendsto (fun t : ℂ => t • w) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun t : ℂ => t • w) := continuous_id.smul continuous_const
    simpa using this.tendsto 0
  have h1 := h.comp_tendsto ht
  have h2 : (fun t : ℂ => ‖t • w‖ ^ 2) =O[𝓝 0] (fun t : ℂ => t ^ 2) := by
    refine IsBigO.of_bound (‖w‖ ^ 2) (Eventually.of_forall fun t => ?_)
    rw [norm_smul, norm_pow, norm_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [mul_pow, mul_comm]
  refine (h1.trans h2).congr_left fun t => ?_
  simp [map_smul, smul_eq_mul]

theorem prod_lemma {φ ψ : ℂ → ℂ} {α β : ℂ}
    (hφ : (fun t => φ t - t * α) =O[𝓝 0] (fun t => t ^ 2))
    (hψ : (fun t => ψ t - t * β) =O[𝓝 0] (fun t => t ^ 2)) :
    (fun t => φ t * ψ t - t ^ 2 * (α * β)) =O[𝓝 0] (fun t => t ^ 3) := by
  have hlin : ∀ γ : ℂ, (fun t : ℂ => t * γ) =O[𝓝 0] (fun t : ℂ => t) := fun γ =>
    (isBigO_const_mul_self γ (fun t : ℂ => t) _).congr_left fun t => mul_comm γ t
  have h43 : (fun t : ℂ => t ^ 4) =O[𝓝 0] (fun t : ℂ => t ^ 3) :=
    (isLittleO_pow_pow (by norm_num : 3 < 4)).isBigO
  have A := (hφ.mul hψ).trans (h43.congr_left fun t => by ring)
  have B := ((hlin α).mul hψ).congr_right (fun t => by ring : ∀ t : ℂ, t * t ^ 2 = t ^ 3)
  have C := ((hlin β).mul hφ).congr_right (fun t => by ring : ∀ t : ℂ, t * t ^ 2 = t ^ 3)
  refine ((A.add B).add C).congr_left fun t => ?_
  ring

theorem freq_ne : ∃ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 := by
  have : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
  exact (this.frequently).filter_mono nhdsWithin_le_nhds

theorem coef_zero {k : ℕ} {a : ℂ} (h : (fun t : ℂ => t ^ k * a) =O[𝓝 0] (fun t => t ^ (k + 1))) :
    a = 0 := by
  by_contra ha
  have h1 : (fun t : ℂ => t ^ k) =O[𝓝 0] (fun t : ℂ => t ^ k * a) :=
    (isBigO_self_const_mul ha (fun t : ℂ => t ^ k) _).congr_right fun t => mul_comm a (t ^ k)
  have h2 := h1.trans_isLittleO (h.trans_isLittleO (isLittleO_pow_pow (Nat.lt_succ_self k)))
  refine isLittleO_irrefl ?_ h2
  exact freq_ne.mono fun t ht => pow_ne_zero k ht

open OMA.S_mo_75581

/-- The Whitney umbrella `x² - y² z`. -/
def fW : E3 → ℂ := fun v => v 0 ^ 2 - v 1 ^ 2 * v 2

theorem coord_analytic (i : Fin 3) (a : E3) : AnalyticAt ℂ (fun v : E3 => v i) a :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).analyticAt a

theorem fW_analytic (a : E3) : AnalyticAt ℂ fW a :=
  ((coord_analytic 0 a).pow 2).sub (((coord_analytic 1 a).pow 2).mul (coord_analytic 2 a))

theorem tendsto_line (w : E3) : Tendsto (fun t : ℂ => t • w) (𝓝 0) (𝓝 0) := by
  have : Continuous (fun t : ℂ => t • w) := continuous_id.smul continuous_const
  simpa using this.tendsto 0

theorem irr0 : IrredAt 3 fW 0 := by
  refine ⟨fW_analytic 0, by simp [fW], ?_⟩
  intro g h hg hh hfgh
  by_contra hcon
  push_neg at hcon
  obtain ⟨hg0, hh0⟩ := hcon
  obtain ⟨ℓg, hℓg⟩ := taylor1 hg hg0
  obtain ⟨ℓh, hℓh⟩ := taylor1 hh hh0
  have hline : ∀ w : E3, ∀ᶠ t in 𝓝 (0 : ℂ), fW (t • w) = g (t • w) * h (t • w) := fun w =>
    (tendsto_line w).eventually hfgh
  have key1 : ∀ s : ℂ, ℓg ![1, s, s] * ℓh ![1, s, s] = 1 := by
    intro s
    have P := prod_lemma (line hℓg ![1, s, s]) (line hℓh ![1, s, s])
    have R0 : (fun t : ℂ => t ^ 3 * (-(s ^ 3))) =O[𝓝 0] (fun t : ℂ => t ^ 3) :=
      ((isBigO_refl (fun t : ℂ => t ^ 3) _).const_mul_left (-(s ^ 3))).congr_left
        fun t => mul_comm _ _
    have R1 : (fun t : ℂ => g (t • ![1, s, s]) * h (t • ![1, s, s]) - t ^ 2) =O[𝓝 0]
        (fun t : ℂ => t ^ 3) := by
      refine R0.congr' ?_ EventuallyEq.rfl
      filter_upwards [hline ![1, s, s]] with t ht
      rw [← ht]
      simp [fW]
      ring
    have Q : (fun t : ℂ => t ^ 2 * (ℓg ![1, s, s] * ℓh ![1, s, s] - 1)) =O[𝓝 0]
        (fun t : ℂ => t ^ (2 + 1)) :=
      (R1.sub P).congr_left fun t => by ring
    exact sub_eq_zero.mp (coef_zero Q)
  have hsplit : ∀ s : ℂ, (![1, s, s] : E3) = ![1, 0, 0] + s • ![0, 1, 1] := by
    intro s; ext i; fin_cases i <;> simp
  have kk : ∀ s : ℂ, (ℓg ![1, 0, 0] + s * ℓg ![0, 1, 1]) * (ℓh ![1, 0, 0] + s * ℓh ![0, 1, 1])
      = 1 := by
    intro s
    have := key1 s
    rw [hsplit s, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    exact this
  have k0 := kk 0
  have k1 := kk 1
  have km := kk (-1)
  set a := ℓg ![1, 0, 0]
  set b := ℓg ![0, 1, 1]
  set c := ℓh ![1, 0, 0]
  set d := ℓh ![0, 1, 1]
  have hbd : b * d = 0 := by linear_combination (1 / 2 : ℂ) * k1 + (1 / 2 : ℂ) * km - k0
  have hadbc : a * d + b * c = 0 := by linear_combination (1 / 2 : ℂ) * k1 - (1 / 2 : ℂ) * km
  have hac : a * c = 1 := by linear_combination k0
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hac
  have hc : c ≠ 0 := right_ne_zero_of_mul_eq_one hac
  have hb : b = 0 ∧ d = 0 := by
    rcases mul_eq_zero.mp hbd with h1 | h1
    · refine ⟨h1, ?_⟩
      rw [h1, zero_mul, add_zero] at hadbc
      exact (mul_eq_zero.mp hadbc).resolve_left ha
    · refine ⟨?_, h1⟩
      rw [h1, mul_zero, zero_add] at hadbc
      exact (mul_eq_zero.mp hadbc).resolve_right hc
  -- along the line through `(0, 1, 1)`
  have Lg := line hℓg ![0, 1, 1]
  have Lh := line hℓh ![0, 1, 1]
  have M := (Lg.mul Lh).congr_right (fun t => by ring : ∀ t : ℂ, t ^ 2 * t ^ 2 = t ^ (3 + 1))
  have M2 : (fun t : ℂ => t ^ 3 * (-1)) =O[𝓝 0] (fun t : ℂ => t ^ (3 + 1)) := by
    refine M.congr' ?_ EventuallyEq.rfl
    filter_upwards [hline ![0, 1, 1]] with t ht
    change (g (t • ![0, 1, 1]) - t * b) * (h (t • ![0, 1, 1]) - t * d) = t ^ 3 * (-1)
    rw [hb.1, hb.2]
    simp only [mul_zero, sub_zero]
    rw [← ht]
    simp [fW]
    ring
  exact absurd (coef_zero M2) (by norm_num)

theorem red (c : ℝ) (hc : 0 < c) : ¬ IrredAt 3 fW ![0, 0, (c : ℂ)] := by
  rintro ⟨_, _, H⟩
  have hsl : (fun v : E3 => v 2) ![0, 0, (c : ℂ)] ∈ Complex.slitPlane := by
    simpa using hc
  have hsq : AnalyticAt ℂ (fun v : E3 => v 2 ^ (2⁻¹ : ℂ)) ![0, 0, (c : ℂ)] :=
    (coord_analytic 2 _).cpow analyticAt_const hsl
  have hgA : AnalyticAt ℂ (fun v : E3 => v 0 - v 1 * v 2 ^ (2⁻¹ : ℂ)) ![0, 0, (c : ℂ)] :=
    (coord_analytic 0 _).sub ((coord_analytic 1 _).mul hsq)
  have hhA : AnalyticAt ℂ (fun v : E3 => v 0 + v 1 * v 2 ^ (2⁻¹ : ℂ)) ![0, 0, (c : ℂ)] :=
    (coord_analytic 0 _).add ((coord_analytic 1 _).mul hsq)
  have := H _ _ hgA hhA (Eventually.of_forall fun v => by
    have hr : (v 2 ^ (2⁻¹ : ℂ)) ^ 2 = v 2 := Complex.cpow_ofNat_inv_pow _ 2
    simp only [fW]
    linear_combination (v 1) ^ 2 * hr)
  simp at this

theorem path_tendsto :
    Tendsto (fun c : ℝ => (![0, 0, (c : ℂ)] : E3)) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun c : ℝ => (![0, 0, (c : ℂ)] : E3)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact Complex.continuous_ofReal
  have h00 : (![0, 0, ((0 : ℝ) : ℂ)] : E3) = 0 := by
    ext i; fin_cases i <;> simp
  have := hcont.tendsto 0
  rw [h00] at this
  exact this.mono_left nhdsWithin_le_nhds

end OMA.X_mo_75581

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75581.main) := by
  intro hmain
  have hev := hmain 3 OMA.X_mo_75581.fW OMA.X_mo_75581.irr0
  have h2 := (OMA.X_mo_75581.path_tendsto.eventually hev).and self_mem_nhdsWithin
  obtain ⟨c, hP, hc⟩ := h2.exists
  exact OMA.X_mo_75581.red c hc (hP (by simp [OMA.X_mo_75581.fW]))
