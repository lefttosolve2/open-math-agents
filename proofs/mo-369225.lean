import OMAStatements.S_mo_369225

/-!
# Counterexample to MathOverflow 369225 (Weak limit of `f_n * sign(f_n - 1)`)

We prove `OMA.disproof : ¬ (type_of% @OMA.S_mo_369225.main)`.
For any `p ∈ [1, ∞]` and any candidate map `Φ : Lp ℝ p μ → Lp ℝ p μ`, consider two constant
sequences converging strongly (hence weakly) to `1`:
1. `f₁ n ≡ 1 + 1 / (n + 1)` gives `g₁ n ≡ 1 + 1 / (n + 1) → 1`, forcing `Φ(1) = 1`.
2. `f₂ n ≡ 1 - 1 / (n + 2)` gives `g₂ n ≡ -(1 - 1 / (n + 2)) → -1`, forcing `Φ(1) = -1`.
Since `μ([0, 1]) = 1 > 0`, the constant `Lp` elements `1` and `-1` are distinct, contradiction.
-/

namespace OMA.P_mo_369225

open MeasureTheory Filter Topology
open OMA.S_mo_369225

private lemma mu_univ_eq_one : μ Set.univ = 1 := by
  simp [μ]

private lemma isFiniteMeasure_mu : IsFiniteMeasure μ :=
  ⟨by rw [mu_univ_eq_one]; exact ENNReal.one_lt_top⟩

private lemma norm_le_of_ae_bound_mu {p : ENNReal} [Fact (1 ≤ p)] (u : Lp ℝ p μ) {C : ℝ}
    (hC : 0 ≤ C) (hae : ∀ᵐ x ∂μ, ‖(u : ℝ → ℝ) x‖ ≤ C) : ‖u‖ ≤ C := by
  rw [Lp.norm_def]
  have h1 : eLpNorm (u : ℝ → ℝ) p μ ≤ μ Set.univ ^ p.toReal⁻¹ * ENNReal.ofReal C :=
    eLpNorm_le_of_ae_bound hae
  have h2 : eLpNorm (u : ℝ → ℝ) p μ ≤ ENNReal.ofReal C := by
    rwa [mu_univ_eq_one, ENNReal.one_rpow, one_mul] at h1
  exact ENNReal.toReal_le_of_le_ofReal hC h2

private noncomputable def cLp (p : ENNReal) [Fact (1 ≤ p)] (c : ℝ) : Lp ℝ p μ :=
  have : IsFiniteMeasure μ := isFiniteMeasure_mu
  (memLp_const c).toLp (fun _ => c)

private lemma coeFn_cLp (p : ENNReal) [Fact (1 ≤ p)] (c : ℝ) :
    ((cLp p c : Lp ℝ p μ) : ℝ → ℝ) =ᵐ[μ] fun _ => c := by
  have : IsFiniteMeasure μ := isFiniteMeasure_mu
  exact (memLp_const c).coeFn_toLp

private lemma norm_cLp_le (p : ENNReal) [Fact (1 ≤ p)] (c : ℝ) : ‖cLp p c‖ ≤ |c| := by
  apply norm_le_of_ae_bound_mu (cLp p c) (abs_nonneg c)
  filter_upwards [coeFn_cLp p c] with x hx
  rw [hx, Real.norm_eq_abs]

private lemma norm_cLp_sub_le (p : ENNReal) [Fact (1 ≤ p)] (a b : ℝ) :
    ‖cLp p a - cLp p b‖ ≤ |a - b| := by
  apply norm_le_of_ae_bound_mu (cLp p a - cLp p b) (abs_nonneg (a - b))
  filter_upwards [Lp.coeFn_sub (cLp p a) (cLp p b), coeFn_cLp p a, coeFn_cLp p b] with
    x hsub ha hb
  rw [Real.norm_eq_abs, hsub, Pi.sub_apply, ha, hb]

private lemma weakTendsto_cLp (p : ENNReal) [Fact (1 ≤ p)] {a : ℕ → ℝ} {l : ℝ}
    (ha : Tendsto a atTop (𝓝 l)) :
    WeakTendsto (fun n => cLp p (a n)) (cLp p l) := by
  have hnorm : Tendsto (fun n => cLp p (a n)) atTop (𝓝 (cLp p l)) := by
    rw [Metric.tendsto_atTop] at ha ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := ha ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (norm_cLp_sub_le p (a n) l) (by simpa [Real.dist_eq] using hN n hn)
  intro φ
  exact (φ.continuous.tendsto (cLp p l)).comp hnorm

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_369225.main) := by
  rintro ⟨p, hp, Φ, hΦ⟩
  let a₁ : ℕ → ℝ := fun n => 1 + ((n : ℝ) + 1)⁻¹
  let a₂ : ℕ → ℝ := fun n => 1 - ((n : ℝ) + 2)⁻¹
  let b₂ : ℕ → ℝ := fun n => -(1 - ((n : ℝ) + 2)⁻¹)
  have htinv1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htinv2 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ha₁ : Tendsto a₁ atTop (𝓝 1) := by
    simpa [a₁] using tendsto_const_nhds.add htinv1
  have ha₂ : Tendsto a₂ atTop (𝓝 1) := by
    simpa [a₂] using tendsto_const_nhds.sub htinv2
  have hb₂ : Tendsto b₂ atTop (𝓝 (-1)) := ha₂.neg
  have h1_eq : cLp p 1 = Φ (cLp p 1) := by
    apply hΦ (fun n => cLp p (a₁ n)) (fun n => cLp p (a₁ n)) (cLp p 1) (cLp p 1)
    · refine ⟨2, fun n => ⟨?_, ?_⟩⟩
      · have hle2 : |a₁ n| ≤ 2 := by
          have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          have hle1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
          rw [abs_of_nonneg (by dsimp [a₁]; positivity)]
          dsimp [a₁]; linarith
        exact le_trans (norm_cLp_le p (a₁ n)) hle2
      · filter_upwards [coeFn_cLp p (a₁ n)] with x hx
        rw [hx, abs_of_nonneg (by dsimp [a₁]; positivity)]
        have hle1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
        dsimp [a₁]; linarith
    · intro n
      filter_upwards [coeFn_cLp p (a₁ n)] with x hx
      rw [hx]
      have hpos : 0 < a₁ n - 1 := by
        dsimp [a₁]
        have hi : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
      rw [Real.sign_of_pos hpos, mul_one]
    · exact weakTendsto_cLp p ha₁
    · exact weakTendsto_cLp p ha₁
  have h2_eq : cLp p (-1) = Φ (cLp p 1) := by
    apply hΦ (fun n => cLp p (a₂ n)) (fun n => cLp p (b₂ n)) (cLp p 1) (cLp p (-1))
    · refine ⟨2, fun n => ⟨?_, ?_⟩⟩
      · have hle2 : |a₂ n| ≤ 2 := by
          have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
          have hle1 : ((n : ℝ) + 2)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
          have hnn : 0 ≤ a₂ n := by dsimp [a₂]; linarith
          rw [abs_of_nonneg hnn]
          dsimp [a₂]; linarith
        exact le_trans (norm_cLp_le p (a₂ n)) hle2
      · filter_upwards [coeFn_cLp p (a₂ n)] with x hx
        rw [hx]
        have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
        have hle1 : ((n : ℝ) + 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
        have hnn : 0 ≤ a₂ n := by dsimp [a₂]; linarith
        rw [abs_of_nonneg hnn]
        dsimp [a₂]; linarith
    · intro n
      filter_upwards [coeFn_cLp p (b₂ n), coeFn_cLp p (a₂ n)] with x hbx hax
      rw [hbx, hax]
      have hneg : a₂ n - 1 < 0 := by
        dsimp [a₂]
        have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
        linarith
      rw [Real.sign_of_neg hneg]
      dsimp [a₂, b₂]
      ring
    · exact weakTendsto_cLp p ha₂
    · exact weakTendsto_cLp p hb₂
  have heq : cLp p 1 = cLp p (-1) := h1_eq.trans h2_eq.symm
  have hae : (fun _ : ℝ => (1 : ℝ)) =ᵐ[μ] fun _ : ℝ => (-1 : ℝ) := by
    have hcoe : ((cLp p 1 : Lp ℝ p μ) : ℝ → ℝ) =ᵐ[μ] ((cLp p (-1) : Lp ℝ p μ) : ℝ → ℝ) := by
      rw [heq]
    exact (coeFn_cLp p 1).symm.trans (hcoe.trans (coeFn_cLp p (-1)))
  rw [Filter.EventuallyEq, ae_iff] at hae
  have hsub : {x : ℝ | ¬ (1 : ℝ) = -1} = Set.univ := by
    ext x
    simp
    norm_num
  rw [hsub, mu_univ_eq_one] at hae
  exact one_ne_zero hae

end OMA.P_mo_369225

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369225.main) :=
  OMA.P_mo_369225.disproof_aux
