import OMAStatements.S_mo_383369

namespace OMA.S_mo_383369_Proof

open MeasureTheory OMA.S_mo_383369

private noncomputable def antideriv (ζ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ζ s * s

private lemma antideriv_hasDerivAt {ζ : ℝ → ℝ} (hζ : Continuous ζ) (t : ℝ) :
    HasDerivAt (antideriv ζ) (ζ t * t) t := by
  have hg : Continuous (fun s => ζ s * s) := hζ.mul continuous_id
  exact intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter volume (nhds t))
    hg.continuousAt

private lemma antideriv_continuous {ζ : ℝ → ℝ} (hζ : Continuous ζ) :
    Continuous (antideriv ζ) :=
  Differentiable.continuous fun t => (antideriv_hasDerivAt hζ t).differentiableAt

private lemma antideriv_nonneg {ζ : ℝ → ℝ} (hζ0 : ∀ t, 0 ≤ ζ t) (t : ℝ) :
    0 ≤ antideriv ζ t := by
  unfold antideriv
  rcases le_total 0 t with ht | ht
  · exact intervalIntegral.integral_nonneg ht fun s hs => mul_nonneg (hζ0 s) hs.1
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg ht fun s hs => by
      have hs0 : s ≤ 0 := hs.2
      have hmul : ζ s * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hζ0 s) hs0
      linarith

private lemma expansion_measurable {X : Type} [MeasurableSpace X] {k : ℕ}
    {φ : Fin k → X → ℝ} (hφ : ∀ i, Measurable (φ i)) (c : Fin k → ℝ) :
    Measurable (expansion φ c) := by
  unfold expansion
  exact Finset.measurable_sum Finset.univ fun i _ => measurable_const.mul (hφ i)

private lemma expansion_bound {X : Type} {k : ℕ} {φ : Fin k → X → ℝ} {B : ℝ}
    (hB : ∀ i x, ‖φ i x‖ ≤ B) (c : Fin k → ℝ) (x : X) :
    ‖expansion φ c x‖ ≤ (∑ i : Fin k, ‖c i‖) * B := by
  unfold expansion
  calc
    ‖∑ i : Fin k, c i * φ i x‖ ≤ ∑ i : Fin k, ‖c i * φ i x‖ := norm_sum_le _ _
    _ = ∑ i : Fin k, ‖c i‖ * ‖φ i x‖ := by
        refine Finset.sum_congr rfl fun i _ => norm_mul _ _
    _ ≤ ∑ i : Fin k, ‖c i‖ * B := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hB i x) (norm_nonneg _)
    _ = (∑ i : Fin k, ‖c i‖) * B := by rw [Finset.sum_mul]

private lemma expansion_add_single {X : Type} {k : ℕ} (φ : Fin k → X → ℝ)
    (c : Fin k → ℝ) (i : Fin k) (t : ℝ) (x : X) :
    expansion φ (c + t • (Pi.single i (1 : ℝ) : Fin k → ℝ)) x = expansion φ c x + t * φ i x := by
  unfold expansion
  have hterm : ∀ j : Fin k, (c + t • (Pi.single i (1 : ℝ) : Fin k → ℝ)) j * φ j x =
      c j * φ j x + (if j = i then t * φ i x else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp [Pi.single_eq_same]
      ring
    · simp [Pi.single_eq_of_ne hji, if_neg hji]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib]
  simp

private lemma quad_add_single {k : ℕ} (w : Fin k → ℝ) (c : Fin k → ℝ) (i : Fin k) (t : ℝ) :
    (∑ j : Fin k, w j * ((c + t • (Pi.single i (1 : ℝ) : Fin k → ℝ)) j) ^ 2) =
      (∑ j : Fin k, w j * (c j) ^ 2) + 2 * (w i * c i) * t + w i * t ^ 2 := by
  have hterm : ∀ j : Fin k, w j * ((c + t • (Pi.single i (1 : ℝ) : Fin k → ℝ)) j) ^ 2 =
      w j * (c j) ^ 2 +
        (if j = i then 2 * (w i * c i) * t + w i * t ^ 2 else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp [Pi.single_eq_same]
      ring
    · simp [Pi.single_eq_of_ne hji, if_neg hji]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib]
  simp
  ring

private lemma lin_add_single {k : ℕ} (b c : Fin k → ℝ) (i : Fin k) (t : ℝ) :
    (∑ j : Fin k, b j * (c + t • (Pi.single i (1 : ℝ) : Fin k → ℝ)) j) =
      (∑ j : Fin k, b j * c j) + b i * t := by
  have hterm : ∀ j : Fin k, b j * (c + t • (Pi.single i (1 : ℝ) : Fin k → ℝ)) j =
      b j * c j + (if j = i then b i * t else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp [Pi.single_eq_same]
      ring
    · simp [Pi.single_eq_of_ne hji, if_neg hji]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib]
  simp

private noncomputable def energy {X : Type} [MeasurableSpace X] (μ : Measure X)
    {k : ℕ} (φ : Fin k → X → ℝ) (eigenvalue b : Fin k → ℝ) (ζ : ℝ → ℝ)
    (c : Fin k → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ j : Fin k, eigenvalue j * (c j) ^ 2) +
    (∫ x, antideriv ζ (expansion φ c x) ∂μ) -
    (∑ j : Fin k, b j * c j)

private lemma energy_continuous {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {k : ℕ} (φ : Fin k → X → ℝ) (eigenvalue b : Fin k → ℝ)
    (ζ : ℝ → ℝ) (hφ_meas : ∀ i, Measurable (φ i)) {B : ℝ} (hB0 : 0 ≤ B)
    (hφ_bound : ∀ i x, ‖φ i x‖ ≤ B) (hζ : Continuous ζ) :
    Continuous (energy μ φ eigenvalue b ζ) := by
  have hG : Continuous (antideriv ζ) := antideriv_continuous hζ
  have h1 : Continuous (fun c : Fin k → ℝ => (1 / 2 : ℝ) * ∑ j, eigenvalue j * (c j) ^ 2) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul ((continuous_apply j).pow 2))
  have h3 : Continuous (fun c : Fin k → ℝ => ∑ j, b j * c j) :=
    continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)
  have h2 : Continuous (fun c : Fin k → ℝ => ∫ x, antideriv ζ (expansion φ c x) ∂μ) := by
    rw [continuous_iff_continuousAt]
    intro c₀
    let M : ℝ := (k : ℝ) * (‖c₀‖ + 1) * B
    have hM0 : 0 ≤ M := by positivity
    obtain ⟨C_G, hC_G⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
      hG.continuousOn
    refine continuousAt_of_dominated (bound := fun _ => C_G) ?_ ?_ (integrable_const C_G) ?_
    · filter_upwards [Metric.ball_mem_nhds c₀ zero_lt_one] with c _
      exact (hG.measurable.comp (expansion_measurable hφ_meas c)).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds c₀ zero_lt_one] with c hc
      filter_upwards with x
      have hcoord : ∀ j : Fin k, ‖c j‖ ≤ ‖c₀‖ + 1 := fun j => by
        have h1d : ‖c j - c₀ j‖ ≤ ‖c - c₀‖ := norm_le_pi_norm (c - c₀) j
        have hdist : ‖c - c₀‖ < 1 := by simpa [dist_eq_norm] using hc
        calc
          ‖c j‖ = ‖(c j - c₀ j) + c₀ j‖ := by ring_nf
          _ ≤ ‖c j - c₀ j‖ + ‖c₀ j‖ := norm_add_le _ _
          _ ≤ 1 + ‖c₀‖ := by
              have hc0j : ‖c₀ j‖ ≤ ‖c₀‖ := norm_le_pi_norm c₀ j
              linarith
          _ = ‖c₀‖ + 1 := add_comm _ _
      have hexp : ‖expansion φ c x‖ ≤ M := by
        calc
          ‖expansion φ c x‖ ≤ (∑ j : Fin k, ‖c j‖) * B := expansion_bound hφ_bound c x
          _ ≤ (∑ _ : Fin k, (‖c₀‖ + 1)) * B :=
              mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ => hcoord j) hB0
          _ = M := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hIcc : expansion φ c x ∈ Set.Icc (-M) M := by
        rw [Real.norm_eq_abs, abs_le] at hexp
        exact hexp
      exact hC_G (expansion φ c x) hIcc
    · filter_upwards with x
      refine hG.continuousAt.comp ?_
      unfold expansion
      exact (continuous_finsetSum Finset.univ fun j _ =>
        (continuous_apply j).mul continuous_const).continuousAt
  exact (h1.add h2).sub h3

end OMA.S_mo_383369_Proof

open MeasureTheory OMA.S_mo_383369

/-- Proof of `OMA.S_mo_383369.main`: minimizing the variational energy
`E(c) = (1/2) ∑ eigenvalue_j c_j^2 + ∫ G(expansion φ c x) dμ - ∑ b_j c_j` (where
`G(t) = ∫_0^t ζ(s) s ds ≥ 0`) over a sufficiently large compact cube produces a global
minimizer `c`, whose directional derivatives along coordinate axes vanish and yield
the Galerkin equations. -/
theorem OMA.solution : type_of% @OMA.S_mo_383369.main := by
  intro X _ μ _ k φ eigenvalue b ζ hφ_meas ⟨B, hB0, hφ_bound⟩ heig hζ_cont hζ0 _ _ _ _
  let M_low : ℝ := ∑ j : Fin k, (b j) ^ 2 / (2 * eigenvalue j)
  have hM_low0 : 0 ≤ M_low := Finset.sum_nonneg fun j _ =>
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (heig j).le)
  let R : ℝ := 1 + ∑ i : Fin k, ((2 * |b i| + 2 * (M_low + 1)) / eigenvalue i)
  have hR_ge1 : 1 ≤ R := by
    have hsum0 : 0 ≤ ∑ i : Fin k, ((2 * |b i| + 2 * (M_low + 1)) / eigenvalue i) :=
      Finset.sum_nonneg fun i _ => div_nonneg (by positivity) (heig i).le
    linarith
  have hR_nonneg : 0 ≤ R := by linarith
  have hcoercive : ∀ c : Fin k → ℝ, (∃ i : Fin k, R ≤ |c i|) →
      1 ≤ OMA.S_mo_383369_Proof.energy μ φ eigenvalue b ζ c := by
    intro c ⟨i, hci⟩
    have hR_bound : (2 * |b i| + 2 * (M_low + 1)) / eigenvalue i ≤ R := by
      have hle : (2 * |b i| + 2 * (M_low + 1)) / eigenvalue i ≤
          ∑ j : Fin k, ((2 * |b j| + 2 * (M_low + 1)) / eigenvalue j) :=
        Finset.single_le_sum (f := fun j => (2 * |b j| + 2 * (M_low + 1)) / eigenvalue j)
          (fun j _ => div_nonneg (by positivity) (heig j).le) (Finset.mem_univ i)
      linarith
    have hci_bound : (2 * |b i| + 2 * (M_low + 1)) / eigenvalue i ≤ |c i| := hR_bound.trans hci
    have hci_ge1 : 1 ≤ |c i| := hR_ge1.trans hci
    have hmul : 2 * |b i| + 2 * (M_low + 1) ≤ eigenvalue i * |c i| := by
      rw [div_le_iff₀ (heig i)] at hci_bound
      linarith
    have hterm_i : M_low + 1 ≤ (1 / 2 : ℝ) * eigenvalue i * (c i) ^ 2 - b i * c i := by
      have hquad : M_low + 1 ≤ (1 / 2 : ℝ) * eigenvalue i * |c i| - |b i| := by linarith
      have hprod : M_low + 1 ≤ |c i| * ((1 / 2 : ℝ) * eigenvalue i * |c i| - |b i|) := by
        calc
          M_low + 1 = 1 * (M_low + 1) := (one_mul _).symm
          _ ≤ |c i| * (M_low + 1) := mul_le_mul_of_nonneg_right hci_ge1 (by linarith)
          _ ≤ |c i| * ((1 / 2 : ℝ) * eigenvalue i * |c i| - |b i|) :=
              mul_le_mul_of_nonneg_left hquad (abs_nonneg _)
      have hbc : b i * c i ≤ |b i| * |c i| := by
        rw [← abs_mul]
        exact le_abs_self _
      have habs2 : |c i| * |c i| = (c i) ^ 2 := by
        rw [← sq, sq_abs]
      have hid_abs : |c i| * ((1 / 2 : ℝ) * eigenvalue i * |c i| - |b i|) =
          (1 / 2 : ℝ) * eigenvalue i * (c i) ^ 2 - |b i| * |c i| := by
        calc
          |c i| * ((1 / 2 : ℝ) * eigenvalue i * |c i| - |b i|) =
              (1 / 2 : ℝ) * eigenvalue i * (|c i| * |c i|) - |b i| * |c i| := by ring
          _ = (1 / 2 : ℝ) * eigenvalue i * (c i) ^ 2 - |b i| * |c i| := by rw [habs2]
      linarith
    have hother : ∀ j : Fin k,
        -((b j) ^ 2 / (2 * eigenvalue j)) ≤ (1 / 2 : ℝ) * eigenvalue j * (c j) ^ 2 - b j * c j := by
      intro j
      have hsq : 0 ≤ (1 / 2 : ℝ) * eigenvalue j * (c j - b j / eigenvalue j) ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (heig j).le) (sq_nonneg _)
      have hid : (1 / 2 : ℝ) * eigenvalue j * (c j - b j / eigenvalue j) ^ 2 -
          (b j) ^ 2 / (2 * eigenvalue j) =
          (1 / 2 : ℝ) * eigenvalue j * (c j) ^ 2 - b j * c j := by
        have hej : eigenvalue j ≠ 0 := (heig j).ne'
        field_simp
        ring
      linarith
    have hsum_ge : 1 ≤ ∑ j : Fin k, ((1 / 2 : ℝ) * eigenvalue j * (c j) ^ 2 - b j * c j) := by
      have hsplit1 : ∑ j : Fin k, ((1 / 2 : ℝ) * eigenvalue j * (c j) ^ 2 - b j * c j) =
          ((1 / 2 : ℝ) * eigenvalue i * (c i) ^ 2 - b i * c i) +
            ∑ j ∈ Finset.univ.erase i, ((1 / 2 : ℝ) * eigenvalue j * (c j) ^ 2 - b j * c j) :=
        (Finset.add_sum_erase Finset.univ
          (fun j => (1 / 2 : ℝ) * eigenvalue j * (c j) ^ 2 - b j * c j) (Finset.mem_univ i)).symm
      have hrest_ge : -M_low ≤
          ∑ j ∈ Finset.univ.erase i, ((1 / 2 : ℝ) * eigenvalue j * (c j) ^ 2 - b j * c j) := by
        calc
          -M_low = ∑ j : Fin k, -((b j) ^ 2 / (2 * eigenvalue j)) := by
              simp [M_low, Finset.sum_neg_distrib]
          _ ≤ ∑ j ∈ Finset.univ.erase i, -((b j) ^ 2 / (2 * eigenvalue j)) := by
              rw [← Finset.add_sum_erase Finset.univ
                (fun j => -((b j) ^ 2 / (2 * eigenvalue j))) (Finset.mem_univ i)]
              have hi0 : 0 ≤ (b i) ^ 2 / (2 * eigenvalue i) :=
                div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (heig i).le)
              linarith
          _ ≤ ∑ j ∈ Finset.univ.erase i, ((1 / 2 : ℝ) * eigenvalue j * (c j) ^ 2 - b j * c j) :=
              Finset.sum_le_sum fun j _ => hother j
      linarith
    have hint0 : 0 ≤ ∫ x, OMA.S_mo_383369_Proof.antideriv ζ (expansion φ c x) ∂μ :=
      integral_nonneg fun x => OMA.S_mo_383369_Proof.antideriv_nonneg hζ0 _
    have henergy_eq : OMA.S_mo_383369_Proof.energy μ φ eigenvalue b ζ c =
        (∑ j : Fin k, ((1 / 2 : ℝ) * eigenvalue j * (c j) ^ 2 - b j * c j)) +
          ∫ x, OMA.S_mo_383369_Proof.antideriv ζ (expansion φ c x) ∂μ := by
      unfold OMA.S_mo_383369_Proof.energy
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      simp only [mul_assoc]
      ring
    linarith
  let K : Set (Fin k → ℝ) := Set.univ.pi (fun _ => Set.Icc (-R) R)
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have h0_mem : (0 : Fin k → ℝ) ∈ K := fun _ _ => by
    simp only [Pi.zero_apply, Set.mem_Icc, Left.neg_nonpos_iff]
    exact ⟨hR_nonneg, hR_nonneg⟩
  have hE_cont := OMA.S_mo_383369_Proof.energy_continuous μ φ eigenvalue b ζ
    hφ_meas hB0 hφ_bound hζ_cont
  obtain ⟨c, hcK, hcMin⟩ := hK_comp.exists_isMinOn ⟨0, h0_mem⟩ hE_cont.continuousOn
  have hE0 : OMA.S_mo_383369_Proof.energy μ φ eigenvalue b ζ 0 = 0 := by
    unfold OMA.S_mo_383369_Proof.energy
    have hexp0 : ∀ x, expansion φ (0 : Fin k → ℝ) x = 0 := fun x => by
      simp [expansion]
    have hG0 : OMA.S_mo_383369_Proof.antideriv ζ 0 = 0 := by
      simp [OMA.S_mo_383369_Proof.antideriv]
    simp [hexp0, hG0]
  have hc_global : ∀ c' : Fin k → ℝ,
      OMA.S_mo_383369_Proof.energy μ φ eigenvalue b ζ c ≤
        OMA.S_mo_383369_Proof.energy μ φ eigenvalue b ζ c' := by
    intro c'
    by_cases hc'K : c' ∈ K
    · exact hcMin hc'K
    · have hex : ∃ i : Fin k, R ≤ |c' i| := by
        by_contra h
        push Not at h
        apply hc'K
        intro i _
        have hi := (h i).le
        exact abs_le.mp hi
      have hc0 : OMA.S_mo_383369_Proof.energy μ φ eigenvalue b ζ c ≤
          OMA.S_mo_383369_Proof.energy μ φ eigenvalue b ζ 0 := hcMin h0_mem
      have h1 := hcoercive c' hex
      linarith
  refine ⟨c, fun i => ?_⟩
  have hmin0 : IsLocalMin (fun t : ℝ =>
      OMA.S_mo_383369_Proof.energy μ φ eigenvalue b ζ
        (c + t • (Pi.single i (1 : ℝ) : Fin k → ℝ))) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    simpa using hc_global (c + t • (Pi.single i (1 : ℝ) : Fin k → ℝ))
  let F : ℝ → X → ℝ := fun t x =>
    OMA.S_mo_383369_Proof.antideriv ζ (expansion φ c x + t * φ i x)
  let F' : ℝ → X → ℝ := fun t x =>
    ζ (expansion φ c x + t * φ i x) * (expansion φ c x + t * φ i x) * φ i x
  let M_u : ℝ := (∑ j : Fin k, ‖c j‖) * B + B
  have hM_u0 : 0 ≤ M_u := by positivity
  have hg_cont : Continuous (fun s : ℝ => ζ s * s) := hζ_cont.mul continuous_id
  obtain ⟨C_g, hC_g⟩ := (isCompact_Icc (a := -M_u) (b := M_u)).exists_bound_of_continuousOn
    hg_cont.continuousOn
  have hF_deriv : HasDerivAt (fun t : ℝ => ∫ x, F t x ∂μ)
      (∫ x, ζ (expansion φ c x) * expansion φ c x * φ i x ∂μ) 0 := by
    have hmain_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := F) (F' := F') (x₀ := (0 : ℝ)) (bound := fun _ => C_g * B)
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      ?_ ?_ ?_ ?_ (integrable_const (μ := μ) (C_g * B)) ?_
    · simpa [F'] using hmain_deriv.2
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t _
      have hG_meas : Measurable (OMA.S_mo_383369_Proof.antideriv ζ) :=
        (OMA.S_mo_383369_Proof.antideriv_continuous hζ_cont).measurable
      exact (hG_meas.comp ((OMA.S_mo_383369_Proof.expansion_measurable hφ_meas c).add
        (measurable_const.mul (hφ_meas i)))).aestronglyMeasurable
    · obtain ⟨C_G, hC_G⟩ := (isCompact_Icc (a := -M_u) (b := M_u)).exists_bound_of_continuousOn
        (OMA.S_mo_383369_Proof.antideriv_continuous hζ_cont).continuousOn
      have hG_meas : Measurable (OMA.S_mo_383369_Proof.antideriv ζ) :=
        (OMA.S_mo_383369_Proof.antideriv_continuous hζ_cont).measurable
      have hF0_meas : Measurable (F 0) := by
        simp only [F, zero_mul, add_zero]
        exact hG_meas.comp (OMA.S_mo_383369_Proof.expansion_measurable hφ_meas c)
      refine (integrable_const (μ := μ) C_G).mono' hF0_meas.aestronglyMeasurable ?_
      · filter_upwards with x
        have hexp : ‖expansion φ c x‖ ≤ M_u := by
          have h1 := OMA.S_mo_383369_Proof.expansion_bound hφ_bound c x
          linarith
        have hIcc : expansion φ c x ∈ Set.Icc (-M_u) M_u := by
          rw [Real.norm_eq_abs, abs_le] at hexp
          exact hexp
        simpa [F] using hC_G _ hIcc
    · have hmeas0 : Measurable (F' 0) := by
        simp only [F', zero_mul, add_zero]
        exact ((hζ_cont.measurable.comp (OMA.S_mo_383369_Proof.expansion_measurable hφ_meas c)).mul
          (OMA.S_mo_383369_Proof.expansion_measurable hφ_meas c)).mul (hφ_meas i)
      exact hmeas0.aestronglyMeasurable
    · filter_upwards with x
      intro t ht
      have harg_bound : ‖expansion φ c x + t * φ i x‖ ≤ M_u := by
        have ht1 : ‖t‖ < 1 := by simpa [dist_eq_norm] using ht
        calc
          ‖expansion φ c x + t * φ i x‖ ≤ ‖expansion φ c x‖ + ‖t‖ * ‖φ i x‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul])
          _ ≤ (∑ j : Fin k, ‖c j‖) * B + 1 * B :=
              add_le_add (OMA.S_mo_383369_Proof.expansion_bound hφ_bound c x)
                (mul_le_mul ht1.le (hφ_bound i x) (norm_nonneg _) (by norm_num))
          _ = M_u := by ring
      have hIcc : expansion φ c x + t * φ i x ∈ Set.Icc (-M_u) M_u := by
        rw [Real.norm_eq_abs, abs_le] at harg_bound
        exact harg_bound
      calc
        ‖F' t x‖ = ‖ζ (expansion φ c x + t * φ i x) * (expansion φ c x + t * φ i x)‖ *
            ‖φ i x‖ := by
              simp only [F', norm_mul]
        _ ≤ C_g * B :=
            mul_le_mul (hC_g _ hIcc) (hφ_bound i x) (norm_nonneg _)
              ((norm_nonneg _).trans (hC_g _ hIcc))
    · filter_upwards with x
      intro t _
      have harg_deriv : HasDerivAt (fun s : ℝ => expansion φ c x + s * φ i x) (φ i x) t := by
        simpa using ((hasDerivAt_id t).mul_const (φ i x)).const_add (expansion φ c x)
      exact (OMA.S_mo_383369_Proof.antideriv_hasDerivAt hζ_cont _).comp t harg_deriv
  have hE_eq : (fun t : ℝ => OMA.S_mo_383369_Proof.energy μ φ eigenvalue b ζ
      (c + t • (Pi.single i (1 : ℝ) : Fin k → ℝ))) =
      fun t : ℝ =>
        (1 / 2 : ℝ) * ((∑ j, eigenvalue j * (c j) ^ 2) +
          2 * (eigenvalue i * c i) * t + eigenvalue i * t ^ 2) +
        (∫ x, F t x ∂μ) -
        ((∑ j, b j * c j) + b i * t) := by
    ext t
    unfold OMA.S_mo_383369_Proof.energy
    rw [OMA.S_mo_383369_Proof.quad_add_single, OMA.S_mo_383369_Proof.lin_add_single]
    simp_rw [OMA.S_mo_383369_Proof.expansion_add_single, F]
  have hquad_deriv : HasDerivAt (fun t : ℝ =>
      (1 / 2 : ℝ) * ((∑ j, eigenvalue j * (c j) ^ 2) +
        2 * (eigenvalue i * c i) * t + eigenvalue i * t ^ 2))
      (eigenvalue i * c i) 0 := by
    have hd1 : HasDerivAt (fun t : ℝ =>
        (∑ j, eigenvalue j * (c j) ^ 2) + 2 * (eigenvalue i * c i) * t + eigenvalue i * t ^ 2)
        (2 * (eigenvalue i * c i)) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (eigenvalue i * c i))).const_add
        (∑ j, eigenvalue j * (c j) ^ 2)
      have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (eigenvalue i)
      exact (h1.add h2).congr_deriv (by norm_num)
    exact (hd1.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hlin_deriv : HasDerivAt (fun t : ℝ => (∑ j, b j * c j) + b i * t) (b i) 0 := by
    exact (((hasDerivAt_id (0 : ℝ)).const_mul (b i)).const_add
      (∑ j, b j * c j)).congr_deriv (by ring)
  have hE_deriv : HasDerivAt (fun t : ℝ =>
      OMA.S_mo_383369_Proof.energy μ φ eigenvalue b ζ
        (c + t • (Pi.single i (1 : ℝ) : Fin k → ℝ)))
      (eigenvalue i * c i + (∫ x, ζ (expansion φ c x) * expansion φ c x * φ i x ∂μ) - b i) 0 := by
    rw [hE_eq]
    exact (hquad_deriv.add hF_deriv).sub hlin_deriv
  have hzero := hmin0.hasDerivAt_eq_zero hE_deriv
  linarith
