import OMAStatements.S_mo_391993

namespace OMA.S_mo_391993

open MeasureTheory Set Filter
open scoped Topology ContDiff InnerProductSpace ENNReal

private theorem integrable_inner_mem {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α}
    {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫_ℝ) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem integrable_square_mem {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ :=
  hf.integrable_norm_pow (by omega : (2 : ℕ) ≠ 0)

private theorem bounded_smul_mem {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    {f : α → E} {a : α → ℝ} {C : ℝ}
    (hf : MemLp f 2 μ) (ha : AEStronglyMeasurable a μ)
    (hC : ∀ᵐ x ∂μ, |a x| ≤ C) : MemLp (fun x => a x • f x) 2 μ := by
  apply (hf.norm.const_mul C).mono' (ha.smul hf.aestronglyMeasurable)
  filter_upwards [hC] with x hx
  change ‖a x • f x‖ ≤ C * ‖f x‖
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private theorem energy_nonneg {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (g : α → E) : 0 ≤ energy μ g :=
  integral_nonneg (fun _ => sq_nonneg _)

private theorem cutoff_identity {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α}
    {u η : α → ℝ} {g h : α → E} {M : ℝ}
    (hu : MemLp u 2 μ) (hη : MemLp η 2 μ)
    (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (huM : ∀ᵐ x ∂μ, |u x| ≤ M)
    (hη1 : ∀ᵐ x ∂μ, 0 ≤ η x ∧ η x ≤ 1)
    (weak : (∫ x, ⟪g x, (η x)^2 • g x + (2 * η x * u x) • h x⟫_ℝ ∂μ) =
      ∫ x, (η x)^2 * u x ∂μ) :
    energy μ (fun x => η x • g x + u x • h x) =
      (∫ x, (η x)^2 * u x ∂μ) + energy μ (fun x => u x • h x) := by
  have hηsq : MemLp (fun x => η x ^ 2 • g x) 2 μ := by
    apply bounded_smul_mem hg (hη.aestronglyMeasurable.pow 2) (C := 1)
    filter_upwards [hη1] with x hx
    change |η x ^ 2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have hm : MemLp (fun x => (2 * η x * u x) • h x) 2 μ := by
    apply bounded_smul_mem hh
      ((aestronglyMeasurable_const.mul hη.aestronglyMeasurable).mul hu.aestronglyMeasurable)
      (C := 2 * M)
    filter_upwards [hη1, huM] with x hx hux
    change |2 * η x * u x| ≤ 2 * M
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hx.1]
    exact (mul_le_mul_of_nonneg_right (show 2 * η x ≤ 2 by linarith) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hux (by norm_num))
  have hweakInt : Integrable (fun x =>
      ⟪g x, (η x)^2 • g x + (2 * η x * u x) • h x⟫_ℝ) μ :=
    integrable_inner_mem hg (hηsq.add hm)
  have hcutInt := integrable_square_mem (bounded_smul_mem hh hu.aestronglyMeasurable huM)
  unfold energy
  rw [← weak, ← integral_add hweakInt hcutInt]
  apply integral_congr_ae
  filter_upwards with x
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_add_right, real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

private theorem cutoff_energy_bound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α}
    {u η : α → ℝ} {g h : α → E} {M : ℝ}
    (hu : MemLp u 2 μ) (hη : MemLp η 2 μ)
    (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (huM : ∀ᵐ x ∂μ, |u x| ≤ M)
    (hη1 : ∀ᵐ x ∂μ, 0 ≤ η x ∧ η x ≤ 1)
    (weak : (∫ x, ⟪g x, (η x)^2 • g x + (2 * η x * u x) • h x⟫_ℝ ∂μ) =
      ∫ x, (η x)^2 * u x ∂μ) :
    energy μ (fun x => η x • g x + u x • h x) ≤
      max M (M^2) * (energy μ η + energy μ h) := by
  have hη2 := integrable_square_mem hη
  have hh2 := integrable_square_mem hh
  have hgInt : Integrable (fun x => (η x)^2 * u x) μ := by
    apply (hη2.const_mul M).mono'
      ((hη.aestronglyMeasurable.pow 2).mul hu.aestronglyMeasurable)
    filter_upwards [huM] with x hx
    change ‖η x ^ 2 * u x‖ ≤ M * ‖η x‖ ^ 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
      sq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  have hcutInt := integrable_square_mem (bounded_smul_mem hh hu.aestronglyMeasurable huM)
  have h₁ : (∫ x, (η x)^2 * u x ∂μ) ≤ M * energy μ η := by
    unfold energy
    rw [← integral_const_mul]
    refine integral_mono_ae hgInt (hη2.const_mul M) ?_
    filter_upwards [huM] with x hx
    have hl : u x ≤ M := le_trans (le_abs_self _) hx
    rw [Real.norm_eq_abs, sq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)
  have h₂ : energy μ (fun x => u x • h x) ≤ M^2 * energy μ h := by
    unfold energy
    rw [← integral_const_mul]
    refine integral_mono_ae hcutInt (hh2.const_mul (M^2)) ?_
    filter_upwards [huM] with x hx
    rw [norm_smul, Real.norm_eq_abs, mul_pow]
    have hs : |u x| ^ 2 ≤ M^2 := by
      exact pow_le_pow_left₀ (abs_nonneg _) hx _
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  rw [cutoff_identity hu hη hg hh huM hη1 weak, mul_add]
  exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (energy_nonneg _ _)))
    (h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (energy_nonneg _ _)))

private theorem energy_congr {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f g : α → E} (h : f =ᵐ[μ] g) :
    energy μ f = energy μ g :=
  integral_congr_ae (h.mono fun _ hx => by simp only [hx])

private theorem projection_energy {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α}
    {f g k : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hk : MemLp k 2 μ)
    (orth : (∫ x, ⟪f x - g x, k x - g x⟫_ℝ ∂μ) = 0) :
    energy μ (fun x => f x - g x) ≤ energy μ (fun x => f x - k x) := by
  have hfg : Integrable (fun x => ‖f x - g x‖^2) μ := integrable_square_mem (hf.sub hg)
  have hkg : Integrable (fun x => ‖k x - g x‖^2) μ := integrable_square_mem (hk.sub hg)
  have hcross : Integrable (fun x => ⟪f x - g x, k x - g x⟫_ℝ) μ :=
    integrable_inner_mem (hf.sub hg) (hk.sub hg)
  have hexpand : energy μ (fun x => f x - k x) =
      energy μ (fun x => f x - g x) -
        2 * (∫ x, ⟪f x - g x, k x - g x⟫_ℝ ∂μ) +
          energy μ (fun x => k x - g x) := by
    unfold energy
    rw [← integral_const_mul, ← integral_sub hfg (hcross.const_mul 2)]
    have hsplit : (∫ x, (‖f x - g x‖^2 - 2 * ⟪f x - g x, k x - g x⟫_ℝ) +
        ‖k x - g x‖^2 ∂μ) =
          (∫ x, ‖f x - g x‖^2 - 2 * ⟪f x - g x, k x - g x⟫_ℝ ∂μ) +
          ∫ x, ‖k x - g x‖^2 ∂μ :=
      integral_add (hfg.sub (hcross.const_mul 2)) hkg
    rw [← hsplit]
    apply integral_congr_ae
    filter_upwards with x
    rw [← norm_sub_sq_real, sub_sub_sub_cancel_right]
  rw [hexpand, orth, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (energy_nonneg μ _)

private theorem energy_add_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    energy μ (fun x => f x + g x) ≤ 2 * (energy μ f + energy μ g) := by
  unfold energy
  have hfi := integrable_square_mem hf
  have hgi := integrable_square_mem hg
  rw [← integral_add hfi hgi, ← integral_const_mul]
  refine integral_mono_ae (integrable_square_mem (hf.add hg)) ((hfi.add hgi).const_mul 2) ?_
  filter_upwards with x
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans (by
    nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)])

private theorem capacity_mono {d : ℕ} {A B : Set (Space d)} (hAB : A ⊆ B) :
    capacity A ≤ capacity B := by
  refine le_iInf fun f => le_iInf fun hf => ?_
  obtain ⟨U, hU, hBU, hw⟩ := hf
  exact (iInf_le _ f).trans (iInf_le _ ⟨U, hU, hAB.trans hBU, hw⟩)

private theorem zero_capacity_subset {d : ℕ} {A B : Set (Space d)}
    (hAB : A ⊆ B) (hB : capacity B = 0) : capacity A = 0 :=
  le_antisymm ((capacity_mono hAB).trans_eq hB) bot_le

private theorem dirichlet_mono {d : ℕ} {A B : Set (Space d)} {u : H1 d}
    (hAB : A ⊆ B) (hu : Dirichlet A u) : Dirichlet B u := by
  refine ⟨hu.1, zero_capacity_subset ?_ hu.2⟩
  intro x hx
  exact ⟨fun hA => hx.1 (hAB hA), hx.2⟩

private theorem dirichlet_sub {d : ℕ} (S : SobolevFacts d) {A : Set (Space d)}
    {u v w : H1 d} (hu : Dirichlet A u) (hv : Dirichlet A v)
    (hw : QuasiContinuous w.value) (hwv : w.value = fun x => u.value x - v.value x) :
    Dirichlet A w := by
  refine ⟨hw, zero_capacity_subset ?_ (S.cap_null_union _ _ hu.2 hv.2)⟩
  intro x hx
  by_cases h : u.value x = 0
  · right
    refine ⟨hx.1, fun h' => hx.2 ?_⟩
    simp [hwv, h, h']
  · exact Or.inl ⟨hx.1, h⟩

private theorem sliced_projection {d : ℕ} (S : SobolevFacts d)
    {A D : Set (Space d)} (hDA : D ⊆ A) {u v uD : H1 d}
    (hu : Torsion A u) (huD : Torsion D uD) (hv : Dirichlet D v) :
    energy volume (fun x => u.grad x - uD.grad x) ≤
      energy volume (fun x => u.grad x - v.grad x) := by
  obtain ⟨w, hwq, hwv, hwd⟩ := S.sub v uD hv.1 huD.1.1
  have hw : Dirichlet D w := dirichlet_sub S hv huD.1 hwq hwv
  have hA := hu.2 w (dirichlet_mono hDA hw)
  have hD := huD.2 w hw
  have horth : (∫ x, ⟪u.grad x - uD.grad x, w.grad x⟫_ℝ) = 0 := by
    have hInt₁ := integrable_inner_mem u.square_grad w.square_grad
    have hInt₂ := integrable_inner_mem uD.square_grad w.square_grad
    simp only [inner_sub_left]
    rw [integral_sub hInt₁ hInt₂, hA, hD, sub_self]
  apply projection_energy u.square_grad uD.square_grad v.square_grad
  rw [← horth]
  exact integral_congr_ae (hwd.mono fun _ hx => by simp only [hx])

private theorem cutoff_projection {d : ℕ} (S : SobolevFacts d)
    {A B : Set (Space d)} {u uD η : H1 d} {M : ℝ}
    (hu : Torsion A u) (huD : Torsion (A ∩ B) uD)
    (huM : ∀ᵐ x ∂(volume : Measure (Space d)), |u.value x| ≤ M)
    (hηq : QuasiContinuous η.value)
    (hη1 : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ η.value x ∧ η.value x ≤ 1)
    (hηD : capacity {x | x ∈ Difference A B ∧ η.value x ≠ 1} = 0) :
    energy volume (fun x => u.grad x - uD.grad x) ≤
      max M (M^2) * (energy volume η.value + energy volume η.grad) := by
  have hηB : Bounded η := ⟨1, hη1.mono fun _ hx => (abs_of_nonneg hx.1).symm ▸ hx.2⟩
  obtain ⟨w, hwq, hwv, hwd⟩ := S.mul η u hηq hu.1.1 hηB ⟨M, huM⟩
  have hwB : Bounded w := by
    refine ⟨M, ?_⟩
    filter_upwards [hη1, huM] with x hx hux
    rw [hwv]
    change |η.value x * u.value x| ≤ M
    rw [abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans hux
  obtain ⟨p, hpq, hpv, hpd⟩ := S.mul η w hηq hwq hηB hwB
  have hpt : p.value = fun x => (η.value x)^2 * u.value x := by
    ext x
    rw [hpv, hwv]
    dsimp only
    ring
  have hpg : p.grad =ᵐ[volume] fun x =>
      (η.value x)^2 • u.grad x + (2 * η.value x * u.value x) • η.grad x := by
    filter_upwards [hpd, hwd] with x hx hy
    rw [hx]
    rw [hy, hwv]
    change η.value x • (η.value x • u.grad x + u.value x • η.grad x) +
      (η.value x * u.value x) • η.grad x = _
    rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
    simp only [pow_two, two_mul, add_mul]
  have hp : Dirichlet A p := by
    refine ⟨hpq, zero_capacity_subset ?_ hu.1.2⟩
    intro x hx
    exact ⟨hx.1, fun h => hx.2 (by simp [hpt, h])⟩
  have hweak := hu.2 p hp
  rw [hpt] at hweak
  have hweak' : (∫ x, ⟪u.grad x, (η.value x)^2 • u.grad x +
      (2 * η.value x * u.value x) • η.grad x⟫_ℝ) = ∫ x, (η.value x)^2 * u.value x := by
    refine (integral_congr_ae (hpg.mono fun _ hx => ?_)).symm.trans hweak
    rw [hx]
  obtain ⟨v, hvq, hvv, hvd⟩ := S.sub u w hu.1.1 hwq
  have hv : Dirichlet (A ∩ B) v := by
    refine ⟨hvq, zero_capacity_subset ?_ (S.cap_null_union _ _ hu.1.2 hηD)⟩
    intro x hx
    have hvx : v.value x = u.value x - η.value x * u.value x := by rw [hvv, hwv]
    by_cases hA : x ∈ A
    · right
      refine ⟨Or.inl ⟨hA, fun hB => hx.1 ⟨hA, hB⟩⟩, ?_⟩
      intro h
      exact hx.2 (by simp [hvx, h])
    · left
      refine ⟨hA, fun h => hx.2 ?_⟩
      simp [hvx, h]
  have hproj := sliced_projection S inter_subset_left hu huD hv
  refine hproj.trans ?_
  have hcut := cutoff_energy_bound u.square_value η.square_value u.square_grad η.square_grad
    huM hη1 hweak'
  refine (energy_congr ?_).trans_le hcut
  filter_upwards [hvd, hwd] with x hx hy
  rw [hx]
  rw [sub_sub_cancel, hy]

private theorem gradient_stability {d : ℕ} (S : SobolevFacts d)
    {A B : Set (Space d)} {u v w : H1 d} {M δ : ℝ}
    (hu : Torsion A u) (hv : Torsion B v) (hi : Torsion (A ∩ B) w)
    (huM : ∀ᵐ x ∂(volume : Measure (Space d)), |u.value x| ≤ M)
    (hvM : ∀ᵐ x ∂(volume : Measure (Space d)), |v.value x| ≤ M)
    (hM : 0 < M) (hδ : 0 < δ) (hcap : capacity (Difference A B) < ENNReal.ofReal δ) :
    energy volume (fun x => u.grad x - v.grad x) ≤ 4 * max M (M^2) * δ := by
  simp only [capacity, iInf_lt_iff] at hcap
  obtain ⟨test, hAd, htest⟩ := hcap
  have htest' := (ENNReal.ofReal_lt_ofReal_iff hδ).mp htest
  obtain ⟨η, hηq, hη1, hηD, hηle⟩ := S.cutoff _ test hAd
  have hcut := le_of_lt (hηle.trans_lt htest')
  have hleft := cutoff_projection S hu hi huM hηq hη1 hηD
  have hright := cutoff_projection S hv (inter_comm A B ▸ hi) hvM hηq hη1
    (show capacity {x | x ∈ Difference B A ∧ η.value x ≠ 1} = 0 from by
      simpa only [Difference, union_comm] using hηD)
  have hnegE : energy volume (fun x => w.grad x - v.grad x) =
      energy volume (fun x => v.grad x - w.grad x) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ => by simp only [norm_sub_rev]
  have hadd : energy volume (fun x => (u.grad x - w.grad x) + (w.grad x - v.grad x)) ≤
      2 * (energy volume (fun x => u.grad x - w.grad x) +
        energy volume (fun x => w.grad x - v.grad x)) :=
    energy_add_le (u.square_grad.sub w.square_grad) (w.square_grad.sub v.square_grad)
  have hsum : (fun x => (u.grad x - w.grad x) + (w.grad x - v.grad x)) =
      fun x => u.grad x - v.grad x := by
    funext x
    exact sub_add_sub_cancel _ _ _
  rw [hsum, hnegE] at hadd
  have hconst : 0 ≤ max M (M^2) := hM.le.trans (le_max_left _ _)
  have hL := hleft.trans (mul_le_mul_of_nonneg_left hcut hconst)
  have hR := hright.trans (mul_le_mul_of_nonneg_left hcut hconst)
  linarith

private theorem restricted_energy_le {d : ℕ} {B : Set (Space d)} {f : Space d → ℝ}
    (hf : MemLp f 2 volume) :
    energy (volume.restrict B) f ≤ energy volume f :=
  integral_mono_measure Measure.restrict_le_self
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (integrable_square_mem hf)

private theorem volume_le_capacity {d : ℕ} (A : Set (Space d)) :
    volume A ≤ capacity A := by
  unfold capacity
  refine le_iInf fun f => le_iInf fun hf => ?_
  obtain ⟨U, _, hAU, hUf⟩ := hf
  have hsq : ∀ᵐ x ∂(volume.restrict U), (1 : ℝ≥0∞) ≤
      ENNReal.ofReal (‖f.value x‖ ^ 2) := by
    filter_upwards [hUf] with x hx
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith
  calc
    volume A ≤ volume U := measure_mono hAU
    _ = ∫⁻ _x, 1 ∂(volume.restrict U) := by simp
    _ ≤ ∫⁻ x, ENNReal.ofReal (‖f.value x‖ ^ 2) ∂(volume.restrict U) :=
      lintegral_mono_ae hsq
    _ ≤ ∫⁻ x, ENNReal.ofReal (‖f.value x‖ ^ 2) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (energy volume f.value) :=
      (ofReal_integral_eq_lintegral_ofReal (integrable_square_mem f.square_value)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (energy volume f.value + energy volume f.grad) :=
      ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (energy_nonneg _ _))

private theorem energy_tendsto {d : ℕ} (S : SobolevFacts d)
    (c : Space d) (R : ℝ) (hR : 0 < R)
    (A : Set (Space d)) (As : ℕ → Set (Space d)) (hA : A ⊆ Metric.ball c R)
    (u : H1 d) (us : ℕ → H1 d) (hu : Torsion A u) (hus : ∀ n, Torsion (As n) (us n))
    (hcap : Tendsto (fun n => capacity (Difference A (As n))) atTop (𝓝 0)) :
    Tendsto (fun n => energy (volume.restrict (Metric.ball c R))
      (fun x => (us n).value x - u.value x)) atTop (𝓝 0) := by
  let V : ℝ≥0∞ := volume (Metric.ball c R) + 1
  have hV : V < ⊤ := ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top, ENNReal.one_lt_top⟩
  have hAV : volume A ≤ V :=
    (measure_mono hA).trans (le_add_of_nonneg_right bot_le)
  obtain ⟨M, hM, hb⟩ := S.torsion_bound V hV
  obtain ⟨C, hC, hc⟩ := S.poincare V hV
  refine tendsto_order.2 ⟨fun _ h => Filter.Eventually.of_forall fun _ =>
    h.trans_le (energy_nonneg _ _), ?_⟩
  intro ε hε
  let K : ℝ := C * (4 * max M (M^2))
  have hK : 0 < K := mul_pos hC (mul_pos (by norm_num) (hM.trans_le (le_max_left _ _)))
  let δ := ε / (2 * K)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hK)
  have htail := (tendsto_order.1 hcap).2 _ (ENNReal.ofReal_pos.mpr hδ)
  have hsmall := (tendsto_order.1 hcap).2 1 (by norm_num)
  filter_upwards [htail, hsmall] with n hn hn1
  have hUV : volume (A ∪ As n) ≤ V := by
    have hsub : A ∪ As n ⊆ A ∪ Difference A (As n) := by
      intro x hx
      rcases hx with hx | hx
      · exact Or.inl hx
      · by_cases h : x ∈ A
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨hx, h⟩)
    calc
      volume (A ∪ As n) ≤ volume (A ∪ Difference A (As n)) := measure_mono hsub
      _ ≤ volume A + volume (Difference A (As n)) := measure_union_le _ _
      _ ≤ V := add_le_add (measure_mono hA) ((volume_le_capacity _).trans hn1.le)
  have hAsV : volume (As n) ≤ V := (measure_mono subset_union_right).trans hUV
  obtain ⟨w, hw⟩ := S.torsion_exists c R hR (A ∩ As n) (inter_subset_left.trans hA)
  have hg := gradient_stability S hu (hus n) hw (hb A hAV u hu)
    (hb (As n) hAsV (us n) (hus n)) hM hδ hn
  obtain ⟨v, hvq, hvv, hvd⟩ := S.sub (us n) u (hus n).1.1 hu.1.1
  have hv := dirichlet_sub S (dirichlet_mono subset_union_right (hus n).1)
    (dirichlet_mono subset_union_left hu.1) hvq hvv
  have hP := hc (A ∪ As n) hUV v hv
  rw [hvv, energy_congr hvd] at hP
  have hrevg : energy volume (fun x => (us n).grad x - u.grad x) =
      energy volume (fun x => u.grad x - (us n).grad x) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ => by simp only [norm_sub_rev]
  rw [hrevg] at hP
  have hnorm := (restricted_energy_le (B := Metric.ball c R)
    ((us n).square_value.sub u.square_value)).trans hP
  have hfinal : C * (4 * max M (M^2) * δ) < ε := by
    have heq : C * (4 * max M (M^2) * δ) = ε / 2 := by
      rw [← mul_assoc]
      change K * (ε / (2 * K)) = ε / 2
      field_simp
    rw [heq]
    linarith
  exact (hnorm.trans (mul_le_mul_of_nonneg_left hg hC.le)).trans_lt hfinal

private theorem restrictL2_sub_energy {d : ℕ} (B : Set (Space d)) (u v : H1 d) :
    ‖restrictL2 B u - restrictL2 B v‖ ^ 2 =
      energy (volume.restrict B) (fun x => u.value x - v.value x) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  let μ : Measure (Space d) := volume.restrict B
  have hu : MemLp u.value 2 μ := u.square_value.mono_measure Measure.restrict_le_self
  have hv : MemLp v.value 2 μ := v.square_value.mono_measure Measure.restrict_le_self
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (restrictL2 B u) (restrictL2 B v),
    hu.coeFn_toLp, hv.coeFn_toLp] with x hx hux hvx
  change restrictL2 B u x = u.value x at hux
  change restrictL2 B v x = v.value x at hvx
  simp only [real_inner_self_eq_norm_sq, hx, Pi.sub_apply, hux, hvx]

end OMA.S_mo_391993

open OMA.S_mo_391993 MeasureTheory Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_391993.main := by
  intro d _hd S c R hR A As _hAq _hAsq hA u us hu hus hcap
  have he := energy_tendsto S c R hR A As hA u us hu hus hcap
  have hnorm := (Real.continuous_sqrt.tendsto 0).comp he
  apply tendsto_iff_norm_sub_tendsto_zero.2
  change Tendsto (fun n => Real.sqrt (energy (volume.restrict (Metric.ball c R))
    (fun x => (us n).value x - u.value x))) atTop (𝓝 (Real.sqrt 0)) at hnorm
  simpa only [← restrictL2_sub_energy, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hnorm
