import OMAStatements.S_mo_257538

namespace OMA.X_mo_257538
open OMA.S_mo_257538 OMA.S_mo_257538.PowerCurve OMA.S_mo_257538.PowerSeriesEdge
open Set Filter
open scoped ContDiff Topology

lemma lower_semi (f : ℕ → Icc (0 : ℝ) 1 → ℝ) (hc : ∀ k, Continuous (f k))
    (hn : ∀ k x, 0 ≤ f k x) (hs : ∀ x, Summable fun k => f k x) :
    LowerSemicontinuous (fun x => ∑' k, f k x) := by
  intro x y hy
  have ht := (hasSum_iff_tendsto_nat_of_nonneg (fun k => hn k x) _).mp (hs x).hasSum
  obtain ⟨n, hny⟩ := (ht.eventually (lt_mem_nhds hy)).exists
  have hcont : Continuous (fun z => ∑ k ∈ Finset.range n, f k z) :=
    continuous_finsetSum _ fun k _ => hc k
  have hb := hcont.continuousAt.eventually (lt_mem_nhds hny)
  filter_upwards [hb] with z hz
  exact hz.trans_le ((hs z).sum_le_tsum _ fun k _ => hn k z)

lemma eta_zero {t : ℝ} (ht : t ≤ 1 / 4) : eta t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma eta_one {t : ℝ} (ht : 1 / 2 ≤ t) : eta t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma gamma_smooth : ContDiff ℝ ∞ gamma := by
  unfold gamma eta
  fun_prop

lemma gamma_emb : Topology.IsEmbedding gamma := by
  have hinv : Function.LeftInverse (fun p : ℝ × ℝ => 1 - p.1) gamma := by
    intro t
    simp [gamma]
  exact hinv.isEmbedding (by fun_prop) gamma_smooth.continuous

lemma gamma_regular (t : ℝ) : deriv gamma t ≠ 0 := by
  have h₁ : HasDerivAt (fun z : ℝ => 1 - z) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub 1
  have h₂ : DifferentiableAt ℝ (fun z : ℝ => z * eta z) t :=
    (gamma_smooth.snd.differentiable (by simp)).differentiableAt
  have he : deriv gamma t = (-1, deriv (fun z : ℝ => z * eta z) t) :=
    (h₁.prodMk h₂.hasDerivAt).deriv
  rw [he]
  intro h
  have hf := congrArg Prod.fst h
  norm_num at hf

lemma endpoint_zero : gamma 0 = (1, 0) := by simp [gamma]
lemma endpoint_one : gamma 1 = (0, 1) := by simp [gamma, eta_one (by norm_num : (1 : ℝ) / 2 ≤ 1)]

lemma y_bounds {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t * eta t ∧ t * eta t ≤ t := by
  exact ⟨mul_nonneg ht (Real.smoothTransition.nonneg _),
    (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) ht).trans_eq (mul_one _)⟩

lemma coords_inner (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (gamma t).1 ∈ Ico 0 1 ∧ (gamma t).2 ∈ Ico 0 1 := by
  exact ⟨⟨by change 0 ≤ 1 - t; linarith [ht.2], by change 1 - t < 1; linarith [ht.1]⟩,
    ⟨(y_bounds ht.1.le).1, (y_bounds ht.1.le).2.trans_lt ht.2⟩⟩

lemma abs_mem {p : ℝ × ℝ} (hp : |p.2| < 1) : p ∈ absDomain := by
  have hh : ‖|p.2|‖ < 1 := by simpa using hp
  change Summable (fun k => |term p.1 p.2 k|)
  simp only [term, abs_mul, abs_pow, pow_succ, ← mul_assoc]
  have hs := (summable_geometric_of_norm_lt_one hh).mul_left |p.1|
  exact hs.mul_right |p.2|

lemma abs_interior {p : ℝ × ℝ} (hp : |p.2| < 1) : p ∈ interior absDomain := by
  have ho : IsOpen {z : ℝ × ℝ | |z.2| < 1} := isOpen_lt (by fun_prop) continuous_const
  exact (interior_maximal (fun _ hp => abs_mem hp) ho) hp

lemma value_formula (x y : ℝ) (hy : |y| < 1) :
    value x y = x * y / (1 - y) := by
  have hy' : ‖y‖ < 1 := by simpa [Real.norm_eq_abs] using hy
  unfold value term
  simp only [pow_succ', ← mul_assoc]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hy', div_eq_mul_inv]

lemma along_bounds (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    gamma t ∈ absDomain ∧ 0 ≤ along t ∧ along t < 1 := by
  rcases eq_or_lt_of_le ht.2 with he | hlt
  · subst t
    simp [along, endpoint_one, absDomain, value, term]
  · have hy := y_bounds ht.1
    have hylt : t * eta t < 1 := hy.2.trans_lt hlt
    have habs : |t * eta t| < 1 := by simpa [abs_of_nonneg hy.1] using hylt
    refine ⟨abs_mem habs, ?_⟩
    change 0 ≤ value (1 - t) (t * eta t) ∧ value (1 - t) (t * eta t) < 1
    rw [value_formula _ _ habs]
    constructor
    · positivity [sub_nonneg.mpr hlt.le, sub_nonneg.mpr hylt.le, hy.1]
    · have hh : (1 - t) * (t * eta t) / (1 - t * eta t) ≤ t * eta t := by
        apply (div_le_iff₀ (sub_pos.mpr hylt)).2
        rw [mul_comm (t * eta t)]
        exact mul_le_mul_of_nonneg_right (sub_le_sub_left hy.2 1) hy.1
      exact hh.trans_lt hylt

lemma interior_before (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    gamma t ∈ interior absDomain := by
  have hy := y_bounds ht.1
  exact abs_interior (by simpa [gamma, abs_of_nonneg hy.1] using hy.2.trans_lt ht.2)

lemma boundary_last : gamma 1 ∉ interior absDomain := by
  rw [endpoint_one]
  intro h
  have hn : absDomain ∈ 𝓝 ((0, 1) : ℝ × ℝ) := mem_interior_iff_mem_nhds.mp h
  have hc : Continuous (fun x : ℝ => (x, (1 : ℝ))) := by fun_prop
  have hh : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), (x, (1 : ℝ)) ∈ absDomain :=
    hc.continuousAt.preimage_mem_nhds hn
  have hz : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), x = 0 := hh.mono fun x hx => by
    change Summable (fun k => |term x 1 k|) at hx
    simpa [term, summable_const_iff] using hx
  have hm : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), x = 0 := hz.filter_mono nhdsWithin_le_nhds
  have hne : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), x ≠ 0 := eventually_mem_nhdsWithin
  exact ((hm.and hne).exists.elim fun _ hx => hx.2 hx.1)

lemma along_first (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 4)) : along t = 0 := by
  simp [along, gamma, eta_zero ht.2, value, term]

lemma along_second (t : ℝ) (ht : t ∈ Ico (1 / 2 : ℝ) 1) : along t = t := by
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have ht' : |t| < 1 := by simpa [abs_of_nonneg ht0] using ht.2
  simp only [along, gamma, eta_one ht.1, mul_one, value_formula _ _ ht']
  field_simp [sub_ne_zero.mpr ht.2.ne.symm]

lemma along_last : along 1 = 0 := by simp [along, endpoint_one, value, term]

lemma left_limit : Tendsto along (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[<] (1 : ℝ)) (𝓝 1) := nhdsWithin_le_nhds
  apply hid.congr'
  have hA : ∀ᶠ t in 𝓝[<] (1 : ℝ), (1 / 2 : ℝ) < t :=
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hB : ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1 := eventually_mem_nhdsWithin
  exact (hA.and hB).mono fun t ht => (along_second t ⟨ht.1.le, ht.2⟩).symm

lemma not_continuous_last : ¬ ContinuousWithinAt along (Icc (0 : ℝ) 1) 1 := by
  intro hc
  have hA : ∀ᶠ t in 𝓝[<] (1 : ℝ), (0 : ℝ) < t :=
    (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hB : ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1 := eventually_mem_nhdsWithin
  have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 1 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ((hA.and hB).mono fun _ h => ⟨h.1.le, h.2.le⟩))
  have h := tendsto_nhds_unique left_limit (hc.mono_left hle)
  rw [along_last] at h
  exact one_ne_zero h

end OMA.X_mo_257538

theorem OMA.solution : type_of% @OMA.S_mo_257538.main := by
  open OMA.X_mo_257538 in
  exact ⟨lower_semi, gamma_smooth, gamma_emb, gamma_regular, endpoint_zero, endpoint_one,
    coords_inner, along_bounds, interior_before, boundary_last, along_first, along_second,
    along_last, left_limit, not_continuous_last⟩
