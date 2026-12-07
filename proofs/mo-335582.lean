import OMAStatements.S_mo_335582
import Mathlib

namespace OMA.P335582
open MeasureTheory Filter Set Topology OMA.S_mo_335582
open scoped Pointwise ENNReal

private lemma exists_cutoffs {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsOpenPosMeasure] {f : G → ℂ} (hf : Continuous f) (hint : Integrable f μ) :
    ∃ χ : ℕ → G → ℝ, (∀ n, Continuous (χ n)) ∧ (∀ n, HasCompactSupport (χ n)) ∧
      (∀ n x, 0 ≤ χ n x) ∧ (∀ n x, χ n x ≤ 1) ∧ ∀ x, f x ≠ 0 → ∀ᶠ n in atTop, χ n x = 1 := by
  have hG0 : ∃ G0 : Subgroup G, IsOpen (G0 : Set G) ∧ IsSigmaCompact (G0 : Set G) := by
    obtain ⟨V, hV, hV1⟩ := exists_compact_mem_nhds (1 : G)
    set W : Set G := V ∪ V⁻¹ with hWdef
    have hW : IsCompact W := hV.union hV.inv
    have hWinv : W⁻¹ = W := by rw [hWdef, Set.union_inv, inv_inv, Set.union_comm]
    have hpow (n : ℕ) : IsCompact (W ^ n) := by
      induction n with | zero => simpa [← Set.singleton_one] using isCompact_singleton | succ n ih => rw [pow_succ]; exact ih.mul hW
    let G0 : Subgroup G :=
      { carrier := ⋃ n : ℕ, W ^ n
        one_mem' := Set.mem_iUnion.2 ⟨0, by simp⟩
        mul_mem' := fun ha hb => by
          obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ha; obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hb
          exact Set.mem_iUnion.2 ⟨m + n, pow_add W m n ▸ Set.mul_mem_mul hm hn⟩
        inv_mem' := fun ha => by
          obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ha
          exact Set.mem_iUnion.2 ⟨m, by have h := Set.inv_mem_inv.2 hm; rwa [← inv_pow, hWinv] at h⟩ }
    exact ⟨G0, Subgroup.isOpen_of_mem_nhds G0 (g := 1) (mem_of_superset hV1 fun x hx => Set.mem_iUnion.2 ⟨1, by rw [pow_one]; exact .inl hx⟩),
      isSigmaCompact_iUnion_of_isCompact _ hpow⟩
  obtain ⟨G0, hG0, hσ0⟩ := hG0
  have : DiscreteTopology (G ⧸ G0) := QuotientGroup.discreteTopology hG0
  have hsup {A : Set G} (hA : IsOpen A) (hμ : μ A < ∞) : ∃ S, IsSigmaCompact S ∧ A ⊆ S := by
    let B : G ⧸ G0 → Set G := fun q => A ∩ ((↑) : G → G ⧸ G0) ⁻¹' {q}
    have hBo (q) : IsOpen (B q) := hA.inter ((isOpen_discrete _).preimage QuotientGroup.continuous_mk)
    have hcount : Set.Countable {q | 0 < μ (B q)} :=
      Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top μ (fun q => (hBo q).measurableSet)
        (fun p q hpq => Set.disjoint_left.2 fun _ ⟨_, h1⟩ ⟨_, h2⟩ => hpq (h1.symm.trans h2))
        (lt_of_le_of_lt (measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)) hμ).ne
    refine ⟨⋃ q ∈ {q | 0 < μ (B q)}, (fun y => Quotient.out q * y) '' (G0 : Set G),
      isSigmaCompact_biUnion hcount fun _ _ => hσ0.image (continuous_const.mul continuous_id), fun a ha =>
        Set.mem_biUnion ((hBo _).measure_pos μ ⟨a, ha, rfl⟩)
          ⟨(Quotient.out (a : G ⧸ G0))⁻¹ * a, QuotientGroup.eq.1 (QuotientGroup.out_eq' _), by group⟩⟩
  choose S hS hAS using fun n : ℕ => hsup (isOpen_lt continuous_const hf.norm) (hint.measure_norm_gt_lt_top (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
  obtain ⟨K, hK, hKS⟩ := isSigmaCompact_iUnion _ hS
  choose g hg1 _ hgc hg01 using fun n : ℕ =>
    exists_continuous_one_zero_of_isCompact (Finset.isCompact_biUnion (Finset.range (n + 1)) fun k _ => hK k) isClosed_empty (Set.disjoint_empty _)
  refine ⟨fun n => g n, fun n => (g n).continuous, hgc, fun n x => (hg01 n x).1, fun n x => (hg01 n x).2, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hx)
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (hKS.symm ▸ Set.mem_iUnion.2 ⟨n, hAS n hn⟩)
  filter_upwards [eventually_ge_atTop m] with k hk
  exact hg1 k (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hk))) hm)

theorem core {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure H) [ν.IsHaarMeasure] (lam : @Measure (G ⧸ H) (borel (G ⧸ H)))
    (hlam : ∀ phi : G → ℂ, Continuous phi → HasCompactSupport phi → ∫ g, phi g ∂μ = ∫ x, fiberIntegral ν phi x ∂lam)
    (f : G → ℂ) (hf : Continuous f) (hint : Integrable f μ)
    (hfib : ∀ g : G, Integrable (fun h : H => f (g * (h : G))) ν) :
    Integrable (fiberIntegral ν f) lam ∧ ∫ g, f g ∂μ = ∫ x, fiberIntegral ν f x ∂lam := by
  letI : MeasurableSpace (G ⧸ H) := borel (G ⧸ H)
  have fib_cc {ψ : G → ℂ} (hc : Continuous ψ) (hs : HasCompactSupport ψ) (g : G) :
      Integrable (fun h : H => ψ (g * (h : G))) ν := by
    have he : IsClosedEmbedding (fun h : H => g * (h : G)) :=
      (Homeomorph.mulLeft g).isClosedEmbedding.comp hH.isClosedEmbedding_subtypeVal
    exact (hc.comp he.continuous).integrable_of_hasCompactSupport (hs.comp_isClosedEmbedding he)
  have phi_int {ψ : G → ℂ} (hc : Continuous ψ) (hs : HasCompactSupport ψ) : Integrable (fiberIntegral ν ψ) lam := by
    have key {φ : G → ℂ} (h1 : Continuous φ) (h2 : HasCompactSupport φ) (h3 : ∫ g, φ g ∂μ ≠ 0) :
        Integrable (fiberIntegral ν φ) lam := by_contra fun hni => h3 ((hlam φ h1 h2).trans (integral_undef hni))
    by_cases h0 : ∫ g, ψ g ∂μ = 0; swap; · exact key hc hs h0
    set p : G → ℂ := fun g => ((‖ψ g‖ : ℝ) : ℂ)
    have hpc : Continuous p := Complex.continuous_ofReal.comp hc.norm
    have hps : HasCompactSupport p := hs.norm.comp_left Complex.ofReal_zero
    by_cases hp0 : ∫ g, p g ∂μ = 0
    · have h1 : ∫ g, ‖ψ g‖ ∂μ = 0 := by have hp0' : ∫ g, ((‖ψ g‖ : ℝ) : ℂ) ∂μ = 0 := hp0; rw [integral_complex_ofReal] at hp0'; exact_mod_cast hp0'
      have h3 : (fun g => ‖ψ g‖) = 0 := (Continuous.ae_eq_iff_eq μ hc.norm continuous_const).1
        ((integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) (hc.integrable_of_hasCompactSupport hs).norm).1 h1)
      have hz : ψ = 0 := funext fun g => norm_eq_zero.1 (congrFun h3 g)
      rw [show fiberIntegral ν ψ = 0 from funext fun _ => by simp [fiberIntegral, hz]]; exact integrable_zero _ _ _
    · have hi2 : Integrable (fiberIntegral ν (fun g => ψ g + p g)) lam :=
        key (hc.add hpc) (hs.add hps) (by rw [integral_add (hc.integrable_of_hasCompactSupport hs) (hpc.integrable_of_hasCompactSupport hps), h0, zero_add]; exact hp0)
      rw [show fiberIntegral ν ψ = fun x => fiberIntegral ν (fun g => ψ g + p g) x - fiberIntegral ν p x from
        funext fun x => by simp only [fiberIntegral]; rw [integral_add (fib_cc hc hs _) (fib_cc hpc hps _)]; ring]
      exact hi2.sub (key hpc hps hp0)
  have fib_le {ψ : G → ℂ} (hb : ∀ g, ‖ψ g‖ ≤ ‖f g‖) (x : G ⧸ H) :
      ‖fiberIntegral ν ψ x‖ ≤ ‖fiberIntegral ν (fun g => ((‖f g‖ : ℝ) : ℂ)) x‖ := by
    rw [show fiberIntegral ν (fun g => ((‖f g‖ : ℝ) : ℂ)) x = ((∫ h : H, ‖f (Quotient.out x * (h : G))‖ ∂ν : ℝ) : ℂ) from integral_ofReal,
      Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact norm_integral_le_of_norm_le (hfib _).norm (Eventually.of_forall fun _ => hb _)
  obtain ⟨χ, hχc, hχs, hχ0, hχ1, hχe⟩ := exists_cutoffs μ hf hint
  have cut (F0 : G → ℂ) (hF0 : Continuous F0) (hz : ∀ g, f g = 0 → F0 g = 0) :
      (∀ n, Continuous (fun g => (χ n g : ℂ) * F0 g)) ∧
      (∀ n, HasCompactSupport (fun g => (χ n g : ℂ) * F0 g)) ∧
      (∀ n g, ‖(χ n g : ℂ) * F0 g‖ ≤ ‖F0 g‖) ∧
      (∀ g, Tendsto (fun n => (χ n g : ℂ) * F0 g) atTop (𝓝 (F0 g))) :=
    ⟨fun n => (Complex.continuous_ofReal.comp (hχc n)).mul hF0,
     fun n => ((hχs n).comp_left Complex.ofReal_zero).mul_right,
     fun n g => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ0 n g)]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 n g),
     fun g => by
       by_cases hg : f g = 0; · simp [hz g hg]
       refine tendsto_const_nhds.congr' ?_; filter_upwards [hχe g hg] with n hn; simp [hn]⟩
  set F' : G → ℂ := fun g => ((‖f g‖ : ℝ) : ℂ) with hF'
  obtain ⟨hθc, hθs, hθb, hθl⟩ := cut F' (Complex.continuous_ofReal.comp hf.norm) fun g hg => by simp [hF', hg]
  obtain ⟨hψc, hψs, hψb, hψl⟩ := cut f hf fun _ => id
  set θ : ℕ → G → ℂ := fun n g => (χ n g : ℂ) * F' g
  set ψ : ℕ → G → ℂ := fun n g => (χ n g : ℂ) * f g
  have hθint (n) : Integrable (fiberIntegral ν (θ n)) lam := phi_int (hθc n) (hθs n)
  have hψint (n) : Integrable (fiberIntegral ν (ψ n)) lam := phi_int (hψc n) (hψs n)
  have fib_ten {F : G → ℂ} (hF : ∀ g, Integrable (fun h : H => F (g * (h : G))) ν) {φ : ℕ → G → ℂ}
      (hc : ∀ n, Continuous (φ n)) (hs : ∀ n, HasCompactSupport (φ n)) (hb : ∀ n g, ‖φ n g‖ ≤ ‖F g‖)
      (hl : ∀ g, Tendsto (fun n => φ n g) atTop (𝓝 (F g))) (x : G ⧸ H) :
      Tendsto (fun n => fiberIntegral ν (φ n) x) atTop (𝓝 (fiberIntegral ν F x)) :=
    tendsto_integral_of_dominated_convergence (fun h : H => ‖F (Quotient.out x * (h : G))‖)
      (fun n => (fib_cc (hc n) (hs n) _).aestronglyMeasurable) (hF _).norm
      (fun n => Eventually.of_forall fun _ => hb n _) (Eventually.of_forall fun _ => hl _)
  have tend1 := fib_ten (fun g => (hfib g).norm.ofReal) hθc hθs hθb hθl
  have tend2 := fib_ten hfib hψc hψs hψb hψl
  have hDfin : ∫⁻ x, ‖fiberIntegral ν F' x‖ₑ ∂lam ≤ ENNReal.ofReal (∫ g, ‖f g‖ ∂μ) := by
    calc ∫⁻ x, ‖fiberIntegral ν F' x‖ₑ ∂lam
        = ∫⁻ x, liminf (fun n => ‖fiberIntegral ν (θ n) x‖ₑ) atTop ∂lam :=
          lintegral_congr fun x => (((continuous_enorm.tendsto _).comp (tend1 x)).liminf_eq).symm
      _ ≤ liminf (fun n => ∫⁻ x, ‖fiberIntegral ν (θ n) x‖ₑ ∂lam) atTop :=
          lintegral_liminf_le' fun n => (hθint n).aestronglyMeasurable.enorm
      _ ≤ ENNReal.ofReal (∫ g, ‖f g‖ ∂μ) := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
          rw [← ofReal_integral_norm_eq_lintegral_enorm (hθint n)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hre (x) : ‖fiberIntegral ν (θ n) x‖ = (fiberIntegral ν (θ n) x).re := by
            have h1 : fiberIntegral ν (θ n) x = ((∫ h : H, χ n (Quotient.out x * (h : G)) * ‖f (Quotient.out x * (h : G))‖ ∂ν : ℝ) : ℂ) := by
              unfold fiberIntegral; rw [← integral_complex_ofReal]; exact integral_congr_ae (Eventually.of_forall fun _ => by simp [θ, hF'])
            rw [h1, Complex.norm_real, Complex.ofReal_re]
            exact Real.norm_of_nonneg (integral_nonneg fun _ => mul_nonneg (hχ0 _ _) (norm_nonneg _))
          calc ∫ x, ‖fiberIntegral ν (θ n) x‖ ∂lam = ∫ x, (fiberIntegral ν (θ n) x).re ∂lam :=
                integral_congr_ae (Eventually.of_forall hre)
            _ = (∫ x, fiberIntegral ν (θ n) x ∂lam).re := integral_re (hθint n)
            _ = (∫ g, θ n g ∂μ).re := by rw [hlam (θ n) (hθc n) (hθs n)]
            _ ≤ ‖∫ g, θ n g ∂μ‖ := Complex.re_le_norm _
            _ ≤ ∫ g, ‖f g‖ ∂μ := norm_integral_le_of_norm_le hint.norm
                (Eventually.of_forall fun g => (hθb n g).trans (by simp [hF']))
  have hDint : Integrable (fiberIntegral ν F') lam :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hθint n).aestronglyMeasurable) (Eventually.of_forall tend1),
     lt_of_le_of_lt hDfin ENNReal.ofReal_lt_top⟩
  have hΦmeas : AEStronglyMeasurable[borel (G ⧸ H)] (fiberIntegral ν f) lam :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hψint n).aestronglyMeasurable) (Eventually.of_forall tend2)
  refine ⟨hDint.norm.mono' hΦmeas (Eventually.of_forall fun x => fib_le (fun _ => le_rfl) x),
    tendsto_nhds_unique
      (tendsto_integral_of_dominated_convergence (fun g => ‖f g‖)
        (fun n => ((hψc n).integrable_of_hasCompactSupport (hψs n)).aestronglyMeasurable) hint.norm
        (fun n => Eventually.of_forall fun g => hψb n g) (Eventually.of_forall hψl))
      ((tendsto_integral_of_dominated_convergence (fun x => ‖fiberIntegral ν F' x‖)
        (fun n => (hψint n).aestronglyMeasurable) hDint.norm
        (fun n => Eventually.of_forall fun x => fib_le (hψb n) x) (Eventually.of_forall tend2)).congr
        fun n => (hlam (ψ n) (hψc n) (hψs n)).symm)⟩

end OMA.P335582

theorem OMA.solution : type_of% @OMA.S_mo_335582.main :=
  fun _ _ _ _ _ _ _ _ _ hH mu _ nu _ lam hlam f hf hint hfib =>
    OMA.P335582.core hH mu nu lam hlam f hf hint hfib
