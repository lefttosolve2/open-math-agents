import OMAStatements.S_mo_362189

open OMA.S_mo_362189 UnitAddTorus Filter Topology

theorem coeff_dense : DenseRange coefficient := by
  have h : DenseRange (fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ))) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
  exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp h Complex.equivRealProdCLM.symm.continuous

section
open OMA.S_mo_362189 Filter Topology UnitAddTorus
theorem oma_band {d : ℕ} (S : ℕ → Finset (Fin d → ℚ)) (w : ∀ n, S n → (Fin d → ℤ) →₀ ℚ × ℚ) : ∃ b : ℕ → ℕ, Monotone b ∧ ∀ n (y : S n) j, j ∈ (w n y).support → ∀ i, (j i).natAbs ≤ b n := by
  classical
  let J (j : Fin d → ℤ) := Finset.univ.sup fun i => (j i).natAbs
  let Y (n) (y : S n) := (w n y).support.sup J
  let B (n) := Finset.univ.sup (Y n)
  refine ⟨fun n => (Finset.range (n+1)).sup B, fun a b hab => Finset.sup_mono (Finset.range_mono (by omega)), ?_⟩
  intro n y j hj i
  exact (Finset.le_sup (f := fun k => (j k).natAbs) (Finset.mem_univ i)).trans ((Finset.le_sup (f := J) hj).trans ((Finset.le_sup (f := Y n) (Finset.mem_univ y)).trans (Finset.le_sup (f := B) (Finset.mem_range.mpr (by omega)))))
end

section
open OMA.S_mo_362189 Filter Topology UnitAddTorus
theorem main_of_core_bridge {d : ℕ} (S : ℕ → Finset (Fin d → ℚ)) (w : ∀ n, S n → (Fin d → ℤ) →₀ ℚ × ℚ) (h : ∀ f : C(UnitAddTorus (Fin d), ℂ), Tendsto (fun n => ∑ y : S n, f (samplePoint y) • trig (w n y)) atTop (𝓝 f)) : ∃ b : ℕ → ℕ, Monotone b ∧ (∀ n (y : S n) j, j ∈ (w n y).support → ∀ i, (j i).natAbs ≤ b n) ∧ ∀ f : C(UnitAddTorus (Fin d), ℂ), Tendsto (fun n => ∑ y : S n, f (samplePoint y) • trig (w n y)) atTop (𝓝 f) := by
  obtain ⟨b,hb,hb'⟩ := oma_band S w
  exact ⟨b,hb,hb',h⟩
end

open OMA.S_mo_362189 UnitAddTorus Filter Topology

lemma trig_fin_sum {d : ℕ} (s : Finset (Fin d → ℤ)) (q : (Fin d → ℤ) → ℚ × ℚ) :
 (∑ j ∈ s, coefficient (q j) • mFourier j) ∈ Set.range (@trig d) := by
 classical
 let a := Finsupp.onFinset s (fun j => if j ∈ s then q j else 0) (by grind)
 refine ⟨a, ?_⟩
 unfold trig
 have ha (j) : a j = (if j ∈ s then q j else 0) := rfl
 rw [Finsupp.sum_of_support_subset a (s := s) (by intro j h; by_contra hn; simpa [Finsupp.mem_support_iff, ha, hn] using h) (fun j c => coefficient c • mFourier j) (by
   intro i hi
   have hz : coefficient 0 = 0 := by simp [coefficient, Complex.equivRealProdCLM_symm_apply]
   rw [hz]
   ext x
   change (0 : ℂ) * _ = 0
   exact zero_mul _)]
 exact Finset.sum_congr rfl fun j hj => by simp [ha, hj]

lemma fourier_span_in_closure {d : ℕ} : (Submodule.span ℂ (Set.range (@mFourier (Fin d) _)) : Set _) ⊆ closure (Set.range (@trig d)) := by
 intro x hx
 obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
 let F := fun b : (Fin d → ℤ) → ℂ => ∑ j ∈ c.support, b j • mFourier j
 have hc : Continuous F := by dsimp [F]; fun_prop
 have hd : DenseRange (fun q : (Fin d → ℤ) → ℚ × ℚ => fun j => coefficient (q j)) := DenseRange.piMap (fun _ => coeff_dense)
 apply closure_mono _ (hc.range_subset_closure_image_dense hd ⟨(c : _ → ℂ), rfl⟩)
 rintro _ ⟨_, ⟨q,rfl⟩,rfl⟩
 exact trig_fin_sum _ q

lemma dense_trig {d : ℕ} : DenseRange (@trig d) := by
 intro f
 have h : f ∈ (Submodule.span ℂ (Set.range (@mFourier (Fin d) _))).topologicalClosure := by rw [span_mFourier_closure_eq_top]; trivial
 exact (closure_minimal fourier_span_in_closure isClosed_closure) h

section
open OMA.S_mo_362189 Filter Topology UnitAddTorus
theorem oma_sample_dense (d : ℕ) : DenseRange (@samplePoint d) := by
  have h := ((QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ))).denseRange.comp (Rat.denseRange_cast (𝕜 := ℝ)) (AddCircle.continuous_mk' (1:ℝ)))
  exact DenseRange.piMap (Y := fun _ : Fin d => AddCircle (1:ℝ)) (fun _ => h)
end

section
open OMA.S_mo_362189 Filter Topology UnitAddTorus
theorem oma_part (d : ℕ) {r : ℝ} (hr : 0 < r) : ∃ S : Finset (Fin d → ℚ), ∃ p : PartitionOfUnity S (UnitAddTorus (Fin d)) Set.univ, p.IsSubordinate (fun y => Metric.ball (samplePoint y.val) r) := by
  let U := fun y : Fin d → ℚ => Metric.ball (samplePoint y) r
  have hU : Set.univ ⊆ ⋃ y, U y := by
    intro x hx
    obtain ⟨y,hy⟩ := Metric.denseRange_iff.mp (oma_sample_dense d) x r hr
    exact Set.mem_iUnion.mpr ⟨y,by simpa [U, Metric.mem_ball, dist_comm] using hy⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hU
  refine ⟨S,PartitionOfUnity.exists_isSubordinate isClosed_univ _ (fun _ => Metric.isOpen_ball) ?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hS hx)
  obtain ⟨hy,hx⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hx⟩
end

section
open OMA.S_mo_362189 Filter Topology UnitAddTorus
noncomputable def oma_cweight {X : Type*} [TopologicalSpace X] (g : C(X,ℝ)) : C(X,ℂ) := ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
end

section
open OMA.S_mo_362189 Filter Topology UnitAddTorus
theorem oma_part_error {d} {S : Finset (Fin d → ℚ)} (p : PartitionOfUnity S (UnitAddTorus (Fin d)) Set.univ) {r e : ℝ} (he : 0 ≤ e) (hp : p.IsSubordinate (fun y => Metric.ball (samplePoint y.val) r)) (f : C(UnitAddTorus (Fin d), ℂ)) (hf : ∀ x y, dist x y < r → dist (f x) (f y) < e) : dist (∑ y : S, f (samplePoint y) • oma_cweight (p y)) f ≤ e := by
  classical
  rw [dist_eq_norm]
  apply (ContinuousMap.norm_le _ he).mpr
  intro x
  have hs : ∑ y, p y x = 1 := by simpa only [finsum_eq_sum_of_fintype] using p.sum_eq_one (Set.mem_univ x)
  have hs' : ∑ y, (p y x : ℂ) = 1 := by exact_mod_cast hs
  simp only [ContinuousMap.sub_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  change ‖(∑ y : S, f (samplePoint y) * (p y x : ℂ)) - f x‖ ≤ e
  have hrewrite : (∑ y : S, f (samplePoint y) * (p y x : ℂ)) - f x = ∑ y : S, (f (samplePoint y) - f x) * (p y x : ℂ) := by simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hs', mul_one]
  rw [hrewrite]
  calc
    _ ≤ ∑ y : S, ‖(f (samplePoint y) - f x) * (p y x : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ y : S, e * p y x := by
      apply Finset.sum_le_sum
      intro y _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nonneg y x)]
      by_cases h : p y x = 0
      · simp [h]
      apply mul_le_mul_of_nonneg_right _ (p.nonneg y x)
      rw [← dist_eq_norm]
      apply le_of_lt (hf _ _ _)
      rw [dist_comm]
      exact hp y (subset_tsupport _ h)
    _ = e := by rw [← Finset.mul_sum, hs, mul_one]
end

section
open OMA.S_mo_362189 Filter Topology UnitAddTorus
theorem oma_cont_core (d : ℕ) : ∃ (S : ℕ → Finset (Fin d → ℚ)) (g : ∀ n, S n → C(UnitAddTorus (Fin d),ℂ)), ∀ f : C(UnitAddTorus (Fin d),ℂ), Tendsto (fun n => ∑ y : S n, f (samplePoint y) • g n y) atTop (𝓝 f) := by
  classical
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hr (n) : 0 < r n := by dsimp [r]; positivity
  choose S p hp using fun n => oma_part d (hr n)
  refine ⟨S,fun n y => oma_cweight (p n y), ?_⟩
  intro f
  apply Metric.tendsto_atTop.mpr
  intro e he
  obtain ⟨δ,hδ,hf⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous) (e/2) (half_pos he)
  have hh : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hh.eventually_lt_const hδ)
  exact ⟨N,fun n hn => (oma_part_error (p n) (half_pos he).le (hp n) f (fun _ _ h => hf (h.trans (hN n hn)))).trans_lt (half_lt_self he)⟩
end

open OMA.S_mo_362189 UnitAddTorus Filter Topology

lemma oma_perturb_one {d : ℕ} (S : Finset (Fin d → ℚ)) (p : S → C(UnitAddTorus (Fin d), ℂ)) {e : ℝ} (he : 0 < e) :
 ∃ w : S → (Fin d → ℤ) →₀ ℚ × ℚ, ∀ f : C(UnitAddTorus (Fin d), ℂ), ‖(∑ y : S, f (samplePoint y) • trig (w y)) - ∑ y : S, f (samplePoint y) • p y‖ ≤ ‖f‖ * e := by
 classical
 let N : ℝ := Fintype.card S
 have hN : 0 ≤ N := Nat.cast_nonneg _
 have hp (y : S) := Metric.mem_closure_iff.mp (dense_trig (p y)) (e / (N+1)) (div_pos he (by positivity))
 choose z hz hd using hp
 choose w hw using hz
 refine ⟨w, fun f => ?_⟩
 rw [← Finset.sum_sub_distrib]
 calc
  _ ≤ ∑ y : S, ‖f (samplePoint y)‖ * ‖trig (w y) - p y‖ := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro y _
    apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
    intro x
    change ‖f (samplePoint y) * trig (w y) x - f (samplePoint y) * p y x‖ ≤ _
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left ((trig (w y) - p y).norm_coe_le_norm x) (norm_nonneg _)
  _ ≤ ∑ _y : S, ‖f‖ * (e / (N+1)) := Finset.sum_le_sum fun y _ => mul_le_mul (f.norm_coe_le_norm _) (by rw [hw, ← dist_eq_norm, dist_comm]; exact (hd y).le) (norm_nonneg _) (norm_nonneg _)
  _ ≤ _ := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; change N * (‖f‖ * (e / (N+1))) ≤ _
    field_simp [show N+1 ≠ 0 by positivity]; nlinarith [mul_nonneg (norm_nonneg f) he.le]

open OMA.S_mo_362189 UnitAddTorus Filter Topology

lemma core_bridge (d : ℕ) : ∃ (S : ℕ → Finset (Fin d → ℚ)) (w : ∀ n, S n → (Fin d → ℤ) →₀ ℚ × ℚ), ∀ f : C(UnitAddTorus (Fin d), ℂ), Tendsto (fun n => ∑ y : S n, f (samplePoint y) • trig (w n y)) atTop (𝓝 f) := by
 obtain ⟨S,g,hg⟩ := oma_cont_core d
 choose w hw using fun n => oma_perturb_one (S n) (g n) (e := 1 / ((n:ℝ)+1)) (by positivity)
 refine ⟨S,w, fun f => ?_⟩
 have h := (tendsto_const_nhds (x := ‖f‖)).mul tendsto_one_div_add_atTop_nhds_zero_nat
 rw [mul_zero] at h
 have h0 := squeeze_zero (fun n => norm_nonneg _) (fun n => hw n f) h
 have h1 := (tendsto_zero_iff_norm_tendsto_zero.mpr h0).add (hg f)
 simpa using h1

section
open OMA.S_mo_362189 Filter Topology UnitAddTorus
end

theorem OMA.solution : type_of% @OMA.S_mo_362189.main := by
 intro d
 obtain ⟨S,w,h⟩ := core_bridge d
 exact ⟨S,w,main_of_core_bridge S w h⟩
