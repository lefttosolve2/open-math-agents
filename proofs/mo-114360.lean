import OMAStatements.S_mo_114360

open Set MeasureTheory
namespace OMA.S_mo_114360
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {F : ℝ → H}

lemma integral_est {e : ℝ} (u : H)
    (h : ∀ x ∈ dom, ‖inner ℂ u (F x)‖ ≤ e) :
    (∫ x in dom, ‖inner ℂ u (F x)‖ ^ 2) ≤ (2 * e)^2 := by
  have hconst : IntegrableOn (fun _ : ℝ => e^2) dom :=
    ContinuousOn.integrableOn_compact isCompact_Icc continuousOn_const
  calc
    _ ≤ ∫ _ in dom, e^2 := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hconst
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact pow_le_pow_left₀ (norm_nonneg _) (h x hx) 2
    _ = 2 * e^2 := by simp [Measure.real, Real.volume_Icc, dom]; norm_num
    _ ≤ _ := by nlinarith [sq_nonneg e]

def admissible (F : ℝ → H) (m : ℕ) : Set ℝ := {a : ℝ | 0 ≤ a ∧
  ∃ t : Finset H, t.card ≤ m ∧ ∀ u : H, ‖u‖ ≤ 1 → (∀ v ∈ t, inner ℂ u v = 0) →
    (∫ x in dom, ‖inner ℂ u (F x)‖ ^ 2) ≤ a^2}

lemma singular_mem {m : ℕ} {e : ℝ} (he : 0 ≤ e) (s : Finset H) (hs : s.card ≤ m)
    (h : ∀ u : H, ‖u‖ ≤ 1 → (∀ v ∈ s, inner ℂ u v = 0) →
      ∀ x ∈ dom, ‖inner ℂ u (F x)‖ ≤ e) : 2 * e ∈ admissible F m :=
  ⟨by positivity, s, hs, fun u hu huz => integral_est u (h u hu huz)⟩

lemma singular_point {ι : Type*} [Fintype ι] {m : ℕ} {e : ℝ} (he : 0 ≤ e)
    (b : ι → H) (hm : Fintype.card ι ≤ m)
    (h : ∀ u : H, ‖u‖ ≤ 1 → (∀ i, inner ℂ u (b i) = 0) →
      ∀ x ∈ dom, ‖inner ℂ u (F x)‖ ≤ e) : singular F m ≤ 2 * e := by
  classical
  change sInf (admissible F m) ≤ _
  apply csInf_le ⟨0, fun _ hx => hx.1⟩
  apply singular_mem he (Finset.univ.image b)
  · exact (Finset.card_image_le).trans (by simpa using hm)
  · intro u hu hz
    exact h u hu (fun i => hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

lemma inner_bound {u w : H} (hu : ‖u‖ ≤ 1) : ‖inner ℂ u w‖ ≤ ‖w‖ :=
  (norm_inner_le_norm _ _).trans (by simpa using mul_le_mul_of_nonneg_right hu (norm_nonneg w))

lemma analytic_local (hf : AnalyticOnNhd ℝ F dom) (a : dom) :
    ∃ (r : NNReal) (p : FormalMultilinearSeries ℝ ℝ H) (q C : ℝ),
      0 < r ∧ q ∈ Ioo 0 1 ∧ 0 < C ∧ ∀ x ∈ Metric.ball (a:ℝ) r, ∀ k : ℕ,
        ‖F x - p.partialSum k (x-a)‖ ≤ C*q^k := by
  obtain ⟨p, R, hp⟩ := hf a a.property
  obtain ⟨r, hr0, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  obtain ⟨q,hq,C,hC,h⟩ := hp.uniform_geometric_approx hrR
  refine ⟨r,p,q,C,by exact_mod_cast hr0,hq,hC,?_⟩
  intro x hx k
  have hx' : x - (a:ℝ) ∈ Metric.ball (0:ℝ) r := by simpa [Metric.mem_ball, Real.dist_eq] using hx
  simpa only [add_sub_cancel] using h (x-a) hx' k

lemma series_orth (p : FormalMultilinearSeries ℝ ℝ H) (u : H) (y : ℝ) (k : ℕ)
    (h : ∀ j < k, inner ℂ u (p j (fun _ => 1)) = 0) :
    inner ℂ u (p.partialSum k y) = 0 := by
  unfold FormalMultilinearSeries.partialSum
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hsm := (p j).map_smul_univ (fun _ => y) (fun _ => (1:ℝ))
  simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsm
  rw [hsm]
  change inner ℂ u (((y ^ j : ℝ) : ℂ) • p j (fun _ => 1)) = 0
  rw [inner_smul_right, h j (Finset.mem_range.mp hj), mul_zero]

lemma analytic_est (hf : AnalyticOnNhd ℝ F dom) :
    ∃ d : ℕ, 0 < d ∧ ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧
      ∀ k m : ℕ, d*k ≤ m → singular F m ≤ C*q^k := by
  classical
  choose r p q C hr hq hC happ using analytic_local hf
  have hcov : dom ⊆ ⋃ a : dom, Metric.ball (a:ℝ) (r a : ℝ) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (by exact_mod_cast hr ⟨x,hx⟩)⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun a : dom => Metric.ball (a:ℝ) (r a : ℝ)) (fun _ => Metric.isOpen_ball) hcov
  have cover (x : ℝ) (hx : x ∈ dom) : ∃ a ∈ s, x ∈ Metric.ball (a:ℝ) (r a : ℝ) := by
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨has,hxa⟩ := mem_iUnion.mp ha
    exact ⟨a,has,hxa⟩
  have hne : s.Nonempty := by
    obtain ⟨a,ha,_⟩ := cover 0 (by norm_num [dom])
    exact ⟨a,ha⟩
  let Q := s.sup' hne q
  let M := s.sup' hne C
  have hQ0 : 0 < Q := by
    obtain ⟨a,ha⟩ := hne
    exact (hq a).1.trans_le (Finset.le_sup' q ha)
  have hQ1 : Q < 1 := (Finset.sup'_lt_iff hne).2 (fun a _ => (hq a).2)
  have hM : 0 < M := by
    obtain ⟨a,ha⟩ := hne
    exact (hC a).trans_le (Finset.le_sup' C ha)
  refine ⟨s.card, Finset.card_pos.mpr hne, 2*M,Q,by positivity,hQ0,hQ1,?_⟩
  intro k m hm
  rw [mul_assoc]
  apply singular_point (by positivity : 0 ≤ M * Q^k)
    (fun i : s × Fin k => p i.1 i.2.val (fun _ => 1)) (by simpa using hm)
  intro u hu hz x hx
  obtain ⟨a,ha,hxa⟩ := cover x hx
  have hp : inner ℂ u ((p a).partialSum k (x-a)) = 0 :=
    series_orth (p a) u (x-a) k (fun j hj => hz (⟨a,ha⟩, ⟨j,hj⟩))
  calc
    _ = ‖inner ℂ u (F x - (p a).partialSum k (x-a))‖ := by rw [inner_sub_right, hp, sub_zero]
    _ ≤ ‖F x - (p a).partialSum k (x-a)‖ := inner_bound hu
    _ ≤ C a * (q a)^k := happ a x hxa k
    _ ≤ M * Q^k := mul_le_mul (Finset.le_sup' C ha)
      (pow_le_pow_left₀ (hq a).1.le (Finset.le_sup' q ha) _) (pow_nonneg (hq a).1.le _) hM.le

lemma grid (J : ℕ) (hJ : 0 < J) {x : ℝ} (hx : x ∈ dom) :
    ∃ i : Fin J, ((i:ℕ) : ℝ) * (2/(J:ℝ)) - 1 ≤ x ∧
      x - (((i:ℕ) : ℝ) * (2/(J:ℝ)) - 1) ≤ 2/(J:ℝ) := by
  let δ : ℝ := 2/(J:ℝ)
  have hlast : (J:ℝ)*δ = 2 := by dsimp [δ]; field_simp
  have he : x ≤ (((J-1:ℕ):ℝ)+1)*δ - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ J), Nat.cast_one, sub_add_cancel, hlast]
    linarith [hx.2]
  have e : ∃ j : ℕ, x ≤ ((j:ℝ)+1)*δ - 1 := ⟨J-1, he⟩
  have hmin := Nat.find_min' e he
  let i := Nat.find e
  have hi : i < J := by change i ≤ J-1 at hmin; omega
  refine ⟨⟨i,hi⟩, ?_, ?_⟩
  · change (i:ℝ)*δ - 1 ≤ x
    rcases Nat.eq_zero_or_pos i with hz | hp
    · simpa [hz] using hx.1
    · have hn := Nat.find_min e (show i-1 < Nat.find e by change i-1 < i; omega)
      rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one, sub_add_cancel] at hn
      exact (lt_of_not_ge hn).le
  · have h := Nat.find_spec e
    change x ≤ ((i:ℝ)+1)*δ - 1 at h
    change x - ((i:ℝ)*δ-1) ≤ δ
    linarith

lemma jet_bound {a z B δ : ℝ} (haz : a ≤ z) (hδ : z-a ≤ δ)
    (k : ℕ) (g : ℕ → ℝ → ℂ)
    (hder : ∀ j < k, ∀ x ∈ Icc a z, HasDerivWithinAt (g j) (g (j+1) x) (Icc a z) x)
    (hzero : ∀ j < k, g j a = 0)
    (hb : ∀ x ∈ Icc a z, ‖g k x‖ ≤ B) :
    ∀ x ∈ Icc a z, ‖g 0 x‖ ≤ B*δ^k := by
  induction k generalizing g with
  | zero => simpa using hb
  | succ k ih =>
    have hb' := ih (fun j => g (j+1))
      (fun j _ => hder (j+1) (by omega))
      (fun j _ => hzero (j+1) (by omega)) hb
    intro x hx
    have h := (convex_Icc a z).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hder 0 (by omega)) hb' ⟨le_rfl,haz⟩ hx
    rw [hzero 0 (by omega), sub_zero] at h
    have hnn : 0 ≤ B*δ^k := (norm_nonneg _).trans (hb' a ⟨le_rfl,haz⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] at h
    rw [pow_succ, ← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hnn)

lemma jet_deriv {a z : ℝ} (hs : Icc a z ⊆ dom) {k j : ℕ}
    (hf : ContDiffOn ℝ k F dom) (hj : j < k) (u : H) (x : ℝ) (hx : x ∈ Icc a z) :
    HasDerivWithinAt (fun y => inner ℂ u (iteratedDerivWithin j F dom y))
      (inner ℂ u (iteratedDerivWithin (j+1) F dom x)) (Icc a z) x := by
  let l : H →L[ℝ] ℂ := (innerSL ℂ u).restrictScalars ℝ
  have hf' := hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj)
    (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1)) x (hs hx)
  rw [iteratedDerivWithin_succ]
  exact (l.hasFDerivAt.comp_hasDerivWithinAt x hf'.hasDerivWithinAt).mono hs

lemma grid_est {k r J m : ℕ} {B : ℝ} (hf : ContDiffOn ℝ k F dom) (hkr : k ≤ r)
    (hJ : 0 < J) (hm : J*r ≤ m) (hB : 0 ≤ B)
    (hb : ∀ a ∈ dom, ∀ u : H, ‖u‖ ≤ 1 →
      (∀ j : Fin r, inner ℂ u (iteratedDerivWithin j.val F dom a) = 0) →
      ∀ y ∈ dom, ‖y-a‖ ≤ 2/(J:ℝ) → ‖inner ℂ u (iteratedDerivWithin k F dom y)‖ ≤ B) :
    singular F m ≤ 2 * (B * (2/(J:ℝ))^k) := by
  let δ : ℝ := 2/(J:ℝ)
  let a (i : Fin J) : ℝ := (i.val:ℝ)*δ - 1
  have hn : 0 ≤ δ := by dsimp [δ]; positivity
  apply singular_point (by positivity : 0 ≤ B * δ^k)
    (fun ij : Fin J × Fin r => iteratedDerivWithin ij.2.val F dom (a ij.1)) (by simpa using hm)
  intro u hu hz x hx
  obtain ⟨i,hi,hδ⟩ := grid J hJ hx
  change a i ≤ x at hi
  change x-a i ≤ δ at hδ
  have hai : a i ∈ dom := ⟨by dsimp [a]; nlinarith [mul_nonneg (Nat.cast_nonneg i.val : 0 ≤ (i.val:ℝ)) hn], hi.trans hx.2⟩
  have hs : Icc (a i) x ⊆ dom := Icc_subset_Icc hai.1 hx.2
  have b := jet_bound hi hδ k (fun j y => inner ℂ u (iteratedDerivWithin j F dom y))
    (fun j hj y hy => jet_deriv hs hf hj u y hy) (fun j hj => hz (i,⟨j,hj.trans_le hkr⟩))
    (fun y hy => hb (a i) hai u hu (fun j => hz (i,j)) y (hs hy) (by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy.1)]
      linarith [hy.2])) x ⟨hi,le_rfl⟩
  simpa using b

lemma smooth_est (k : ℕ) (hf : ContDiffOn ℝ k F dom) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J m : ℕ, 0 < J → J*k ≤ m → singular F m ≤ C*(2/(J:ℝ))^k := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn_iteratedDerivWithin (m := k) le_rfl (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1)))
  have hn : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by norm_num [dom]))
  refine ⟨2*B, by positivity, ?_⟩
  intro J m hJ hm
  rw [mul_assoc]
  exact grid_est hf le_rfl hJ hm hn (fun _ _ _ hu _ y hy _ => (inner_bound hu).trans (hB y hy))

lemma lip_est (k : ℕ) (hf : ContDiffOn ℝ k F dom) (L : NNReal)
    (hL : LipschitzOnWith L (iteratedDerivWithin k F dom) dom) (J m : ℕ) (hJ : 0 < J)
    (hm : J*(k+1) ≤ m) : singular F m ≤ 2*(L:ℝ)*(2/(J:ℝ))^(k+1) := by
  rw [pow_succ, mul_assoc (2:ℝ), ← mul_assoc (L:ℝ), mul_right_comm (L:ℝ)]
  apply grid_est hf (Nat.le_succ k) hJ hm (by positivity)
  intro a ha u hu hz y hy hya
  have hz' := hz ⟨k,Nat.lt_succ_self k⟩
  have h := hL.dist_le_mul y hy a ha
  rw [dist_eq_norm, dist_eq_norm] at h
  calc
    _ = ‖inner ℂ u (iteratedDerivWithin k F dom y - iteratedDerivWithin k F dom a)‖ := by
      rw [inner_sub_right, hz', sub_zero]
    _ ≤ _ := (inner_bound hu).trans (h.trans (mul_le_mul_of_nonneg_left hya L.coe_nonneg))

lemma coeff_energy {U : ℕ → H} (hU : Orthonormal ℂ U) {d : ℕ} (c : Fin d → ℂ) :
    ‖∑ i, c i • U i.val‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  have h := (hU.comp Fin.val Fin.val_injective).inner_sum (s := Finset.univ) (l₁ := c) (l₂ := c)
  have h' := congrArg Complex.re h
  simp [inner_self_eq_norm_sq_to_K, pow_two] at h'
  rw [pow_two]
  refine h'.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_apply]

lemma orth_coeff {U : ℕ → H} {m : ℕ} (s : Finset H) (hs : s.card ≤ m) :
    ∃ c : Fin (m+1) → ℂ, c ≠ 0 ∧ ∀ v ∈ s, inner ℂ v (∑ i, c i • U i.val) = 0 := by
  classical
  let A : (Fin (m+1) → ℂ) →ₗ[ℂ] (s → ℂ) := LinearMap.pi fun v =>
    (innerSL ℂ (v:H)).toLinearMap.comp (∑ i : Fin (m+1), (LinearMap.proj i).smulRight (U i.val))
  have hnot : ¬ Function.Injective A := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp at h
    omega
  obtain ⟨c,hc,hAc⟩ : ∃ c, c ≠ 0 ∧ A c = 0 := by
    by_contra! h
    apply hnot ((LinearMap.ker_eq_bot).mp _)
    rw [Submodule.eq_bot_iff]
    intro c hc
    exact not_not.mp (fun hn => h c hn (LinearMap.mem_ker.mp hc))
  refine ⟨c,hc,?_⟩
  intro v hv
  have h := congrFun hAc ⟨v,hv⟩
  simpa [A, LinearMap.sum_apply, inner_sum, inner_smul_right] using h

lemma unit_coeff {U : ℕ → H} (hU : Orthonormal ℂ U) {m : ℕ} (s : Finset H) (hs : s.card ≤ m) :
    ∃ c : Fin (m+1) → ℂ, ‖∑ i, c i • U i.val‖ = 1 ∧
      ∀ v ∈ s, inner ℂ (∑ i, c i • U i.val) v = 0 := by
  classical
  obtain ⟨c,hc,hz⟩ := orth_coeff (U := U) s hs
  let w := ∑ i, c i • U i.val
  have hw : w ≠ 0 := by
    intro h0
    have h := coeff_energy hU c
    change ‖w‖^2 = _ at h
    simp [h0] at h
    apply hc
    ext i
    have hi := Finset.single_le_sum (f := fun j => ‖c j‖^2)
      (fun j _ => sq_nonneg ‖c j‖) (Finset.mem_univ i)
    rw [← h] at hi
    have hz' : ‖c i‖ = 0 := by nlinarith [norm_nonneg (c i)]
    simpa using hz'
  let t : ℂ := ((‖w‖⁻¹ : ℝ) : ℂ)
  refine ⟨fun i => t * c i, ?_⟩
  have he : (∑ i, (t * c i) • U i.val) = t • w := by simp [w, Finset.smul_sum, mul_smul]
  simp only [he]
  constructor
  · rw [norm_smul, show ‖t‖ = ‖w‖⁻¹ by simp [t]]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)
  · intro v hv
    have hzero : inner ℂ v (t • w) = 0 := by rw [inner_smul_right, hz v hv, mul_zero]
    simpa [or_comm] using congrArg (star : ℂ → ℂ) hzero

lemma lower_est (U : ℕ → H) (σ : ℕ → ℝ) (hf : ContinuousOn F dom) (hU : Orthonormal ℂ U)
    (hσ : Antitone σ) (hσ0 : ∀ j, 0 ≤ σ j)
    (hE : ∀ (d : ℕ) (c : Fin d → ℂ),
      (∫ x in dom, ‖inner ℂ (∑ i, c i • U i.val) (F x)‖^2) =
        ∑ i, (σ i.val)^2 * ‖c i‖^2) (m : ℕ) : σ m ≤ singular F m := by
  classical
  change σ m ≤ sInf (admissible F m)
  apply le_csInf
  · obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have hn : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by norm_num [dom]))
    exact ⟨2*B, singular_mem hn ∅ (by simp) (fun _ hu _ x hx => (inner_bound hu).trans (hB x hx))⟩
  · rintro e ⟨he, s, hs, he'⟩
    obtain ⟨c,hc,hz⟩ := unit_coeff hU s hs
    have h := he' _ hc.le hz
    rw [hE] at h
    have hc' := coeff_energy hU c
    rw [hc, one_pow] at hc'
    have hsquare : (σ m)^2 ≤ e^2 := by
      calc
        _ = (σ m)^2 * ∑ i, ‖c i‖^2 := by rw [← hc', mul_one]
        _ ≤ ∑ i, (σ i.val)^2 * ‖c i‖^2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (hσ0 m) (hσ (by omega : i.val ≤ m)) 2) (sq_nonneg _)
        _ ≤ _ := h
    nlinarith [hσ0 m]
end OMA.S_mo_114360

open OMA.S_mo_114360

theorem OMA.solution : type_of% @OMA.S_mo_114360.main := by
  intro H _ _ _ F
  exact ⟨analytic_est, smooth_est, lip_est, lower_est⟩
