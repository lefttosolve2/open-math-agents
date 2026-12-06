import OMAStatements.S_mo_466328

namespace OMAProof

open intervalIntegral

theorem cocycle_trivial (θ : ℝ → ℝ → ℝ) (hθ : Continuous (Function.uncurry θ)) (c : ℝ) (hc : 0 < c)
    (hco : ∀ r s u : ℝ, |r| ≤ c → |s| ≤ c → |u| ≤ c →
      θ r s + θ (r + s) u = θ s u + θ r (s + u)) :
    ∃ β : ℝ → ℝ, Continuous β ∧ ∀ r s : ℝ, |r| ≤ c → |s| ≤ c → θ r s = β (r + s) - β r - β s := by
  have hcont1 : ∀ x, Continuous (θ x) := fun x => hθ.comp (Continuous.prodMk_right x)
  have hcont2 : ∀ y, Continuous (fun x => θ x y) := fun y => hθ.comp (Continuous.prodMk_left y)
  set K : ℝ → ℝ := fun x => ∫ w in (0:ℝ)..x, θ w c
  set B : ℝ → ℝ := fun x => ∫ u in (0:ℝ)..c, θ x u
  refine ⟨fun x => (K x - B x) / c, ?_, ?_⟩
  · have hK : Continuous K := continuous_iff_continuousAt.2 fun b =>
      ((hcont2 c).integral_hasStrictDerivAt 0 b).hasDerivAt.continuousAt
    have hB : Continuous B :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hθ 0 c
    exact ((hK.sub hB).div_const c)
  · intro r s hr hs
    have ii : ∀ (f : ℝ → ℝ), Continuous f → ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b :=
      fun f hf a b => hf.intervalIntegrable a b
    have h1 : ∫ u in (0:ℝ)..c, (θ r s + θ (r + s) u) = ∫ u in (0:ℝ)..c, (θ s u + θ r (s + u)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hc.le] at hu
      exact hco r s u hr hs (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2])
    rw [intervalIntegral.integral_add (ii _ continuous_const _ _) (ii _ (hcont1 _) _ _),
      intervalIntegral.integral_add (ii _ (hcont1 _) _ _)
        (ii (fun u => θ r (s + u)) ((hcont1 r).comp (continuous_const_add s)) _ _)] at h1
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    have h2 : ∫ u in (0:ℝ)..c, θ r (s + u) = ∫ v in s..s + c, θ r v := by
      rw [intervalIntegral.integral_comp_add_left (θ r) s]; simp
    have h3 : ∫ v in s..s + c, θ r v = (∫ v in s..0, θ r v) + (∫ v in (0:ℝ)..c, θ r v)
        + ∫ v in c..s + c, θ r v := by
      rw [intervalIntegral.integral_add_adjacent_intervals (ii _ (hcont1 _) _ _) (ii _ (hcont1 _) _ _),
        intervalIntegral.integral_add_adjacent_intervals (ii _ (hcont1 _) _ _) (ii _ (hcont1 _) _ _)]
    have h4 : ∫ v in c..s + c, θ r v = ∫ v in (0:ℝ)..s, θ r (v + c) := by
      rw [intervalIntegral.integral_comp_add_right (θ r) c]; simp [add_comm]
    have h5 : ∫ v in (0:ℝ)..s, θ r (v + c) = ∫ v in (0:ℝ)..s, (θ r v + (θ (r + v) c - θ v c)) := by
      apply intervalIntegral.integral_congr
      intro v hv
      have hv' : |v| ≤ c := by
        rcases le_total 0 s with h | h
        · rw [Set.uIcc_of_le h] at hv
          rw [abs_le] at hs ⊢; constructor <;> linarith [hv.1, hv.2]
        · rw [Set.uIcc_of_ge h] at hv
          rw [abs_le] at hs ⊢; constructor <;> linarith [hv.1, hv.2]
      have := hco r v c hr hv' (by rw [abs_of_pos hc])
      simp only
      linarith
    have h6 : ∫ v in (0:ℝ)..s, (θ r v + (θ (r + v) c - θ v c))
        = (∫ v in (0:ℝ)..s, θ r v) + ((∫ v in (0:ℝ)..s, θ (r + v) c) - K s) := by
      rw [intervalIntegral.integral_add (ii _ (hcont1 _) _ _)
        (ii (fun v => θ (r + v) c - θ v c) (((hcont2 c).comp (continuous_const_add r)).sub (hcont2 c)) _ _),
        intervalIntegral.integral_sub (ii (fun v => θ (r + v) c) ((hcont2 c).comp (continuous_const_add r)) _ _)
          (ii _ (hcont2 c) _ _)]
    have h7 : ∫ v in (0:ℝ)..s, θ (r + v) c = K (r + s) - K r := by
      rw [intervalIntegral.integral_comp_add_left (fun w => θ w c) r]
      simp only [add_zero, K]
      rw [intervalIntegral.integral_interval_sub_left (ii _ (hcont2 c) _ _) (ii _ (hcont2 c) _ _)]
    have h8 : ∫ v in s..0, θ r v = - ∫ v in (0:ℝ)..s, θ r v := intervalIntegral.integral_symm _ _
    simp only [B] at h1 ⊢
    field_simp
    linarith [h1, h2, h3, h4, h5, h6, h7, h8]


section Ops
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem cont_apply {α : Type*} [TopologicalSpace α] (X : α → H →L[ℂ] H)
    (hX : ∀ v, Continuous fun a => X a v) (hb : ∀ a v, ‖X a v‖ ≤ ‖v‖)
    (g : α → H) (hg : Continuous g) : Continuous fun a => X a (g a) := by
  rw [continuous_iff_continuousAt]
  intro a0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Filter.Tendsto (fun a => ‖g a - g a0‖ + ‖X a (g a0) - X a0 (g a0)‖) (nhds a0) (nhds 0) := by
    have hc1 : Continuous (fun a => ‖g a - g a0‖ + ‖X a (g a0) - X a0 (g a0)‖) :=
      (hg.sub continuous_const).norm.add (((hX (g a0)).sub continuous_const).norm)
    simpa using hc1.tendsto a0
  refine squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_) h1
  calc ‖X a (g a) - X a0 (g a0)‖ = ‖X a (g a - g a0) + (X a (g a0) - X a0 (g a0))‖ := by
        rw [map_sub]; congr 1; abel
    _ ≤ ‖X a (g a - g a0)‖ + ‖X a (g a0) - X a0 (g a0)‖ := norm_add_le _ _
    _ ≤ _ := by gcongr; exact hb _ _

theorem cont_pow {α : Type*} [TopologicalSpace α] (X : α → H →L[ℂ] H)
    (hX : ∀ v, Continuous fun a => X a v) (hb : ∀ a v, ‖X a v‖ ≤ ‖v‖) :
    ∀ k : ℕ, (∀ v, Continuous fun a => (X a ^ k) v) ∧ ∀ a v, ‖(X a ^ k) v‖ ≤ ‖v‖ := by
  intro k
  induction k with
  | zero => exact ⟨fun v => by simpa using continuous_const, fun a v => by simp⟩
  | succ k ih =>
    refine ⟨fun v => ?_, fun a v => ?_⟩
    · simp only [pow_succ, ContinuousLinearMap.mul_apply]
      exact cont_apply _ ih.1 ih.2 _ (hX v)
    · simp only [pow_succ, ContinuousLinearMap.mul_apply]
      exact (ih.2 a _).trans (hb a v)

theorem extend (σ : ℝ → (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (hσ : ∀ (s t : ℝ) (A : H →L[ℂ] H), σ (s + t) A = σ s (σ t A))
    (U : ℝ → H →L[ℂ] H) (c : ℝ) (hc : 0 < c)
    (hU : ∀ t, |t| ≤ c → U t ∈ unitary (H →L[ℂ] H))
    (hmul : ∀ r s, |r| ≤ c → |s| ≤ c → U (r + s) = U r * U s)
    (himpl : ∀ t, |t| ≤ c → ∀ A, σ t A = U t * A * star (U t))
    (hcont : ∀ v, Continuous fun t => U (max (-c) (min c t)) v) :
    ∃ V : ℝ → H →L[ℂ] H,
        (∀ t : ℝ, V t ∈ unitary (H →L[ℂ] H)) ∧
        (∀ s t : ℝ, V (s + t) = V s * V t) ∧
        (∀ ξ : H, Continuous fun t : ℝ => V t ξ) ∧
        ∀ (t : ℝ) (A : H →L[ℂ] H), σ t A = V t * A * star (V t) := by
  have hU0 : U 0 = 1 := by
    have h := hmul 0 0 (by simp [hc.le]) (by simp [hc.le])
    rw [add_zero] at h
    have hu := hU 0 (by simp [hc.le])
    have : star (U 0) * U 0 = star (U 0) * (U 0 * U 0) := by rw [← h]
    rw [← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul] at this
    exact this.symm
  -- powers
  have hpow : ∀ n : ℕ, ∀ x : ℝ, |(n:ℝ) * x| ≤ c → U x ^ n = U (n * x) := by
    intro n
    induction n with
    | zero => intro x _; simp [hU0]
    | succ n ih =>
      intro x hx
      have hx1 : |x| ≤ c := by
        refine le_trans ?_ hx
        rw [abs_mul, Nat.abs_cast]
        have : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by norm_cast; omega
        nlinarith [abs_nonneg x]
      have hxn : |(n:ℝ) * x| ≤ c := by
        refine le_trans ?_ hx
        rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
        have : ((n:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) := by norm_cast; omega
        nlinarith [abs_nonneg x]
      rw [pow_succ, ih x hxn, ← hmul _ _ hxn hx1]
      congr 1; push_cast; ring
  have hindep : ∀ (t : ℝ) (n m : ℕ), 0 < n → 0 < m → |t / n| ≤ c → |t / m| ≤ c →
      U (t / n) ^ n = U (t / m) ^ m := by
    intro t n m hn hm htn htm
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have e1 : U (t / n) = U (t / (n * m)) ^ m := by
      rw [hpow m _ (by rwa [show (m:ℝ) * (t / (n * m)) = t / n by field_simp])]
      congr 1; field_simp
    have e2 : U (t / m) = U (t / (n * m)) ^ n := by
      rw [hpow n _ (by rwa [show (n:ℝ) * (t / (n * m)) = t / m by field_simp])]
      congr 1; field_simp
    rw [e1, e2, ← pow_mul, ← pow_mul, mul_comm m n]
  let N : ℝ → ℕ := fun t => ⌈|t| / c⌉₊ + 1
  have hN : ∀ t, |t / (N t)| ≤ c := by
    intro t
    have hpos : (0:ℝ) < (N t : ℝ) := by positivity
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hpos]
    have h1 : |t| / c ≤ ⌈|t| / c⌉₊ := Nat.le_ceil _
    have h2 : |t| ≤ c * ⌈|t| / c⌉₊ := by rwa [div_le_iff₀ hc, mul_comm] at h1
    simp only [N]; push_cast; nlinarith
  let V : ℝ → H →L[ℂ] H := fun t => U (t / N t) ^ N t
  have hV : ∀ (t : ℝ) (n : ℕ), 0 < n → |t / n| ≤ c → V t = U (t / n) ^ n := by
    intro t n hn htn
    exact hindep t _ _ (by positivity) hn (hN t) htn
  -- large n
  have hbig : ∀ R : ℝ, ∃ n : ℕ, 0 < n ∧ ∀ t, |t| ≤ R → |t / n| ≤ c := by
    intro R
    refine ⟨⌈|R| / c⌉₊ + 1, by omega, fun t ht => ?_⟩
    have hpos : (0:ℝ) < ((⌈|R| / c⌉₊ + 1 : ℕ) : ℝ) := by positivity
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hpos]
    have h1 : |R| / c ≤ ⌈|R| / c⌉₊ := Nat.le_ceil _
    have h2 : |R| ≤ c * ⌈|R| / c⌉₊ := by rwa [div_le_iff₀ hc, mul_comm] at h1
    have : t ≤ |R| := (le_abs_self t).trans (ht.trans (le_abs_self R))
    have : |t| ≤ |R| := ht.trans (le_abs_self R)
    push_cast; nlinarith
  have hunit_pow : ∀ x, |x| ≤ c → ∀ k : ℕ, U x ^ k ∈ unitary (H →L[ℂ] H) :=
    fun x hx k => pow_mem (hU x hx) k
  refine ⟨V, fun t => hunit_pow _ (hN t) _, ?_, ?_, ?_⟩
  · intro s t
    obtain ⟨n, hn, hn'⟩ := hbig (2 * (|s| + |t|))
    have hs : |s / n| ≤ c / 2 := by
      have := hn' (2 * s) (by rw [abs_mul]; norm_num)
      rw [mul_div_assoc, abs_mul] at this; norm_num at this; linarith
    have ht : |t / n| ≤ c / 2 := by
      have := hn' (2 * t) (by rw [abs_mul]; norm_num)
      rw [mul_div_assoc, abs_mul] at this; norm_num at this; linarith
    have hst : |(s + t) / n| ≤ c := by
      rw [add_div]; exact (abs_add_le _ _).trans (by linarith)
    rw [hV _ n hn hst, hV _ n hn (by linarith), hV _ n hn (by linarith), add_div,
      hmul _ _ (by linarith) (by linarith)]
    apply Commute.mul_pow
    show U (s / n) * U (t / n) = U (t / n) * U (s / n)
    rw [← hmul _ _ (by linarith) (by linarith), ← hmul _ _ (by linarith) (by linarith), add_comm]
  · intro ξ
    rw [continuous_iff_continuousAt]
    intro t0
    obtain ⟨n, hn, hn'⟩ := hbig (|t0| + 1)
    let cl : ℝ → ℝ := fun t => max (-c) (min c t)
    have hcl : ∀ x, |x| ≤ c → cl x = x := by
      intro x hx; rw [abs_le] at hx; simp only [cl]; rw [min_eq_right hx.2, max_eq_right hx.1]
    have hcl_abs : ∀ x, |cl x| ≤ c := by
      intro x; rw [abs_le]; simp only [cl]; constructor
      · exact le_max_left _ _
      · exact max_le (by linarith) (min_le_left _ _)
    have hcontX : ∀ v, Continuous fun t : ℝ => U (cl (t / n)) v := fun v =>
      (hcont v).comp (continuous_id.div_const _)
    have hbX : ∀ (t : ℝ) v, ‖U (cl (t / n)) v‖ ≤ ‖v‖ := fun t v =>
      (ContinuousLinearMap.norm_map_of_mem_unitary (hU _ (hcl_abs _)) v).le
    have hc2 := (cont_pow (fun t : ℝ => U (cl (t / n))) hcontX hbX n).1 ξ
    refine (hc2.continuousAt (x := t0)).congr ?_
    have : Set.Ioo (t0 - 1) (t0 + 1) ∈ nhds t0 := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [this] with t ht
    have htR : |t| ≤ |t0| + 1 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, abs_nonneg t0, le_abs_self t0, neg_abs_le t0]
    rw [hV t n hn (hn' t htR), hcl _ (hn' t htR)]
  · have hsig : ∀ x, |x| ≤ c → ∀ k : ℕ, ∀ A, σ (k * x) A = U x ^ k * A * star (U x ^ k) := by
      intro x hx k
      induction k with
      | zero =>
        intro A
        have h0 : ∀ B, σ 0 B = B := by
          intro B
          have := hσ 0 0 B
          rw [add_zero] at this
          exact ((σ 0).injective this).symm
        simp [h0]
      | succ k ih =>
        intro A
        rw [show ((k+1:ℕ):ℝ) * x = k * x + x by push_cast; ring, hσ, himpl x hx, ih, pow_succ,
          star_mul]
        simp only [mul_assoc]
    intro t A
    have hpos : (0:ℝ) < (N t : ℝ) := by positivity
    have := hsig _ (hN t) (N t) A
    rw [show ((N t : ℕ) : ℝ) * (t / N t) = t by field_simp] at this
    exact this

end Ops

section W
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open InnerProductSpace

theorem map_star_eq (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (X : H →L[ℂ] H) :
    α (star X) = star (α X) := α.map_star' X

theorem ip (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e ξ η : H) :
    inner ℂ (α (rankOne ℂ ξ e) e) (α (rankOne ℂ η e) e)
      = inner ℂ ξ η * inner ℂ e (α (rankOne ℂ e e) e) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star_eq, ← ContinuousLinearMap.mul_apply, ← map_mul, ContinuousLinearMap.star_eq_adjoint,
    InnerProductSpace.adjoint_rankOne,
    show rankOne ℂ e ξ * rankOne ℂ η e = inner ℂ ξ η • rankOne ℂ e e from
      InnerProductSpace.rankOne_comp_rankOne _ _ _ _, map_smul, ContinuousLinearMap.smul_apply,
    inner_smul_right]

theorem ip_self (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (he : ‖e‖ = 1) :
    inner ℂ e (α (rankOne ℂ e e) e) = ((‖α (rankOne ℂ e e) e‖ : ℂ) ^ 2) := by
  have := ip α e e e
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, he] at this
  simpa using this.symm

theorem norm_sq_apply (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e ξ : H) (he : ‖e‖ = 1) :
    ‖α (rankOne ℂ ξ e) e‖ = ‖ξ‖ * ‖α (rankOne ℂ e e) e‖ := by
  have h := ip α e ξ ξ
  rw [ip_self α e he, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖α (rankOne ℂ ξ e) e‖ ^ 2 = (‖ξ‖ * ‖α (rankOne ℂ e e) e‖) ^ 2 := by
    rw [mul_pow]; apply Complex.ofReal_injective; push_cast; exact h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

noncomputable def rr (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) : ℝ := ‖α (rankOne ℂ e e) e‖

noncomputable def Wop (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (he : ‖e‖ = 1) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun ξ => ((rr α e : ℂ)⁻¹) • α (rankOne ℂ ξ e) e
      map_add' := by intro x y; simp [map_add, smul_add]
      map_smul' := by
        intro c x
        simp only [RingHom.id_apply]
        rw [map_smul, ContinuousLinearMap.smul_apply, map_smul, ContinuousLinearMap.smul_apply,
          smul_comm] }
    1 (by
      intro ξ
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      unfold rr
      rw [norm_smul, norm_sq_apply α e ξ he, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
      rcases eq_or_ne ‖α (rankOne ℂ e e) e‖ 0 with h | h
      · rw [h]; simp
      · rw [mul_comm ‖ξ‖, ← mul_assoc, inv_mul_cancel₀ h])

theorem Wop_apply (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (he : ‖e‖ = 1) (ξ : H) :
    Wop α e he ξ = ((rr α e : ℂ)⁻¹) • α (rankOne ℂ ξ e) e := rfl

theorem Wop_inner (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (he : ‖e‖ = 1)
    (hr : rr α e ≠ 0) (ξ η : H) : inner ℂ (Wop α e he ξ) (Wop α e he η) = inner ℂ ξ η := by
  rw [Wop_apply, Wop_apply, inner_smul_left, inner_smul_right, ip, ip_self α e he]
  have : ((rr α e : ℂ)) ≠ 0 := by exact_mod_cast hr
  unfold rr at this ⊢
  simp only [map_inv₀, Complex.conj_ofReal]
  field_simp

theorem Wop_intertwine (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (he : ‖e‖ = 1)
    (A : H →L[ℂ] H) (ξ : H) : Wop α e he (A ξ) = α A (Wop α e he ξ) := by
  rw [Wop_apply, Wop_apply, map_smul, ← InnerProductSpace.comp_rankOne,
    show A ∘L rankOne ℂ ξ e = A * rankOne ℂ ξ e from rfl, map_mul, ContinuousLinearMap.mul_apply]

theorem Wop_surj (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (he : ‖e‖ = 1)
    (hr : rr α e ≠ 0) (y : H) : ∃ x, Wop α e he x = y := by
  set f := Wop α e he e
  have hf : inner ℂ f f = 1 := by
    rw [Wop_inner α e he hr, inner_self_eq_norm_sq_to_K, he]; simp
  refine ⟨α.symm (rankOne ℂ y f) e, ?_⟩
  rw [Wop_intertwine, StarAlgEquiv.apply_symm_apply, InnerProductSpace.rankOne_apply, hf, one_smul]

theorem mem_unitary_of (W : H →L[ℂ] H) (hW : ∀ x y, inner ℂ (W x) (W y) = inner ℂ x y)
    (hs : ∀ y, ∃ x, W x = y) : W ∈ unitary (H →L[ℂ] H) := by
  have h1 : star W * W = 1 := by
    ext ξ
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, hW]
    rfl
  refine Unitary.mem_iff.2 ⟨h1, ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := hs y
  rw [ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply (star W), h1]
  rfl

theorem Wop_unitary (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (he : ‖e‖ = 1)
    (hr : rr α e ≠ 0) : Wop α e he ∈ unitary (H →L[ℂ] H) :=
  mem_unitary_of _ (Wop_inner α e he hr) (Wop_surj α e he hr)

theorem Wop_impl (α : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (he : ‖e‖ = 1)
    (hr : rr α e ≠ 0) (A : H →L[ℂ] H) : α A = Wop α e he * A * star (Wop α e he) := by
  have h1 : Wop α e he * A = α A * Wop α e he := by
    ext ξ; rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, Wop_intertwine]
  rw [h1, mul_assoc, Unitary.mul_star_self_of_mem (Wop_unitary α e he hr), mul_one]


theorem commutant_scalar (T : H →L[ℂ] H) (e : H) (he : ‖e‖ = 1)
    (hT : ∀ A : H →L[ℂ] H, T * A = A * T) : T = inner ℂ e (T e) • (1 : H →L[ℂ] H) := by
  ext ξ
  have h := congrArg (fun B : H →L[ℂ] H => B e) (hT (rankOne ℂ ξ e))
  simp only [ContinuousLinearMap.mul_apply, InnerProductSpace.rankOne_apply] at h
  rw [inner_self_eq_norm_sq_to_K, he] at h
  have h' : T ξ = inner ℂ e (T e) • ξ := by simpa using h
  rw [h']; simp

theorem implement_unique (X Y : H →L[ℂ] H) (hX : X ∈ unitary (H →L[ℂ] H))
    (hY : Y ∈ unitary (H →L[ℂ] H)) (e : H) (he : ‖e‖ = 1)
    (h : ∀ A, X * A * star X = Y * A * star Y) : Y = inner ℂ (X e) (Y e) • X := by
  have hc : ∀ A, (star X * Y) * A = A * (star X * Y) := by
    intro A
    have e1 : Y * A = (Y * A * star Y) * Y := by
      rw [mul_assoc, Unitary.star_mul_self_of_mem hY, mul_one]
    have e2 : star X * (X * A * star X) = A * star X := by
      rw [← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem hX, one_mul]
    calc star X * Y * A = star X * (Y * A) := mul_assoc _ _ _
      _ = star X * (X * A * star X) * Y := by rw [e1, ← h]; simp only [mul_assoc]
      _ = A * (star X * Y) := by rw [e2, mul_assoc]
  have hT := commutant_scalar (star X * Y) e he hc
  have : inner ℂ e ((star X * Y) e) = inner ℂ (X e) (Y e) := by
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  rw [this] at hT
  calc Y = X * (star X * Y) := by rw [← mul_assoc, Unitary.mul_star_self_of_mem hX, one_mul]
    _ = _ := by rw [hT, mul_smul_comm, mul_one]

theorem strong_of_weak {α : Type*} [TopologicalSpace α] (f : α → H) (C : ℝ)
    (hn : ∀ a, ‖f a‖ = C) (hw : ∀ y, Continuous fun a => inner ℂ (f a) y) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro a0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hg : Continuous fun a => 2 * C ^ 2 - 2 * Complex.re (inner ℂ (f a) (f a0)) :=
    continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp (hw (f a0))))
  have h0 : 2 * C ^ 2 - 2 * Complex.re (inner ℂ (f a0) (f a0)) = 0 := by
    rw [show Complex.re (inner ℂ (f a0) (f a0)) = ‖f a0‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _,
      hn]; ring
  have ht := (Real.continuous_sqrt.comp hg).tendsto a0
  simp only [Function.comp, h0, Real.sqrt_zero] at ht
  refine ht.congr (fun a => ?_)
  have key : ‖f a - f a0‖ ^ 2 = 2 * C ^ 2 - 2 * Complex.re (inner ℂ (f a) (f a0)) := by
    rw [@norm_sub_sq ℂ, hn, hn]; simp only [RCLike.re_to_complex]; ring
  rw [Function.comp_apply, ← key, Real.sqrt_sq (norm_nonneg _)]


theorem clamp_abs (c : ℝ) (hc : 0 ≤ c) (t : ℝ) : |max (-c) (min c t)| ≤ c := by
  rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem clamp_eq (c t : ℝ) (h : |t| ≤ c) : max (-c) (min c t) = t := by
  rw [abs_le] at h; rw [min_eq_right h.2, max_eq_right h.1]

theorem clamp_cont (c : ℝ) : Continuous fun t : ℝ => max (-c) (min c t) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem smul_unitary (a : ℂ) (ha : ‖a‖ = 1) (X : H →L[ℂ] H) (hX : X ∈ unitary (H →L[ℂ] H)) :
    a • X ∈ unitary (H →L[ℂ] H) := by
  have h1 : star a * a = 1 := by
    rw [Complex.star_def, Complex.conj_mul', ha]; simp
  have h2 : a * star a = 1 := by rw [mul_comm]; exact h1
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · rw [star_smul, smul_mul_smul_comm, h1, Unitary.star_mul_self_of_mem hX, one_smul]
  · rw [star_smul, smul_mul_smul_comm, h2, Unitary.mul_star_self_of_mem hX, one_smul]

theorem stage2 (σ : ℝ → (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (hσ : ∀ (s t : ℝ) (A : H →L[ℂ] H), σ (s + t) A = σ s (σ t A))
    (e : H) (he : ‖e‖ = 1) (W : ℝ → H →L[ℂ] H) (ω : ℝ → ℝ → ℂ) (ε : ℝ) (hε : 0 < ε)
    (hWu : ∀ t, |t| ≤ ε → W t ∈ unitary (H →L[ℂ] H))
    (hWi : ∀ t, |t| ≤ ε → ∀ A, σ t A = W t * A * star (W t))
    (hWs : ∀ ξ, Continuous fun t => W (max (-ε) (min ε t)) ξ)
    (hω : Continuous (Function.uncurry ω))
    (hWmul : ∀ s t, |s| ≤ ε → |t| ≤ ε → |s + t| ≤ ε → W s * W t = ω s t • W (s + t))
    (hω0 : ω 0 0 = 1) :
    ∃ V : ℝ → H →L[ℂ] H,
        (∀ t : ℝ, V t ∈ unitary (H →L[ℂ] H)) ∧
        (∀ s t : ℝ, V (s + t) = V s * V t) ∧
        (∀ ξ : H, Continuous fun t : ℝ => V t ξ) ∧
        ∀ (t : ℝ) (A : H →L[ℂ] H), σ t A = V t * A * star (V t) := by
  let cl : ℝ → ℝ := fun t => max (-ε) (min ε t)
  have hcle : ∀ t, |t| ≤ ε → cl t = t := clamp_eq ε
  obtain ⟨ε', hε', hε'le, hωre⟩ : ∃ ε' > 0, ε' ≤ ε / 3 ∧
      ∀ s t, |s| ≤ ε' → |t| ≤ ε' → 0 < (ω s t).re := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hω (0, 0) 1 one_pos
    refine ⟨min (δ / 2) (ε / 3), by positivity, min_le_right _ _, fun s t hs ht => ?_⟩
    have hm := min_le_left (δ / 2) (ε / 3)
    have hd : dist (s, t) ((0:ℝ), (0:ℝ)) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_lt (by linarith) (by linarith)
    have := h (s, t) hd
    simp only [Function.uncurry_apply_pair, hω0] at this
    rw [Complex.dist_eq] at this
    have hre := Complex.abs_re_le_norm (ω s t - 1)
    rw [Complex.sub_re, Complex.one_re, abs_le] at hre
    linarith [hre.1]
  let cl' : ℝ → ℝ := fun t => max (-ε') (min ε' t)
  have hclc' : Continuous cl' := clamp_cont ε'
  have hcla' : ∀ t, |cl' t| ≤ ε' := clamp_abs ε' hε'.le
  have hcle' : ∀ t, |t| ≤ ε' → cl' t = t := clamp_eq ε'
  let θ : ℝ → ℝ → ℝ := fun s t => Complex.arg (ω (cl' s) (cl' t))
  have hθ : Continuous (Function.uncurry θ) := by
    rw [continuous_iff_continuousAt]
    intro p
    have hc2 : Continuous fun q : ℝ × ℝ => ω (cl' q.1) (cl' q.2) :=
      hω.comp ((hclc'.comp continuous_fst).prodMk (hclc'.comp continuous_snd))
    show ContinuousAt (fun q : ℝ × ℝ => Complex.arg (ω (cl' q.1) (cl' q.2))) p
    have hA : ContinuousAt Complex.arg (ω (cl' p.1) (cl' p.2)) :=
      Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2
        (Or.inl (hωre _ _ (hcla' p.1) (hcla' p.2))))
    have hB : ContinuousAt (fun q : ℝ × ℝ => ω (cl' q.1) (cl' q.2)) p := hc2.continuousAt
    exact ContinuousAt.comp (g := Complex.arg) hA hB
  set c := ε' / 2 with hc
  have hcpos : 0 < c := by positivity
  have hab : ∀ x y : ℝ, |x| ≤ c → |y| ≤ c → |x + y| ≤ ε' := fun x y hx hy =>
    (abs_add_le x y).trans (by linarith)
  have hcε : ∀ x : ℝ, |x| ≤ ε' → |x| ≤ ε := fun x hx => by linarith
  have hab3 : ∀ x y z : ℝ, |x| ≤ c → |y| ≤ c → |z| ≤ c → |x + y + z| ≤ ε := fun x y z hx hy hz =>
    ((abs_add_le _ _).trans (add_le_add (abs_add_le x y) hz)).trans (by linarith)
  have hWne : ∀ t, |t| ≤ ε → W t e ≠ 0 := by
    intro t ht h
    have := ContinuousLinearMap.norm_map_of_mem_unitary (hWu t ht) e
    rw [h, norm_zero, he] at this; norm_num at this
  have hmc : ∀ r s u, |r| ≤ c → |s| ≤ c → |u| ≤ c →
      ω r s * ω (r + s) u = ω s u * ω r (s + u) := by
    intro r s u hr hs hu
    have hrs := hab r s hr hs
    have hsu := hab s u hs hu
    have hrsu := hab3 r s u hr hs hu
    have hrsu' : |r + (s + u)| ≤ ε := by rw [← add_assoc]; exact hrsu
    have e1 : W r * W s * W u = (ω r s * ω (r + s) u) • W (r + s + u) := by
      rw [hWmul r s (hcε _ (hr.trans (by linarith))) (hcε _ (hs.trans (by linarith))) (hcε _ hrs),
        smul_mul_assoc, hWmul _ _ (hcε _ hrs) (hcε _ (hu.trans (by linarith))) hrsu, smul_smul]
    have e2 : W r * W s * W u = (ω s u * ω r (s + u)) • W (r + s + u) := by
      rw [mul_assoc, hWmul s u (hcε _ (hs.trans (by linarith))) (hcε _ (hu.trans (by linarith)))
        (hcε _ hsu), mul_smul_comm, hWmul _ _ (hcε _ (hr.trans (by linarith))) (hcε _ hsu) hrsu',
        smul_smul, ← add_assoc]
    have e3 := congrArg (fun X : H →L[ℂ] H => X e) (e1.symm.trans e2)
    simp only [ContinuousLinearMap.smul_apply] at e3
    exact smul_left_injective ℂ (hWne _ hrsu) e3
  have hθe : ∀ x y, |x| ≤ ε' → |y| ≤ ε' → θ x y = Complex.arg (ω x y) := by
    intro x y hx hy; simp only [θ, hcle' x hx, hcle' y hy]
  have hargmul : ∀ z w : ℂ, 0 < z.re → 0 < w.re → Complex.arg (z * w) = Complex.arg z + Complex.arg w := by
    intro z w hz hw
    have hz' := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
    have hw' := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw)
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
    have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
    rw [Complex.arg_mul_eq_add_arg_iff hz0 hw0]
    rw [abs_lt] at hz' hw'
    constructor <;> linarith [Real.pi_pos]
  have hco : ∀ r s u : ℝ, |r| ≤ c → |s| ≤ c → |u| ≤ c →
      θ r s + θ (r + s) u = θ s u + θ r (s + u) := by
    intro r s u hr hs hu
    have hr' : |r| ≤ ε' := hr.trans (by linarith)
    have hs' : |s| ≤ ε' := hs.trans (by linarith)
    have hu' : |u| ≤ ε' := hu.trans (by linarith)
    rw [hθe _ _ hr' hs', hθe _ _ (hab r s hr hs) hu', hθe _ _ hs' hu', hθe _ _ hr' (hab s u hs hu),
      ← hargmul _ _ (hωre _ _ hr' hs') (hωre _ _ (hab r s hr hs) hu'),
      ← hargmul _ _ (hωre _ _ hs' hu') (hωre _ _ hr' (hab s u hs hu)), hmc r s u hr hs hu]
  obtain ⟨β, hβc, hβ⟩ := cocycle_trivial θ hθ c hcpos hco
  have hωn : ∀ r s, |r| ≤ c → |s| ≤ c → ‖ω r s‖ = 1 := by
    intro r s hr hs
    have h := congrArg (fun X : H →L[ℂ] H => X e)
      (hWmul r s (hcε _ (hr.trans (by linarith))) (hcε _ (hs.trans (by linarith)))
        (hcε _ (hab r s hr hs)))
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply] at h
    have h2 := congrArg norm h
    rw [norm_smul, ContinuousLinearMap.norm_map_of_mem_unitary (hWu _ (hcε _ (hab r s hr hs))),
      ContinuousLinearMap.norm_map_of_mem_unitary (hWu _ (hcε _ (hr.trans (by linarith)))),
      ContinuousLinearMap.norm_map_of_mem_unitary (hWu _ (hcε _ (hs.trans (by linarith)))), he] at h2
    linarith
  let U : ℝ → H →L[ℂ] H := fun t => Complex.exp (β t * Complex.I) • W t
  apply extend σ hσ U c hcpos
  · intro t ht
    exact smul_unitary _ (Complex.norm_exp_ofReal_mul_I _) _ (hWu t (by linarith))
  · intro r s hr hs
    simp only [U]
    rw [smul_mul_smul_comm, hWmul r s (by linarith) (by linarith) (hcε _ (hab r s hr hs)), smul_smul]
    congr 1
    have hω' : ω r s = Complex.exp (θ r s * Complex.I) := by
      rw [hθe _ _ (hr.trans (by linarith)) (hs.trans (by linarith))]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (ω r s), hωn r s hr hs]
      simp
    rw [hω', ← Complex.exp_add, ← Complex.exp_add, hβ r s hr hs]
    congr 1; push_cast; ring
  · intro t ht A
    simp only [U]
    have ha : Complex.exp (β t * Complex.I) * star (Complex.exp (β t * Complex.I)) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]; simp
    rw [hWi t (by linarith), star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      ha, one_smul]
  · intro v
    have : (fun t => U (max (-c) (min c t)) v) = fun t =>
        Complex.exp (β (max (-c) (min c t)) * Complex.I) • W (cl (max (-c) (min c t))) v := by
      funext t
      simp only [U, ContinuousLinearMap.smul_apply]
      rw [hcle _ ((clamp_abs c hcpos.le t).trans (by linarith))]
    rw [this]
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (hβc.comp (clamp_cont c))).mul continuous_const)).smul ((hWs v).comp (clamp_cont c))


theorem main_unit (σ : ℝ → (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (hσ : ∀ (s t : ℝ) (A : H →L[ℂ] H), σ (s + t) A = σ s (σ t A))
    (hcσ : ∀ (A : H →L[ℂ] H) (ξ η : H), Continuous fun t : ℝ => inner ℂ (σ t A ξ) η)
    (e : H) (he : ‖e‖ = 1) :
    ∃ V : ℝ → H →L[ℂ] H,
        (∀ t : ℝ, V t ∈ unitary (H →L[ℂ] H)) ∧
        (∀ s t : ℝ, V (s + t) = V s * V t) ∧
        (∀ ξ : H, Continuous fun t : ℝ => V t ξ) ∧
        ∀ (t : ℝ) (A : H →L[ℂ] H), σ t A = V t * A * star (V t) := by
  have h0 : ∀ A, σ 0 A = A := by
    intro A
    have := hσ 0 0 A
    rw [add_zero] at this
    exact ((σ 0).injective this).symm
  have hee : inner ℂ e e = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  set P := rankOne ℂ e e with hP
  let g : ℝ → ℝ := fun t => Complex.re (inner ℂ (σ t P e) e)
  have hg : Continuous g := Complex.continuous_re.comp (hcσ P e e)
  have hg0 : g 0 = 1 := by
    simp only [g, h0, hP, InnerProductSpace.rankOne_apply, hee, one_smul]; simp
  have hrg : ∀ t, rr (σ t) e ^ 2 = g t := by
    intro t
    have h1 := ip_self (σ t) e he
    simp only [g]
    rw [← inner_conj_symm, hP, h1]
    unfold rr
    rw [← Complex.ofReal_pow, Complex.conj_ofReal, Complex.ofReal_re]
  have hrnn : ∀ t, 0 ≤ rr (σ t) e := fun t => norm_nonneg _
  obtain ⟨ε, hε, hεg⟩ : ∃ ε > 0, ∀ t, |t| ≤ ε → 1/2 < g t := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hg 0 (1/2) (by norm_num)
    refine ⟨δ/2, by linarith, fun t ht => ?_⟩
    have := h t (by rw [Real.dist_eq, sub_zero]; linarith)
    rw [Real.dist_eq, hg0, abs_lt] at this; linarith
  have hr : ∀ t, |t| ≤ ε → rr (σ t) e ≠ 0 := by
    intro t ht h
    have := hrg t
    rw [h] at this
    linarith [hεg t ht]
  let W : ℝ → H →L[ℂ] H := fun t => Wop (σ t) e he
  have hWu : ∀ t, |t| ≤ ε → W t ∈ unitary (H →L[ℂ] H) := fun t ht => Wop_unitary _ e he (hr t ht)
  have hWi : ∀ t, |t| ≤ ε → ∀ A, σ t A = W t * A * star (W t) :=
    fun t ht A => Wop_impl _ e he (hr t ht) A
  let cl : ℝ → ℝ := fun t => max (-ε) (min ε t)
  have hclc : Continuous cl := clamp_cont ε
  have hcla : ∀ t, |cl t| ≤ ε := clamp_abs ε hε.le
  have hcle : ∀ t, |t| ≤ ε → cl t = t := clamp_eq ε
  have hWw : ∀ ξ η, Continuous fun t => inner ℂ (W (cl t) ξ) η := by
    intro ξ η
    have hform : ∀ s, inner ℂ (W s ξ) η
        = ((Real.sqrt (g s) : ℂ))⁻¹ * inner ℂ (σ s (rankOne ℂ ξ e) e) η := by
      intro s
      simp only [W]
      rw [Wop_apply, inner_smul_left, ← hrg s, Real.sqrt_sq (hrnn s)]
      simp
    simp only [hform]
    refine Continuous.mul ?_ ((hcσ _ e η).comp hclc)
    refine Continuous.inv₀ (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (hg.comp hclc))) (fun t => ?_)
    have := hεg (cl t) (hcla t)
    simp only [ne_eq, Complex.ofReal_eq_zero]
    rw [Real.sqrt_eq_zero']; exact not_le.2 (by linarith)
  have hWs : ∀ ξ, Continuous fun t => W (cl t) ξ := fun ξ =>
    strong_of_weak _ ‖ξ‖ (fun t => ContinuousLinearMap.norm_map_of_mem_unitary (hWu _ (hcla t)) ξ)
      (hWw ξ)
  let ω : ℝ → ℝ → ℂ := fun s t => inner ℂ (W (cl (s + t)) e) (W (cl s) (W (cl t) e))
  have hω : Continuous (Function.uncurry ω) := by
    refine Continuous.inner ((hWs e).comp (continuous_fst.add continuous_snd)) ?_
    exact cont_apply (fun p : ℝ × ℝ => W (cl p.1)) (fun v => (hWs v).comp continuous_fst)
      (fun p v => (ContinuousLinearMap.norm_map_of_mem_unitary (hWu _ (hcla p.1)) v).le)
      (fun p => W (cl p.2) e) ((hWs e).comp continuous_snd)
  have hWmul : ∀ s t, |s| ≤ ε → |t| ≤ ε → |s + t| ≤ ε → W s * W t = ω s t • W (s + t) := by
    intro s t hs ht hst
    have := implement_unique (W (s + t)) (W s * W t) (hWu _ hst)
      (mul_mem (hWu _ hs) (hWu _ ht)) e he (fun A => by
        rw [← hWi _ hst, hσ, hWi _ hs, hWi _ ht, star_mul]; simp only [mul_assoc])
    rw [this]
    simp only [ω, hcle _ hs, hcle _ ht, hcle _ hst, ContinuousLinearMap.mul_apply]
  have hW0 : W 0 = 1 := by
    have hr0 : rr (σ 0) e = 1 := by
      unfold rr; rw [h0, InnerProductSpace.rankOne_apply, hee, one_smul, he]
    ext ξ
    simp only [W]
    rw [Wop_apply, hr0, h0, InnerProductSpace.rankOne_apply, hee]; simp
  have hω0 : ω 0 0 = 1 := by
    simp only [ω, add_zero, hcle 0 (by simp [hε.le]), hW0, ContinuousLinearMap.one_apply, hee]
  exact stage2 σ hσ e he W ω ε hε hWu hWi hWs hω hWmul hω0

end W

end OMAProof

theorem OMA.solution : type_of% @OMA.S_mo_466328.main := by
  intro H _ _ _ σ hσ hc
  by_cases h : ∃ x : H, x ≠ 0
  · obtain ⟨x, hx⟩ := h
    exact OMAProof.main_unit σ hσ hc (((‖x‖ : ℂ))⁻¹ • x) (norm_smul_inv_norm hx)
  · push Not at h
    have h0 : ∀ B : H →L[ℂ] H, B = 0 := fun B => by
      ext v; rw [h v]; simp
    refine ⟨fun _ => 1, fun _ => one_mem _, fun _ _ => (one_mul 1).symm,
      fun ξ => continuous_const, fun t A => ?_⟩
    rw [h0 (σ t A), h0 A]; simp
