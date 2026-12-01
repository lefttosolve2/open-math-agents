import OMAStatements.S_mo_345798
import Mathlib

lemma pic_key {Q : Type} [CommRing Q] (A : Subring Q) (M : Submodule A Q)
    (hμ : ∀ x y : M, x.1 * y.1 ∈ A) (c s : M) (h1 : c.1 * c.1 + s.1 * s.1 = 1)
    [Subsingleton (CommRing.Pic A)] : ∃ g ∈ M, ∃ h : Q, g * g * h = 1 := by
  let μ : M →ₗ[A] M →ₗ[A] A :=
    LinearMap.mk₂ A (fun x y => ⟨x.1 * y.1, hμ x y⟩)
      (fun _ _ _ => Subtype.ext (add_mul _ _ _))
      (fun _ _ _ => Subtype.ext (mul_assoc _ _ _))
      (fun _ _ _ => Subtype.ext (mul_add _ _ _))
      (fun a x y => Subtype.ext
        (show x.1 * (a.1 * y.1) = a.1 * (x.1 * y.1) from mul_left_comm x.1 a.1 y.1))
  have h2 : ∀ y : M, μ y c • c + μ y s • s = y := fun y => Subtype.ext (by
    show y.1 * c.1 * c.1 + y.1 * s.1 * s.1 = y.1
    rw [mul_assoc, mul_assoc, ← mul_add, h1, mul_one])
  have h3 : μ c c + μ s s = 1 := Subtype.ext h1
  have e : TensorProduct A M M ≃ₗ[A] A := by
    refine LinearEquiv.ofLinear (TensorProduct.lift μ) (LinearMap.toSpanSingleton A _
      (TensorProduct.tmul A c c + TensorProduct.tmul A s s)) ?_ ?_
    · refine LinearMap.ext_ring ?_
      rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul, map_add,
        TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      exact h3
    · refine TensorProduct.ext' fun x y => ?_
      have k2 : ∀ z : M, μ x y • TensorProduct.tmul A z z
          = TensorProduct.tmul A x (μ y z • z) := fun z => by
        rw [TensorProduct.smul_tmul', show μ x y • z = μ y z • x from
          Subtype.ext (show x.1 * y.1 * z.1 = y.1 * z.1 * x.1 by ring), TensorProduct.smul_tmul]
      rw [LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.toSpanSingleton_apply,
        LinearMap.id_apply, smul_add, k2 c, k2 s, ← TensorProduct.tmul_add, h2]
  have : Module.Invertible A M := Module.Invertible.left e
  have h4 : CommRing.Pic.mk A M = 1 := Subsingleton.elim _ _
  rw [CommRing.Pic.mk_eq_one_iff] at h4
  obtain ⟨t⟩ := h4
  have hgen : ∀ z : M, z = t z • t.symm 1 := fun z => t.injective (by
    rw [map_smul, t.apply_symm_apply, smul_eq_mul, mul_one])
  have h5 : (t.symm 1).1 * (t.symm 1).1 * ((t c).1 * (t c).1 + (t s).1 * (t s).1) = 1 := by
    have hc' : c.1 = (t c).1 * (t.symm 1).1 := congrArg Subtype.val (hgen c)
    have hs' : s.1 = (t s).1 * (t.symm 1).1 := congrArg Subtype.val (hgen s)
    refine Eq.trans ?_ h1
    rw [hc', hs']
    ring
  exact ⟨_, (t.symm 1).2, _, h5⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345798.main) := by
  intro H
  let N : Ideal (BoundedContinuousFunction (ℕ × ℝ) ℝ) :=
    { carrier := {f | Filter.Tendsto (fun p => f p) (Filter.comap Prod.fst Filter.atTop) (nhds 0)}
      zero_mem' := tendsto_const_nhds
      add_mem' := fun {a b} ha hb => by
        show Filter.Tendsto (fun p => a p + b p) _ (nhds 0)
        have h := Filter.Tendsto.add ha hb
        rw [add_zero] at h
        exact h
      smul_mem' := fun c {f} hf => by
        show Filter.Tendsto (fun p => c p * f p) _ (nhds 0)
        refine squeeze_zero_norm (a := fun p => ‖c‖ * ‖f p‖) (fun p => ?_) ?_
        · exact (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (c.norm_coe_le_norm p) (norm_nonneg _))
        · have h := (Filter.Tendsto.norm hf).const_mul ‖c‖
          rw [norm_zero, mul_zero] at h
          exact h }
  let E : Subring (BoundedContinuousFunction (ℕ × ℝ) ℝ) :=
    { carrier := {f | ∀ n t, f (n, t + Real.pi) = f (n, t)}
      zero_mem' := fun _ _ => rfl
      one_mem' := fun _ _ => rfl
      add_mem' := fun ha hb n t => congrArg₂ (· + ·) (ha n t) (hb n t)
      mul_mem' := fun ha hb n t => congrArg₂ (· * ·) (ha n t) (hb n t)
      neg_mem' := fun ha n t => congrArg Neg.neg (ha n t) }
  have hE : ∀ (f : E) (n : ℕ) (t : ℝ), f.1 (n, t + Real.pi) = f.1 (n, t) := fun f => f.2
  let A : Subring (BoundedContinuousFunction (ℕ × ℝ) ℝ ⧸ N) := E.map (Ideal.Quotient.mk N)
  let ψ : E → A := fun f => ⟨Ideal.Quotient.mk N f.1, Subring.mem_map.mpr ⟨f.1, f.2, rfl⟩⟩
  have hψ : ∀ x : A, ∃ f : E, ψ f = x := fun x => by
    obtain ⟨f, hf, h⟩ := Subring.mem_map.mp x.2
    exact ⟨⟨f, hf⟩, Subtype.ext h⟩
  have key : ∀ u v r k : E, (∀ p, |u.1 p| ≤ k.1 p) → (∀ p, |r.1 p| ≤ k.1 p) →
      (∀ p, r.1 p * k.1 p = u.1 p * v.1 p) →
      ∃ q : E, ψ q * ψ v = ψ r := by
    intro u v r k hu hr h
    have hw : ∀ p : ℕ × ℝ, 0 < (1:ℝ) / ((p.1:ℝ) + 1) := fun p => by positivity
    have hd : ∀ p : ℕ × ℝ, 0 < k.1 p + 1 / ((p.1:ℝ) + 1) := fun p => by
      have h3 : 0 ≤ k.1 p := (abs_nonneg _).trans (hu p)
      have h4 := hw p
      linarith
    have hc : Continuous fun p : ℕ × ℝ => (1:ℝ) / ((p.1:ℝ) + 1) :=
      (continuous_of_discreteTopology (f := fun n : ℕ => (1:ℝ) / ((n:ℝ) + 1))).comp continuous_fst
    let q : BoundedContinuousFunction (ℕ × ℝ) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun p => u.1 p / (k.1 p + 1 / ((p.1:ℝ) + 1)))
        (u.1.continuous.div (k.1.continuous.add hc) (fun p => (hd p).ne')) 1 (fun p => by
          show ‖u.1 p / (k.1 p + 1 / ((p.1:ℝ) + 1))‖ ≤ 1
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (hd p), div_le_one (hd p)]
          linarith [hu p, hw p])
    have hq : q ∈ E := show ∀ n t, q (n, t + Real.pi) = q (n, t) from fun n t => by
      show u.1 (n, t + Real.pi) / (k.1 (n, t + Real.pi) + 1 / ((n:ℝ) + 1))
        = u.1 (n, t) / (k.1 (n, t) + 1 / ((n:ℝ) + 1))
      rw [hE u n t, hE k n t]
    refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
    show Ideal.Quotient.mk N (q * v.1) = Ideal.Quotient.mk N r.1
    refine Ideal.Quotient.eq.mpr ?_
    show Filter.Tendsto (fun p => q p * v.1 p - r.1 p) (Filter.comap Prod.fst Filter.atTop) (nhds 0)
    refine squeeze_zero_norm (a := fun p : ℕ × ℝ => 1 / ((p.1:ℝ) + 1)) (fun p => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp Filter.tendsto_comap)
    have hD := hd p
    have hW := hw p
    show ‖u.1 p / (k.1 p + 1 / ((p.1:ℝ) + 1)) * v.1 p - r.1 p‖ ≤ 1 / ((p.1:ℝ) + 1)
    generalize (1:ℝ) / ((p.1:ℝ) + 1) = w at hD hW ⊢
    have e : u.1 p / (k.1 p + w) * v.1 p - r.1 p = -(r.1 p / (k.1 p + w)) * w := by
      rw [div_mul_eq_mul_div, ← h p]
      linear_combination (r.1 p) * mul_inv_cancel₀ hD.ne'
    have h1 : ‖r.1 p / (k.1 p + w)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hD, div_le_one hD]
      linarith [hr p]
    rw [e, norm_mul, norm_neg, Real.norm_of_nonneg hW.le]
    exact mul_le_of_le_one_left hW.le h1
  have habs : ∀ f : E, ∃ g : E, ∀ p, g.1 p = |f.1 p| := fun f =>
    ⟨⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun p => |f.1 p|) f.1.continuous.abs ‖f.1‖
      (fun p => by simpa using f.1.norm_coe_le_norm p),
      fun n t => congrArg abs (hE f n t)⟩, fun _ => rfl⟩
  have hB : IsBezout A := by
    refine IsBezout.iff_span_pair_isPrincipal.mpr fun x y => ?_
    obtain ⟨f, rfl⟩ := hψ x
    obtain ⟨g, rfl⟩ := hψ y
    obtain ⟨f', hf⟩ := habs f
    obtain ⟨g', hg⟩ := habs g
    have hk : ∀ p, (f' + g').1 p = |f.1 p| + |g.1 p| := fun p =>
      congrArg₂ (· + ·) (hf p) (hg p)
    have h1 : ∀ p, |f.1 p| ≤ (f' + g').1 p := fun p => by
      rw [hk]
      exact le_add_of_nonneg_right (abs_nonneg _)
    have h2 : ∀ p, |g.1 p| ≤ (f' + g').1 p := fun p => by
      rw [hk]
      exact le_add_of_nonneg_left (abs_nonneg _)
    obtain ⟨a, ha⟩ := key f (f' + g') f (f' + g') h1 h1 (fun _ => rfl)
    obtain ⟨b, hb⟩ := key g (f' + g') g (f' + g') h2 h2 (fun _ => rfl)
    obtain ⟨c, hc⟩ := key f f f' f' (fun p => (hf p).ge)
      (fun p => (abs_of_nonneg ((abs_nonneg _).trans (hf p).ge)).le)
      (fun p => by rw [hf, abs_mul_abs_self])
    obtain ⟨d, hd⟩ := key g g g' g' (fun p => (hg p).ge)
      (fun p => (abs_of_nonneg ((abs_nonneg _).trans (hg p).ge)).le)
      (fun p => by rw [hg, abs_mul_abs_self])
    refine ⟨⟨ψ (f' + g'), le_antisymm ?_ ?_⟩⟩
    · rw [Ideal.span_le]
      rintro z (rfl | rfl)
      exacts [Ideal.mem_span_singleton'.mpr ⟨_, ha⟩, Ideal.mem_span_singleton'.mpr ⟨_, hb⟩]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine Ideal.mem_span_pair.mpr ⟨ψ c, ψ d, ?_⟩
      rw [hc, hd]
      exact Subtype.ext (map_add (Ideal.Quotient.mk N) f'.1 g'.1).symm
  have hsub : Subsingleton (CommRing.Pic A) := H A hB
  let M : Submodule A (BoundedContinuousFunction (ℕ × ℝ) ℝ ⧸ N) :=
    { carrier := {a | ∃ f : BoundedContinuousFunction (ℕ × ℝ) ℝ,
        (∀ n t, f (n, t + Real.pi) = -f (n, t)) ∧ Ideal.Quotient.mk N f = a}
      zero_mem' := ⟨0, fun _ _ => (neg_zero : -(0:ℝ) = 0).symm, map_zero (Ideal.Quotient.mk N)⟩
      add_mem' := by
        rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        refine ⟨f + g, fun n t => ?_, map_add (Ideal.Quotient.mk N) f g⟩
        show f (n, t + Real.pi) + g (n, t + Real.pi) = -(f (n, t) + g (n, t))
        rw [hf, hg, neg_add]
      smul_mem' := by
        rintro ⟨_, r, hr, rfl⟩ _ ⟨f, hf, rfl⟩
        refine ⟨r * f, fun n t => ?_, map_mul (Ideal.Quotient.mk N) r f⟩
        have hr' : r (n, t + Real.pi) = r (n, t) := hE ⟨r, hr⟩ n t
        show r (n, t + Real.pi) * f (n, t + Real.pi) = -(r (n, t) * f (n, t))
        rw [hr', hf, mul_neg] }
  have hμ : ∀ x y : M, x.1 * y.1 ∈ A := by
    rintro ⟨_, f, hf, rfl⟩ ⟨_, g, hg, rfl⟩
    refine Subring.mem_map.mpr ⟨f * g, fun n t => ?_, map_mul (Ideal.Quotient.mk N) f g⟩
    show f (n, t + Real.pi) * g (n, t + Real.pi) = f (n, t) * g (n, t)
    rw [hf, hg, neg_mul_neg]
  let C : BoundedContinuousFunction (ℕ × ℝ) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun p => Real.cos p.2)
      (Real.continuous_cos.comp continuous_snd) 1 (fun p => Real.abs_cos_le_one p.2)
  let S : BoundedContinuousFunction (ℕ × ℝ) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun p => Real.sin p.2)
      (Real.continuous_sin.comp continuous_snd) 1 (fun p => Real.abs_sin_le_one p.2)
  let c : M := ⟨Ideal.Quotient.mk N C, ⟨C, fun _ t => Real.cos_add_pi t, rfl⟩⟩
  let s : M := ⟨Ideal.Quotient.mk N S, ⟨S, fun _ t => Real.sin_add_pi t, rfl⟩⟩
  have h1 : c.1 * c.1 + s.1 * s.1 = 1 := by
    have h0 : C * C + S * S = 1 := by
      ext p
      show Real.cos p.2 * Real.cos p.2 + Real.sin p.2 * Real.sin p.2 = 1
      rw [← sq, ← sq, Real.cos_sq_add_sin_sq]
    have h := congrArg (Ideal.Quotient.mk N) h0
    rw [map_add, map_mul, map_mul, map_one] at h
    exact h
  obtain ⟨u, ⟨f, hf, hu⟩, v, h5⟩ := pic_key A M hμ c s h1
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective v
  have h6 : Ideal.Quotient.mk N (f * f * g) = Ideal.Quotient.mk N 1 := by
    rw [map_mul, map_mul, map_one, hg, hu]
    exact h5
  have h8 : Filter.Tendsto (fun p => f p * f p * g p - 1) (Filter.comap Prod.fst Filter.atTop)
      (nhds 0) := Ideal.Quotient.eq.mp h6
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ x : ℝ, f (n, x) ≠ 0 := by
    have h9 : (fun p => f p * f p * g p - 1) ⁻¹' Metric.ball (0:ℝ) 1
        ∈ Filter.comap Prod.fst (Filter.atTop : Filter ℕ) :=
      h8 (Metric.ball_mem_nhds (0:ℝ) one_pos)
    obtain ⟨V, hV, hVs⟩ := Filter.mem_comap.mp h9
    obtain ⟨n, hn⟩ := Filter.nonempty_of_mem hV
    refine ⟨n, fun x h0 => ?_⟩
    have h : dist (f (n, x) * f (n, x) * g (n, x) - 1) 0 < 1 :=
      hVs (show (n, x) ∈ Prod.fst ⁻¹' V from hn)
    rw [h0] at h
    norm_num at h
  have hF : Continuous fun x : ℝ => f (n, x) :=
    f.continuous.comp (by fun_prop : Continuous fun x : ℝ => (n, x))
  have hπ : f (n, Real.pi) = -f (n, 0) := by simpa using hf n 0
  have h0 : (0:ℝ) ∈ Set.range fun x : ℝ => f (n, x) := by
    rcases le_total (f (n, 0)) 0 with h | h
    · exact intermediate_value_univ 0 Real.pi hF ⟨h, show 0 ≤ f (n, Real.pi) by linarith⟩
    · exact intermediate_value_univ Real.pi 0 hF ⟨show f (n, Real.pi) ≤ 0 by linarith, h⟩
  obtain ⟨x, hx⟩ := h0
  exact hn x hx
