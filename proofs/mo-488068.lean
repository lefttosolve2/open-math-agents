import OMAStatements.S_mo_488068

namespace OMA.S_mo_488068
open Set Filter MeasureTheory
open scoped Topology

noncomputable def mn (n : ℕ) : E := ⟨fun x => (x : ℂ)^n, by fun_prop⟩
@[simp] lemma mn_apply (n : ℕ) (x : ℝ) : mn n x = (x : ℂ)^n := rfl
lemma mn_mem (n : ℕ) : mn n ∈ polys := Submodule.subset_span ⟨n, rfl⟩
lemma mn_mul (m n : ℕ) : mn m * mn n = mn (m+n) := by ext x; simp [pow_add]
lemma mn_zero : mn 0 = 1 := by ext x; simp

lemma polys_mul {f g : E} (hf : f ∈ polys) (hg : g ∈ polys) : f*g ∈ polys := by
  have aux (n : ℕ) : mn n * g ∈ polys := by
    induction hg using Submodule.span_induction with
    | mem x hx => obtain ⟨m,rfl⟩ := hx; exact mn_mul n m ▸ mn_mem (n+m)
    | zero => simp
    | add x y hx hy ihx ihy => simpa [mul_add] using polys.add_mem ihx ihy
    | smul a x hx ih => simpa [mul_smul_comm] using polys.smul_mem a ih
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨n,rfl⟩ := hx; exact aux n
  | zero => simp
  | add x y hx hy ihx ihy => simpa [add_mul] using polys.add_mem ihx ihy
  | smul a x hx ih => simpa [smul_mul_assoc] using polys.smul_mem a ih

noncomputable def polAlg : StarSubalgebra ℂ E where
  carrier := polys
  zero_mem' := polys.zero_mem
  add_mem' := polys.add_mem
  one_mem' := mn_zero ▸ mn_mem 0
  mul_mem' := polys_mul
  algebraMap_mem' a := by
    have he : algebraMap ℂ E a = a • (1:E) := by
      ext x
      change a = a * 1
      rw [mul_one]
    exact he.symm ▸ polys.smul_mem a (mn_zero ▸ mn_mem 0 : (1:E) ∈ polys)
  star_mem' := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n,rfl⟩ := hx
      have h : star (mn n) = mn n := by ext x; simp
      exact h.symm ▸ mn_mem n
    | zero => simp
    | add x y hx hy ihx ihy => simpa [star_add] using polys.add_mem ihx ihy
    | smul a x hx ih => simpa [star_smul] using polys.smul_mem (star a) ih

noncomputable def rest (K : Set ℝ) : E →⋆ₐ[ℂ] C(K,ℂ) where
  toFun f := f.restrict K
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

lemma dense_polys_aux : Dense (polys : Set E) := by
  change Dense (polAlg : Set E)
  rw [dense_iff_inter_open]
  intro U hU hUn
  obtain ⟨f, hf⟩ := hUn
  have hb := nhds_basis_uniformity' (Metric.uniformity_basis_dist.compactConvergenceUniformity (α := ℝ) (β := ℂ)) (x := f)
  obtain ⟨⟨K, ε⟩, ⟨hK,hε⟩, hsub⟩ := hb.mem_iff.mp (hU.mem_nhds hf)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let AK := polAlg.map (rest K)
  have hs : AK.SeparatesPoints := by
    intro x y hxy
    refine ⟨fun z => (mn 1) z.1, ⟨rest K (mn 1), ⟨mn 1, mn_mem 1, rfl⟩, rfl⟩, ?_⟩
    simpa using (Complex.ofReal_injective.ne (Subtype.val_injective.ne hxy))
  have hcl := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints AK hs
  have hfd : (rest K f) ∈ closure (AK : Set C(K,ℂ)) := by
    change rest K f ∈ AK.topologicalClosure
    simp [hcl]
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp hfd ε hε
  obtain ⟨p, hp, rfl⟩ := hg
  refine ⟨p, hsub ?_, hp⟩
  intro x hx
  exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist ⟨x,hx⟩) hd

lemma poly_eval_ext (L M : E →L[ℂ] ℂ) (h : ∀ n, L (mn n) = M (mn n)) : L = M := by
  have hsub : (polys : Set E) ⊆ {f | L f = M f} := by
    intro f hf
    change L f = M f
    induction hf using Submodule.span_induction with
    | mem x hx => obtain ⟨n,rfl⟩ := hx; exact h n
    | zero => simp
    | add x y hx hy ihx ihy => rw [L.map_add, M.map_add, ihx, ihy]
    | smul a x hx ih => rw [L.map_smul, M.map_smul, ih]
  have hh := closure_minimal hsub (isClosed_eq L.continuous M.continuous)
  ext1 f
  exact hh (dense_polys_aux f)

@[simp] lemma shift_apply_aux (s : ℝ) (f : E) (x : ℝ) : shift s f x = f (x+s) := rfl
lemma inv_apply {T : Op} (h : invariant T) (s : ℝ) (f : E) : T (shift s f) = shift s (T f) := DFunLike.congr_fun (h s) f
lemma inv_at {T : Op} (h : invariant T) (f : E) (x : ℝ) : T f x = T (shift x f) 0 := by rw [inv_apply h]; simp
lemma inv_const {T : Op} (hT : invariant T) (x : ℝ) : T 1 x = T 1 0 := by
  have h : shift x (1:E) = 1 := by ext y; simp
  rw [inv_at hT, h]
lemma inv_comp {T S : Op} (hT : invariant T) (hS : invariant S) : invariant (T.comp S) := by
  intro s
  ext1 f
  change T (S (shift s f)) = shift s (T (S f))
  rw [inv_apply hS, inv_apply hT]

lemma shift_mn (n : ℕ) (s : ℝ) : shift s (mn n) =
    ∑ k ∈ Finset.range (n+1), ((n.choose k : ℂ) * (s : ℂ)^(n-k)) • mn k := by
  ext x
  simp only [shift_apply_aux, mn_apply, Complex.ofReal_add, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro k hk
  ring
lemma shift_mn_flip (n : ℕ) (s : ℝ) : shift s (mn n) =
    ∑ k ∈ Finset.range (n+1), ((n.choose k : ℂ) * (s : ℂ)^k) • mn (n-k) := by
  ext x
  simp only [shift_apply_aux, mn_apply, Complex.ofReal_add, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [add_comm (x:ℂ), add_pow]
  apply Finset.sum_congr rfl
  intro k hk
  ring
lemma op_mn {T : Op} (h : invariant T) (n : ℕ) : T (mn n) =
    ∑ k ∈ Finset.range (n+1), ((n.choose k : ℂ) * T (mn (n-k)) 0) • mn k := by
  ext x
  rw [inv_at h (mn n) x, shift_mn_flip]
  simp only [map_sum, ContinuousMap.sum_apply, map_smul, ContinuousMap.smul_apply, smul_eq_mul, mn_apply]
  apply Finset.sum_congr rfl
  intro k hk
  ring
lemma op_mn_flip {T : Op} (h : invariant T) (n : ℕ) : T (mn n) =
    ∑ k ∈ Finset.range (n+1), ((n.choose k : ℂ) * T (mn k) 0) • mn (n-k) := by
  ext x
  rw [inv_at h (mn n) x, shift_mn]
  simp only [map_sum, ContinuousMap.sum_apply, map_smul, ContinuousMap.smul_apply, smul_eq_mul, mn_apply]
  apply Finset.sum_congr rfl
  intro k hk
  ring

lemma commute_zero {T S : Op} (hT : invariant T) (hS : invariant S) (n : ℕ) : T (S (mn n)) 0 = S (T (mn n)) 0 := by
  conv_lhs => arg 1; arg 2; rw [op_mn hS]
  conv_rhs => arg 1; arg 2; rw [op_mn_flip hT]
  simp only [map_sum, ContinuousMap.sum_apply, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k hk
  ring
lemma inv_comm {T S : Op} (hT : invariant T) (hS : invariant S) : T.comp S = S.comp T := by
  have h := poly_eval_ext ((ContinuousMap.evalCLM ℂ (0:ℝ)).comp (T.comp S))
    ((ContinuousMap.evalCLM ℂ (0:ℝ)).comp (S.comp T)) (commute_zero hT hS)
  ext f x
  rw [inv_at (inv_comp hT hS), inv_at (inv_comp hS hT)]
  exact DFunLike.congr_fun h (shift x f)
lemma exists_moment {T : Op} (hT : stage T) : ∃ n, T (mn n) 0 ≠ 0 := by
  by_contra! h
  have H := poly_eval_ext ((ContinuousMap.evalCLM ℂ (0:ℝ)).comp T) 0 h
  apply hT.1
  ext f x
  change T f x = 0
  rw [inv_at hT.2]
  exact DFunLike.congr_fun H (shift x f)

noncomputable def prim : Op where
  toFun f := ⟨(fun x => ∫ t in (0:ℝ)..x, f t), by
    have hc : Continuous (Function.uncurry (fun (_ : Unit) (t : ℝ) => f t)) := f.continuous.comp continuous_snd
    exact (intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := 0) hc).comp (continuous_const (y := ()) |>.prodMk continuous_id)⟩
  map_add' f g := by
    ext x
    exact intervalIntegral.integral_add (f.continuous.intervalIntegrable _ _) (g.continuous.intervalIntegrable _ _)
  map_smul' a f := by
    ext x
    exact intervalIntegral.integral_smul (f := fun t : ℝ => f t) a
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) continuous_eval

@[simp] lemma prim_apply (f : E) (x : ℝ) : prim f x = ∫ t in (0:ℝ)..x, f t := rfl
lemma prim_shift (s : ℝ) (f : E) : prim (shift s f) = shift s (prim f) - prim f s • (1:E) := by
  ext x
  simp only [prim_apply, shift_apply_aux, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
  rw [intervalIntegral.integral_comp_add_right]
  have h := intervalIntegral.integral_add_adjacent_intervals (f.continuous.intervalIntegrable (μ := volume) 0 s) (f.continuous.intervalIntegrable (μ := volume) s (x+s))
  simp only [zero_add]
  rw [← h]
  abel
lemma prim_mn (n : ℕ) : prim (mn n) = ((n+1 : ℂ)⁻¹) • mn (n+1) := by
  ext x
  change (∫ t in (0:ℝ)..x, (t:ℂ)^n) = (n+1 : ℂ)⁻¹ * (x:ℂ)^(n+1)
  have hd (t : ℝ) : HasDerivAt (fun z : ℝ => (n+1 : ℂ)⁻¹ * (z:ℂ)^(n+1)) ((t:ℂ)^n) t := by
    have h := Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)
    convert (h.pow (n+1)).const_mul ((n+1 : ℂ)⁻¹) using 1 <;> try rfl
    simp only [Complex.ofRealCLM_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Complex.ofReal_one, mul_one]
    have hn : (n+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ((mn n).continuous.intervalIntegrable 0 x)]
  simp
lemma smul_zero_E (a : ℂ) : a • (0:E) = 0 := by
  ext x
  exact mul_zero a
lemma inv_prim {T : Op} (hT : invariant T) (h : T 1 = 0) : invariant (T.comp prim) := by
  intro s
  ext1 f
  change T (prim (shift s f)) = shift s (T (prim f))
  rw [prim_shift, map_sub, map_smul, h, inv_apply hT, smul_zero_E, sub_zero]
noncomputable def avg (s : ℝ) : Op := (shift s).comp prim - prim
lemma inv_avg (s : ℝ) : invariant (avg s) := by
  intro t
  ext f x
  change (prim (shift t f)) (x+s) - (prim (shift t f)) x = prim f (x+t+s) - prim f (x+t)
  rw [prim_shift]
  simp only [ContinuousMap.sub_apply, shift_apply_aux, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
  rw [add_right_comm x s t]
  abel
lemma prim_comm_aux {T : Op} (hT : invariant T) (f : E) : T (prim f) = prim (T f) + T (prim f) 0 • (1:E) := by
  ext x
  have h := congrArg (fun B : Op => B f 0) (inv_comm hT (inv_avg x))
  change T (shift x (prim f) - prim f) 0 = prim (T f) (0+x) - prim (T f) 0 at h
  rw [map_sub, inv_apply hT] at h
  simp only [ContinuousMap.sub_apply, shift_apply_aux, zero_add, prim_apply, intervalIntegral.integral_same, sub_zero] at h
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one, prim_apply]
  exact sub_eq_iff_eq_add.mp h

noncomputable def low (n : ℕ) : Submodule ℂ E := Submodule.span ℂ (mn '' Iio n)
lemma mn_low {k n : ℕ} (hk : k < n) : mn k ∈ low n := Submodule.subset_span ⟨k,hk,rfl⟩
lemma low_mono {m n : ℕ} (h : m ≤ n) : low m ≤ low n := by
  apply Submodule.span_mono
  exact image_mono (Iio_subset_Iio h)
lemma low_poly (n : ℕ) : low n ≤ polys := Submodule.span_mono (image_subset_range _ _)
lemma low_fin (n : ℕ) : FiniteDimensional ℂ (low n) := FiniteDimensional.span_of_finite ℂ ((finite_Iio n).image mn)
lemma poly_low {f : E} (h : f ∈ polys) : ∃ n, f ∈ low n := by
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨n,rfl⟩ := hx; exact ⟨n+1, mn_low (Nat.lt_succ_self n)⟩
  | zero => exact ⟨0, (low 0).zero_mem⟩
  | add f g hf hg ihf ihg =>
    obtain ⟨m,hm⟩ := ihf
    obtain ⟨n,hn⟩ := ihg
    exact ⟨max m n, (low _).add_mem (low_mono (le_max_left m n) hm) (low_mono (le_max_right m n) hn)⟩
  | smul a f hf ih => obtain ⟨n,hn⟩ := ih; exact ⟨n,(low n).smul_mem a hn⟩
lemma inv_low {T : Op} (hT : invariant T) (n : ℕ) : ∀ f ∈ low n, T f ∈ low n := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm : m < n, rfl⟩ := hx
    rw [op_mn hT]
    exact (low n).sum_mem fun k hk => (low n).smul_mem _ (mn_low (by simp at hk; omega))
  | zero => simp
  | add x y hx hy ihx ihy => simpa using (low n).add_mem ihx ihy
  | smul a x hx ih => simpa using (low n).smul_mem a ih
lemma inv_low_surj {T : Op} (hT : invariant T) (h : T 1 0 ≠ 0) (n : ℕ) :
    low n ≤ (low n).map T.toLinearMap := by
  have step (m : ℕ) : mn m ∈ (low (m+1)).map T.toLinearMap := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      let V := (low (m+1)).map T.toLinearMap
      change mn m ∈ V
      have ht : T (mn m) ∈ V := ⟨mn m, mn_low (Nat.lt_succ_self m), rfl⟩
      have hs : (∑ k ∈ Finset.range m, ((m.choose k : ℂ) * T (mn (m-k)) 0) • mn k) ∈ V := by
        apply V.sum_mem
        intro k hk
        have hk' := Finset.mem_range.mp hk
        exact V.smul_mem _ (Submodule.map_mono (low_mono (by omega)) (ih k hk'))
      rw [op_mn hT, Finset.sum_range_succ] at ht
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, mn_zero, one_mul] at ht
      have hh := V.sub_mem ht hs
      rw [add_sub_cancel_left] at hh
      simpa [smul_smul, h] using V.smul_mem (T 1 0)⁻¹ hh
  apply Submodule.span_le.mpr
  rintro f ⟨m, hm : m < n, rfl⟩
  exact Submodule.map_mono (low_mono (by omega)) (step m)
lemma inv_low_inj {T : Op} (hT : invariant T) (h : T 1 0 ≠ 0) (n : ℕ) : Set.InjOn T (low n) := by
  have := low_fin n
  apply (LinearMap.injOn_iff_surjOn (f := T.toLinearMap) (inv_low hT n)).2
  intro y hy
  exact inv_low_surj hT h n hy
lemma prim_low {n : ℕ} {f : E} (hf : f ∈ low n) : prim f ∈ low (n+1) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k,hk : k < n,rfl⟩ := hx
    rw [prim_mn]
    exact (low _).smul_mem _ (mn_low (by omega))
  | zero => simp
  | add x y hx hy ihx ihy => simpa using (low (n+1)).add_mem ihx ihy
  | smul a x hx ih => simpa using (low (n+1)).smul_mem a ih

lemma normalize_aux (V : Submodule ℂ E) (n : ℕ) (T : Op) (hT : invariant T) (r : ℕ)
    (hr : ∀ f ∈ V, T f ∈ low r) (hm : T (mn n) 0 ≠ 0) :
    ∃ (B : Op) (m : ℕ), invariant B ∧ B 1 0 ≠ 0 ∧ ∀ f ∈ V, B f ∈ low m := by
  induction n generalizing T r with
  | zero => exact ⟨T,r,hT,mn_zero ▸ hm,hr⟩
  | succ n ih =>
    by_cases h : T 1 0 = 0
    · have h1 : T 1 = 0 := by ext x; exact (inv_const hT x).trans h
      apply ih (T.comp prim) (inv_prim hT h1) (r+1)
      · intro f hf
        change T (prim f) ∈ low (r+1)
        rw [prim_comm_aux hT]
        exact (low _).add_mem (prim_low (hr f hf)) ((low _).smul_mem _ (mn_zero ▸ mn_low (Nat.zero_lt_succ r)))
      · change T (prim (mn n)) 0 ≠ 0
        rw [prim_mn, map_smul]
        change (n+1 : ℂ)⁻¹ * T (mn (n+1)) 0 ≠ 0
        exact mul_ne_zero (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)) hm
    · exact ⟨T,r,hT,h,hr⟩
lemma normalize_stage (T : Op) (hT : stage T) :
    ∃ (B : Op) (m : ℕ), invariant B ∧ B 1 0 ≠ 0 ∧ ∀ f ∈ T.ker, B f ∈ low m := by
  obtain ⟨n,hn⟩ := exists_moment hT
  apply normalize_aux T.ker n T hT.2 0 _ hn
  intro f hf
  have he : T f = 0 := hf
  rw [he]
  exact (low 0).zero_mem

lemma comp_const {T S : Op} (hS : invariant S) : (T.comp S) 1 0 = S 1 0 * T 1 0 := by
  have h : S 1 = S 1 0 • (1:E) := by ext x; simp [inv_const hS x, smul_eq_mul]
  calc
    T (S 1) 0 = T (S 1 0 • (1:E)) 0 := congrArg (fun z : E => T z 0) h
    _ = S 1 0 * T 1 0 := by rw [map_smul]; rfl
noncomputable def reg : Submodule ℂ E where
  carrier := {f | ∃ B : Op, invariant B ∧ B 1 0 ≠ 0 ∧ B f = 0}
  zero_mem' := by
    refine ⟨ContinuousLinearMap.id ℂ E, fun s => ?_, ?_, map_zero _⟩
    · ext1 f; rfl
    · exact (one_ne_zero : (1:ℂ) ≠ 0)
  add_mem' := by
    rintro f g ⟨T,hT,hT0,hf⟩ ⟨S,hS,hS0,hg⟩
    refine ⟨T.comp S, inv_comp hT hS, ?_, ?_⟩
    · rw [comp_const hS]; exact mul_ne_zero hS0 hT0
    · have hh := DFunLike.congr_fun (inv_comm hT hS) f
      change T (S f) = S (T f) at hh
      change T (S (f+g)) = 0
      rw [map_add, map_add, hh, hf, hg, map_zero, map_zero, add_zero]
  smul_mem' := by
    rintro c f ⟨T,hT,hT0,hf⟩
    refine ⟨T,hT,hT0,?_⟩
    rw [map_smul, hf]
    exact smul_zero_E c
lemma disj_reg : Disjoint polys reg := by
  apply Submodule.disjoint_def.mpr
  intro f hf hg
  obtain ⟨B,hB,hB0,hBf⟩ := hg
  obtain ⟨n,hn⟩ := poly_low hf
  exact inv_low_inj hB hB0 n hn ((low n).zero_mem) (hBf.trans (map_zero B).symm)
lemma stage_decomp (T : Op) (hT : stage T) : T.ker ≤ polys ⊔ reg := by
  obtain ⟨B,n,hB,hB0,hV⟩ := normalize_stage T hT
  intro f hf
  obtain ⟨p,hp,he⟩ := inv_low_surj hB hB0 n (hV f hf)
  refine Submodule.mem_sup.mpr ⟨p, low_poly n hp, f-p, ⟨B,hB,hB0,?_⟩, ?_⟩
  · change B p = B f at he
    exact (B.map_sub f p).trans (sub_eq_zero.mpr he.symm)
  · abel
lemma mp_decomp : MP ≤ polys ⊔ reg := iSup_le fun T => iSup_le fun hT => stage_decomp T hT
lemma split_exists (f : MP) : ∃ p : E, p ∈ polys ∧ f.1 - p ∈ reg := by
  obtain ⟨p, hp, q, hq, heq⟩ := Submodule.mem_sup.mp (mp_decomp f.2)
  exact ⟨p, hp, by rw [← heq, add_sub_cancel_left]; exact hq⟩
lemma split_unique {f p q : E} (hp : p ∈ polys) (hq : q ∈ polys)
    (hrp : f-p ∈ reg) (hrq : f-q ∈ reg) : p=q := by
  have hh : (f-q)-(f-p) = p-q := by abel
  have hz := reg.sub_mem hrq hrp
  rw [hh] at hz
  exact sub_eq_zero.mp ((Submodule.disjoint_def.mp disj_reg) _ (polys.sub_mem hp hq) hz)
noncomputable def spl : MP →ₗ[ℂ] E where
  toFun f := (split_exists f).choose
  map_add' f g := by
    change (split_exists (f+g)).choose = (split_exists f).choose + (split_exists g).choose
    have S := fun f => (split_exists f).choose_spec
    apply split_unique (S (f+g)).1 (polys.add_mem (S f).1 (S g).1) (S (f+g)).2
    change f.1 + g.1 - _ ∈ reg
    rw [add_sub_add_comm]
    exact reg.add_mem (S f).2 (S g).2
  map_smul' c f := by
    change (split_exists (c • f)).choose = c • (split_exists f).choose
    have S := fun f => (split_exists f).choose_spec
    apply split_unique (S (c • f)).1 (polys.smul_mem c (S f).1) (S (c • f)).2
    change c • f.1 - c • _ ∈ reg
    exact (smul_sub c f.1 (split_exists f).choose) ▸ reg.smul_mem c (S f).2
lemma spl_spec (f : MP) : spl f ∈ polys ∧ f.1 - spl f ∈ reg := (split_exists f).choose_spec
lemma spl_cont (T : Op) (hT : stage T) : Continuous (fun f : T.ker => spl (intoMP hT f)) := by
  obtain ⟨B,n,hB,hB0,hV⟩ := normalize_stage T hT
  have := low_fin n
  let F : low n →ₗ[ℂ] low n := B.toLinearMap.restrict (inv_low hB n)
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨p,hp,he⟩ := inv_low_surj hB hB0 n y.2
    exact ⟨⟨p,hp⟩, Subtype.ext he⟩
  have hinj : Function.Injective F := by
    intro a b hab
    apply Subtype.ext
    exact inv_low_inj hB hB0 n a.2 b.2 (congrArg Subtype.val hab)
  let G : low n ≃ₗ[ℂ] low n := (LinearEquiv.ofBijective F ⟨hinj, hsurj⟩).symm
  let J : T.ker → low n := fun f => ⟨B f.1, hV f.1 f.2⟩
  have hJ : Continuous J := (B.continuous.comp continuous_subtype_val).subtype_mk _
  have hG : Continuous G :=
    LinearMap.continuous_of_finiteDimensional (𝕜 := ℂ) (E := ↥(low n)) (F' := ↥(low n)) G.toLinearMap
  have heq (f : T.ker) : spl (intoMP hT f) = (G (J f)).1 := by
    apply split_unique (spl_spec _).1 (low_poly n (G (J f)).2) (spl_spec _).2
    have he : B (G (J f)).1 = B f.1 := congrArg Subtype.val (G.symm_apply_apply (J f))
    exact ⟨B,hB,hB0,(B.map_sub f.1 (G (J f)).1).trans (sub_eq_zero.mpr he.symm)⟩
  have hc : Continuous (fun f : T.ker => (G (J f)).1) :=
    (continuous_subtype_val : Continuous (fun z : low n => z.1)).comp (hG.comp hJ)
  rw [funext heq]
  exact hc

end OMA.S_mo_488068

open OMA.S_mo_488068

theorem OMA.solution : type_of% @OMA.S_mo_488068.main := by
  let : TopologicalSpace MP := limitTopology
  let L : MP →ₗ[ℂ] E := MP.subtype - spl
  have hz (f : MP) : L f = 0 ↔ f.1 ∈ polys := by
    change f.1 - spl f = 0 ↔ f.1 ∈ polys
    constructor
    · intro hf
      rw [sub_eq_zero.mp hf]
      exact (spl_spec f).1
    · intro hf
      apply sub_eq_zero.mpr
      exact split_unique hf (spl_spec f).1 (by simp) (spl_spec f).2
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro f hf
  have hL : L f ≠ 0 := fun h0 => hf ((hz f).mp h0)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, L f x ≠ 0 := by
    by_contra! h0
    apply hL
    ext x
    exact h0 x
  let M : MP →ₗ[ℂ] ℂ := (ContinuousMap.evalCLM ℂ x).toLinearMap.comp L
  let p : Seminorm ℂ MP := (normSeminorm ℂ ℂ).comp M
  have hp : admissible p := by
    intro T hT
    change Continuous (fun g : T.ker => ‖(L (intoMP hT g)) x‖)
    apply Continuous.norm
    apply (continuous_eval_const x).comp
    change Continuous (fun g : T.ker => g.1 - spl (intoMP hT g))
    exact continuous_subtype_val.sub (spl_cont T hT)
  have hr : 0 < p f := norm_pos_iff.mpr hx
  have hopen : IsOpen {g : MP | p (g-f) < p f} := TopologicalSpace.GenerateOpen.basic _ ⟨p,f,p f,hp,hr,rfl⟩
  have hfball : p (f-f) < p f := by
    calc
      p (f-f) = p 0 := congrArg p (sub_self f)
      _ = 0 := map_zero p
      _ < p f := hr
  refine Filter.mem_of_superset (hopen.mem_nhds hfball) ?_
  intro g hg hgp
  have heq : M g = 0 := by change (L g) x = 0; simp [(hz g).mpr hgp]
  have hh : p (g-f) = p f := by
    change ‖M (g-f)‖ = ‖M f‖
    rw [M.map_sub g f, heq, zero_sub, norm_neg]
  change p (g-f) < p f at hg
  rw [hh] at hg
  exact (lt_irrefl _ hg)
