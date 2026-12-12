import OMAStatements.S_mo_106557

/-!
Test with a strict quadratic barrier and use Hahn-Banach on the range
of the Dirichlet Laplacian. This produces the zero-trace correction.
Lozio
-/

open Filter Topology Set OMA.S_mo_106557

namespace Lozio106557

variable {n : ℕ} {Ω : Set (Space n)} {f w u v : Tests Ω}

lemma addLap (h : Lap f w) (g : Lap u v) : Lap (f+u) (w+v) := by
  intro x hx
  have he (y : Space n) : val (f+u) y = val f y + val u y := by
    unfold val
    split <;> simp
  have he' : diff (f+u) x.val = diff f x.val + diff u x.val := by
    ext t
    simp only [diff, Pi.add_apply, he]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he']
  exact (h x hx).add (g x hx)

lemma scaleLap (h : Lap f w) (c : ℝ) : Lap (c • f) (c • w) := by
  intro x hx
  have he (y : Space n) : val (c • f) y = c * val f y := by
    unfold val
    split <;> simp
  have he' : diff (c • f) x.val = fun t => c * diff f x.val t := by
    ext t
    simp only [diff, he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he']
  exact (h x hx).const_mul c

lemma negLap (h : Lap f w) : Lap (-f) (-w) := by
  simpa using scaleLap h (-1)

lemma dirs (ho : IsOpen Ω) {x : Space n} (hx : x ∈ Ω) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i : Fin (n+1),
      x + Pi.single i h ∈ closure Ω ∧ x - Pi.single i h ∈ closure Ω := by
  refine eventually_nhdsWithin_of_eventually_nhds (eventually_all.mpr ?_)
  intro i
  have hc : Continuous (fun t : ℝ => (Pi.single i t : Space n)) := by
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · subst j
      simp
      exact continuous_id
    · simp [Pi.single_eq_of_ne hj]
      exact continuous_const
  have hv : Tendsto (fun t : ℝ => (Pi.single i t : Space n)) (𝓝 0) (𝓝 0) := by
    simpa using hc.tendsto 0
  have h₁ : Tendsto (fun t => x + Pi.single i t) (𝓝 0) (𝓝 x) := by
    simpa using hv.const_add x
  have h₂ : Tendsto (fun t => x - Pi.single i t) (𝓝 0) (𝓝 x) := by
    simpa using hv.const_sub x
  exact (h₁.eventually (ho.mem_nhds hx) |>.and (h₂.eventually (ho.mem_nhds hx))).mono
    (fun _ h => ⟨subset_closure h.1,subset_closure h.2⟩)

lemma at_max (ho : IsOpen Ω) {x : ↥(closure Ω)} (hx : x.val ∈ Ω)
    (h : Lap f w) (hm : ∀ y, f y ≤ f x) : w x ≤ 0 := by
  apply le_of_tendsto (h x hx)
  filter_upwards [dirs ho hx] with t ht
  apply Finset.sum_nonpos
  intro i _
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  rw [val, dif_pos (ht i).1,val,dif_pos (ht i).2,val,dif_pos x.property]
  linarith [hm ⟨_,(ht i).1⟩,hm ⟨_,(ht i).2⟩]

noncomputable def quad (Ω : Set (Space n)) : Tests Ω :=
  ⟨fun x => (x.val 0)^2, ((continuous_apply (0 : Fin (n+1))).comp continuous_subtype_val).pow 2⟩

lemma quadLap (ho : IsOpen Ω) :
    Lap (quad Ω) (ContinuousMap.const _ (2:ℝ)) := by
  intro x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [dirs ho hx,self_mem_nhdsWithin] with t ht h0
  have hne : t ≠ 0 := (show 0 < t from h0).ne'
  unfold diff
  symm
  rw [Finset.sum_eq_single (0 : Fin (n+1))]
  · rw [val, dif_pos (ht 0).1,val,dif_pos (ht 0).2,val,dif_pos x.property]
    simp [quad]
    field_simp
    ring
  · intro j _ hj
    rw [val, dif_pos (ht j).1,val,dif_pos (ht j).2,val,dif_pos x.property]
    simp [quad,Pi.single_eq_of_ne (Ne.symm hj),hne]
    ring
  · simp

variable [CompactSpace ↥(closure Ω)]

lemma upper (ho : IsOpen Ω) (R : ℝ) (hr : 0 < R)
    (hr' : ∀ y ∈ closure Ω, |y 0| ≤ R)
    (h : Lap f w) (hz : ZeroTrace f) (x : ↥(closure Ω)) :
    f x ≤ R^2 / 2 * ‖w‖ := by
  rw [show R^2 / 2 * ‖w‖ = ‖w‖ / 2 * R^2 by ring, ← div_le_iff₀ (by positivity : 0 < R^2)]
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  rw [div_le_iff₀ (by positivity : 0 < R^2)]
  have cp : 0 ≤ c := le_trans (by positivity : 0 ≤ ‖w‖ / 2) hc.le
  let g := f + c • quad Ω
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn ⟨x,mem_univ _⟩ g.continuous.continuousOn
  have hb : ∀ z, g z ≤ g y := fun z => hy (mem_univ z)
  have hout : y.val ∉ Ω := by
    intro hin
    have H := at_max ho hin (addLap h (scaleLap (quadLap ho) c)) hb
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.const_apply,
      smul_eq_mul] at H
    have hw := w.norm_coe_le_norm y
    rw [Real.norm_eq_abs] at hw
    linarith [neg_le_abs (w y)]
  have hh := hb x
  have hl := hz y hout
  simp [g,quad,hl] at hh
  have hsq : (y.val 0)^2 ≤ R^2 := sq_le_sq.mpr (by rw [abs_of_pos hr]; exact hr' _ y.property)
  nlinarith [mul_le_mul_of_nonneg_left hsq cp,mul_nonneg cp (sq_nonneg (x.val 0))]

lemma max_bound (ho : IsOpen Ω) (R : ℝ) (hr : 0 < R)
    (hr' : ∀ y ∈ closure Ω, |y 0| ≤ R)
    (h : Lap f w) (hz : ZeroTrace f) :
    ‖f‖ ≤ R^2 / 2 * ‖w‖ := by
  rw [f.norm_le (by positivity)]
  intro x
  rw [Real.norm_eq_abs,abs_le]
  have hzn : ZeroTrace (-f) := by
    intro y hy
    simp [hz y hy]
  have lo := upper ho R hr hr' (negLap h) hzn x
  simp only [ContinuousMap.neg_apply,norm_neg] at lo
  exact ⟨by linarith,upper ho R hr hr' h hz x⟩

noncomputable def imageSpace (Ω : Set (Space n)) [CompactSpace ↥(closure Ω)] :
    Submodule ℝ (Tests Ω) where
  carrier := {w | ∃ f : Tests Ω, Lap f w ∧ ZeroTrace f}
  zero_mem' := by
    refine ⟨0,?_,fun _ _ => rfl⟩
    intro x _
    have hv (y : Space n) : val (0 : Tests Ω) y = 0 := by
      unfold val
      split <;> simp
    apply tendsto_const_nhds.congr'
    exact Filter.Eventually.of_forall (fun t => by simp [diff,hv])
  add_mem' := by
    rintro w v ⟨f,hf,hz⟩ ⟨u,hu,ht⟩
    refine ⟨f+u,addLap hf hu,?_⟩
    intro x hx
    simp [hz x hx,ht x hx]
  smul_mem' := by
    rintro c w ⟨f,hf,hz⟩
    refine ⟨c • f,scaleLap hf c,?_⟩
    intro x hx
    simp [hz x hx]

lemma unique (ho : IsOpen Ω) (R : ℝ) (hr : 0 < R)
    (hr' : ∀ y ∈ closure Ω, |y 0| ≤ R)
    (hf : Lap f w) (hz : ZeroTrace f) (hu : Lap u w) (ht : ZeroTrace u) : f = u := by
  have hd : Lap (f-u) 0 := by simpa [sub_eq_add_neg] using addLap hf (negLap hu)
  have he : ZeroTrace (f-u) := by
    intro x hx
    simp [hz x hx,ht x hx]
  have hnorm := max_bound ho R hr hr' hd he
  rw [norm_zero,mul_zero] at hnorm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

lemma extendLinear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Submodule ℝ E) (L : P →ₗ[ℝ] ℝ) (K : ℝ)
    (hk : 0 ≤ K) (hb : ∀ s, ‖L s‖ ≤ K*‖s‖) :
    ∃ V : E →L[ℝ] ℝ, ‖V‖ ≤ K ∧ ∀ s : P, V s.val = L s := by
  obtain ⟨V,hV,hn⟩ := exists_extension_norm_eq P (L.mkContinuous K hb)
  exact ⟨V,hn.trans_le (L.mkContinuous_norm_le hk hb),hV⟩

set_option maxHeartbeats 1200000 in
lemma correction (ho : IsOpen Ω) (R : ℝ) (hr : 0 < R)
    (hr' : ∀ y ∈ closure Ω, |y 0| ≤ R) (F : Tests Ω →L[ℝ] ℝ) :
    ∃ V : Tests Ω →L[ℝ] ℝ, ‖V‖ ≤ R^2 / 2 * ‖F‖ ∧
      ∀ f w : Tests Ω, Lap f w → ZeroTrace f → V w = F f := by
  have exists_preimage (s : imageSpace Ω) : ∃ f : Tests Ω, Lap f s.val ∧ ZeroTrace f := s.property
  choose pre hp using exists_preimage
  let L : imageSpace Ω →ₗ[ℝ] ℝ := {
    toFun := fun s => F (pre s)
    map_add' := by
      intro s t
      have hz : ZeroTrace (pre s + pre t) := by
        intro x hx
        simp [(hp s).2 x hx,(hp t).2 x hx]
      rw [unique ho R hr hr' (hp (s+t)).1 (hp (s+t)).2
           (addLap (hp s).1 (hp t).1) hz,map_add]
    map_smul' := by
      intro c s
      have hz : ZeroTrace (c • pre s) := by
        intro x hx
        simp [(hp s).2 x hx]
      rw [unique ho R hr hr' (hp (c • s)).1 (hp (c • s)).2
           (scaleLap (hp s).1 c) hz,map_smul]
      rfl }
  have hb (s : imageSpace Ω) : ‖L s‖ ≤ R^2 / 2 * ‖F‖ * ‖s‖ := by
    calc
      ‖L s‖ ≤ ‖F‖ * ‖pre s‖ := F.le_opNorm _
      _ ≤ ‖F‖ * (R^2 / 2 * ‖s.val‖) :=
        mul_le_mul_of_nonneg_left (max_bound ho R hr hr' (hp s).1 (hp s).2) (norm_nonneg F)
      _ = R^2 / 2 * ‖F‖ * ‖s‖ := by change _ = _ * ‖s.val‖; ring
  obtain ⟨V,hn,hV⟩ := extendLinear (imageSpace Ω) L (R^2 / 2 * ‖F‖)
    (mul_nonneg (by positivity) (norm_nonneg F)) hb
  refine ⟨V,hn,?_⟩
  intro f w hf hz
  let s : imageSpace Ω := ⟨w,⟨f,hf,hz⟩⟩
  change V s.val = _
  rw [hV]
  change F (pre s) = F f
  rw [unique ho R hr hr' (hp s).1 (hp s).2 hf hz]

end Lozio106557

theorem OMA.solution : type_of% @OMA.S_mo_106557.main := by
  intro n Ω hc ho R hr hr' F G D hGD
  obtain ⟨V,hV,hv⟩ := Lozio106557.correction ho R hr hr' (F-D)
  refine ⟨V+G,by simpa using hV,?_,?_⟩
  · intro f w hf hz
    simp [hv f w hf hz]
  · intro f w hf hs hz
    have hzero : ZeroTrace f := fun x hx => (hz x hx).self_of_nhds
    simp [hv f w hf hzero,hGD f w hf hs hz]
