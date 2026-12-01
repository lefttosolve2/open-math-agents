import OMAStatements.S_mo_28079
import Mathlib

open MeasureTheory Filter OMA.S_mo_28079
open scoped Pointwise

noncomputable def cc (b : Bool) : ℝ := if b then 1 else -1

noncomputable def LL (s : Fin 5 → Bool) (w : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  ∑ k, w k * cc (s k)

def HH (s : Fin 5 → Bool) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
  {x | 0 ≤ LL s x.1}

lemma key {α : Type*} [MeasurableSpace α] (σ : Measure α) [IsFiniteMeasure σ]
    (H : (Fin 5 → Bool) → Set α) (hm : ∀ s, MeasurableSet (H s))
    (hU : ∀ s, H s ∪ H (fun k => !s k) = Set.univ)
    (hlt : ∀ s t, s ≠ t → σ.real (H s ∩ H t) < σ.real (H s)) :
    ∃ p : ℕ, 1 ≤ p ∧ 12 * (σ.real Set.univ / 2) ^ p ≤
      (Measure.pi (fun _ : Fin p => σ)).real (⋃ s, Set.univ.pi fun _ => H s) := by
  have ha : ∀ s, 0 < σ.real (H s) := fun s =>
    measureReal_nonneg.trans_lt (hlt s (fun k => !s k) (fun h => by
      have := congrFun h 0
      simp at this))
  have hev : ∀ᶠ p : ℕ in atTop, ∀ s, ∑ t ∈ Finset.univ.erase s,
      (σ.real (H s ∩ H t) / σ.real (H s)) ^ p < 1 / 4 := by
    refine eventually_all.2 fun s => ?_
    have h := tendsto_finset_sum (Finset.univ.erase s) (fun t ht =>
      tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (measureReal_nonneg (μ := σ) (s := H s ∩ H t)) (ha s).le)
        ((div_lt_one (ha s)).2 (hlt s t (Finset.ne_of_mem_erase ht).symm)))
    rw [Finset.sum_const_zero] at h
    exact h.eventually_lt_const (by norm_num)
  obtain ⟨p, hp, hp1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  refine ⟨p, hp1, ?_⟩
  let π := Measure.pi (fun _ : Fin p => σ)
  let E : (Fin 5 → Bool) → Set (Fin p → α) := fun s => Set.univ.pi fun _ => H s
  let F := fun s => E s \ ⋃ t ∈ Finset.univ.erase s, E s ∩ E t
  have hpi : ∀ A : Set α, π.real (Set.univ.pi fun _ => A) = σ.real A ^ p := fun A => by
    simp [π, Measure.real, Measure.pi_pi]
  have hE : ∀ s, MeasurableSet (E s) := fun s => MeasurableSet.univ_pi fun _ => hm s
  have h1 : ∀ s, 3 / 4 * σ.real (H s) ^ p ≤ π.real (F s) := by
    intro s
    have h2 : π.real (E s) ≤ π.real (F s) + π.real (⋃ t ∈ Finset.univ.erase s, E s ∩ E t) :=
      (measureReal_mono (Set.subset_diff_union _ _)).trans (measureReal_union_le _ _)
    have h3 : π.real (⋃ t ∈ Finset.univ.erase s, E s ∩ E t)
        ≤ ∑ t ∈ Finset.univ.erase s, π.real (E s ∩ E t) := measureReal_biUnion_finset_le _ _
    have h4 : ∑ t ∈ Finset.univ.erase s, π.real (E s ∩ E t) = σ.real (H s) ^ p *
        ∑ t ∈ Finset.univ.erase s, (σ.real (H s ∩ H t) / σ.real (H s)) ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [E]
      rw [← Set.pi_inter_distrib, hpi, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (ha s).ne')]
    have h5 := mul_le_mul_of_nonneg_left (hp s).le (pow_nonneg (ha s).le p)
    have h6 : π.real (E s) = σ.real (H s) ^ p := hpi _
    linarith
  have hd : Pairwise (Function.onFun Disjoint F) := fun s t h =>
    Set.disjoint_left.2 fun x hs ht =>
      hs.2 (Set.mem_iUnion₂.2 ⟨t, by simp [h.symm], hs.1, ht.1⟩)
  have hF : ∀ s, MeasurableSet (F s) := fun s =>
    (hE s).diff (Finset.measurableSet_biUnion _ fun t _ => (hE s).inter (hE t))
  have h6 : π.real (⋃ s, F s) = ∑ s, π.real (F s) := measureReal_iUnion_fintype hd hF
  have h7 : π.real (⋃ s, F s) ≤ π.real (⋃ s, E s) :=
    measureReal_mono (Set.iUnion_mono fun s => Set.diff_subset)
  let e : Equiv.Perm (Fin 5 → Bool) := Function.Involutive.toPerm (fun s k => !s k)
    (fun s => funext fun k => Bool.not_not _)
  have h2 : ∀ s, (σ.real Set.univ / 2) ^ p ≤ σ.real (H s) ^ p + σ.real (H (e s)) ^ p := by
    intro s
    have hT : σ.real Set.univ ≤ σ.real (H s) + σ.real (H (e s)) := by
      rw [← hU s]
      exact measureReal_union_le _ _
    have h0 : 0 ≤ σ.real Set.univ / 2 := div_nonneg measureReal_nonneg (by norm_num)
    rcases le_total (σ.real (H s)) (σ.real (H (e s))) with h | h
    · have := pow_le_pow_left₀ h0 (show σ.real Set.univ / 2 ≤ σ.real (H (e s)) by linarith) p
      linarith [pow_nonneg (ha s).le p]
    · have := pow_le_pow_left₀ h0 (show σ.real Set.univ / 2 ≤ σ.real (H s) by linarith) p
      linarith [pow_nonneg (ha (e s)).le p]
  have h3 := Finset.sum_le_sum (s := Finset.univ) fun s _ => h2 s
  have h4 : ∑ s, σ.real (H (e s)) ^ p = ∑ s, σ.real (H s) ^ p :=
    Equiv.sum_comp e (fun s => σ.real (H s) ^ p)
  have hc : Fintype.card (Fin 5 → Bool) = 32 := by simp
  rw [Finset.sum_add_distrib, h4, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc] at h3
  push_cast at h3
  have h5 := Finset.sum_le_sum (s := Finset.univ) fun s _ => h1 s
  rw [← Finset.mul_sum] at h5
  change 12 * (σ.real Set.univ / 2) ^ p ≤ π.real (⋃ s, E s)
  linarith

lemma str (p : ℕ) (hp : 1 ≤ p) : stringProb 5 p ≤ 10 / 2 ^ p := by
  have hc : Nat.card {f : Fin p → Fin 5 → Bool // ∃ k : Fin 5, ∀ i j : Fin p, f i k = f j k}
      ≤ 10 * 16 ^ p := by
    classical
    let Φ : Fin 5 × Bool × (Fin p → Fin 4 → Bool) → Fin p → Fin 5 → Bool :=
      fun x i => Fin.insertNth (α := fun _ => Bool) x.1 x.2.1 (x.2.2 i)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (Finset.card_le_card (t := Finset.univ.image Φ) ?_).trans
      (Finset.card_image_le.trans (le_of_eq ?_))
    · intro f hf
      obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hf).2
      refine Finset.mem_image.2 ⟨(k, f ⟨0, hp⟩ k, fun i => Fin.removeNth k (f i)),
        Finset.mem_univ _, funext fun i => ?_⟩
      change Fin.insertNth (α := fun _ => Bool) k (f ⟨0, hp⟩ k) (Fin.removeNth k (f i)) = f i
      rw [hk ⟨0, hp⟩ i]
      exact Fin.insertNth_self_removeNth k (f i)
    · rw [Finset.card_univ]
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      rw [show (2 : ℕ) ^ 4 = 16 by norm_num]
      ring
  unfold stringProb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (2 : ℝ) ^ (5 * p) = 16 ^ p * 2 ^ p := by
    rw [pow_mul, ← mul_pow]
    norm_num
  rw [h2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_28079.main) := by
  intro h
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin 5))).toSphere
  have hL : ∀ s, Continuous (LL s) := fun s => by
    unfold LL
    fun_prop
  have hm : ∀ s, MeasurableSet (HH s) := fun s =>
    (isClosed_le continuous_const ((hL s).comp continuous_subtype_val)).measurableSet
  have hU : ∀ s, HH s ∪ HH (fun k => !s k) = Set.univ := by
    intro s
    refine Set.eq_univ_of_forall fun x => ?_
    have hn : LL (fun k => !s k) x.1 = -LL s x.1 := by
      unfold LL
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      change x.1 k * cc (!s k) = -(x.1 k * cc (s k))
      cases s k <;> simp [cc]
    rcases le_total 0 (LL s x.1) with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (show 0 ≤ LL (fun k => !s k) x.1 by linarith)
  have hlt : ∀ s t, s ≠ t → σ.real (HH s ∩ HH t) < σ.real (HH s) := by
    intro s t hst
    obtain ⟨k0, hk0⟩ := Function.ne_iff.1 hst
    let v : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (fun k => cc (s k) - cc (t k))
    have c1 : ∀ a b, 0 ≤ (cc a - cc b) * cc a := fun a b => by
      cases a <;> cases b <;> norm_num [cc]
    have c2 : ∀ a b, a ≠ b → 0 < (cc a - cc b) * cc a := fun a b => by
      cases a <;> cases b <;> norm_num [cc]
    have c3 : ∀ a b, (cc a - cc b) * cc b = -((cc a - cc b) * cc a) := fun a b => by
      cases a <;> cases b <;> norm_num [cc]
    have vs : 0 < LL s v :=
      Finset.sum_pos' (fun k _ => c1 (s k) (t k)) ⟨k0, Finset.mem_univ _, c2 _ _ hk0⟩
    have vt : LL t v = -LL s v := by
      unfold LL
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => c3 (s k) (t k)
    have hsm : ∀ (u) (r : ℝ) (w : EuclideanSpace ℝ (Fin 5)), LL u (r • w) = r * LL u w := by
      intro u r w
      unfold LL
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by simp [mul_assoc]
    let D : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
      {x | 0 < LL s x.1 ∧ LL t x.1 < 0}
    have hD : MeasurableSet D :=
      ((isOpen_lt continuous_const ((hL s).comp continuous_subtype_val)).inter
        (isOpen_lt ((hL t).comp continuous_subtype_val) continuous_const)).measurableSet
    let W : Set (EuclideanSpace ℝ (Fin 5)) := {w | ‖w‖ < 1 ∧ 0 < LL s w ∧ LL t w < 0}
    have hW : IsOpen W := (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt continuous_const (hL s)).inter (isOpen_lt (hL t) continuous_const))
    have hr : 0 < (‖v‖ + 1)⁻¹ := by positivity
    have hne : W.Nonempty := by
      refine ⟨(‖v‖ + 1)⁻¹ • v, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ (by positivity)]
        linarith
      · rw [hsm]
        exact mul_pos hr vs
      · rw [hsm]
        exact mul_neg_of_pos_of_neg hr (by linarith)
    have hsub : W ⊆ Set.Ioo (0 : ℝ) 1 • (Subtype.val '' D) := by
      intro w hw
      have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (fun h0 => by
        have := hw.2.1
        simp [h0, LL] at this)
      have hmem : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
      have hmD : (⟨‖w‖⁻¹ • w, hmem⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ∈ D := by
        constructor
        · change 0 < LL s (‖w‖⁻¹ • w)
          rw [hsm]
          exact mul_pos (inv_pos.2 hw0) hw.2.1
        · change LL t (‖w‖⁻¹ • w) < 0
          rw [hsm]
          exact mul_neg_of_pos_of_neg (inv_pos.2 hw0) hw.2.2
      exact Set.mem_smul.2 ⟨‖w‖, ⟨hw0, hw.1⟩, ‖w‖⁻¹ • w, ⟨_, hmD, rfl⟩,
        smul_inv_smul₀ hw0.ne' w⟩
    have hpos : 0 < σ D := by
      change 0 < (volume : Measure (EuclideanSpace ℝ (Fin 5))).toSphere D
      rw [Measure.toSphere_apply' _ hD]
      exact ENNReal.mul_pos (by simp) ((hW.measure_pos volume hne).trans_le (measure_mono hsub)).ne'
    have hDr : 0 < σ.real D := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    have hdis : Disjoint (HH s ∩ HH t) D :=
      Set.disjoint_left.2 fun x h1 h2 => not_le.2 h2.2 h1.2
    have hle : σ.real (HH s ∩ HH t ∪ D) ≤ σ.real (HH s) :=
      measureReal_mono (Set.union_subset Set.inter_subset_left
        (fun x hx => show 0 ≤ LL s x.1 from hx.1.le))
    rw [measureReal_union hdis hD] at hle
    linarith
  obtain ⟨p, hp, hk⟩ := key σ HH hm hU hlt
  have hT : 0 < σ.real Set.univ :=
    (measureReal_nonneg.trans_lt (hlt (fun _ => true) (fun _ => false) (fun h0 => by
      have := congrFun h0 0
      simp at this))).trans_le (measureReal_mono (Set.subset_univ _))
  have hset : (⋃ s, Set.univ.pi fun _ : Fin p => HH s) =
      {x : Fin p → Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 |
        ∃ s : Fin 5 → Bool, ∀ j : Fin p, 0 ≤ ∑ k : Fin 5,
          (x j : EuclideanSpace ℝ (Fin 5)) k * (if s k then (1 : ℝ) else -1)} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ_pi]
    rfl
  have hsp : sphereProb 5 p =
      (Measure.pi (fun _ : Fin p => σ)).real (⋃ s, Set.univ.pi fun _ => HH s) /
      (Measure.pi (fun _ : Fin p => σ)).real Set.univ := by
    rw [hset]
    rfl
  have huniv : (Measure.pi (fun _ : Fin p => σ)).real Set.univ = σ.real Set.univ ^ p := by
    simp [Measure.real, Measure.pi_univ]
  have hs : 12 / 2 ^ p ≤ sphereProb 5 p := by
    rw [hsp, huniv, le_div_iff₀ (pow_pos hT p)]
    have : 12 / 2 ^ p * σ.real Set.univ ^ p = 12 * (σ.real Set.univ / 2) ^ p := by
      rw [div_pow]
      ring
    rw [this]
    exact hk
  rw [h 5 p (by norm_num)] at hs
  have := hs.trans (str p hp)
  rw [div_le_div_iff_of_pos_right (by positivity)] at this
  norm_num at this
