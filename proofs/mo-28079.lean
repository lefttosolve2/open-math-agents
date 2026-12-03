import OMAStatements.S_mo_28079
namespace OMA.X_mo_28079

open OMA.S_mo_28079
open MeasureTheory Set Metric Filter
open scoped ENNReal Pointwise BigOperators

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev U := sphere (0 : E) 1
private abbrev Signs := Fin 3 → Bool
private noncomputable abbrev σ : Measure U := (volume : Measure E).toSphere

private def signValue (b : Bool) : ℝ := if b then 1 else -1

private def score (s : Signs) (x : E) : ℝ :=
  ∑ i, x i * signValue (s i)

private def H (s : Signs) : Set U := {x | 0 ≤ score s x.val}

private def flip (s : Signs) : Signs := fun i => !(s i)

private theorem continuous_score (s : Signs) : Continuous (score s) := by
  unfold score
  fun_prop

private theorem measurable_H (s : Signs) : MeasurableSet (H s) :=
  measurableSet_le measurable_const ((continuous_score s).comp continuous_subtype_val).measurable

private theorem score_flip_neg (s : Signs) (x : E) : score (flip s) (-x) = score s x := by
  apply Finset.sum_congr rfl
  intro i _
  cases hs : s i <;> simp [flip, signValue, hs]

private theorem score_flip (s : Signs) (x : E) : score (flip s) x = -score s x := by
  have hh := score_flip_neg s (-x)
  rw [neg_neg] at hh
  rw [hh]
  simp [score, neg_mul, Finset.sum_neg_distrib]

private theorem flip_flip (s : Signs) : flip (flip s) = s := by
  funext i
  simp [flip]

private def cone (s : Signs) : Set E :=
  Ioo (0 : ℝ) 1 • ((Subtype.val : U → E) '' H s)

private theorem neg_cone_imp (s : Signs) {x : E} (hx : x ∈ cone s) : -x ∈ cone (flip s) := by
  rcases hx with ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
  let v : U := ⟨-u.val, by simpa [mem_sphere, dist_zero_right] using u.property⟩
  refine ⟨r, hr, v.val, ⟨v, ?_, rfl⟩, ?_⟩
  · change 0 ≤ score (flip s) (-u.val)
    rwa [score_flip_neg]
  · exact smul_neg _ _

private theorem same_mass (s : Signs) : σ (H (flip s)) = σ (H s) := by
  unfold σ
  rw [Measure.toSphere_apply' _ (measurable_H _), Measure.toSphere_apply' _ (measurable_H _)]
  change _ * volume (cone (flip s)) = _ * volume (cone s)
  congr 1
  have h : (fun x : E => -x) ⁻¹' cone (flip s) = cone s := by
    ext x
    constructor
    · intro hx
      have hh := neg_cone_imp (flip s) hx
      simpa [neg_neg, flip_flip] using hh
    · exact neg_cone_imp s
  rw [← h, (Measure.measurePreserving_neg (volume : Measure E)).measure_preimage_emb
    measurableEmbedding_neg]

private theorem sphere_mass_pos : 0 < σ.real univ := by
  have h : σ ≠ 0 := by unfold σ; exact Measure.toSphere_ne_zero _
  exact ENNReal.toReal_pos ((fun h0 => h (Measure.measure_univ_eq_zero.mp h0))) (measure_ne_top _ _)

private theorem hem_half (s : Signs) : σ.real univ / 2 ≤ σ.real (H s) := by
  have hu : H s ∪ H (flip s) = univ := by
    ext z
    change (0 ≤ score s z.val ∨ 0 ≤ score (flip s) z.val) ↔ True
    rw [score_flip]
    exact iff_true_intro (le_total 0 _ |>.imp_right (fun h => by linarith))
  have hh := measureReal_union_le (μ := σ) (H s) (H (flip s))
  rw [hu, show σ.real (H (flip s)) = σ.real (H s) from congrArg ENNReal.toReal (same_mass s)] at hh
  linarith

private theorem score_single (s : Signs) (i : Fin 3) (a : ℝ) :
    score s (EuclideanSpace.single i a) = a * signValue (s i) := by
  rw [score, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem hem_overlap_lt (s t : Signs) (hst : s ≠ t) :
    σ.real (H s ∩ H t) < σ.real (H s) := by
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := by
    by_contra! h
    exact hst (funext h)
  let x := EuclideanSpace.single i (signValue (s i))
  have hx : x ∈ U := by
    change dist x 0 = 1
    rw [dist_zero_right, show x = _ from rfl, PiLp.norm_single, Real.norm_eq_abs]
    cases s i <;> norm_num [signValue]
  let V : Set U := {z | 0 < score s z.val ∧ score t z.val < 0}
  have hVo : IsOpen V :=
    (isOpen_lt continuous_const ((continuous_score s).comp continuous_subtype_val)).inter
      (isOpen_lt ((continuous_score t).comp continuous_subtype_val) continuous_const)
  have hVn : V.Nonempty := by
    refine ⟨⟨x, hx⟩, ?_⟩
    change 0 < score s x ∧ score t x < 0
    rw [show x = _ from rfl, score_single, score_single]
    cases hs : s i <;> cases ht : t i <;> simp_all [signValue]
  have hVpos : 0 < σ.real V :=
    ENNReal.toReal_pos (hVo.measure_ne_zero σ hVn) (measure_ne_top _ _)
  have hVm : V ⊆ H s \ H t := fun z hz => ⟨hz.1.le, not_le.mpr hz.2⟩
  have hdiff := measureReal_mono (μ := σ) hVm
  have heq := measureReal_sdiff_add_inter (μ := σ) (s := H s) (measurable_H t)
  linarith

private theorem positive_mass (s : Signs) : 0 < σ.real (H s) :=
  (half_pos sphere_mass_pos).trans_le (hem_half s)

private theorem small_overlaps :
    ∃ p : ℕ, 0 < p ∧
      ∀ s t : Signs, s ≠ t →
        (σ.real (H s ∩ H t))^p ≤ (σ.real (H s))^p / 64 := by
  classical
  have hh (s t : Signs) : ∀ᶠ p : ℕ in atTop, s ≠ t →
      (σ.real (H s ∩ H t))^p ≤ (σ.real (H s))^p / 64 := by
    by_cases hst : s = t
    · exact Eventually.of_forall fun _ h => (h hst).elim
    have hlt : σ.real (H s ∩ H t) / σ.real (H s) < 1 :=
      (div_lt_one (positive_mass s)).mpr (hem_overlap_lt s t hst)
    have hnn : 0 ≤ σ.real (H s ∩ H t) / σ.real (H s) :=
      div_nonneg measureReal_nonneg (positive_mass s).le
    have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt).eventually_lt_const
      (show (0 : ℝ) < 1/64 by norm_num)
    filter_upwards [hl] with p hp _
    rw [div_pow, div_lt_iff₀ (pow_pos (positive_mass s) p)] at hp
    simpa [div_eq_mul_inv, mul_comm] using hp.le
  exact ((eventually_gt_atTop 0).and
    (eventually_all.mpr fun s => eventually_all.mpr fun t => hh s t)).exists

private noncomputable abbrev productMeasure (p : ℕ) : Measure (Fin p → U) :=
  Measure.pi fun _ : Fin p => σ

private theorem piMass (p : ℕ) (A : Set U) :
    (productMeasure p).real (univ.pi fun _ => A) = (σ.real A)^p := by
  simp [measureReal_def, Measure.pi_pi, ENNReal.toReal_pow]

private theorem hemisphereLower (p : ℕ)
    (hp : ∀ s t : Signs, s ≠ t → (σ.real (H s ∩ H t))^p ≤ (σ.real (H s))^p / 64) :
    7 * (1/2 : ℝ)^p ≤ sphereProb 3 p := by
  classical
  let μ := productMeasure p
  let A (s : Signs) : Set (Fin p → U) := univ.pi fun _ => H s
  let D (s t : Signs) : Set (Fin p → U) := if t = s then ∅ else A s ∩ A t
  let B (s : Signs) : Set (Fin p → U) := A s \ ⋃ t, D s t
  have hA (s : Signs) : MeasurableSet (A s) :=
    MeasurableSet.pi Set.countable_univ (fun _ _ => measurable_H s)
  have hD (s t : Signs) : MeasurableSet (D s t) := by
    by_cases h : t = s <;> simp [D, h, (hA s).inter (hA t)]
  have hds (s t : Signs) : D s t ⊆ A s := by
    by_cases h : t = s <;> simp [D, h, inter_subset_left]
  have hDB (s t : Signs) : μ.real (D s t) ≤ (σ.real (H s))^p / 64 := by
    by_cases h : t = s
    · simp [D, h, div_nonneg, measureReal_nonneg]
    rw [show D s t = univ.pi (fun _ => H s ∩ H t) by
      ext z; simp [D, h, A, forall_and]]
    exact (piMass p _).trans_le (hp s t (Ne.symm h))
  have hpair : Pairwise (fun s t => Disjoint (B s) (B t)) := by
    intro s t hst
    apply Set.disjoint_left.mpr
    intro z hs ht
    apply hs.2
    refine mem_iUnion.mpr ⟨t, ?_⟩
    change z ∈ if t = s then ∅ else A s ∩ A t
    rw [if_neg (Ne.symm hst)]
    exact ⟨hs.1, ht.1⟩
  have hsep (s : Signs) : (7/8 : ℝ) * (σ.real univ / 2)^p ≤ μ.real (B s) := by
    have hu := measureReal_iUnion_fintype_le (μ := μ) (D s)
    have hb : μ.real (⋃ t, D s t) ≤ (σ.real (H s))^p / 8 := by
      apply hu.trans
      calc
        _ ≤ ∑ _ : Signs, (σ.real (H s))^p / 64 := Finset.sum_le_sum fun t _ => hDB s t
        _ = _ := by simp; ring
    have hBs : μ.real (B s) = (σ.real (H s))^p - μ.real (⋃ t, D s t) := by
      change μ.real (A s \ ⋃ t, D s t) = _
      rw [measureReal_sdiff (iUnion_subset (hds s)) (MeasurableSet.iUnion (hD s)), piMass]
    rw [hBs]
    have hh := pow_le_pow_left₀ (half_pos sphere_mass_pos).le (hem_half s) p
    linarith
  have hU : μ.real univ = (σ.real univ)^p := by
    simpa using piMass p univ
  have hmu : 0 < μ.real univ := hU ▸ pow_pos sphere_mass_pos p
  have hevent : {z : Fin p → U | ∃ s : Signs, ∀ j, 0 ≤ score s (z j).val} = ⋃ s, A s := by
    ext z
    simp [A, H]
  have hle : μ.real (⋃ s, B s) ≤ μ.real (⋃ s, A s) :=
    measureReal_mono (Set.iUnion_mono fun _ => sdiff_subset)
  have hsum : 7 * (σ.real univ / 2)^p ≤ μ.real (⋃ s, B s) := by
    rw [measureReal_iUnion_fintype hpair (fun s => (hA s).diff (MeasurableSet.iUnion (hD s)))]
    calc
      _ = ∑ _ : Signs, (7/8 : ℝ) * (σ.real univ / 2)^p := by
        simp; ring
      _ ≤ _ := Finset.sum_le_sum fun s _ => hsep s
  change 7 * (1/2 : ℝ)^p ≤ μ.real {z | ∃ s : Signs, ∀ j, 0 ≤ score s (z j).val} / μ.real univ
  rw [hevent, le_div_iff₀ hmu, hU]
  calc
    _ = 7 * (σ.real univ / 2)^p := by rw [mul_assoc, ← mul_pow]; congr 1; congr 1; ring
    _ ≤ _ := hsum.trans hle

private abbrev ConstantAt (p : ℕ) (k : Fin 3) :=
  {f : Fin p → Signs // ∀ i j, f i k = f j k}

private abbrev AllConstant (p : ℕ) :=
  {f : Fin p → Signs // ∃ k, ∀ i j, f i k = f j k}

private theorem constantAtCard (p : ℕ) (hp : 0 < p) (k : Fin 3) :
    Nat.card (ConstantAt p k) = 2 * 2^(2*p) := by
  classical
  let a : Fin p := ⟨0, hp⟩
  let T := {j : Fin 3 // j ≠ k}
  let e : ConstantAt p k ≃ Bool × (Fin p → T → Bool) :=
    { toFun := fun f => (f.val a k, fun i j => f.val i j.val)
      invFun := fun d => ⟨fun i j => if h : j = k then d.1 else d.2 i ⟨j, h⟩,
        by intro i j; simp⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext i j
        by_cases h : j = k
        · subst j
          exact (dif_pos rfl).trans (f.2 _ _)
        · exact dif_neg h
      right_inv := by
        intro d
        ext
        · exact dif_pos rfl
        · exact dif_neg _ }
  have hT : Fintype.card T = 2 := by
    simp [T, Fintype.card_subtype_compl]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, hT]
  simp [pow_mul]

private theorem stringUpper (p : ℕ) (hp : 0 < p) : stringProb 3 p ≤ 6 * (1/2 : ℝ)^p := by
  classical
  let f : (Σ k : Fin 3, ConstantAt p k) → AllConstant p :=
    fun z => ⟨z.2.val, z.1, z.2.prop⟩
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨k, hk⟩ := z.prop
    exact ⟨⟨k, ⟨z.val, hk⟩⟩, rfl⟩
  have hc := Nat.card_le_card_of_surjective f hf
  simp only [Nat.card_sigma, constantAtCard p hp] at hc
  have hadd : Nat.card (AllConstant p) ≤ 6 * 2^(2*p) := by
    calc
      _ ≤ ∑ _ : Fin 3, 2 * 2^(2*p) := hc
      _ = _ := by simp <;> ring
  change (Nat.card (AllConstant p) : ℝ) / 2 ^ (3*p) ≤ 6 * (1/2 : ℝ)^p
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    (Nat.card (AllConstant p) : ℝ) ≤ 6 * 2^(2*p) := by exact_mod_cast hadd
    _ = _ := by rw [show 3*p = p + 2*p from by omega, pow_add, div_pow]; field_simp; simp

end OMA.X_mo_28079

open OMA.S_mo_28079 OMA.X_mo_28079

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_28079.main) := by
  intro h
  obtain ⟨p, hp, hbound⟩ := small_overlaps
  have h₁ := hemisphereLower p hbound
  have h₂ := stringUpper p hp
  rw [h 3 p (by decide)] at h₁
  linarith [pow_pos (by norm_num : (0 : ℝ) < 1/2) p]
