import OMAStatements.S_mo_98703

open Set Filter Function
open scoped BigOperators Topology

namespace OMA.X_mo_98703

open OMA.S_mo_98703

section Generated

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

def positiveHull (u : I → E) : Set E :=
  {x | ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i • u i) = x}

lemma zero_mem_hull (u : I → E) : (0 : E) ∈ positiveHull u :=
  ⟨fun _ => 0, fun _ => le_rfl, by simp⟩

lemma generator_mem (u : I → E) (i : I) : u i ∈ positiveHull u := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp; split <;> norm_num, ?_⟩
  simp [ite_smul]

lemma hull_smul (u : I → E) {x : E} (hx : x ∈ positiveHull u) {t : ℝ} (ht : 0 ≤ t) :
    t • x ∈ positiveHull u := by
  rcases hx with ⟨a, ha, he⟩
  exact ⟨fun i => t * a i, fun i => mul_nonneg ht (ha i), by simp [mul_smul, ← Finset.smul_sum, he]⟩

lemma hull_convex (u : I → E) : Convex ℝ (positiveHull u) := by
  intro x hx y hy a b ha hb _
  rcases hull_smul u hx ha with ⟨p, hp, hP⟩
  rcases hull_smul u hy hb with ⟨q, hq, hQ⟩
  exact ⟨fun i => p i + q i, fun i => add_nonneg (hp i) (hq i),
    by simp [add_smul, Finset.sum_add_distrib, hP, hQ]⟩

lemma sum_on_support (u : I → E) (a : I → ℝ) [DecidablePred (fun i => a i ≠ 0)] :
    ∑ i ∈ Finset.univ.filter (fun i => a i ≠ 0), a i • u i = ∑ i, a i • u i := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
  have he : a i = 0 := by simpa using hi
  simp [he]

lemma drop_generator (u : I → E) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (S : Finset I) (hS : ∀ i, i ∈ S ↔ a i ≠ 0)
    (hbad : ¬ LinearIndepOn ℝ u S) :
    ∃ b : I → ℝ, (∀ i, 0 ≤ b i) ∧ (∑ i, b i • u i) = (∑ i, a i • u i) ∧
      (Finset.univ.filter (fun i => b i ≠ 0)).card < S.card := by
  classical
  rw [linearIndepOn_finset_iff] at hbad
  push Not at hbad
  obtain ⟨f, hf, i, hi, hfi⟩ := hbad
  have hposrel : ∃ f : I → ℝ, (∑ i ∈ S, f i • u i) = 0 ∧ ∃ i ∈ S, 0 < f i := by
    rcases lt_or_gt_of_ne hfi with h | h
    · exact ⟨fun i => -f i, by simp only [neg_smul]; rw [Finset.sum_neg_distrib, hf, neg_zero], i, hi, neg_pos.mpr h⟩
    · exact ⟨f, hf, i, hi, h⟩
  obtain ⟨f, hf, i, hi, hfi⟩ := hposrel
  let T := S.filter (fun j => 0 < f j)
  have hT : T.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi,hfi⟩⟩
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image T (fun i => a i / f i) hT
  have hkS := (Finset.mem_filter.mp hk).1
  have hkp := (Finset.mem_filter.mp hk).2
  let t := a k / f k
  have ht : 0 ≤ t := div_nonneg (ha k) hkp.le
  let b (j : I) := if j ∈ S then a j - t * f j else 0
  have hb (j : I) : 0 ≤ b j := by
    by_cases hj : j ∈ S
    · dsimp [b]
      rw [if_pos hj, sub_nonneg]
      by_cases hp : 0 < f j
      · exact (le_div_iff₀ hp).mp (hmin j (Finset.mem_filter.mpr ⟨hj,hp⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hp)).trans (ha j)
    · simp [b, hj]
  have hsum : (∑ j ∈ S, b j • u j) = ∑ j ∈ S, a j • u j := by
    calc
      _ = ∑ j ∈ S, (a j • u j - t • (f j • u j)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        dsimp [b]
        rw [if_pos hj, sub_smul, mul_smul]
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hf, smul_zero, sub_zero]
  have hfsub : Finset.univ.filter (fun j => b j ≠ 0) ⊆ S := by
    intro j hj
    by_contra! hu
    exact (Finset.mem_filter.mp hj).2 (if_neg hu)
  have hbzero : b k = 0 := by dsimp [b,t]; rw [if_pos hkS, sub_eq_zero, div_mul_cancel₀ _ hkp.ne']
  refine ⟨b, hb, ?_, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hfsub, ?_⟩)⟩
  · rw [← Finset.sum_subset (Finset.subset_univ S)
      (fun j _ hj => show b j • u j = 0 by simp [b, hj]), hsum]
    exact Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by
      have h : a j = 0 := by simpa [hS] using hj
      simp [h])
  · intro he
    have hk' : k ∈ Finset.univ.filter (fun j => b j ≠ 0) := he.symm ▸ hkS
    exact (Finset.mem_filter.mp hk').2 hbzero

lemma hull_independent (u : I → E) {x : E} (hx : x ∈ positiveHull u) :
    ∃ S : Finset I, LinearIndepOn ℝ u S ∧ ∃ a : S → ℝ,
      (∀ i, 0 ≤ a i) ∧ (∑ i : S, a i • u i) = x := by
  classical
  let h (k : ℕ) := ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i • u i) = x ∧
    (Finset.univ.filter (fun i => a i ≠ 0)).card = k
  have hex : ∃ k, h k := by
    rcases hx with ⟨a,ha,he⟩
    exact ⟨_, a,ha,he,rfl⟩
  obtain ⟨a,ha,he,hcard⟩ := Nat.find_spec hex
  let S := Finset.univ.filter (fun i => a i ≠ 0)
  have hS (i : I) : i ∈ S ↔ a i ≠ 0 := by simp [S]
  have hi : LinearIndepOn ℝ u S := by
    by_contra hh
    obtain ⟨b,hb,hs,hbcard⟩ := drop_generator u a ha S hS hh
    have hcontr := Nat.find_min' hex (show h _ from ⟨b,hb,hs.trans he,rfl⟩)
    exact (not_lt_of_ge hcontr) (hbcard.trans_le (le_of_eq hcard))
  refine ⟨S, hi, fun i => a i, fun i => ha i, ?_⟩
  change (∑ i : S, a i.val • u i.val) = x
  exact (S.sum_coe_sort (fun i : I => a i • u i)).trans ((sum_on_support u a).trans he)

lemma closed_positiveHull (u : I → E) : IsClosed (positiveHull u) := by
  classical
  let Slices (S : {s : Finset I // LinearIndepOn ℝ u s}) : Set E :=
    (Fintype.linearCombination ℝ (fun i : S.val => u i)) '' {a | ∀ i, 0 ≤ a i}
  have he : positiveHull u = ⋃ S, Slices S := by
    ext x
    constructor
    · intro hx
      obtain ⟨S,hS,a,ha,hh⟩ := hull_independent u hx
      exact mem_iUnion.mpr ⟨⟨S,hS⟩, a, ha, hh⟩
    · intro hx
      obtain ⟨⟨S,hS⟩,a,ha,hh⟩ := mem_iUnion.mp hx
      let b (i : I) := if hi : i ∈ S then a ⟨i,hi⟩ else 0
      refine ⟨b, fun i => by dsimp [b]; split_ifs with hi; exacts [ha _, le_rfl], ?_⟩
      have heq : (∑ i ∈ S, b i • u i) = ∑ i : S, a i • u i := by
        rw [← Finset.sum_coe_sort]
        exact Finset.sum_congr rfl (fun i _ => by simp [b, i.property])
      rw [← Finset.sum_subset (Finset.subset_univ S)
        (fun i _ hi => show b i • u i = 0 by simp [b, hi]), heq]
      exact hh
  rw [he]
  apply isClosed_iUnion_of_finite
  intro S
  let L := Fintype.linearCombination ℝ (fun i : S.val => u i)
  have hker : LinearMap.ker L = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    funext i
    exact (Fintype.linearIndependent_iff.mp S.property) a ha i
  apply (LinearMap.isClosedEmbedding_of_injective hker).isClosedMap
  convert isClosed_iInter (fun i : S.val => isClosed_le (continuous_const (y := (0 : ℝ))) (continuous_apply i)) using 1
  ext a
  simp

lemma separate_positiveHull (u : I → E) {x : E} (hx : x ∉ positiveHull u) :
    ∃ F : StrongDual ℝ E, (∀ i, 0 ≤ F (u i)) ∧ F x < 0 := by
  obtain ⟨F,b,hx',hb⟩ := geometric_hahn_banach_point_closed (hull_convex u) (closed_positiveHull u) hx
  have hb' : b < 0 := by simpa using hb 0 (zero_mem_hull u)
  refine ⟨F, fun i => ?_, hx'.trans hb'⟩
  by_contra! hi
  have h := hb _ (hull_smul u (generator_mem u i) (div_nonneg_of_nonpos hb'.le hi.le) :
    (b / F (u i)) • u i ∈ positiveHull u)
  simp only [map_smul, smul_eq_mul, div_mul_cancel₀ _ hi.ne] at h
  exact (lt_irrefl _ h)

end Generated

open scoped Matrix.Norms.Elementwise

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def logLikelihood {n : ℕ} (C M : Mat n) : ℝ :=
  ∑ i, ∑ j, C i j * Real.log (M i j)

lemma compact_doubly (n : ℕ) : IsCompact (doublyStochastic ℝ (Fin n) : Set (Mat n)) := by
  rw [doublyStochastic_eq_convexHull_permMatrix]
  exact (Set.finite_range fun σ : Equiv.Perm (Fin n) => σ.permMatrix ℝ).isCompact_convexHull (𝕜 := ℝ)

lemma positive_uniform (n : ℕ) :
    ∃ U ∈ doublyStochastic ℝ (Fin n), ∀ i j, 0 < U i j := by
  let U : Mat n := fun _ _ => (n : ℝ)⁻¹
  have h (i : Fin n) : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  have hp (i : Fin n) : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.zero_lt_of_lt i.isLt)
  refine ⟨U, (mem_doublyStochastic_iff_sum).mpr ⟨?_,?_,?_⟩, ?_⟩
  · exact fun i j => (hp i).le
  · intro i
    simp [U, h i]
  · intro j
    simp [U, h j]
  · exact fun i j => hp i

lemma exists_maximum {n : ℕ} (C : Mat n) (hC : ∀ i j, 0 ≤ C i j) :
    ∃ M ∈ doublyStochastic ℝ (Fin n), IsMaxOn (emissionLikelihood C) (doublyStochastic ℝ (Fin n)) M := by
  obtain ⟨U,hU,_⟩ := positive_uniform n
  apply (compact_doubly n).exists_isMaxOn ⟨U,hU⟩
  apply Continuous.continuousOn
  unfold emissionLikelihood
  exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
    (Real.continuous_rpow_const (hC i j)).comp ((continuous_apply j).comp (continuous_apply i))

lemma likelihood_pos {n : ℕ} {C M : Mat n} (hp : ∀ i j, C i j ≠ 0 → 0 < M i j) :
    0 < emissionLikelihood C M := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  by_cases h : C i j = 0
  · simp [h]
  · exact Real.rpow_pos_of_pos (hp i j h) _

lemma likelihood_zero {n : ℕ} {C M : Mat n} {i j : Fin n}
    (hc : C i j ≠ 0) (hm : M i j = 0) : emissionLikelihood C M = 0 := by
  unfold emissionLikelihood
  apply Finset.prod_eq_zero (i := i) (Finset.mem_univ _)
  exact Finset.prod_eq_zero (i := j) (Finset.mem_univ _) (by rw [hm]; exact Real.zero_rpow hc)

lemma supported_positive {n : ℕ} {C M : Mat n} (hM : M ∈ doublyStochastic ℝ (Fin n))
    (hm : IsMaxOn (emissionLikelihood C) (doublyStochastic ℝ (Fin n)) M) :
    ∀ i j, C i j ≠ 0 → 0 < M i j := by
  obtain ⟨U,hU,hp⟩ := positive_uniform n
  have hpos := (likelihood_pos (C := C) (M := U) fun i j _ => hp i j).trans_le (hm hU)
  intro i j h
  refine lt_of_le_of_ne (nonneg_of_mem_doublyStochastic hM) (fun hzero => ?_)
  exact hpos.ne' (likelihood_zero h hzero.symm)

lemma likelihood_exp {n : ℕ} {C M : Mat n} (hp : ∀ i j, C i j ≠ 0 → 0 < M i j) :
    emissionLikelihood C M = Real.exp (logLikelihood C M) := by
  simp only [emissionLikelihood, logLikelihood, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : C i j = 0
  · simp [h]
  · exact (Real.rpow_def_of_pos (hp i j h) _).trans (congrArg Real.exp (mul_comm _ _))

noncomputable def gradient {n : ℕ} (C M : Mat n) : Mat n :=
  fun i j => C i j / M i j

noncomputable def ray {n : ℕ} (M B : Mat n) (t : ℝ) : Mat n :=
  fun i j => M i j + t * B i j

lemma ray_eventually {n : ℕ} {M B : Mat n} (hM : M ∈ doublyStochastic ℝ (Fin n))
    (hrow : ∀ i, ∑ j, B i j = 0) (hcol : ∀ j, ∑ i, B i j = 0)
    (hb : ∀ i j, M i j = 0 → 0 ≤ B i j) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ray M B t ∈ doublyStochastic ℝ (Fin n) ∧
      ∀ i j, 0 < M i j → 0 < ray M B t i j := by
  have he (i j : Fin n) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ ray M B t i j ∧
      (0 < M i j → 0 < ray M B t i j) := by
    by_cases h : M i j = 0
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
      simp only [ray, h, zero_add, lt_irrefl, false_implies, and_true]
      exact mul_nonneg ht.le (hb i j h)
    · have hp := lt_of_le_of_ne (nonneg_of_mem_doublyStochastic hM (i := i) (j := j)) (Ne.symm h)
      have hc : Continuous (fun t => ray M B t i j) := by unfold ray; fun_prop
      have hn : {t | 0 < ray M B t i j} ∈ 𝓝 (0 : ℝ) :=
        (isOpen_lt continuous_const hc).mem_nhds (by simpa [ray] using hp)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hn] with t ht
      exact ⟨ht.le, fun _ => ht⟩
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (he i))] with t ht
  refine ⟨mem_doublyStochastic_iff_sum.mpr ⟨fun i j => (ht i j).1, ?_, ?_⟩,
    fun i j => (ht i j).2⟩
  · intro i
    simp only [ray, Finset.sum_add_distrib, ← Finset.mul_sum, hrow i, mul_zero, add_zero,
      sum_row_of_mem_doublyStochastic hM]
  · intro j
    simp only [ray, Finset.sum_add_distrib, ← Finset.mul_sum, hcol j, mul_zero, add_zero,
      sum_col_of_mem_doublyStochastic hM]

lemma log_ray_deriv {n : ℕ} {C M B : Mat n} (hp : ∀ i j, C i j ≠ 0 → 0 < M i j) :
    HasDerivAt (fun t => logLikelihood C (ray M B t)) (∑ i, ∑ j, gradient C M i j * B i j) 0 := by
  unfold logLikelihood
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  by_cases hc : C i j = 0
  · simpa [gradient, hc] using (hasDerivAt_const 0 (0 : ℝ))
  · have hh : HasDerivAt (fun t => M i j + t * B i j) (B i j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (B i j)).const_add (M i j)
    have hL := ((Real.hasDerivAt_log (show M i j + 0 * B i j ≠ 0 by simpa using (hp i j hc).ne')).comp 0 hh).const_mul
      (C i j)
    simpa [ray, gradient, Function.comp_def, div_eq_mul_inv, mul_assoc] using hL

lemma derivative_nonpositive {n : ℕ} {C M B : Mat n} (hM : M ∈ doublyStochastic ℝ (Fin n))
    (hm : IsMaxOn (emissionLikelihood C) (doublyStochastic ℝ (Fin n)) M)
    (hrow : ∀ i, ∑ j, B i j = 0) (hcol : ∀ j, ∑ i, B i j = 0)
    (hb : ∀ i j, M i j = 0 → 0 ≤ B i j) :
    (∑ i, ∑ j, gradient C M i j * B i j) ≤ 0 := by
  have hp := supported_positive hM hm
  have hlim := (log_ray_deriv (B := B) hp).tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
  apply le_of_tendsto hlim
  filter_upwards [ray_eventually hM hrow hcol hb,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht hpos
  have hup : emissionLikelihood C (ray M B t) ≤ emissionLikelihood C M := hm ht.1
  rw [likelihood_exp hp, likelihood_exp (fun i j hc => ht.2 i j (hp i j hc))] at hup
  have hle := Real.exp_le_exp.mp hup
  have hzero : ray M B 0 = M := by ext; simp [ray]
  rw [slope_fun_def_field]
  change (logLikelihood C (ray M B t) - logLikelihood C (ray M B 0)) / (t-0) ≤ 0
  rw [hzero, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hpos.le

def rowUnit {n : ℕ} (i : Fin n) : Mat n := fun j _ => if i = j then 1 else 0

def colUnit {n : ℕ} (i : Fin n) : Mat n := fun _ j => if i = j then 1 else 0

lemma rowUnit_sum {n : ℕ} (i : Fin n) : rowUnit i = ∑ j, Matrix.single i j (1 : ℝ) := by
  ext r c
  simp only [Matrix.sum_apply, rowUnit, Matrix.single_apply, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma colUnit_sum {n : ℕ} (j : Fin n) : colUnit j = ∑ i, Matrix.single i j (1 : ℝ) := by
  ext r c
  by_cases h : j = c <;> simp [colUnit, Matrix.sum_apply, Matrix.single_apply, h]

abbrev Missing {n : ℕ} (M : Mat n) := {p : Fin n × Fin n // M p.1 p.2 = 0}

abbrev PM (n : ℕ) := Fin n ⊕ Fin n

abbrev Gen {n : ℕ} (M : Mat n) := (PM n ⊕ PM n) ⊕ Missing M

noncomputable def gen {n : ℕ} (M : Mat n) : Gen M → Mat n
  | .inl (.inl (.inl i)) => rowUnit i
  | .inl (.inl (.inr i)) => -rowUnit i
  | .inl (.inr (.inl j)) => colUnit j
  | .inl (.inr (.inr j)) => -colUnit j
  | .inr p => -Matrix.single p.val.1 p.val.2 1

lemma multipliers_hull {n : ℕ} {C M : Mat n} (hM : M ∈ doublyStochastic ℝ (Fin n))
    (hm : IsMaxOn (emissionLikelihood C) (doublyStochastic ℝ (Fin n)) M) :
    gradient C M ∈ positiveHull (gen M) := by
  classical
  by_contra hg
  obtain ⟨F,hgen,hneg⟩ := separate_positiveHull (gen M) hg
  let B : Mat n := fun i j => -F (Matrix.single i j 1)
  have hR (i : Fin n) : F (rowUnit i) = 0 := by
    have h₁ : 0 ≤ F (rowUnit i) := hgen (.inl (.inl (.inl i)))
    have h₂ : 0 ≤ F (-rowUnit i) := hgen (.inl (.inl (.inr i)))
    rw [map_neg] at h₂
    linarith
  have hC (j : Fin n) : F (colUnit j) = 0 := by
    have h₁ : 0 ≤ F (colUnit j) := hgen (.inl (.inr (.inl j)))
    have h₂ : 0 ≤ F (-colUnit j) := hgen (.inl (.inr (.inr j)))
    rw [map_neg] at h₂
    linarith
  have hr (i : Fin n) : ∑ j, B i j = 0 := by
    have he := hR i
    rw [rowUnit_sum, map_sum] at he
    simp [B, Finset.sum_neg_distrib, he]
  have hc (j : Fin n) : ∑ i, B i j = 0 := by
    have he := hC j
    rw [colUnit_sum, map_sum] at he
    simp [B, Finset.sum_neg_distrib, he]
  have hb (i j : Fin n) (h : M i j = 0) : 0 ≤ B i j := by
    have he : 0 ≤ F (-Matrix.single i j 1) := hgen (.inr ⟨(i,j),h⟩)
    simpa [B, map_neg] using he
  have hder := derivative_nonpositive hM hm hr hc hb
  have he := congrArg F (Matrix.matrix_eq_sum_single (gradient C M))
  have hsingle (i j : Fin n) : Matrix.single i j (gradient C M i j) =
      (gradient C M i j) • Matrix.single i j 1 := by simp
  simp_rw [hsingle, map_sum, map_smul, smul_eq_mul] at he
  have htotal : (∑ i, ∑ j, gradient C M i j * B i j) = - F (gradient C M) := by
    simp [B, mul_neg, Finset.sum_neg_distrib, he]
  rw [htotal] at hder
  linarith

lemma extract_multipliers {n : ℕ} {C M : Mat n} (hC : ∀ i j, 0 ≤ C i j)
    (hM : M ∈ doublyStochastic ℝ (Fin n))
    (hm : IsMaxOn (emissionLikelihood C) (doublyStochastic ℝ (Fin n)) M) :
    ∃ α β : Fin n → ℝ, ∀ i j, 0 ≤ α i + β j ∧ C i j = M i j * (α i + β j) := by
  classical
  obtain ⟨w,hw,he⟩ := multipliers_hull hM hm
  let α (i : Fin n) := w (.inl (.inl (.inl i))) - w (.inl (.inl (.inr i)))
  let β (j : Fin n) := w (.inl (.inr (.inl j))) - w (.inl (.inr (.inr j)))
  refine ⟨α,β,fun i j => ?_⟩
  let slack (p : Missing M) := if p.val = (i,j) then w (.inr p) else 0
  have hslack : 0 ≤ ∑ p, slack p := Finset.sum_nonneg fun p _ => by
    dsimp [slack]
    split_ifs <;> simp [hw]
  have heq : gradient C M i j = α i + β j - ∑ p, slack p := by
    have he' := congrArg (fun B : Mat n => B i j) he
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type] at he'
    simp only [Matrix.add_apply, Matrix.sum_apply, gen, Matrix.smul_apply,
      Matrix.neg_apply, smul_eq_mul, rowUnit, colUnit, Matrix.single_apply,
      mul_neg, mul_ite, mul_zero, mul_one, Finset.sum_neg_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, ← Prod.mk_inj] at he'
    dsimp [α, β, slack]
    linarith [he']
  by_cases h : M i j = 0
  · have hc : C i j = 0 := by
      by_contra h'
      exact (supported_positive hM hm i j h').ne' h
    have hg : gradient C M i j = 0 := by simp [gradient, h]
    exact ⟨by linarith, by simp [hc,h]⟩
  · have hs : ∑ p, slack p = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      have h' : p.val ≠ (i,j) := by
        intro he
        have hp : M p.val.1 p.val.2 = 0 := p.property
        rw [he] at hp
        exact h hp
      simp [slack,h']
    rw [hs, sub_zero] at heq
    refine ⟨?_, ?_⟩
    · rw [← heq]
      exact div_nonneg (hC i j) (nonneg_of_mem_doublyStochastic hM)
    · exact (div_eq_iff h).mp heq |>.trans (mul_comm _ _)

lemma log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y - Real.log x ≤ (y-x)/x := by
  rw [← Real.log_div hy.ne' hx.ne']
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  exact h.trans_eq (by field_simp)

lemma optimal_of_multipliers {n : ℕ} {C M : Mat n} (hC : ∀ i j, 0 ≤ C i j)
    (hM : M ∈ doublyStochastic ℝ (Fin n))
    {α β : Fin n → ℝ} (hab : ∀ i j, 0 ≤ α i + β j ∧ C i j = M i j * (α i + β j)) :
    IsMaxOn (emissionLikelihood C) (doublyStochastic ℝ (Fin n)) M := by
  intro N hN
  change emissionLikelihood C N ≤ emissionLikelihood C M
  have hpM (i j : Fin n) (hc : C i j ≠ 0) : 0 < M i j := by
    apply lt_of_le_of_ne (nonneg_of_mem_doublyStochastic hM)
    intro hz
    exact hc (by rw [(hab i j).2, ← hz, zero_mul])
  by_cases hpN : ∀ i j, C i j ≠ 0 → 0 < N i j
  · rw [likelihood_exp hpN, likelihood_exp hpM, Real.exp_le_exp, ← sub_nonpos]
    have hcancel : (∑ i, ∑ j, (α i + β j) * (N i j - M i j)) = 0 := by
      simp only [add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => β j * (N i j - M i j))]
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib,
        sum_row_of_mem_doublyStochastic hN, sum_row_of_mem_doublyStochastic hM,
        sum_col_of_mem_doublyStochastic hN, sum_col_of_mem_doublyStochastic hM,
        sub_self, mul_zero, Finset.sum_const_zero, add_zero]
    calc
      _ = ∑ i, ∑ j, C i j * (Real.log (N i j) - Real.log (M i j)) := by
        simp only [logLikelihood, mul_sub, Finset.sum_sub_distrib]
      _ ≤ ∑ i, ∑ j, gradient C M i j * (N i j - M i j) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        by_cases h : C i j = 0
        · simp [gradient,h]
        · have hh := mul_le_mul_of_nonneg_left (log_tangent (hpM _ _ h) (hpN _ _ h)) (hC i j)
          simpa [gradient, div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc] using hh
      _ ≤ _ := by
        rw [← hcancel]
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        by_cases h : M i j = 0
        · simp only [gradient, h, div_zero, zero_mul, sub_zero]
          exact mul_nonneg (hab i j).1 (nonneg_of_mem_doublyStochastic hN)
        · rw [gradient, (hab i j).2, mul_comm (M i j), mul_div_cancel_right₀ _ h]
  · push Not at hpN
    obtain ⟨i,j,hc,hzero⟩ := hpN
    rw [likelihood_zero hc (hzero.antisymm (nonneg_of_mem_doublyStochastic hN))]
    exact (likelihood_pos hpM).le

theorem update : type_of% @OMA.S_mo_98703.main := by
  intro n C hC
  exact ⟨exists_maximum C hC, fun M hM =>
    ⟨fun h => extract_multipliers hC hM h, fun ⟨α,β,h⟩ => optimal_of_multipliers hC hM h⟩⟩

end OMA.X_mo_98703

theorem OMA.solution : type_of% @OMA.S_mo_98703.main :=
  OMA.X_mo_98703.update
