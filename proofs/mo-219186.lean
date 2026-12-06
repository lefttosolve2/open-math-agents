import OMAStatements.S_mo_219186

/-!
Every tail of a cofinal subnet over finite subsets of the reals and a natural
level has infinitely many distinct indices at some fixed level. At level n the
coordinate vectors have distance 1/(n+1) from zero in the square-root sum metric.
Averaging (n+1)^2 distinct vectors at that level gives distance one. The choice
of these averages can be made separately at every index of a proposed subnet.
-/

open Filter Set
open scoped Topology

namespace ConvexSubnet

/-- The image of a tail under a cofinal map into finite subsets of an uncountable type
cannot be countable, even with an extra natural-number coordinate. -/
theorem tailRange_not_countable {K J : Type*} [Uncountable K]
    [Preorder J] [IsDirectedOrder J] {φ : J → Finset K × ℕ}
    (hφ : Tendsto φ atTop atTop) (j₀ : J) :
    ¬ (φ '' Ici j₀).Countable := by
  classical
  intro hc
  have hu : (⋃ i ∈ φ '' Ici j₀, (↑i.1 : Set K)).Countable :=
    hc.biUnion fun i _ => i.1.countable_toSet
  apply (not_countable_univ : ¬ (univ : Set K).Countable)
  apply hu.mono
  intro k _
  obtain ⟨j, hj, hkj⟩ := exists_le_of_tendsto_atTop hφ j₀ ({k}, 0)
  exact mem_iUnion₂.mpr ⟨φ j, ⟨j, hj, rfl⟩, hkj.1 (Finset.mem_singleton_self k)⟩

/-- Some single level of every cofinal subnet tail contains infinitely many distinct
original indices. This lets the counterexample take large finite averages at one level. -/
theorem exists_infinite_level {K J : Type*} [Uncountable K]
    [Preorder J] [IsDirectedOrder J] {φ : J → Finset K × ℕ}
    (hφ : Tendsto φ atTop atTop) (j₀ : J) :
    ∃ n : ℕ, {i ∈ φ '' Ici j₀ | i.2 = n}.Infinite := by
  classical
  by_contra! h
  have hu : (⋃ n : ℕ, {i ∈ φ '' Ici j₀ | i.2 = n}).Countable :=
    countable_iUnion fun n => (h n).countable
  apply tailRange_not_countable hφ j₀
  apply hu.mono
  intro i hi
  have hi' : i ∈ {j ∈ φ '' Ici j₀ | j.2 = i.2} := ⟨hi, rfl⟩
  exact mem_iUnion_of_mem i.2 hi'

/-- Any infinite level of a subnet tail supplies finite sets of arbitrary cardinality
whose images under the subnet map are distinct. -/
theorem finset_at_level {K J : Type*} [Preorder J] {φ : J → Finset K × ℕ}
    {j₀ : J} {n : ℕ} (hn : {i ∈ φ '' Ici j₀ | i.2 = n}.Infinite) (m : ℕ) :
    ∃ s : Finset J, s.card = m ∧
      (∀ j ∈ s, j₀ ≤ j ∧ (φ j).2 = n) ∧ Set.InjOn φ (s : Set J) := by
  classical
  obtain ⟨t, ht, hcard⟩ := hn.exists_subset_card_eq m
  have hLift (i : {i // i ∈ t}) : ∃ j, j₀ ≤ j ∧ φ j = i.val :=
    (ht i.property).1
  let lift (i : {i // i ∈ t}) : J := Classical.choose (hLift i)
  have hLift_spec (i : {i // i ∈ t}) : j₀ ≤ lift i ∧ φ (lift i) = i.val :=
    Classical.choose_spec (hLift i)
  let embedding : {i // i ∈ t} ↪ J := ⟨lift, by
    intro a b h
    apply Subtype.ext
    simpa only [(hLift_spec _).2] using congrArg φ h⟩
  refine ⟨t.attach.map embedding, by simpa using hcard, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    change j₀ ≤ lift i ∧ (φ (lift i)).2 = n
    exact ⟨(hLift_spec i).1, (hLift_spec i).2 ▸ (ht i.property).2⟩
  · intro j hj j' hj' heq
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨i', _, rfl⟩ := Finset.mem_map.mp hj'
    change φ (lift i) = φ (lift i') at heq
    rw [(hLift_spec i).2, (hLift_spec i').2] at heq
    exact congrArg embedding (Subtype.ext heq)

private noncomputable def mass {A : Type*} (x : A →₀ ℝ) : ℝ :=
  x.sum fun _ r => Real.sqrt |r|

private theorem mass_add_le {A : Type*} (x y : A →₀ ℝ) :
    mass (x + y) ≤ mass x + mass y := by
  classical
  let s := x.support ∪ y.support
  have hsum (f : A →₀ ℝ) (h : f.support ⊆ s) :
      mass f = ∑ i ∈ s, Real.sqrt |f i| :=
    Finsupp.sum_of_support_subset f h _ (fun _ _ => by simp)
  rw [hsum (x + y) Finsupp.support_add,
    hsum x Finset.subset_union_left, hsum y Finset.subset_union_right, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Finsupp.add_apply]
  refine (Real.sqrt_le_sqrt (abs_add_le (x i) (y i))).trans ?_
  have ha := Real.sq_sqrt (abs_nonneg (x i))
  have hb := Real.sq_sqrt (abs_nonneg (y i))
  have hab := Real.sq_sqrt (add_nonneg (abs_nonneg (x i)) (abs_nonneg (y i)))
  have h1 := Real.sqrt_nonneg (|x i| + |y i|)
  have h2 := Real.sqrt_nonneg |x i|
  have h3 := Real.sqrt_nonneg |y i|
  by_contra! h
  have hs := (sq_lt_sq₀ (add_nonneg h2 h3) h1).2 h
  nlinarith [mul_nonneg h2 h3]

private theorem mass_smul {A : Type*} (r : ℝ) (x : A →₀ ℝ) :
    mass (r • x) = Real.sqrt |r| * mass x := by
  classical
  unfold mass
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (fun _ _ => by simp),
    Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finsupp.smul_apply, smul_eq_mul, abs_mul, Real.sqrt_mul (abs_nonneg r)]

private theorem mass_neg {A : Type*} (x : A →₀ ℝ) : mass (-x) = mass x := by
  simpa using mass_smul (-1) x

private noncomputable instance massMetric (A : Type*) : MetricSpace (A →₀ ℝ) where
  dist x y := mass (x - y)
  dist_self x := by simp [mass]
  dist_comm x y := by rw [← neg_sub y x, mass_neg]
  dist_triangle x y z := by
    rw [← sub_add_sub_cancel x y z]
    exact mass_add_le _ _
  eq_of_dist_eq_zero := by
    classical
    intro x y h
    change mass (x - y) = 0 at h
    ext a
    by_contra hne
    have hne' : (x - y) a ≠ 0 := by
      change x a - y a ≠ 0
      exact sub_ne_zero.mpr hne
    have ha : a ∈ (x - y).support := Finsupp.mem_support_iff.mpr hne'
    have hpos : 0 < Real.sqrt |(x - y) a| := Real.sqrt_pos.2 (abs_pos.2 hne')
    have hle : Real.sqrt |(x - y) a| ≤ mass (x - y) := by
      unfold mass Finsupp.sum
      exact Finset.single_le_sum (f := fun i => Real.sqrt |(x - y) i|)
        (fun _ _ => Real.sqrt_nonneg _) ha
    linarith

private instance massTopologicalAddGroup (A : Type*) : IsTopologicalAddGroup (A →₀ ℝ) where
  continuous_add := continuous_iff_continuousAt.2 fun p => by
    apply tendsto_iff_dist_tendsto_zero.2
    have h₁ : Tendsto (fun z : (A →₀ ℝ) × (A →₀ ℝ) => dist z.1 p.1) (𝓝 p) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 continuous_fst.continuousAt
    have h₂ : Tendsto (fun z : (A →₀ ℝ) × (A →₀ ℝ) => dist z.2 p.2) (𝓝 p) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 continuous_snd.continuousAt
    refine squeeze_zero (fun _ => dist_nonneg) ?_ (by simpa using h₁.add h₂)
    intro z
    change mass ((z.1 + z.2) - (p.1 + p.2)) ≤ mass (z.1 - p.1) + mass (z.2 - p.2)
    rw [add_sub_add_comm]
    exact mass_add_le _ _
  continuous_neg := continuous_iff_continuousAt.2 fun x => by
    apply tendsto_iff_dist_tendsto_zero.2
    change Tendsto (fun y => mass (-y - -x)) (𝓝 x) (𝓝 0)
    simp_rw [neg_sub_neg]
    have h : Tendsto (fun y => dist y x) (𝓝 x) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 tendsto_id
    exact h.congr (fun y => dist_comm y x)

private instance massContinuousSMul (A : Type*) : ContinuousSMul ℝ (A →₀ ℝ) where
  continuous_smul := continuous_iff_continuousAt.2 fun p => by
    apply tendsto_iff_dist_tendsto_zero.2
    have ha : Continuous (fun z : ℝ × (A →₀ ℝ) => Real.sqrt |z.1|) := by fun_prop
    have ha' : Tendsto (fun z : ℝ × (A →₀ ℝ) => Real.sqrt |z.1|) (𝓝 p)
        (𝓝 (Real.sqrt |p.1|)) := ha.continuousAt
    have hb : Tendsto (fun z : ℝ × (A →₀ ℝ) => dist z.2 p.2) (𝓝 p) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 continuous_snd.continuousAt
    have hc : Continuous (fun z : ℝ × (A →₀ ℝ) => Real.sqrt |z.1 - p.1|) := by fun_prop
    have hc' : Tendsto (fun z : ℝ × (A →₀ ℝ) => Real.sqrt |z.1 - p.1|) (𝓝 p) (𝓝 0) := by
      have h := hc.continuousAt (x := p)
      change Tendsto _ _ (𝓝 (Real.sqrt |p.1 - p.1|)) at h
      simpa using h
    have hd : Tendsto (fun z : ℝ × (A →₀ ℝ) =>
        Real.sqrt |z.1| * dist z.2 p.2 + Real.sqrt |z.1 - p.1| * mass p.2) (𝓝 p) (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℝ × (A →₀ ℝ) => mass p.2) (𝓝 p) (𝓝 (mass p.2)) :=
        tendsto_const_nhds
      simpa using (ha'.mul hb).add (hc'.mul hconst)
    refine squeeze_zero (fun _ => dist_nonneg) ?_ hd
    intro z
    change mass (z.1 • z.2 - p.1 • p.2) ≤
      Real.sqrt |z.1| * mass (z.2 - p.2) + Real.sqrt |z.1 - p.1| * mass p.2
    have heq : z.1 • z.2 - p.1 • p.2 = z.1 • (z.2 - p.2) + (z.1 - p.1) • p.2 := by
      rw [smul_sub, sub_smul]
      abel
    rw [heq]
    simpa only [mass_smul] using mass_add_le (z.1 • (z.2 - p.2)) ((z.1 - p.1) • p.2)

/-- Distinct coordinate vectors contribute separately to the distance from zero. -/
private theorem mass_sum_single {A B : Type*} {s : Finset B} {φ : B → A} {r : ℝ}
    (hφ : Set.InjOn φ (s : Set B)) :
    mass (∑ j ∈ s, Finsupp.single (φ j) r) = (s.card : ℝ) * Real.sqrt |r| := by
  classical
  let f : A →₀ ℝ := ∑ j ∈ s, Finsupp.single (φ j) r
  have hs : f.support ⊆ s.image φ := by
    intro a ha
    by_contra h
    have hz : f a = 0 := by
      simp only [f, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro j hj
      exact Finsupp.single_eq_of_ne (fun he => h (Finset.mem_image.mpr ⟨j, hj, he.symm⟩))
    exact (Finsupp.mem_support_iff.mp ha) hz
  have he (j : B) (hj : j ∈ s) : f (φ j) = r := by
    simp only [f, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single j]
    · exact Finsupp.single_eq_same
    · intro k hk hkj
      apply Finsupp.single_eq_of_ne
      exact fun heq => hkj (hφ hk hj heq.symm)
    · exact fun h => (h hj).elim
  change mass f = _
  rw [mass, Finsupp.sum_of_support_subset f hs _ (fun _ _ => by simp), Finset.sum_image hφ]
  calc
    (∑ j ∈ s, Real.sqrt |f (φ j)|) = ∑ _j ∈ s, Real.sqrt |r| :=
      Finset.sum_congr rfl fun j hj => by rw [he j hj]
    _ = _ := by simp [nsmul_eq_mul]

private abbrev Index := Finset ℝ × ℕ
private abbrev Vectors := Index →₀ ℝ

private noncomputable def spike (i : Index) : Vectors :=
  Finsupp.single i ((1 / (i.2 + 1 : ℝ)) ^ 2)

private theorem tendsto_spike : Tendsto spike atTop (𝓝 (0 : Vectors)) := by
  apply tendsto_iff_dist_tendsto_zero.2
  have hproj : Tendsto (Prod.snd : Index → ℕ) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun n => ⟨(∅, n), fun _ hi => hi.2⟩
  apply (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hproj |>.congr
  intro i
  have hp : 0 ≤ (i.2 + 1 : ℝ) := by positivity
  change 1 / (i.2 + 1 : ℝ) = mass (spike i - 0)
  simp [spike, mass, Finsupp.sum_single_index, Real.sqrt_sq_eq_abs, abs_of_nonneg hp]

private theorem average_at_distance_one {J : Type*} [Preorder J] [IsDirectedOrder J]
    {φ : J → Index} (hφ : Tendsto φ atTop atTop) (j₀ : J) :
    ∃ s : Finset J, 0 < s.card ∧ (∀ j ∈ s, j₀ ≤ j) ∧
      dist (∑ j ∈ s, (1 / (s.card : ℝ)) • spike (φ j)) 0 = 1 := by
  classical
  obtain ⟨n, hn⟩ := exists_infinite_level hφ j₀
  -- Choose the square of the inverse distance of a spike at this level.
  obtain ⟨s, hcard, hlevel, hinj⟩ := finset_at_level hn ((n + 1) ^ 2)
  refine ⟨s, by rw [hcard]; positivity, fun j hj => (hlevel j hj).1, ?_⟩
  change mass ((∑ j ∈ s, (1 / (s.card : ℝ)) • spike (φ j)) - 0) = 1
  rw [sub_zero]
  have hsum : (∑ j ∈ s, (1 / (s.card : ℝ)) • spike (φ j)) =
      ∑ j ∈ s, Finsupp.single (φ j) ((1 / (s.card : ℝ)) * (1 / (n + 1 : ℝ)) ^ 2) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [spike, (hlevel j hj).2, Finsupp.smul_single, smul_eq_mul]
  rw [hsum, mass_sum_single hinj, hcard]
  push_cast
  have hp : 0 < (n + 1 : ℝ) := by positivity
  have hc : (1 / (n + 1 : ℝ) ^ 2) * (1 / (n + 1 : ℝ)) ^ 2 =
      (1 / (n + 1 : ℝ) ^ 2) ^ 2 := by
    rw [div_pow (1 : ℝ) (n + 1) 2, one_pow, pow_two (1 / (n + 1 : ℝ) ^ 2)]
  rw [hc, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos (by positivity)]
  field_simp

universe u v

/-- The general subnet assertion of MathOverflow 219186 is false. -/
theorem counterexample : ¬ (
    ∀ (V : Type v) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
      (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I]
      (x : I → V) (a : V), Tendsto x atTop (𝓝 a) →
      ∃ (J : Type u) (order : Preorder J) (φ : J → I),
        letI := order
        Nonempty J ∧ IsDirectedOrder J ∧ Monotone φ ∧ Tendsto φ atTop atTop ∧
          ∀ (support : J → Finset J) (weight : J → J → ℝ),
            (∀ i j, j ∈ support i → i ≤ j ∧ 0 ≤ weight i j) →
            (∀ i, ∑ j ∈ support i, weight i j = 1) →
            Tendsto (fun i => ∑ j ∈ support i, weight i j • x (φ j)) atTop (𝓝 a)) := by
  classical
  intro h
  have _ : IsTopologicalAddGroup (ULift.{v} Vectors) :=
    { continuous_add := continuous_uliftUp.comp
        ((continuous_uliftDown.comp continuous_fst).add (continuous_uliftDown.comp continuous_snd))
      continuous_neg := continuous_uliftUp.comp (continuous_uliftDown.neg) }
  have _ : ContinuousSMul ℝ (ULift.{v} Vectors) := ⟨
    continuous_uliftUp.comp (continuous_fst.smul (continuous_uliftDown.comp continuous_snd))⟩
  have hIndex : Tendsto (ULift.down : ULift.{u} Index → Index) atTop atTop :=
    tendsto_atTop_atTop.2 fun i => ⟨ULift.up i, fun _ hi => hi⟩
  let liftSpike (i : ULift.{u} Index) : ULift.{v} Vectors := ULift.up (spike i.down)
  have hSpike : Tendsto liftSpike atTop (𝓝 0) :=
    (continuous_uliftUp.tendsto 0).comp (tendsto_spike.comp hIndex)
  obtain ⟨J, order, φ, hj⟩ := h (ULift.{v} Vectors) (ULift.{u} Index) liftSpike 0 hSpike
  let _ := order
  obtain ⟨hJ, hdJ, _, hφ, hconv⟩ := hj
  have _ := hJ
  have _ := hdJ
  choose s hpos htail hdist using average_at_distance_one (hIndex.comp hφ)
  have hweights (i j : J) (hj : j ∈ s i) : i ≤ j ∧ 0 ≤ 1 / ((s i).card : ℝ) :=
    ⟨htail i j hj, by positivity⟩
  have hsum (i : J) : (∑ _j ∈ s i, (1 / ((s i).card : ℝ))) = 1 := by
    have hp : (0 : ℝ) < (s i).card := by exact_mod_cast hpos i
    simp [nsmul_eq_mul, hp.ne']
  have hlimLift := hconv s (fun i _ => 1 / (s i).card) hweights hsum
  have hlim : Tendsto (fun i => ∑ j ∈ s i, (1 / ((s i).card : ℝ)) • spike (φ j).down)
      atTop (𝓝 (0 : Vectors)) := by
    let down : ULift.{v} Vectors ≃ₗ[ℝ] Vectors := ULift.moduleEquiv
    have hc : Continuous down := continuous_uliftDown
    have hlim := (hc.tendsto (0 : ULift.{v} Vectors)).comp hlimLift
    change Tendsto (fun i => down (∑ j ∈ s i, (1 / ((s i).card : ℝ)) • liftSpike (φ j)))
      atTop (𝓝 (0 : Vectors)) at hlim
    refine hlim.congr fun i => ?_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    rfl
  obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.1 hlim 1 zero_lt_one).exists
  change dist (∑ j ∈ s i, (1 / ((s i).card : ℝ)) • spike (φ j).down) 0 < 1 at hi
  have heq := hdist i
  simp only [Function.comp_apply] at heq
  rw [heq] at hi
  exact lt_irrefl _ hi

end ConvexSubnet

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219186.main) :=
  ConvexSubnet.counterexample
