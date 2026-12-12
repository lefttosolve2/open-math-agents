import OMAReductions.R_mo_245516_R1

/-!
## A compact selection criterion using finite rows

Develops the finite-row idea of desk note 924695. The row vectors
may change completely with the level. Their coordinate estimates have
slack tending to zero. The compact sets bound individual columns only.
A dense list of approximation targets and a countable open-ball cover
of the punctured space encode respectively fundamentalness and totality.
Every test at one level concerns a finite set of column indices.

The moving-span step is independent of basis existence. Its usual
compactness proof bounds each coefficient by twice the norm of the
approximant and extracts a convergent subsequence in the resulting box.
-/


-- Reduction mo-245516.R1.H2.R1 of step mo-245516.R1.H2
-- Credit: @vovakirdan

namespace OMA.R_mo_245516_R1_H2_R1

open Set Filter Topology
open scoped Classical

/-- Closedness under convergence of the columns, for a uniformly
well-conditioned finite span. No bound on witnesses is part of the input. -/
def H1 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
    ∀ (s : Finset ℕ) (v : X) (r : ℝ) (y : ℕ → ℕ → X) (x : ℕ → X),
    Tendsto y atTop (𝓝 x) →
    (∀ᶠ n in atTop,
      (∀ a : ℕ → ℝ, ∀ i ∈ s, |a i| ≤ 2 * ‖∑ j ∈ s, a j • y n j‖) ∧
      ∃ a : ℕ → ℝ, ‖v - ∑ j ∈ s, a j • y n j‖ ≤ r) →
    ∃ a : ℕ → ℝ, ‖v - ∑ j ∈ s, a j • x j‖ ≤ r

/-- Finite rows with uniform column compactness and two countable schedules.
Only the tests up to n have to hold on the row selected at level n. -/
def H2 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X], ¬ FiniteDimensional ℝ X →
    ∃ (K : ℕ → Set X) (d z : ℕ → X) (r : ℕ → ℝ) (m : ℕ → ℕ)
      (L : ℕ → ℕ → Finset ℕ),
      (∀ i, IsCompact (K i)) ∧ DenseRange d ∧
      (∀ v : X, v ≠ 0 → ∃ j, ‖z j - v‖ < r j) ∧
      ∀ n : ℕ, ∃ y : ℕ → X, (∀ i, y i ∈ K i) ∧
        (∀ i ≤ n, ‖y i‖ = 1) ∧
        (∀ s : Finset ℕ, (∀ i ∈ s, i ≤ n) →
          ∀ a : ℕ → ℝ, ∀ i ∈ s, |a i| ≤ (1+1/((n:ℝ)+1)) * ‖∑ j ∈ s, a j • y j‖) ∧
        (∀ j ≤ n, ∀ k ≤ n, ∃ a : ℕ → ℝ, ‖d j - ∑ i ∈ L j k, a i • y i‖ ≤ 1/((k:ℝ)+1)) ∧
        (∀ j ≤ n, ∀ s : Finset ℕ, (∀ i ∈ s, m j ≤ i ∧ i ≤ n) →
          ∀ a : ℕ → ℝ, r j ≤ ‖z j - ∑ i ∈ s, a i • y i‖)

lemma eventually_contains (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ i ∈ s, i ≤ φ n :=
  s.eventually_all.mpr (fun i _ => hφ.tendsto_atTop.eventually_ge_atTop i)

lemma sum_limit {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {y : ℕ → ℕ → X} {x : ℕ → X} (h : Tendsto y atTop (𝓝 x))
    (s : Finset ℕ) (c : ℕ → ℝ) :
    Tendsto (fun n => ∑ i ∈ s, c i • y n i) atTop (𝓝 (∑ i ∈ s, c i • x i)) := by
  apply tendsto_finsetSum
  intro i _
  exact tendsto_const_nhds.smul (tendsto_pi_nhds.mp h i)

/-- The coordinate bound at the limit gives all affine separation tests. -/
lemma separation {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : ℕ → X) (est : ∀ (s : Finset ℕ) (c : ℕ → ℝ), ∀ i ∈ s, |c i| ≤ ‖∑ j ∈ s, c j • x j‖)
    (i : ℕ) (p : ℕ →₀ ℝ) (hp : p i = 0) :
    1 ≤ ‖x i - p.sum (fun j a => a • x j)‖ := by
  let c := fun j => if j = i then (1:ℝ) else -p j
  have hn : i ∉ p.support := fun h => (Finsupp.mem_support_iff.mp h) hp
  have h := est (insert i p.support) c i (Finset.mem_insert_self _ _)
  have he : ∑ j ∈ p.support, c j • x j = -p.sum (fun j a => a • x j) := by
    unfold Finsupp.sum
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have ne : j ≠ i := fun e => hn (e ▸ hj)
    simp [c,ne]
  rw [Finset.sum_insert hn,he] at h
  simpa only [c,if_true,abs_one,one_smul,sub_eq_add_neg] using h

/-- Conversely the row schedules lose no generality. For the tail tests
use every pair consisting of a dense center and one coordinate functional,
taking the norm of the evaluation at the center as its radius. -/
theorem schedules_of_basis (basis : type_of% @OMA.S_mo_245516.main) : H2 := by
  intro X _ _ _ _ inf
  obtain ⟨x,f,sp,bi,separates,unit⟩ := basis X inf
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq X
  have contract (i : ℕ) (u : X) : ‖f i u‖ ≤ ‖u‖ := by
    simpa only [(unit i).2,one_mul] using (f i).le_opNorm u
  let z := fun j : ℕ => d j.unpair.1
  let r := fun j : ℕ => ‖f j.unpair.2 (z j)‖
  let m := fun j : ℕ => j.unpair.2 + 1
  have cover (v : X) (hv : v ≠ 0) : ∃ j, ‖z j - v‖ < r j := by
    have nonzero : ∃ i, f i v ≠ 0 := by
      by_contra! h
      exact hv (separates v h)
    obtain ⟨i,hi⟩ := nonzero
    have pos := norm_pos_iff.mpr hi
    obtain ⟨k,hk⟩ := hd.exists_dist_lt v (half_pos pos)
    rw [dist_eq_norm] at hk
    have lim := contract i (v-d k)
    rw [map_sub] at lim
    refine ⟨Nat.pair k i,?_⟩
    simp only [r,z,Nat.unpair_pair]
    rw [norm_sub_rev]
    linarith [norm_sub_norm_le (f i v) (f i (d k))]
  have approx (j k : ℕ) :
      ∃ s : Finset ℕ, ∃ a : ℕ → ℝ, ‖d j - ∑ i ∈ s, a i • x i‖ ≤ 1/((k:ℝ)+1) := by
    obtain ⟨w,hw,near⟩ := Metric.mem_closure_iff.mp (sp (d j)) _ (by positivity : 0 < 1/((k:ℝ)+1))
    obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
    rw [dist_eq_norm] at near
    exact ⟨c.support,c,near.le⟩
  choose L a good using approx
  refine ⟨fun i => {x i},d,z,r,m,L,fun _ => isCompact_singleton,hd,cover,?_⟩
  intro n
  refine ⟨x,fun _ => Set.mem_singleton _,fun i _ => (unit i).1,?_,
    fun j _ k _ => ⟨a j k,good j k⟩,?_⟩
  · intro s _ c i hi
    have h := contract i (∑ j ∈ s, c j • x j)
    have hval : f i (∑ j ∈ s, c j • x j) = c i := by
      rw [map_sum,Finset.sum_eq_single_of_mem i hi]
      · simp [bi]
      · intro j _ hj
        simp [bi,Ne.symm hj]
    rw [hval,Real.norm_eq_abs] at h
    exact h.trans (le_mul_of_one_le_left (norm_nonneg _) (by simp; positivity))
  · intro j _ s hs c
    have hz : f j.unpair.2 (∑ i ∈ s, c i • x i) = 0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      have ne : j.unpair.2 ≠ i := Nat.ne_of_lt (show j.unpair.2 < i from (hs i hi).1)
      simp [bi,ne]
    have h := contract j.unpair.2 (z j - ∑ i ∈ s, c i • x i)
    rwa [map_sub,hz,sub_zero] at h

theorem main : H1 → H2 → OMA.R_mo_245516_R1.H2 := by
  intro moving rows X _ _ _ _ infinite
  obtain ⟨K,d,z,r,m,L,compact,dense,cover,levels⟩ := rows X infinite
  choose y box unit stab approx tail using levels
  have prod : IsCompact {x : ℕ → X | ∀ i, x i ∈ K i} := isCompact_pi_infinite compact
  obtain ⟨x,_,φ,hφ,conv⟩ := prod.tendsto_subseq (x:=y) box
  have norm_one (i : ℕ) : ‖x i‖ = 1 := by
    have h := (tendsto_pi_nhds.mp conv i).norm
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
      ((hφ.tendsto_atTop.eventually_ge_atTop i).mono fun n hn => (unit _ i hn).symm))
  have estimate (s : Finset ℕ) (c : ℕ → ℝ) (i : ℕ) (hi : i ∈ s) :
      |c i| ≤ ‖∑ j ∈ s, c j • x j‖ := by
    have lim : Tendsto (fun n => 1 + 1/((φ n:ℝ)+1)) atTop (𝓝 1) := by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        hφ.tendsto_atTop).const_add (1:ℝ)
    have h := lim.mul (sum_limit conv s c).norm
    rw [one_mul] at h
    apply ge_of_tendsto h
    filter_upwards [eventually_contains φ hφ s] with n hn
    exact stab (φ n) s hn c i hi
  have fundamental : Dense (Submodule.span ℝ (range x) : Set X) := by
    have targets (j : ℕ) (k : ℕ) :
        ∃ a : ℕ → ℝ, ‖d j - ∑ i ∈ L j k, a i • x i‖ ≤ 1/((k:ℝ)+1) := by
      apply moving X (L j k) (d j) _ (y ∘ φ) x conv
      filter_upwards [eventually_contains φ hφ (L j k), hφ.tendsto_atTop.eventually_ge_atTop j,
        hφ.tendsto_atTop.eventually_ge_atTop k] with n hn jn kn
      refine ⟨?_,approx (φ n) j jn k kn⟩
      intro c i hi
      apply le_trans (stab (φ n) _ hn c i hi)
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
        (show (1:ℝ) ≤ (φ n:ℝ)+1 by simp)
      rw [div_one] at h
      linarith
    have incl : range d ⊆ closure (Submodule.span ℝ (range x) : Set X) := by
      rintro _ ⟨j,rfl⟩
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨a,ha⟩ := targets j k
      refine ⟨∑ i ∈ L j k, a i • x i,?_,by rw [dist_eq_norm]; exact ha.trans_lt hk⟩
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span (mem_range_self i)))
    exact fun v => closure_minimal incl isClosed_closure (dense v)
  have total (v : X) (hv : ∀ n : ℕ,
      v ∈ (Submodule.span ℝ (x '' Set.Ici n)).topologicalClosure) : v = 0 := by
    by_contra ne
    obtain ⟨j,hj⟩ := cover v ne
    have lower : (Submodule.span ℝ (x '' Set.Ici (m j)) : Set X) ⊆
        {w : X | r j ≤ ‖z j - w‖} := by
      intro w hw
      obtain ⟨a,ha,rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).mp hw
      rw [Finsupp.linearCombination_apply]
      apply ge_of_tendsto (tendsto_const_nhds.sub (sum_limit conv a.support a)).norm
      filter_upwards [eventually_contains φ hφ a.support,hφ.tendsto_atTop.eventually_ge_atTop j]
        with n hn hjn
      apply tail (φ n) j hjn a.support _ a
      intro i hi
      refine ⟨?_,hn i hi⟩
      by_contra h
      exact (Finsupp.mem_support_iff.mp hi) ((Finsupp.mem_supported' ℝ _).mp ha i h)
    have last : r j ≤ ‖z j - v‖ :=
      closure_minimal lower (isClosed_le continuous_const (continuous_const.sub continuous_id).norm)
        (hv (m j))
    exact hj.not_ge last
  refine ⟨{x},isCompact_singleton,?_,?_⟩
  · intro w hw
    rw [Set.mem_singleton_iff.mp hw]
    exact ⟨fundamental,norm_one,total⟩
  · intro F _
    refine ⟨x,Set.mem_singleton _,?_⟩
    intro p _ hp
    exact p.2.2.property.2.le.trans (separation x estimate p.1 p.2.1 hp)

end OMA.R_mo_245516_R1_H2_R1
