import OMAStatements.S_mo_126682
import Mathlib

/-!
Disproof of the affirmative universal reading of MO 126682.
Counterexample: X = l^1(N), Y = R, and A = the operators T with T(e_n) -> 0 along a free
ultrafilter U. A is norm closed of codimension 1. The SOT-continuous map from Cantor space
sending S to the functional x -> sum over S of x_n pulls A back to {S | complement of S in U},
which is not Baire measurable (a tail flip swaps it with its complement), hence A is not SOT-Borel.
-/

open Filter Set Topology

namespace OMA.D_mo_126682

/-- The set of `S : ℕ → Bool` whose false-set lies in the hyperfilter. -/
def W : Set (ℕ → Bool) := {S | {n | S n = false} ∈ hyperfilter ℕ}

def flp (n : ℕ) (S : ℕ → Bool) : ℕ → Bool := fun k => if k < n then S k else !S k

lemma flp_flp (n : ℕ) : Function.LeftInverse (flp n) (flp n) := by
  intro S; funext k; unfold flp; split_ifs <;> simp

lemma flp_cont (n : ℕ) : Continuous (flp n) := by
  refine continuous_pi fun k => ?_
  unfold flp
  split_ifs
  · exact continuous_apply k
  · exact (continuous_of_discreteTopology (f := fun b : Bool => !b)).comp
      (continuous_apply (A := fun _ : ℕ => Bool) k)

lemma flp_open (n : ℕ) : IsOpenMap (flp n) := by
  intro s hs
  rw [image_eq_preimage_of_inverse (flp_flp n) (flp_flp n)]
  exact hs.preimage (flp_cont n)

lemma tail_mem (n : ℕ) : {k : ℕ | n ≤ k} ∈ hyperfilter ℕ := by
  apply mem_hyperfilter_of_finite_compl
  refine (Set.finite_lt_nat n).subset ?_
  intro k hk; simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hk; exact hk

lemma flp_mem_W (n : ℕ) (S : ℕ → Bool) : flp n S ∈ W ↔ S ∉ W := by
  have key : {k | flp n S k = false} ∈ hyperfilter ℕ ↔ {k | S k = false}ᶜ ∈ hyperfilter ℕ := by
    constructor
    · intro h
      refine mem_of_superset (inter_mem h (tail_mem n)) ?_
      rintro k ⟨hk1, hk2⟩
      simp only [mem_ofPred_eq, flp] at hk1 hk2
      simp only [mem_compl_iff, mem_ofPred_eq]
      rw [if_neg (by omega)] at hk1
      simpa using hk1
    · intro h
      refine mem_of_superset (inter_mem h (tail_mem n)) ?_
      rintro k ⟨hk1, hk2⟩
      simp only [mem_ofPred_eq, flp] at hk2 ⊢
      simp only [mem_compl_iff, mem_ofPred_eq] at hk1
      rw [if_neg (by omega)]
      simpa using hk1
  simp only [W, mem_ofPred_eq]
  rw [key, Ultrafilter.compl_mem_iff_notMem]

def cyl (n : ℕ) (S0 : ℕ → Bool) : Set (ℕ → Bool) := {S | ∀ k < n, S k = S0 k}

lemma cyl_open (n : ℕ) (S0 : ℕ → Bool) : IsOpen (cyl n S0) := by
  have : cyl n S0 = ⋂ k ∈ Finset.range n, (fun S : ℕ → Bool => S k) ⁻¹' {S0 k} := by
    ext S; simp [cyl]
  rw [this]
  exact isOpen_biInter_finset fun k _ => (isOpen_discrete _).preimage (continuous_apply k)

lemma flp_cyl (n : ℕ) (S0 S : ℕ → Bool) : flp n S ∈ cyl n S0 ↔ S ∈ cyl n S0 := by
  simp only [cyl, mem_ofPred_eq, flp]
  constructor
  · intro h k hk; have := h k hk; rwa [if_pos hk] at this
  · intro h k hk; rw [if_pos hk]; exact h k hk

lemma not_meagre_open {C : Set (ℕ → Bool)} (hC : IsOpen C) (hne : C.Nonempty) :
    ¬ IsMeagre C := by
  intro h
  have hd : Dense Cᶜ := dense_of_mem_residual h
  obtain ⟨x, hx1, hx2⟩ := hd.inter_open_nonempty C hC hne
  exact hx2 hx1

lemma cyl_inter_not_meagre (n : ℕ) (S0 : ℕ → Bool) : ¬ IsMeagre (cyl n S0 ∩ W) := by
  intro h
  have h2 : IsMeagre (cyl n S0 ∩ Wᶜ) := by
    have := h.preimage_of_isOpenMap (flp_cont n) (flp_open n)
    convert this using 1
    ext S
    simp only [mem_inter_iff, mem_compl_iff, mem_preimage, flp_cyl, flp_mem_W]
  apply not_meagre_open (cyl_open n S0) ⟨S0, fun k _ => rfl⟩
  have : cyl n S0 = (cyl n S0 ∩ W) ∪ (cyl n S0 ∩ Wᶜ) := by
    rw [← inter_union_distrib_left, union_compl_self, inter_univ]
  rw [this]
  exact h.union h2

lemma cyl_diff_not_meagre (n : ℕ) (S0 : ℕ → Bool) : ¬ IsMeagre (cyl n S0 ∩ Wᶜ) := by
  intro h
  apply cyl_inter_not_meagre n S0
  have := h.preimage_of_isOpenMap (flp_cont n) (flp_open n)
  convert this using 1
  ext S
  simp only [mem_inter_iff, mem_compl_iff, mem_preimage, flp_cyl, flp_mem_W]
  tauto

lemma W_not_baire : ¬ BaireMeasurableSet W := by
  intro hW
  obtain ⟨u, hu, hWu⟩ := hW.residualEq_isOpen
  rcases u.eq_empty_or_nonempty with he | ⟨S0, hS0⟩
  · subst he
    apply cyl_inter_not_meagre 0 (fun _ => true)
    refine IsMeagre.mono inter_subset_right ?_
    unfold IsMeagre
    filter_upwards [hWu] with S hS
    change (S ∈ W) = (S ∈ (∅ : Set (ℕ → Bool))) at hS
    simp only [mem_empty_iff_false, eq_iff_iff, iff_false] at hS
    exact hS
  · obtain ⟨I, v, hv, hsub⟩ := isOpen_pi_iff.1 hu S0 hS0
    set n := I.sup id + 1
    have hcyl : cyl n S0 ⊆ u := by
      intro S hS
      apply hsub
      intro k hk
      have hkn : k < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
      rw [hS k hkn]
      exact (hv k hk).2
    apply cyl_diff_not_meagre n S0
    unfold IsMeagre
    filter_upwards [hWu] with S hS
    intro ⟨h1, h2⟩
    simp only [mem_compl_iff] at h2
    have : S ∈ u := hcyl h1
    change (S ∈ W) = (S ∈ u) at hS
    rw [hS] at h2
    exact h2 this


abbrev X := lp (fun _ : ℕ => ℝ) 1

lemma one_toReal : (1 : ENNReal).toReal = 1 := by simp

lemma summ (x : X) : Summable fun n => ‖x n‖ := by
  have := (memℓp_gen_iff (p := 1) (by simp)).1 (lp.memℓp x)
  simpa using this

lemma norm_eq (x : X) : ‖x‖ = ∑' n, ‖x n‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp

instance sepX : TopologicalSpace.SeparableSpace X := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hs : TopologicalSpace.IsSeparable
      (Submodule.span ℝ (range fun n : ℕ => lp.single (E := fun _ : ℕ => ℝ) 1 n (1 : ℝ)) : Set X) :=
    (countable_range _).isSeparable.span
  refine hs.closure.mono ?_
  intro f _
  refine mem_closure_of_tendsto (lp.hasSum_single (by simp) f) (Eventually.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun n _ => ?_
  have : lp.single (E := fun _ : ℕ => ℝ) 1 n (f n) = f n • lp.single (E := fun _ : ℕ => ℝ) 1 n (1 : ℝ) := by
    ext k
    simp only [lp.single_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases h : k = n
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

def g (S : ℕ → Bool) (x : X) (n : ℕ) : ℝ := if S n then x n else 0

lemma g_le (S : ℕ → Bool) (x : X) (n : ℕ) : ‖g S x n‖ ≤ ‖x n‖ := by
  unfold g; split_ifs <;> simp

lemma g_summ (S : ℕ → Bool) (x : X) : Summable (g S x) :=
  Summable.of_norm_bounded (summ x) (g_le S x)

noncomputable def cl (S : ℕ → Bool) : X →ₗ[ℝ] ℝ where
  toFun x := ∑' n, g S x n
  map_add' x y := by
    rw [← (g_summ S x).tsum_add (g_summ S y)]
    congr 1; funext n; simp only [g, lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' r x := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← tsum_mul_left]
    congr 1; funext n; simp only [g, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp

noncomputable def c (S : ℕ → Bool) : X →L[ℝ] ℝ :=
  (cl S).mkContinuous 1 fun x => by
    rw [one_mul, norm_eq]
    exact (norm_tsum_le_tsum_norm (g_summ S x).norm).trans
      ((g_summ S x).norm.tsum_le_tsum (g_le S x) (summ x))

lemma c_apply (S : ℕ → Bool) (x : X) : c S x = ∑' n, g S x n := rfl

def e (n : ℕ) : X := lp.single 1 n (1 : ℝ)

lemma norm_e (n : ℕ) : ‖e n‖ = 1 := by
  unfold e; rw [lp.norm_single (by norm_num)]; simp

lemma c_e (S : ℕ → Bool) (n : ℕ) : c S (e n) = if S n then 1 else 0 := by
  rw [c_apply, tsum_eq_single n]
  · simp [g, e]
  · intro k hk
    simp [g, e, Pi.single_eq_of_ne hk]

lemma c_cont : Continuous[_, OMA.S_mo_126682.sot ℝ X ℝ] c := by
  refine continuous_induced_rng.2 (continuous_pi fun x => ?_)
  change Continuous fun S => ∑' n, g S x n
  refine continuous_tsum (fun n => ?_) (summ x) (fun n S => g_le S x n)
  have : (fun S : ℕ → Bool => g S x n) = (fun b : Bool => if b then x n else 0) ∘ (fun S => S n) := by
    funext S; rfl
  rw [this]
  exact continuous_of_discreteTopology.comp (continuous_apply (A := fun _ : ℕ => Bool) n)

noncomputable def U : Filter ℕ := (hyperfilter ℕ : Filter ℕ)

noncomputable def A : Submodule ℝ (X →L[ℝ] ℝ) where
  carrier := {T | Tendsto (fun n => T (e n)) U (𝓝 0)}
  add_mem' {a b} ha hb := by
    simp only [mem_ofPred_eq, add_apply] at *
    simpa using ha.add hb
  zero_mem' := by simp [tendsto_const_nhds]
  smul_mem' r a ha := by
    simp only [mem_ofPred_eq, smul_apply, smul_eq_mul] at *
    simpa using ha.const_mul r

lemma A_closed : IsClosed (A : Set (X →L[ℝ] ℝ)) := by
  refine isClosed_of_closure_subset fun T hT => ?_
  change Tendsto _ _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨b, hb, hTb⟩ := Metric.mem_closure_iff.1 hT (ε / 2) (by linarith)
  have hb' : Tendsto (fun n => b (e n)) U (𝓝 0) := hb
  filter_upwards [Metric.tendsto_nhds.1 hb' (ε / 2) (by linarith)] with n hn
  rw [dist_zero_right] at hn ⊢
  have h1 : ‖(T - b) (e n)‖ ≤ ‖T - b‖ * ‖e n‖ := (T - b).le_opNorm _
  rw [norm_e, mul_one, ← dist_eq_norm] at h1
  rw [sub_apply] at h1
  calc ‖T (e n)‖ = ‖(T (e n) - b (e n)) + b (e n)‖ := by ring_nf
    _ ≤ ‖T (e n) - b (e n)‖ + ‖b (e n)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

lemma exists_lim (T : X →L[ℝ] ℝ) : ∃ r : ℝ, Tendsto (fun n => T (e n)) U (𝓝 r) := by
  have hK : IsCompact (Metric.closedBall (0 : ℝ) ‖T‖) := isCompact_closedBall 0 _
  obtain ⟨r, -, hr⟩ := hK.ultrafilter_le_nhds
    (Ultrafilter.map (fun n => T (e n)) (hyperfilter ℕ)) (by
      rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      refine univ_mem' fun n => ?_
      simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right]
      simpa [norm_e] using T.le_opNorm (e n))
  exact ⟨r, hr⟩

lemma A_fin : FiniteDimensional ℝ ((X →L[ℝ] ℝ) ⧸ A) := by
  let T0 := c (fun _ => true)
  have hT0 : ∀ n, T0 (e n) = 1 := fun n => by simp [T0, c_e]
  refine Module.Finite.of_surjective (LinearMap.toSpanSingleton ℝ _ (A.mkQ T0)) ?_
  intro q
  obtain ⟨T, rfl⟩ := A.mkQ_surjective q
  obtain ⟨r, hr⟩ := exists_lim T
  refine ⟨r, ?_⟩
  simp only [LinearMap.toSpanSingleton_apply, ← LinearMap.map_smul]
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  change Tendsto _ _ _
  simp only [sub_apply, smul_apply, hT0, smul_eq_mul,
    mul_one]
  have := (tendsto_const_nhds (x := r) (f := U)).sub hr
  rwa [sub_self] at this

lemma c_mem_A (S : ℕ → Bool) : c S ∈ A ↔ {n | S n = false} ∈ hyperfilter ℕ := by
  change Tendsto _ _ _ ↔ _
  simp only [c_e]
  constructor
  · intro h
    have := Metric.tendsto_nhds.1 h (1 / 2) (by norm_num)
    refine mem_of_superset this fun n hn => ?_
    simp only [mem_ofPred_eq] at hn ⊢
    cases hS : S n
    · rfl
    · rw [hS] at hn; norm_num at hn
  · intro h
    refine tendsto_const_nhds.congr' ?_
    refine mem_of_superset h fun n hn => ?_
    simp only [mem_ofPred_eq] at hn ⊢
    rw [hn]; rfl


lemma pre_borel {α β : Type} [TopologicalSpace α] (tb : TopologicalSpace β) (f : α → β)
    (hf : Continuous[_, tb] f) (s : Set β) (hs : @MeasurableSet β (@borel β tb) s) :
    @MeasurableSet α (borel α) (f ⁻¹' s) := by
  letI := tb
  letI : MeasurableSpace β := borel β
  haveI : BorelSpace β := ⟨rfl⟩
  letI : MeasurableSpace α := borel α
  haveI : BorelSpace α := ⟨rfl⟩
  exact hf.measurable hs

end OMA.D_mo_126682

open OMA.D_mo_126682 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126682.main) := by
  intro h
  have hA := h ℝ X ℝ A A_closed A_fin
  have hpre := pre_borel (OMA.S_mo_126682.sot ℝ X ℝ) c c_cont _ hA
  have hW : c ⁻¹' (A : Set (X →L[ℝ] ℝ)) = W := by
    ext S; exact c_mem_A S
  rw [hW] at hpre
  have hm : MeasurableSet W := by
    rw [BorelSpace.measurable_eq (α := ℕ → Bool)]; exact hpre
  exact W_not_baire hm.baireMeasurableSet
