import OMAStatements.S_mo_35585


open scoped InnerProductSpace
open Set Filter Topology

namespace MO35585

def T : Set ℝ := insert 0 (Set.range fun m : ℕ => 1 / ((m : ℝ) + 1))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def ES (u : ℕ → H) : Set H :=
  {x | (∀ n, ⟪u n, x⟫_ℝ ∈ T) ∧ ∀ y : H, (∀ n, ⟪u n, y⟫_ℝ = 0) → ⟪y, x⟫_ℝ = 0}

/-- Inversion in the unit sphere. -/
noncomputable def inv (y : H) : H := (‖y‖ ^ 2)⁻¹ • y

theorem T_subset_Icc : T ⊆ Icc (0 : ℝ) 1 := by
  rintro t (rfl | ⟨m, rfl⟩)
  · simp
  · have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; linarith

theorem isClosed_T : IsClosed T :=
  (tendsto_one_div_add_atTop_nhds_zero_nat).isCompact_insert_range.isClosed

theorem T_countable : T.Countable :=
  (Set.countable_range _).insert 0

theorem T_next {t : ℝ} (ht : t ∈ T) (ht1 : t < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t' ∈ T, t < t' ∧ t' ≤ t + max t δ := by
  rcases ht with rfl | ⟨m, rfl⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine ⟨1 / ((n:ℝ) + 1), Or.inr ⟨n, rfl⟩, by positivity, ?_⟩
    simp only [zero_add]
    exact le_trans hn.le (le_max_right _ _)
  · -- m ≥ 1 since t < 1
    have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; norm_num at ht1
      · exact h
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine ⟨1 / ((k:ℝ) + 1), Or.inr ⟨k, rfl⟩, ?_, ?_⟩
    · have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      apply one_div_lt_one_div_of_lt (by positivity); linarith
    · have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      refine le_trans ?_ (add_le_add le_rfl (le_max_left _ _))
      push_cast
      rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

theorem isClosed_ES (u : ℕ → H) : IsClosed (ES u) := by
  have h1 : IsClosed {x : H | ∀ n, ⟪u n, x⟫_ℝ ∈ T} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun n => isClosed_T.preimage (continuous_const.inner continuous_id)
  have h2 : IsClosed {x : H | ∀ y : H, (∀ n, ⟪u n, y⟫_ℝ = 0) → ⟪y, x⟫_ℝ = 0} := by
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun y => isClosed_iInter fun _ => ?_
    exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact h1.inter h2

theorem ES_ext {u : ℕ → H} {x y : H} (hx : x ∈ ES u) (hy : y ∈ ES u)
    (h : ∀ n, ⟪u n, x⟫_ℝ = ⟪u n, y⟫_ℝ) : x = y := by
  have hz : ∀ n, ⟪u n, x - y⟫_ℝ = 0 := fun n => by rw [inner_sub_right, h n, sub_self]
  have h1 := hx.2 (x - y) hz
  have h2 := hy.2 (x - y) hz
  have : ⟪x - y, x - y⟫_ℝ = 0 := by rw [inner_sub_right, h1, h2, sub_self]
  rw [real_inner_self_eq_norm_sq] at this
  have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

theorem isTotallyDisconnected_ES (u : ℕ → H) : IsTotallyDisconnected (ES u) := by
  intro S hS hSc
  intro x hx y hy
  apply ES_ext (hS hx) (hS hy)
  intro n
  have hpc : IsPreconnected ((fun z : H => ⟪u n, z⟫_ℝ) '' S) :=
    hSc.image _ (continuous_const.inner continuous_id).continuousOn
  have hsub : ((fun z : H => ⟪u n, z⟫_ℝ) '' S) ⊆ T := by
    rintro _ ⟨z, hz, rfl⟩; exact (hS hz).1 n
  exact T_countable.mono hsub |>.isTotallyDisconnected _ le_rfl hpc
    ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

theorem exists_orthonormal_nat [CompleteSpace H] (h : ¬ FiniteDimensional ℝ H) :
    ∃ u : ℕ → H, Orthonormal ℝ u := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ H
  haveI : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    apply h
    have hfd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
    have hcl : IsClosed ((Submodule.span ℝ (Set.range b) : Submodule ℝ H) : Set H) :=
      Submodule.closed_of_finiteDimensional _
    have htop : Submodule.span ℝ (Set.range b) = ⊤ := by
      rw [← hcl.submodule_topologicalClosure_eq]; exact b.dense_span
    have : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := htop ▸ hfd
    exact Module.Finite.equiv (Submodule.topEquiv)
  exact ⟨b ∘ Infinite.natEmbedding w, b.orthonormal.comp _ (Infinite.natEmbedding w).injective⟩

/-! ## Part B (Erdős' lemma): no nonempty bounded relatively clopen subset. -/

/-- The admissible set of new values of coordinate `n` at the point `x`. -/
def stepSet (u : ℕ → H) (U : Set H) (x : H) (n : ℕ) : Set ℝ :=
  {t | t ∈ T ∧ x + (t - ⟪u n, x⟫_ℝ) • u n ∈ U}

noncomputable def stepT (u : ℕ → H) (U : Set H) (x : H) (n : ℕ) : ℝ := sSup (stepSet u U x n)

noncomputable def stepX (u : ℕ → H) (U : Set H) (x : H) (n : ℕ) : H :=
  x + (stepT u U x n - ⟪u n, x⟫_ℝ) • u n

noncomputable def seqX (u : ℕ → H) (U : Set H) (x0 : H) : ℕ → H
  | 0 => x0
  | n + 1 => stepX u U (seqX u U x0 n) n

lemma stepSet_bdd (u : ℕ → H) (U : Set H) (x : H) (n : ℕ) : BddAbove (stepSet u U x n) :=
  ⟨1, fun _ ht => (T_subset_Icc ht.1).2⟩

lemma isClosed_stepSet (u : ℕ → H) {U : Set H} (hU : IsClosed U) (x : H) (n : ℕ) :
    IsClosed (stepSet u U x n) := by
  apply isClosed_T.inter
  exact hU.preimage (by fun_prop)

lemma stepSet_nonempty {u : ℕ → H} {U : Set H} (hUE : U ⊆ ES u) {x : H} (hx : x ∈ U) (n : ℕ) :
    (stepSet u U x n).Nonempty :=
  ⟨⟪u n, x⟫_ℝ, (hUE hx).1 n, by simpa using hx⟩

lemma stepT_mem {u : ℕ → H} {U : Set H} (hUE : U ⊆ ES u) (hU : IsClosed U) {x : H} (hx : x ∈ U)
    (n : ℕ) : stepT u U x n ∈ stepSet u U x n :=
  (isClosed_stepSet u hU x n).csSup_mem (stepSet_nonempty hUE hx n) (stepSet_bdd u U x n)

lemma seqX_mem {u : ℕ → H} {U : Set H} (hUE : U ⊆ ES u) (hU : IsClosed U) {x0 : H} (hx : x0 ∈ U)
    (n : ℕ) : seqX u U x0 n ∈ U := by
  induction n with
  | zero => exact hx
  | succ n ih => exact (stepT_mem hUE hU ih n).2

lemma inner_step {u : ℕ → H} (hu : Orthonormal ℝ u) (x : H) (c : ℝ) (n k : ℕ) :
    ⟪u k, x + c • u n⟫_ℝ = if k = n then ⟪u k, x⟫_ℝ + c else ⟪u k, x⟫_ℝ := by
  rw [inner_add_right, inner_smul_right, orthonormal_iff_ite.mp hu]
  split_ifs <;> simp

lemma inner_seqX_of_le {u : ℕ → H} (hu : Orthonormal ℝ u) (U : Set H) (x0 : H) {k m : ℕ}
    (h : m ≤ k) : ⟪u k, seqX u U x0 m⟫_ℝ = ⟪u k, x0⟫_ℝ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [seqX, stepX]
    rw [inner_step hu, if_neg (by omega), ih (by omega)]

lemma inner_seqX_of_lt {u : ℕ → H} (hu : Orthonormal ℝ u) (U : Set H) (x0 : H) {k m : ℕ}
    (h : k < m) : ⟪u k, seqX u U x0 m⟫_ℝ = stepT u U (seqX u U x0 k) k := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [seqX, stepX]
    rw [inner_step hu]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · rw [if_neg (by omega), ih h']
    · subst h'; rw [if_pos rfl]; ring

lemma seqX_eq_sum {u : ℕ → H} (hu : Orthonormal ℝ u) (U : Set H) (x0 : H) (n : ℕ) :
    seqX u U x0 n = x0 + ∑ k ∈ Finset.range n,
      (stepT u U (seqX u U x0 k) k - ⟪u k, x0⟫_ℝ) • u k := by
  induction n with
  | zero => simp [seqX]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    simp only [seqX, stepX]
    rw [inner_seqX_of_le hu U x0 le_rfl]

lemma norm_sq_sum {u : ℕ → H} (hu : Orthonormal ℝ u) (d : ℕ → ℝ) (s : Finset ℕ) :
    ‖∑ k ∈ s, d k • u k‖ ^ 2 = ∑ k ∈ s, d k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hu.inner_sum]
  simp [sq]

lemma summable_of_bdd [CompleteSpace H] {u : ℕ → H} (hu : Orthonormal ℝ u) (d : ℕ → ℝ) {C : ℝ}
    (hC : ∀ n, ‖∑ k ∈ Finset.range n, d k • u k‖ ≤ C) : Summable fun k => d k • u k := by
  have hs : Summable fun k => d k ^ 2 := by
    refine summable_of_sum_range_le (c := C ^ 2) (fun k => sq_nonneg _) fun n => ?_
    rw [← norm_sq_sum hu]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC n) 2
  rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs'⟩ := cauchySeq_finset_iff_vanishing_norm.mp
    (summable_iff_cauchySeq_finset.mp hs) (ε ^ 2) (by positivity)
  refine ⟨s, fun t ht => ?_⟩
  have h1 := hs' t ht
  rw [Real.norm_eq_abs, ← norm_sq_sum hu] at h1
  have h2 : ‖∑ i ∈ t, d i • u i‖ ^ 2 < ε ^ 2 := lt_of_abs_lt h1
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h2

theorem erdos_no_bounded_clopen [CompleteSpace H] {u : ℕ → H} (hu : Orthonormal ℝ u)
    {U : Set H} (hUE : U ⊆ ES u) (hUc : IsClosed U)
    (hUo : ∀ x ∈ U, ∃ ε > 0, ∀ y ∈ ES u, dist y x < ε → y ∈ U)
    {R : ℝ} (hR : ∀ x ∈ U, ‖x‖ ≤ R) : U = ∅ := by
  by_contra hne
  obtain ⟨x0, hx0⟩ := Set.nonempty_iff_ne_empty.mpr hne
  set x := seqX u U x0 with hxdef
  set t : ℕ → ℝ := fun k => stepT u U (x k) k with htdef
  have hxU : ∀ n, x n ∈ U := seqX_mem hUE hUc hx0
  have hxsum : ∀ n, x n = x0 + ∑ k ∈ Finset.range n, (t k - ⟪u k, x0⟫_ℝ) • u k :=
    seqX_eq_sum hu U x0
  have hsum : Summable fun k => (t k - ⟪u k, x0⟫_ℝ) • u k := by
    refine summable_of_bdd hu _ (C := 2 * R) fun n => ?_
    have h1 : ∑ k ∈ Finset.range n, (t k - ⟪u k, x0⟫_ℝ) • u k = x n - x0 := by
      rw [hxsum n]; abel
    rw [h1]
    calc ‖x n - x0‖ ≤ ‖x n‖ + ‖x0‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith [hR _ (hxU n), hR _ hx0]
  set xinf := x0 + ∑' k, (t k - ⟪u k, x0⟫_ℝ) • u k with hxinf
  have hlim : Tendsto x atTop (𝓝 xinf) := by
    have := (hsum.hasSum.tendsto_sum_nat).const_add x0
    exact this.congr fun n => (hxsum n).symm
  have hinfU : xinf ∈ U := hUc.mem_of_tendsto hlim (Eventually.of_forall hxU)
  have hcoord : ∀ n, ⟪u n, xinf⟫_ℝ = t n := by
    intro n
    have h1 : Tendsto (fun m => ⟪u n, x m⟫_ℝ) atTop (𝓝 ⟪u n, xinf⟫_ℝ) :=
      tendsto_const_nhds.inner hlim
    have h2 : Tendsto (fun m => ⟪u n, x m⟫_ℝ) atTop (𝓝 (t n)) :=
      tendsto_const_nhds.congr' ((eventually_gt_atTop n).mono fun m hm =>
        (inner_seqX_of_lt hu U x0 hm).symm)
    exact tendsto_nhds_unique h1 h2
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have h := (hu.inner_products_summable xinf).tendsto_atTop_zero
    simp_rw [hcoord, Real.norm_eq_abs, sq_abs] at h
    have h' := h.sqrt
    simp_rw [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h'
    exact (tendsto_zero_iff_abs_tendsto_zero t).mpr h'
  obtain ⟨ε, hε, hεU⟩ := hUo xinf hinfU
  have hev : ∀ᶠ n in atTop, ‖x (n + 1) - xinf‖ < ε / 2 ∧ t n < min (ε / 2) (1 / 2) :=
    ((tendsto_iff_norm_sub_tendsto_zero.mp (hlim.comp (tendsto_add_atTop_nat 1))).eventually
      (gt_mem_nhds (by linarith))).and (ht0.eventually (gt_mem_nhds (by positivity)))
  obtain ⟨n, hn1, hn2⟩ := hev.exists
  have htn : t n ∈ stepSet u U (x n) n := stepT_mem hUE hUc (hxU n) n
  have htn1 : t n < ε / 2 := lt_of_lt_of_le hn2 (min_le_left _ _)
  have htn2 : t n < 1 := by linarith [min_le_right (ε / 2) (1 / 2)]
  obtain ⟨t', ht'T, hlt, hle⟩ := T_next htn.1 htn2 (half_pos hε)
  have hyE : x n + (t' - ⟪u n, x n⟫_ℝ) • u n ∈ ES u := by
    have hxE := hUE (hxU n)
    refine ⟨fun k => ?_, fun z hz => ?_⟩
    · rw [inner_step hu]
      split_ifs with h
      · subst h; simpa using ht'T
      · exact hxE.1 k
    · have hzn : ⟪z, u n⟫_ℝ = 0 := by rw [real_inner_comm]; exact hz n
      rw [inner_add_right, inner_smul_right, hxE.2 z hz, hzn]
      simp
  have hxn1 : x (n + 1) = x n + (t n - ⟪u n, x n⟫_ℝ) • u n := rfl
  have hy' : x n + (t' - ⟪u n, x n⟫_ℝ) • u n = x (n + 1) + (t' - t n) • u n := by
    rw [hxn1, add_assoc, ← add_smul]
    congr 2
    ring
  have hdist : dist (x n + (t' - ⟪u n, x n⟫_ℝ) • u n) xinf < ε := by
    rw [dist_eq_norm, hy', add_sub_right_comm]
    have hmax : max (t n) (ε / 2) = ε / 2 := max_eq_right htn1.le
    calc ‖x (n + 1) - xinf + (t' - t n) • u n‖
        ≤ ‖x (n + 1) - xinf‖ + ‖(t' - t n) • u n‖ := norm_add_le _ _
      _ = ‖x (n + 1) - xinf‖ + (t' - t n) := by
        rw [norm_smul, hu.1 n, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
      _ < ε := by linarith
  have hyU := hεU _ hyE hdist
  have : t' ≤ t n := le_csSup (stepSet_bdd u U (x n) n) ⟨ht'T, hyU⟩
  linarith

/-! ## Final assembly -/

theorem inv_zero' : inv (0 : H) = 0 := by simp [inv]

theorem norm_inv' (y : H) : ‖inv y‖ = ‖y‖⁻¹ := by
  by_cases hy : y = 0
  · simp [hy, inv]
  · have : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [inv, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp

theorem inv_inv' (y : H) : inv (inv y) = y := by
  by_cases hy : y = 0
  · simp [hy, inv]
  · have h0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have h1 := norm_inv' y
    show (‖inv y‖ ^ 2)⁻¹ • inv y = y
    rw [h1, inv, smul_smul]
    have : ((‖y‖⁻¹) ^ 2)⁻¹ * (‖y‖ ^ 2)⁻¹ = 1 := by field_simp
    rw [this, one_smul]

theorem continuousAt_inv' {y : H} (hy : y ≠ 0) : ContinuousAt inv y := by
  unfold inv
  have h0 : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  exact ((continuous_norm.pow 2).continuousAt.inv₀ h0).smul continuousAt_id

theorem continuousOn_inv' {s : Set H} (hs : ∀ y ∈ s, y ≠ 0) : ContinuousOn inv s :=
  fun y hy => (continuousAt_inv' (hs y hy)).continuousWithinAt

theorem norm_ge_two {u : ℕ → H} (hu : Orthonormal ℝ u) {y : H}
    (hy : y - (2:ℝ) • u 0 ∈ ES u) : 2 ≤ ‖y‖ := by
  have h1 : ⟪u 0, y - (2:ℝ) • u 0⟫_ℝ ∈ T := hy.1 0
  have h2 := (T_subset_Icc h1).1
  have h3 : ⟪u 0, y - (2:ℝ) • u 0⟫_ℝ = ⟪u 0, y⟫_ℝ - 2 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu.1 0]; norm_num
  have h4 : ⟪u 0, y⟫_ℝ ≤ ‖u 0‖ * ‖y‖ := real_inner_le_norm _ _
  rw [hu.1 0, one_mul] at h4
  linarith

theorem zero_mem_ES (u : ℕ → H) : (0:H) ∈ ES u :=
  ⟨fun n => by simp [T], fun y _ => by simp⟩

theorem td_pre {u : ℕ → H} (hu : Orthonormal ℝ u) :
    IsTotallyDisconnected (inv ⁻¹' {y : H | y - (2:ℝ) • u 0 ∈ ES u}) := by
  intro S hS hSc
  have hne : ∀ z ∈ S, z ≠ 0 := by
    intro z hz h0
    have := norm_ge_two hu (hS hz)
    rw [h0, inv_zero'] at this; norm_num at this
  have hc : IsPreconnected ((fun y => y - (2:ℝ) • u 0) '' (inv '' S)) :=
    (hSc.image _ (continuousOn_inv' hne)).image _
      (by fun_prop : Continuous fun y : H => y - (2:ℝ) • u 0).continuousOn
  have hsub : (fun y => y - (2:ℝ) • u 0) '' (inv '' S) ⊆ ES u := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact hS hz
  have hss := isTotallyDisconnected_ES u _ hsub hc
  intro a ha b hb
  have := hss ⟨inv a, ⟨a, ha, rfl⟩, rfl⟩ ⟨inv b, ⟨b, hb, rfl⟩, rfl⟩
  have h2 : inv a = inv b := sub_left_injective this
  rw [← inv_inv' a, h2, inv_inv']

theorem aux_conn [CompleteSpace H] {u : ℕ → H} (hu : Orthonormal ℝ u) (P Q : Set H)
    (hP : IsClosed P) (hQ : IsClosed Q)
    (hcov : insert 0 (inv ⁻¹' {y : H | y - (2:ℝ) • u 0 ∈ ES u}) ⊆ P ∪ Q)
    (hdis : insert 0 (inv ⁻¹' {y : H | y - (2:ℝ) • u 0 ∈ ES u}) ∩ (P ∩ Q) = ∅)
    (h0 : (0:H) ∈ P) :
    insert 0 (inv ⁻¹' {y : H | y - (2:ℝ) • u 0 ∈ ES u}) ⊆ P := by
  set C := insert 0 (inv ⁻¹' {y : H | y - (2:ℝ) • u 0 ∈ ES u}) with hC
  have h0Q : (0:H) ∉ Q := fun h => by
    have : (0:H) ∈ C ∩ (P ∩ Q) := ⟨mem_insert _ _, h0, h⟩
    rw [hdis] at this; exact this
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hQ.isOpen_compl 0 h0Q
  set g : H → H := fun x => inv (x + (2:ℝ) • u 0) with hg
  have hne : ∀ x ∈ ES u, x + (2:ℝ) • u 0 ≠ 0 := by
    intro x hx h
    have := norm_ge_two hu (y := x + (2:ℝ) • u 0) (by simpa using hx)
    rw [h] at this; norm_num at this
  have hgc : ∀ x ∈ ES u, ContinuousAt g x := fun x hx =>
    (continuousAt_inv' (hne x hx)).comp (f := fun x : H => x + (2:ℝ) • u 0) (by fun_prop)
  have hgC : ∀ x ∈ ES u, g x ∈ C := by
    intro x hx; apply mem_insert_of_mem
    show inv (inv _) - _ ∈ ES u
    simpa [inv_inv'] using hx
  set U := ES u ∩ g ⁻¹' Q with hUdef
  have hU : U = ∅ := by
    refine erdos_no_bounded_clopen hu inter_subset_left ?_ ?_ (R := 1/r + 2) ?_
    · exact ContinuousOn.preimage_isClosed_of_isClosed
        (fun x hx => (hgc x hx).continuousWithinAt) (isClosed_ES u) hQ
    · intro x hx
      have hxP : g x ∉ P := fun h => by
        have : g x ∈ C ∩ (P ∩ Q) := ⟨hgC x hx.1, h, hx.2⟩
        rw [hdis] at this; exact this
      obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhds_iff.mp
        ((hgc x hx.1).preimage_mem_nhds (hP.isOpen_compl.mem_nhds hxP))
      refine ⟨ε, hε, fun y hy hyx => ⟨hy, ?_⟩⟩
      have h1 : g y ∉ P := hεb (Metric.mem_ball.mpr hyx)
      rcases hcov (hgC y hy) with h | h
      · exact absurd h h1
      · exact h
    · intro x hx
      have h1 : r ≤ ‖g x‖ := by
        by_contra h
        push Not at h
        exact hball (mem_ball_zero_iff.mpr h) hx.2
      have hpos : 0 < ‖x + (2:ℝ) • u 0‖ := norm_pos_iff.mpr (hne x hx.1)
      have h2 : ‖g x‖ = ‖x + (2:ℝ) • u 0‖⁻¹ := norm_inv' _
      rw [h2] at h1
      have h4 : ‖(2:ℝ) • u 0‖ = 2 := by rw [norm_smul, hu.1 0]; norm_num
      have h5 : ‖x‖ ≤ ‖x + (2:ℝ) • u 0‖ + ‖(2:ℝ) • u 0‖ := by
        simpa using norm_sub_le (x + (2:ℝ) • u 0) ((2:ℝ) • u 0)
      have h3 := (le_inv_comm₀ hr hpos).mp h1
      rw [one_div]; linarith
  intro z hz
  rcases hz with rfl | hz
  · exact h0
  · have hx : inv z - (2:ℝ) • u 0 ∈ ES u := hz
    have hgz : g (inv z - (2:ℝ) • u 0) = z := by simp [hg, inv_inv']
    rcases hcov (mem_insert_of_mem _ hz) with h | h
    · exact h
    · have : inv z - (2:ℝ) • u 0 ∈ U := ⟨hx, by simp only [mem_preimage, hgz]; exact h⟩
      rw [hU] at this; exact this.elim

theorem final : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H],
      ¬ FiniteDimensional ℝ H →
      ∃ C : Set H,
        IsClosed C ∧
        IsConnected C ∧
        C.Nontrivial ∧
        ∃ F : ℕ → Set H,
          (∀ n, IsClosed (F n) ∧ IsTotallyDisconnected (F n)) ∧
          C = ⋃ n, F n := by
  intro H _ _ _ _ hfin
  obtain ⟨u, hu⟩ := exists_orthonormal_nat hfin
  set A : Set H := {y : H | y - (2:ℝ) • u 0 ∈ ES u} with hA
  have hAc : IsClosed A := (isClosed_ES u).preimage (by fun_prop)
  have h2 : ∀ y ∈ A, 2 ≤ ‖y‖ := fun y hy => norm_ge_two hu hy
  have hnot0 : ∀ z, inv z ∈ A → z ≠ 0 := by
    intro z hz h; rw [h, inv_zero'] at hz; have := h2 _ hz; norm_num at this
  refine ⟨insert 0 (inv ⁻¹' A), ?_, ?_, ?_,
    fun n => if n = 0 then {0} else inv ⁻¹' (A ∩ Metric.closedBall 0 (n:ℝ)), ?_, ?_⟩
  · have : insert 0 (inv ⁻¹' A) = ({0}ᶜ ∩ inv ⁻¹' Aᶜ)ᶜ := by
      ext z; by_cases hz : z = 0 <;> simp [hz]
    rw [this]
    exact (ContinuousOn.isOpen_inter_preimage (continuousOn_inv' (fun y hy => hy))
      isOpen_compl_singleton hAc.isOpen_compl).isClosed_compl
  · refine ⟨⟨0, mem_insert _ _⟩, ?_⟩
    rw [isPreconnected_iff_subset_of_disjoint_closed]
    intro P Q hP hQ hcov hdis
    by_cases h0 : (0:H) ∈ P
    · exact Or.inl (aux_conn hu P Q hP hQ hcov hdis h0)
    · have h0Q : (0:H) ∈ Q := (hcov (mem_insert _ _)).resolve_left h0
      exact Or.inr (aux_conn hu Q P hQ hP (by rwa [union_comm]) (by rwa [inter_comm Q]) h0Q)
  · refine ⟨0, mem_insert _ _, inv ((2:ℝ) • u 0), mem_insert_of_mem _ ?_, ?_⟩
    · show inv (inv _) - _ ∈ ES u
      rw [inv_inv', sub_self]; exact zero_mem_ES u
    · intro h
      have := congrArg norm h
      rw [norm_inv', norm_smul, hu.1 0] at this; norm_num at this
  · intro n
    dsimp only
    by_cases hn : n = 0
    · rw [if_pos hn]; exact ⟨isClosed_singleton, isTotallyDisconnected_singleton⟩
    · rw [if_neg hn]
      have hnpos : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      refine ⟨?_, fun t ht hc => td_pre hu t (ht.trans fun z hz => hz.1) hc⟩
      have : inv ⁻¹' (A ∩ Metric.closedBall 0 (n:ℝ)) =
          {z : H | 1/(n:ℝ) ≤ ‖z‖} ∩ inv ⁻¹' (A ∩ Metric.closedBall 0 (n:ℝ)) := by
        ext z; constructor
        · intro hz; refine ⟨?_, hz⟩
          have hz0 := hnot0 z hz.1
          have h1 : ‖inv z‖ ≤ n := mem_closedBall_zero_iff.mp hz.2
          rw [norm_inv'] at h1
          have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          rw [inv_le_comm₀ hp hnpos] at h1
          show 1 / (n:ℝ) ≤ ‖z‖
          rwa [one_div]
        · exact fun h => h.2
      rw [this]
      refine ContinuousOn.preimage_isClosed_of_isClosed (continuousOn_inv' ?_)
        (isClosed_le continuous_const continuous_norm) (hAc.inter Metric.isClosed_closedBall)
      intro y hy h
      have hy' : 1 / (n:ℝ) ≤ ‖y‖ := hy
      rw [h, norm_zero] at hy'
      linarith [one_div_pos.mpr hnpos]
  · ext z; simp only [mem_iUnion]; constructor
    · rintro (rfl | hz)
      · exact ⟨0, by simp⟩
      · obtain ⟨m, hm⟩ := exists_nat_ge ‖inv z‖
        refine ⟨m + 1, ?_⟩
        rw [if_neg (Nat.succ_ne_zero m)]
        exact ⟨hz, mem_closedBall_zero_iff.mpr (by push_cast; linarith)⟩
    · rintro ⟨n, hn⟩
      by_cases h : n = 0
      · rw [if_pos h] at hn; rw [mem_singleton_iff.mp hn]; exact mem_insert _ _
      · rw [if_neg h] at hn; exact mem_insert_of_mem _ hn.1

end MO35585

theorem OMA.solution : type_of% @OMA.S_mo_35585.main := MO35585.final
