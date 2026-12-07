import OMAStatements.S_mo_239768
import Mathlib

section
open Filter Topology
open scoped ENNReal

private abbrev LInf := lp (fun _ : ℕ => ℝ) ⊤
private abbrev L1 := lp (fun _ : ℕ => ℝ) 1

private def c0Sub : Subspace ℝ LInf where
  carrier := {x : LInf | Tendsto (x : ℕ → ℝ) atTop (nhds 0)}
  zero_mem' := by show Tendsto (fun n : ℕ => (0 : LInf) n) atTop (nhds 0); simp
  add_mem' hx hy := by
    have h := hx.add hy; rw [add_zero] at h
    exact h.congr fun n => by simp [lp.coeFn_add]
  smul_mem' c _ hx := by
    have h := hx.const_mul c; rw [mul_zero] at h
    exact h.congr fun n => by simp [lp.coeFn_smul]

private lemma isClosed_c0Sub : IsClosed (c0Sub : Set LInf) :=
  closure_subset_iff_isClosed.mp fun x hx => Metric.tendsto_atTop.2 fun ε hε => by
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : dist (x n) (y n) ≤ dist x y := by rw [dist_eq_norm, dist_eq_norm]; simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) n
    linarith [dist_triangle (x n) (y n) 0, hN n hn]

private def c0 : Type := c0Sub
private noncomputable instance : NormedAddCommGroup c0 := inferInstanceAs (NormedAddCommGroup c0Sub)
private noncomputable instance : NormedSpace ℝ c0 := inferInstanceAs (NormedSpace ℝ c0Sub)
private instance : CompleteSpace c0 := isClosed_c0Sub.completeSpace_coe
private def c0ToLInf (x : c0) : LInf := Subtype.val (p := fun y : LInf => y ∈ c0Sub) x

private noncomputable def eC0 (n : ℕ) : c0 :=
  (⟨lp.single (E := fun _ : ℕ => ℝ) ⊤ n (1 : ℝ),
    tendsto_atTop_of_eventually_const (i₀ := n + 1) fun k hk => by simp [lp.single_apply, Pi.single_eq_of_ne (by omega : k ≠ n)]⟩ : c0Sub)

private lemma eC0_apply (n k : ℕ) : c0ToLInf (eC0 n) k = if k = n then 1 else 0 := by
  by_cases h : k = n <;> simp [c0ToLInf, eC0, lp.single_apply, h]

private lemma sum_eC0_apply (s : Finset ℕ) (a : ℕ → ℝ) (k : ℕ) :
    c0ToLInf (∑ n ∈ s, a n • eC0 n) k = if k ∈ s then a k else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [c0ToLInf]; rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    change (a i • c0ToLInf (eC0 i) + c0ToLInf (∑ n ∈ s, a n • eC0 n)) k = _
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih, eC0_apply]
    by_cases h : k = i <;> simp [h, hi]

private lemma not_finDim_c0 : ¬ FiniteDimensional ℝ c0 := fun _ => by
  have hli : LinearIndependent ℝ eC0 := by
    classical
    rw [linearIndependent_iff']; intro s g hg j hj
    have h0 : c0ToLInf (∑ n ∈ s, g n • eC0 n) j = 0 := by rw [hg]; rfl
    rwa [sum_eC0_apply, if_pos hj] at h0
  exact not_lt_of_ge (by simpa [Cardinal.mk_nat] using hli.cardinal_le_rank) (Module.rank_lt_aleph0 ℝ c0)

private lemma sum_abs_dual_le (φ : StrongDual ℝ c0) (s : Finset ℕ) :
    ∑ n ∈ s, ‖φ (eC0 n)‖ ^ (1 : ℝ≥0∞).toReal ≤ ‖φ‖ := by
  let a : ℕ → ℝ := fun n => if 0 ≤ φ (eC0 n) then 1 else -1
  have hsum : ∑ n ∈ s, ‖φ (eC0 n)‖ ^ (1 : ℝ≥0∞).toReal = φ (∑ n ∈ s, a n • eC0 n) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, smul_eq_mul]; simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, a]
    by_cases h : 0 ≤ φ (eC0 n)
    · rw [if_pos h, abs_of_nonneg h, one_mul]
    · rw [if_neg h, abs_of_neg (not_le.mp h), neg_one_mul]
  have hnorm : ‖∑ n ∈ s, a n • eC0 n‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun k => by
    change ‖c0ToLInf (∑ n ∈ s, a n • eC0 n) k‖ ≤ 1
    rw [sum_eC0_apply]; split_ifs <;> simp [a]; split_ifs <;> norm_num
  rw [hsum]
  exact ((Real.le_norm_self _).trans (φ.le_opNorm _)).trans ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg φ)).trans_eq (mul_one _))

private noncomputable def c0DualToL1 : StrongDual ℝ c0 →ₗᵢ[ℝ] L1 where
  toLinearMap :=
    { toFun := fun φ => ⟨fun n => φ (eC0 n), memℓp_gen' (C := ‖φ‖) (sum_abs_dual_le φ)⟩
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  norm_map' φ := by
    let y : L1 := ⟨fun n => φ (eC0 n), memℓp_gen' (C := ‖φ‖) (sum_abs_dual_le φ)⟩
    change ‖y‖ = ‖φ‖
    refine le_antisymm (lp.norm_le_of_forall_sum_le (by simp) (norm_nonneg φ) fun s => by
        rw [ENNReal.toReal_one, Real.rpow_one]; simpa [y] using sum_abs_dual_le φ s)
      (ContinuousLinearMap.opNorm_le_bound φ (norm_nonneg y) fun x => ?_)
    have hps : Tendsto (fun N => ∑ n ∈ Finset.range N, (c0ToLInf x n) • eC0 n) atTop (nhds x) :=
      Metric.tendsto_atTop.2 fun ε hε => by
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (Subtype.property (p := fun z : LInf => z ∈ c0Sub) x) (ε / 2) (by positivity)
        refine ⟨N₀, fun N hN => ?_⟩; rw [dist_eq_norm]
        have hle : ‖(∑ n ∈ Finset.range N, (c0ToLInf x n) • eC0 n) - x‖ ≤ ε / 2 :=
          lp.norm_le_of_forall_le (by positivity) fun k => by
            change ‖c0ToLInf (∑ n ∈ Finset.range N, (c0ToLInf x n) • eC0 n) k - c0ToLInf x k‖ ≤ ε / 2
            rw [sum_eC0_apply]; simp only [Finset.mem_range]
            split_ifs with hk
            · simp; positivity
            · have h := hN₀ k (le_trans hN (not_lt.mp hk)); simpa [Real.dist_eq, c0ToLInf, norm_neg] using h.le
        linarith
    refine le_of_tendsto ((φ.continuous.tendsto x |>.comp hps).norm) (Eventually.of_forall fun N => ?_)
    change ‖φ (∑ n ∈ Finset.range N, (c0ToLInf x n) • eC0 n)‖ ≤ ‖y‖ * ‖x‖
    rw [map_sum]
    calc ‖∑ n ∈ Finset.range N, φ ((c0ToLInf x n) • eC0 n)‖
        ≤ ∑ n ∈ Finset.range N, ‖φ ((c0ToLInf x n) • eC0 n)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, ‖x‖ * ‖y n‖ := Finset.sum_le_sum fun n _ => by
          rw [map_smul, norm_smul]; exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero (c0ToLInf x) n) (norm_nonneg _)
      _ = ‖x‖ * ∑ n ∈ Finset.range N, ‖y n‖ ^ (1 : ℝ≥0∞).toReal := by rw [← Finset.mul_sum]; simp
      _ ≤ ‖x‖ * ‖y‖ ^ (1 : ℝ≥0∞).toReal := mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow (by simp) y _) (norm_nonneg _)
      _ = ‖y‖ * ‖x‖ := by simp [mul_comm]

private lemma norm_L1 (x : L1) : ‖x‖ = ∑' n, |x n| := by simpa [Real.norm_eq_abs] using lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal) x
private lemma sum_abs_L1 (x : L1) : Summable (fun n => |x n|) := by simpa [Real.norm_eq_abs] using (lp.memℓp x).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)

private lemma L1_tail (x : L1) (N : ℕ) : ∑' n, (if N ≤ n then |x n| else 0) = ‖x‖ - ∑ n ∈ Finset.range N, |x n| := by
  have h1 : Summable (fun n => if n < N then |x n| else 0) :=
    summable_of_ne_finset_zero (s := Finset.range N) fun n hn => if_neg (by simpa [Finset.mem_range] using hn)
  have h2 : Summable (fun n => if N ≤ n then |x n| else 0) :=
    (sum_abs_L1 x).of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> simp [abs_nonneg])
  have hsum : (∑' n, if n < N then |x n| else 0) + (∑' n, if N ≤ n then |x n| else 0) = ‖x‖ := by
    rw [← h1.tsum_add h2, norm_L1]; congr 1; ext n; by_cases h : n < N <;> simp [h, not_le.mpr, not_lt.mp]
  have hfin : (∑' n, if n < N then |x n| else 0) = ∑ n ∈ Finset.range N, |x n| := by
    rw [tsum_eq_sum (s := Finset.range N) fun n hn => if_neg (by simpa [Finset.mem_range] using hn)]
    exact Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_range.mp hn)
  linarith

private noncomputable def ratToL1 (q : ℕ →₀ ℚ) : L1 :=
  ⟨fun n => (q n : ℝ), memℓp_gen (summable_of_ne_finset_zero (s := q.support) fun n hn => by simp [Finsupp.notMem_support_iff.mp hn])⟩

private instance : TopologicalSpace.SeparableSpace L1 := by
  refine ⟨⟨Set.range ratToL1, Set.countable_range _, Metric.dense_iff.2 fun x ε hε => ?_⟩⟩
  have hs := sum_abs_L1 x
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (norm_L1 x ▸ hs.hasSum.tendsto_sum_nat) (ε / 2) (by positivity)
  have htail : ‖x‖ - ∑ n ∈ Finset.range N, |x n| < ε / 2 := by
    have hd := hN N le_rfl; rw [Real.dist_eq] at hd; linarith [abs_lt.mp hd]
  choose qf hqf using fun n : ℕ => show ∃ q : ℚ, |x n - (q : ℝ)| < ε / (2 * (N + 1 : ℝ)) from by
    have : 0 < ε / (2 * (N + 1 : ℝ)) := by positivity
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x n - ε / (2 * (N + 1 : ℝ)) < x n + ε / (2 * (N + 1 : ℝ)) by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  let q : ℕ →₀ ℚ := Finsupp.onFinset (Finset.range N) (fun n => if n < N then qf n else 0) (fun _ hn => by by_contra h; simp only [Finset.mem_range] at h; exact hn (if_neg h))
  refine ⟨ratToL1 q, ?_, Set.mem_range_self q⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, norm_L1]
  have hsub := sum_abs_L1 (x - ratToL1 q)
  have h1 : Summable (fun n => if n < N then |(x - ratToL1 q) n| else 0) :=
    summable_of_ne_finset_zero (s := Finset.range N) fun n hn => if_neg (by simpa [Finset.mem_range] using hn)
  have h2 : Summable (fun n => if N ≤ n then |(x - ratToL1 q) n| else 0) :=
    hsub.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> simp [abs_nonneg])
  have hsp : ∑' n, |(x - ratToL1 q) n| = (∑ n ∈ Finset.range N, |x n - (qf n : ℝ)|) + ∑' n, (if N ≤ n then |x n| else 0) := by
    rw [show (fun n => |(x - ratToL1 q) n|) = fun n => (if n < N then |(x - ratToL1 q) n| else 0) + (if N ≤ n then |(x - ratToL1 q) n| else 0) from
      funext fun n => by by_cases h : n < N <;> simp [h, not_le.mpr, not_lt.mp], h1.tsum_add h2]
    congr 1
    · rw [tsum_eq_sum (s := Finset.range N) fun n hn => if_neg (by simpa [Finset.mem_range] using hn)]
      exact Finset.sum_congr rfl fun n hn => by have hlt := Finset.mem_range.mp hn; rw [if_pos hlt, lp.coeFn_sub, Pi.sub_apply]; simp [hlt, ratToL1, q]
    · congr 1; ext n; split_ifs with hn
      · rw [lp.coeFn_sub, Pi.sub_apply]; simp [not_lt.mpr hn, ratToL1, q]
      · rfl
  have hf : ∑ n ∈ Finset.range N, |x n - (qf n : ℝ)| ≤ (N : ℝ) * (ε / (2 * (N + 1 : ℝ))) :=
    (Finset.sum_le_sum fun n _ => (hqf n).le).trans_eq (by simp)
  have hflt : (N : ℝ) * (ε / (2 * (N + 1 : ℝ))) < ε / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rw [hsp, L1_tail]; linarith

private lemma sep_of_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace (StrongDual ℝ E)] :
    TopologicalSpace.SeparableSpace E := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ E)
  choose x hxn hxv using fun n : ℕ => show ∃ x : E, ‖x‖ ≤ 1 ∧ ‖d n‖ / 2 ≤ ‖d n x‖ from by
    by_cases h0 : d n = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    · have hp : 0 < ‖d n‖ := norm_pos_iff.mpr h0
      by_contra hnot; push Not at hnot
      have hle : ‖d n‖ ≤ ‖d n‖ / 2 := ContinuousLinearMap.opNorm_le_bound (d n) (by positivity) fun y => by
        by_cases hy : y = 0
        · simp [hy]
        · have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy
          have hlt := hnot (‖y‖⁻¹ • y) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyp.ne'])
          rw [map_smul, norm_smul, norm_inv, norm_norm] at hlt; linarith [(inv_mul_lt_iff₀ hyp).mp hlt]
      linarith
  let F : Subspace ℝ E := (Submodule.span ℝ (Set.range x)).topologicalClosure
  have hFtop : F = ⊤ := by
    by_contra hne
    have ⟨e, he⟩ : ∃ e : E, e ∉ F := by by_contra h; push Not at h; exact hne (Submodule.eq_top_iff'.mpr h)
    obtain ⟨Φ, u, hFu, hue⟩ := geometric_hahn_banach_closed_point F.convex (Submodule.span ℝ (Set.range x)).isClosed_topologicalClosure he
    have hFz : ∀ y ∈ F, Φ y = 0 := fun y hy => by
      by_contra hnz; have := hFu _ (F.smul_mem ((u + 1) / Φ y) hy)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hnz] at this; linarith
    have hu : 0 < u := by simpa using hFu 0 F.zero_mem
    have hΦp : 0 < ‖Φ‖ := norm_pos_iff.mpr fun h0 => by rw [h0] at hue; simp at hue; linarith
    let Ψ : StrongDual ℝ E := ‖Φ‖⁻¹ • Φ
    have hΨn : ‖Ψ‖ = 1 := by simp [Ψ, norm_smul, inv_mul_cancel₀ hΦp.ne']
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hd Ψ (1 / 4) (by norm_num)
    rw [dist_eq_norm] at hn
    have hdn : 3 / 4 < ‖d n‖ := by linarith [(abs_sub_le_iff.mp (abs_norm_sub_norm_le Ψ (d n))).1]
    have hxF : x n ∈ F := Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self n))
    have hlt : ‖d n (x n)‖ < 1 / 4 := by
      rw [show d n (x n) = (d n - Ψ) (x n) by simp [Ψ, hFz (x n) hxF]]
      calc ‖(d n - Ψ) (x n)‖ ≤ ‖d n - Ψ‖ * ‖x n‖ := (d n - Ψ).le_opNorm _
        _ ≤ ‖d n - Ψ‖ * 1 := by gcongr; exact hxn n
        _ = ‖Ψ - d n‖ := by rw [mul_one, norm_sub_rev]
        _ < 1 / 4 := hn
    linarith [hxv n]
  let lc : (ℕ →₀ ℚ) → E := fun c => c.sum fun n q => (q : ℝ) • x n
  refine ⟨⟨Set.range lc, Set.countable_range _, Metric.dense_iff.2 fun e ε hε => ?_⟩⟩
  obtain ⟨y, hy, hey⟩ := Metric.mem_closure_iff.mp (show e ∈ (F : Set E) by rw [hFtop]; trivial) (ε / 2) (by positivity)
  obtain ⟨r, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  choose qf hqf using fun n : ℕ => show ∃ q : ℚ, |r n - (q : ℝ)| < ε / (2 * (r.support.card + 1 : ℝ) * (‖x n‖ + 1)) from by
    let δ := ε / (2 * (r.support.card + 1 : ℝ) * (‖x n‖ + 1))
    have : 0 < δ := by positivity
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show r n - δ < r n + δ by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  let c : ℕ →₀ ℚ := Finsupp.onFinset r.support (fun n => if n ∈ r.support then qf n else 0) (fun _ hn => by by_contra h; exact hn (if_neg h))
  refine ⟨lc c, ?_, Set.mem_range_self c⟩
  have hcs : c.support ⊆ r.support := fun n hn => by
    by_contra h; exact (Finsupp.mem_support_iff.mp hn) (by simp [c, Finsupp.notMem_support_iff.mp h])
  have hsum : (r.sum fun n a => a • x n) - lc c = ∑ n ∈ r.support, (r n - (qf n : ℝ)) • x n := by
    dsimp [lc]; rw [Finsupp.sum_of_support_subset c hcs _ (fun _ _ => by simp), Finsupp.sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n hn => by rw [sub_smul]; simp [c, Finsupp.mem_support_iff.mp hn]
  have hd2 : dist (r.sum fun n a => a • x n) (lc c) < ε / 2 := by
    rw [dist_eq_norm, hsum]
    calc ‖∑ n ∈ r.support, (r n - (qf n : ℝ)) • x n‖
        ≤ ∑ n ∈ r.support, |r n - (qf n : ℝ)| * ‖x n‖ := (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ∑ _n ∈ r.support, ε / (2 * (r.support.card + 1 : ℝ)) := Finset.sum_le_sum fun n _ => by
          have hp : (0 : ℝ) < ‖x n‖ + 1 := by positivity
          calc |r n - (qf n : ℝ)| * ‖x n‖ ≤ (ε / (2 * (r.support.card + 1 : ℝ) * (‖x n‖ + 1))) * (‖x n‖ + 1) :=
                mul_le_mul (hqf n).le (by linarith) (norm_nonneg _) (by positivity)
            _ = _ := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hp.ne']
      _ = (r.support.card : ℝ) * (ε / (2 * (r.support.card + 1 : ℝ))) := by simp
      _ < ε / 2 := by rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rw [Metric.mem_ball, dist_comm]; linarith [dist_triangle e (r.sum fun n a => a • x n) (lc c)]

private noncomputable def l1Dual (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1) : StrongDual ℝ L1 :=
  have hmul (z : L1) : Summable (fun n => ‖b n * z n‖) :=
    (sum_abs_L1 z).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
      rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_mul_of_nonneg_right (hb n) (abs_nonneg _)).trans_eq (one_mul _)
  LinearMap.mkContinuous
    { toFun := fun z => ∑' n, b n * z n
      map_add' := fun z1 z2 => by simp only [lp.coeFn_add, Pi.add_apply, mul_add]; exact (hmul z1).of_norm.tsum_add (hmul z2).of_norm
      map_smul' := fun c z => by simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [show (fun n => b n * (c * z n)) = fun n => c * (b n * z n) from funext fun _ => by ring, tsum_mul_left] }
    1 fun z => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      calc ‖∑' n, b n * z n‖ ≤ ∑' n, ‖b n * z n‖ := norm_tsum_le_tsum_norm (hmul z)
        _ ≤ ∑' n, |z n| := (hmul z).tsum_le_tsum (fun n => by rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_mul_of_nonneg_right (hb n) (abs_nonneg _)).trans_eq (one_mul _)) (sum_abs_L1 z)
        _ = ‖z‖ := (norm_L1 z).symm

private lemma schur_L1 (u : ℕ → L1) (hw : ∀ ψ : StrongDual ℝ L1, Tendsto (fun k => ψ (u k)) atTop (nhds 0)) :
    Tendsto (fun k => ‖u k‖) atTop (nhds 0) := by
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hcoord (n : ℕ) : Tendsto (fun k => u k n) atTop (nhds 0) := by
    let b : ℕ → ℝ := fun m => if m = n then 1 else 0
    have hb : ∀ m, |b m| ≤ 1 := fun m => by by_cases h : m = n <;> simp [b, h]
    simpa only [show (fun k => l1Dual b hb (u k)) = fun k => u k n from funext fun k => by
      change (∑' m, b m * u k m) = u k n; rw [tsum_eq_single n (fun m hm => by simp [b, hm])]; simp [b]] using hw (l1Dual b hb)
  have hstep (pK M : ℕ) : ∃ p : ℕ × ℕ, pK < p.1 ∧ M < p.2 ∧ ε ≤ ‖u p.1‖ ∧
      ∑ n ∈ Finset.range M, |u p.1 n| < ε / 5 ∧ ‖u p.1‖ - ∑ n ∈ Finset.range p.2, |u p.1 n| < ε / 5 := by
    have hpre : Tendsto (fun k => ∑ n ∈ Finset.range M, |u k n|) atTop (nhds 0) := by
      simpa using tendsto_finsetSum (Finset.range M) fun n _ => (hcoord n).abs
    obtain ⟨K0, hK0⟩ := Metric.tendsto_atTop.mp hpre (ε / 5) (by positivity)
    obtain ⟨k, hk, hdk⟩ := hfreq (max K0 (pK + 1))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdk
    have hfr := hK0 k (le_trans (le_max_left _ _) hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hfr
    have hs := sum_abs_L1 (u k)
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp (norm_L1 (u k) ▸ hs.hasSum.tendsto_sum_nat) (ε / 5) (by positivity)
    let N := max N0 (M + 1)
    have htl := hN0 N (le_max_left _ _); rw [Real.dist_eq] at htl
    exact ⟨(k, N), by omega, by omega, hdk, hfr, by linarith [abs_lt.mp htl]⟩
  choose ns hns using hstep
  let st : ℕ → ℕ × ℕ := Nat.rec (ns 0 0) fun _ p => ns p.1 p.2
  let k : ℕ → ℕ := fun j => (st j).1; let N : ℕ → ℕ := fun j => (st j).2
  let M : ℕ → ℕ := fun j => if j = 0 then 0 else N (j - 1)
  have hp : ∀ j, M j < N j ∧ ε ≤ ‖u (k j)‖ ∧ ∑ n ∈ Finset.range (M j), |u (k j) n| < ε / 5 ∧
      ‖u (k j)‖ - ∑ n ∈ Finset.range (N j), |u (k j) n| < ε / 5 := fun j => by
    cases j with | zero => exact (hns 0 0).2 | succ j => exact (hns (st j).1 (st j).2).2
  have hks : StrictMono k := strictMono_nat_of_lt_succ fun j => (hns (st j).1 (st j).2).1
  have hNs : StrictMono N := strictMono_nat_of_lt_succ fun j => (hns (st j).1 (st j).2).2.1
  have hNg : ∀ j, j < N j := fun j => by induction j with | zero => exact (hp 0).1 | succ j ih => exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (hNs (Nat.lt_succ_self j))
  let idx (n : ℕ) := Nat.find (⟨n, hNg n⟩ : ∃ j, n < N j)
  have hidx : ∀ j n, M j ≤ n → n < N j → idx n = j := fun j n hMn hnN => by
    have hle : idx n ≤ j := Nat.find_min' ⟨n, hNg n⟩ hnN
    by_contra hne; cases j with
    | zero => omega
    | succ j =>
      have := hNs.monotone (Nat.lt_succ_iff.mp (lt_of_le_of_ne hle hne))
      have hsp : n < N (idx n) := Nat.find_spec (⟨n, hNg n⟩ : ∃ j, n < N j)
      change N j ≤ n at hMn; omega
  let b : ℕ → ℝ := fun n => if 0 ≤ u (k (idx n)) n then 1 else -1
  have hb : ∀ n, |b n| ≤ 1 := fun n => by by_cases h : 0 ≤ u (k (idx n)) n <;> simp [b, h]
  have hlo : ∀ j, ε / 5 < l1Dual b hb (u (k j)) := fun j => by
    change ε / 5 < ∑' n, b n * u (k j) n
    have hz := sum_abs_L1 (u (k j))
    have hbu (n : ℕ) : |b n * u (k j) n| ≤ |u (k j) n| := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (hb n) (abs_nonneg _)).trans_eq (one_mul _)
    have h1 : Summable (fun n => if n < M j then b n * u (k j) n else 0) :=
      summable_of_ne_finset_zero (s := Finset.range (M j)) fun n hn => if_neg (by simpa [Finset.mem_range] using hn)
    have h2 : Summable (fun n => if M j ≤ n ∧ n < N j then b n * u (k j) n else 0) :=
      summable_of_ne_finset_zero (s := Finset.Ico (M j) (N j)) fun n hn => if_neg (by simpa [Finset.mem_Ico] using hn)
    have h3n : Summable (fun n => ‖if N j ≤ n then b n * u (k j) n else 0‖) :=
      hz.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by split_ifs; exact hbu n; simp [abs_nonneg]
    have hsp : (∑' n, b n * u (k j) n) = (∑' n, if n < M j then b n * u (k j) n else 0) +
        (∑' n, if M j ≤ n ∧ n < N j then b n * u (k j) n else 0) + (∑' n, if N j ≤ n then b n * u (k j) n else 0) := by
      rw [← h1.tsum_add h2, ← (h1.add h2).tsum_add h3n.of_norm]; congr 1; ext n
      have := (hp j).1
      by_cases h1' : n < M j
      · simp [h1', show ¬(M j ≤ n ∧ n < N j) by omega, show ¬N j ≤ n by omega]
      · by_cases h2' : n < N j
        · simp [h1', not_lt.mp h1', h2', not_le.mpr h2']
        · simp [h1', h2', not_lt.mp h2']
    have hp1 : -(∑ n ∈ Finset.range (M j), |u (k j) n|) ≤ ∑' n, if n < M j then b n * u (k j) n else 0 := by
      rw [tsum_eq_sum (s := Finset.range (M j)) fun n hn => if_neg (by simpa [Finset.mem_range] using hn), ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun n hn => by rw [if_pos (Finset.mem_range.mp hn)]; linarith [(abs_le.mp (hbu n)).1]
    have hp2 : (∑' n, if M j ≤ n ∧ n < N j then b n * u (k j) n else 0) =
        (∑ n ∈ Finset.range (N j), |u (k j) n|) - ∑ n ∈ Finset.range (M j), |u (k j) n| := by
      rw [tsum_eq_sum (s := Finset.Ico (M j) (N j)) fun n hn => if_neg (by simpa [Finset.mem_Ico] using hn)]
      have hc : ∑ n ∈ Finset.Ico (M j) (N j), (if M j ≤ n ∧ n < N j then b n * u (k j) n else 0) = ∑ n ∈ Finset.Ico (M j) (N j), |u (k j) n| :=
        Finset.sum_congr rfl fun n hn => by
          have hm := Finset.mem_Ico.mp hn; rw [if_pos hm]; simp only [b, hidx j n hm.1 hm.2]
          by_cases h : 0 ≤ u (k j) n
          · rw [if_pos h, abs_of_nonneg h, one_mul]
          · rw [if_neg h, abs_of_neg (not_le.mp h), neg_one_mul]
      rw [hc]; linarith [Finset.sum_range_add_sum_Ico (fun n => |u (k j) n|) (hp j).1.le]
    have hp3 : -(∑' n, if N j ≤ n then |u (k j) n| else 0) ≤ ∑' n, if N j ≤ n then b n * u (k j) n else 0 := by
      have hts : Summable (fun n => if N j ≤ n then |u (k j) n| else 0) :=
        hz.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun _ => by split_ifs <;> simp [abs_nonneg])
      have habs : |∑' n, if N j ≤ n then b n * u (k j) n else 0| ≤ ∑' n, if N j ≤ n then |u (k j) n| else 0 :=
        (norm_tsum_le_tsum_norm h3n).trans (h3n.tsum_le_tsum (fun n => by split_ifs; exact hbu n; simp) hts)
      linarith [(abs_le.mp habs).1]
    rw [L1_tail] at hp3; obtain ⟨_, hnm, hfr, htl⟩ := hp j; linarith
  linarith [ge_of_tendsto ((hw (l1Dual b hb)).comp hks.tendsto_atTop) (Eventually.of_forall fun j => (hlo j).le)]

private lemma isRefl_iso {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : Y ≃ₗᵢ[ℝ] Z) (hY : OMA.S_mo_239768.IsReflexive Y) : OMA.S_mo_239768.IsReflexive Z := fun Ψ => by
  let cs : StrongDual ℝ Y →L[ℝ] StrongDual ℝ Z := LinearMap.mkContinuous
    { toFun := fun g => g.comp e.symm.toLinearIsometry.toContinuousLinearMap
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp } 1 fun g => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun z => (g.le_opNorm _).trans_eq (by congr 1; exact e.symm.norm_map z)
  obtain ⟨y, hy⟩ := hY (Ψ.comp cs)
  refine ⟨e y, ?_⟩; ext g
  have h1 := congrArg (fun T : StrongDual ℝ (StrongDual ℝ Y) => T (g.comp e.toLinearIsometry.toContinuousLinearMap)) hy
  change (g.comp e.toLinearIsometry.toContinuousLinearMap) y = Ψ (cs (g.comp e.toLinearIsometry.toContinuousLinearMap)) at h1
  rwa [show cs (g.comp e.toLinearIsometry.toContinuousLinearMap) = g by ext z; simp [cs]] at h1

private lemma main_disproof : ¬ (type_of% @OMA.S_mo_239768.main) := fun hmain => by
  obtain ⟨Y, hinf, hRefl⟩ := hmain c0 not_finDim_c0
  let f : Y →ₗᵢ[ℝ] L1 := { toLinearMap := c0DualToL1.toLinearMap.comp Y.subtype, norm_map' := fun y => c0DualToL1.norm_map y.1 }
  let Y1 : Subspace ℝ L1 := LinearMap.range f.toLinearMap
  let e : Y ≃ₗᵢ[ℝ] Y1 := { LinearEquiv.ofInjective f.toLinearMap (fun _ _ h => Subtype.ext (c0DualToL1.injective h)) with norm_map' := f.norm_map }
  have hinf1 : ¬ FiniteDimensional ℝ Y1 := fun _ => hinf (Module.Finite.equiv e.symm.toLinearEquiv)
  have hRefl1 : OMA.S_mo_239768.IsReflexive Y1 := isRefl_iso e hRefl
  haveI : SecondCountableTopology L1 := UniformSpace.secondCountable_of_separable L1
  haveI : TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ Y1)) := by
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Y1
    exact ⟨⟨Set.range (NormedSpace.inclusionInDoubleDual ℝ Y1 ∘ d), Set.countable_range _, hRefl1.denseRange.comp hd (NormedSpace.inclusionInDoubleDual ℝ Y1).continuous⟩⟩
  haveI : TopologicalSpace.SeparableSpace (StrongDual ℝ Y1) := sep_of_dual (E := StrongDual ℝ Y1)
  choose nv hnv hd using fun l : List Y1 => show ∃ x : Y1, ‖x‖ = 1 ∧ ∀ y ∈ l, (1 / 2 : ℝ) ≤ ‖x - y‖ from by
    let F : Subspace ℝ Y1 := Submodule.span ℝ {y : Y1 | y ∈ l}
    have hFf : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ (List.finite_toSet l)
    have hFp : ∃ w : Y1, w ∉ F := by by_contra h; push Not at h; exact hinf1 (Module.Finite.equiv (LinearEquiv.ofTop F (Submodule.eq_top_iff'.mpr h)))
    obtain ⟨x0, _, h1, h2⟩ := riesz_lemma_of_lt_one F.closed_of_finiteDimensional hFp (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨x0, h1, fun y hy => h2 y (Submodule.subset_span hy)⟩
  let sq : ℕ → List Y1 := Nat.rec [] fun _ l => nv l :: l
  let v : ℕ → Y1 := fun k => nv (sq k)
  have hmem : ∀ k i, i < k → v i ∈ sq k := fun k => by
    induction k with
    | zero => intro _ h; omega
    | succ k ih => intro i hi; change v i ∈ v k :: sq k; by_cases h : i = k; subst h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (ih i (by omega))
  have hv_sep : ∀ i j, i ≠ j → (1 / 2 : ℝ) ≤ ‖v i - v j‖ := fun i j hij =>
    (lt_or_gt_of_ne hij).elim (fun h => norm_sub_rev (v i) (v j) ▸ hd (sq j) (v i) (hmem j i h)) (fun h => hd (sq i) (v j) (hmem i j h))
  obtain ⟨fd, hfd⟩ := TopologicalSpace.exists_dense_seq (StrongDual ℝ Y1)
  let g : ℕ → ∀ m : ℕ, Set.Icc (-‖fd m‖) ‖fd m‖ := fun k m =>
    ⟨fd m (v k), abs_le.mp ((Real.norm_eq_abs _).symm ▸ ((fd m).le_opNorm _).trans_eq (by rw [hnv (sq k), mul_one]))⟩
  obtain ⟨L, _, φ, hφm, hφt⟩ := isCompact_univ.tendsto_subseq (x := g) fun k => Set.mem_univ (g k)
  have hcf (m : ℕ) : Tendsto (fun k => fd m (v (φ k))) atTop (nhds (L m : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hφt m)
  choose lv hlv using fun h : StrongDual ℝ Y1 => cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hfd h (ε / 3) (by positivity)
    rw [show dist h (fd m) = ‖h - fd m‖ from dist_eq_norm h (fd m)] at hm
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hcf m).cauchySeq (ε / 3) (by positivity)
    have hbd (j : ℕ) : dist (h (v (φ j))) (fd m (v (φ j))) < ε / 3 := by
      rw [Real.dist_eq]; calc |h (v (φ j)) - fd m (v (φ j))| = ‖(h - fd m) (v (φ j))‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖h - fd m‖ * ‖v (φ j)‖ := (h - fd m).le_opNorm _
        _ = ‖h - fd m‖ := by rw [hnv (sq (φ j)), mul_one]
        _ < ε / 3 := hm
    refine ⟨N, fun k hk l hl => ?_⟩
    have h1 := hbd k; have h2 := hbd l; rw [dist_comm] at h2
    linarith [dist_triangle (h (v (φ k))) (fd m (v (φ k))) (h (v (φ l))), dist_triangle (fd m (v (φ k))) (fd m (v (φ l))) (h (v (φ l))), hN k hk l hl])
  let Λ : StrongDual ℝ (StrongDual ℝ Y1) := LinearMap.mkContinuous
    { toFun := lv
      map_add' := fun h1 h2 => tendsto_nhds_unique (hlv (h1 + h2)) ((hlv h1).add (hlv h2))
      map_smul' := fun c h => by simpa using tendsto_nhds_unique (hlv (c • h)) ((hlv h).const_mul c) } 1 fun h => by
    simpa using le_of_tendsto (hlv h).norm (Eventually.of_forall fun k => (h.le_opNorm _).trans_eq (by rw [hnv (sq (φ k)), mul_one]))
  obtain ⟨w, hw⟩ := hRefl1 Λ
  let u : ℕ → L1 := fun k => (v (φ k) : L1) - (w : L1)
  have hnu : Tendsto (fun k => ‖u k‖) atTop (nhds 0) := schur_L1 u fun ψ => by
    let g := ψ.comp Y1.subtypeL
    have heq : g w = lv g := by simpa [NormedSpace.dual_def, Λ] using congrArg (fun T : StrongDual ℝ (StrongDual ℝ Y1) => T g) hw
    have hsub := (hlv g).sub (tendsto_const_nhds (x := lv g))
    rw [sub_self, ← heq] at hsub; simpa [u, g, map_sub] using hsub
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hnu (1 / 4) (by norm_num)
  have hK0 : ‖u K‖ < 1 / 4 := by simpa [Real.dist_eq] using hK K le_rfl
  have hK1 : ‖u (K + 1)‖ < 1 / 4 := by simpa [Real.dist_eq] using hK (K + 1) (Nat.le_succ K)
  have hsep : (1 / 2 : ℝ) ≤ ‖u K - u (K + 1)‖ := by
    rw [show (u K - u (K + 1) : L1) = ((v (φ K) - v (φ (K + 1)) : Y1) : L1) by simp [u]]
    exact hv_sep (φ K) (φ (K + 1)) (hφm (Nat.lt_succ_self K)).ne
  linarith [norm_sub_le (u K) (u (K + 1))]

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239768.main) := main_disproof
