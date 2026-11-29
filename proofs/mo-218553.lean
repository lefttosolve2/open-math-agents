import OMAStatements.S_mo_218553

noncomputable section

namespace OMA.P_mo_218553

open Filter Set Metric TopologicalSpace OMA.S_mo_218553
open scoped ENNReal Topology BigOperators

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev A := Seq ℝ 1
private abbrev H := Seq ℝ 2

private def e (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : ℕ) : Seq ℝ p :=
  lp.single p i (1 : ℝ)

private theorem norm_e (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : ℕ) : ‖e p i‖ = 1 := by
  have h₁ : 1 ≤ p := Fact.out
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one h₁
  have hp' : p ≠ 0 := hp.ne'
  have h : ‖(lp.single p i (1 : ℝ) : Seq ℝ p)‖ = ‖(1 : ℝ)‖ := by
    first | apply lp.norm_single <;> assumption | exact?
  simpa [e] using h

private theorem summable_one (a : A) : Summable (fun n => ‖a n‖) := by
  have hm : Memℓp (fun n => a n) 1 := a.2
  first
  | simpa [Memℓp] using hm
  | have hp : 0 < (1 : ℝ≥0∞).toReal := by simp
    have h : Summable (fun n => ‖a n‖ ^ (1 : ℝ≥0∞).toReal) := by
      first | exact hm.summable hp | exact?
    simpa using h

private theorem norm_one_seq (a : A) : ‖a‖ = ∑' n, ‖a n‖ := by
  have hp : 0 < (1 : ℝ≥0∞).toReal := by simp
  first
  | simpa using lp.norm_eq_tsum_rpow hp a
  | simpa using lp.norm_eq_tsum_rpow a hp
  | rw [lp.norm_eq_tsum_rpow] <;> simp_all <;> done
  | exact?

private theorem term_bound {v : ℕ → H} (hv : ∀ n, ‖v n‖ ≤ 1) (a : A) (n : ℕ) :
    ‖a n • v n‖ ≤ ‖a n‖ := by
  simpa only [norm_smul, mul_one] using
    mul_le_mul_of_nonneg_left (hv n) (norm_nonneg (a n))

private theorem abs_series {v : ℕ → H} (hv : ∀ n, ‖v n‖ ≤ 1) (a : A) :
    Summable (fun n => ‖a n • v n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound hv a) (summable_one a)

private def seriesMap (v : ℕ → H) (hv : ∀ n, ‖v n‖ ≤ 1) : A →L[ℝ] H := by
  have hs (a : A) : Summable (fun n => a n • v n) := (abs_series hv a).of_norm
  let f : A →ₗ[ℝ] H :=
    { toFun := fun a => ∑' n, a n • v n
      map_add' := by
        intro a b
        change (∑' n, (a n + b n) • v n) = _ + _
        simp only [add_smul]
        exact ((hs a).hasSum.add (hs b).hasSum).tsum_eq
      map_smul' := by
        intro c a
        change (∑' n, (c * a n) • v n) = c • (∑' n, a n • v n)
        simp only [mul_smul]
        exact ((hs a).hasSum.const_smul c).tsum_eq }
  refine f.mkContinuous 1 (fun a => ?_)
  change ‖∑' n, a n • v n‖ ≤ 1 * ‖a‖
  rw [one_mul, norm_one_seq]
  calc
    ‖∑' n, a n • v n‖ ≤ ∑' n, ‖a n • v n‖ :=
      norm_tsum_le_tsum_norm (abs_series hv a)
    _ ≤ ∑' n, ‖a n‖ :=
      (abs_series hv a).tsum_le_tsum (term_bound hv a) (summable_one a)

private theorem seriesMap_e (v : ℕ → H) (hv : ∀ n, ‖v n‖ ≤ 1) (i : ℕ) :
    seriesMap v hv (e 1 i) = v i := by
  change (∑' j, (Pi.single i (1 : ℝ) : ℕ → ℝ) j • v j) = v i
  calc
    _ = (Pi.single i (1 : ℝ) : ℕ → ℝ) i • v i := by
      apply tsum_eq_single
      intro j hj
      simp [Pi.single_eq_of_ne hj]
    _ = _ := by simp

private theorem separableH : SeparableSpace H := by
  classical
  letI : Fact ((2 : ℝ≥0∞) < ⊤) := ⟨by norm_num⟩
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  first
  | infer_instance
  | let F (m : ℕ) (c : Fin m → ℝ) : H := ∑ j, c j • e 2 (j : ℕ)
    have cf (m : ℕ) : Continuous (F m) := by
      unfold F
      fun_prop
    choose d hd using (fun m : ℕ => exists_dense_seq (Fin m → ℝ))
    let D : Set H := Set.range (fun k : ℕ × ℕ => F k.1 (d k.1 k.2))
    have hF (m : ℕ) (c : Fin m → ℝ) : F m c ∈ closure D := by
      have hsub : Set.range (d m) ⊆ (F m) ⁻¹' closure D := by
        rintro _ ⟨k, rfl⟩
        exact subset_closure (show F m (d m k) ∈ D from ⟨(m, k), rfl⟩)
      exact closure_minimal hsub (isClosed_closure.preimage (cf m)) (hd m c)
    refine ⟨⟨D, Set.countable_range _, ?_⟩⟩
    intro x
    have sm (i : ℕ) (c : ℝ) : c • e 2 i = (lp.single 2 i c : H) := by
      apply Subtype.ext
      funext j
      change c * (Pi.single i (1 : ℝ) : ℕ → ℝ) j = (Pi.single i c : ℕ → ℝ) j
      by_cases hj : j = i
      · subst j
        simp
      · simp [Pi.single_eq_of_ne hj]
    have hs : HasSum (fun i => x i • e 2 i) x := by
      simp_rw [sm]
      have hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
      have hp' : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      first | apply lp.hasSum_single <;> norm_num <;> done | exact?
    apply isClosed_closure.mem_of_tendsto hs.tendsto_sum_nat
    apply Filter.Eventually.of_forall
    intro n
    rw [← Fin.sum_univ_eq_sum_range]
    exact hF n (fun j => x (j : ℕ))

-- Successive corrections with geometrically decreasing residuals give an exact lift.
private theorem onto_of_step (q : A →L[ℝ] H)
    (h : ∀ x : H, ∃ a : A, ‖a‖ ≤ ‖x‖ ∧ ‖x - q a‖ ≤ (1 / 2) * ‖x‖) :
    Function.Surjective q := by
  classical
  choose g hg₁ hg₂ using h
  intro x
  let u : ℕ → H := Nat.rec x (fun _ y => y - q (g y))
  have hzero : u 0 = x := rfl
  have hstep (n : ℕ) : u (n + 1) = u n - q (g (u n)) := rfl
  have hpos : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hlt : (1 / 2 : ℝ) < 1 := by norm_num
  have bound (n : ℕ) : ‖u n‖ ≤ (1 / 2 : ℝ) ^ n * ‖x‖ := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      calc
        ‖u (n + 1)‖ ≤ (1 / 2) * ‖u n‖ := by rw [hstep]; exact hg₂ _
        _ ≤ (1 / 2) * ((1 / 2) ^ n * ‖x‖) := mul_le_mul_of_nonneg_left ih hpos
        _ = _ := by rw [pow_succ]; ring
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖x‖) :=
    (summable_geometric_of_lt_one hpos hlt).mul_right _
  have hs : Summable (fun n => g (u n)) :=
    (Summable.of_nonneg_of_le (fun n => norm_nonneg (g (u n)))
      (fun n => (hg₁ (u n)).trans (bound n)) hgeom).of_norm
  have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖x‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hpos hlt).mul_const ‖x‖
  have hu : Tendsto u atTop (𝓝 0) := squeeze_zero_norm bound ht
  have hpart (n : ℕ) : ∑ i ∈ Finset.range n, q (g (u i)) = x - u n := by
    induction n with
    | zero => simp [hzero]
    | succ n ih => rw [Finset.sum_range_succ, ih, hstep] <;> abel
  have hx : Tendsto (fun n => x - u n) atTop (𝓝 x) := by
    simpa only [sub_zero] using
      (show Tendsto (fun _ : ℕ => x) atTop (𝓝 x) from tendsto_const_nhds).sub hu
  refine ⟨∑' n, g (u n), tendsto_nhds_unique ?_ hx⟩
  simpa only [Function.comp_def, map_sum, hpart] using
    ((q.continuous.tendsto (∑' n, g (u n))).comp hs.hasSum.tendsto_sum_nat)

private theorem exists_onto : ∃ q : A →L[ℝ] H, Function.Surjective q := by
  classical
  letI : SeparableSpace H := separableH
  letI : Nonempty (Metric.closedBall (0 : H) 1) := ⟨⟨0, by simp⟩⟩
  obtain ⟨d, hd⟩ := exists_dense_seq (Metric.closedBall (0 : H) 1)
  let v (n : ℕ) : H := (d n).val
  have hv (n : ℕ) : ‖v n‖ ≤ 1 := by
    simpa only [v, Metric.mem_closedBall, dist_zero_right] using (d n).property
  refine ⟨seriesMap v hv, onto_of_step _ ?_⟩
  intro x
  by_cases hx : x = 0
  · subst x
    exact ⟨0, by simp, by simp⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  let w : Metric.closedBall (0 : H) 1 :=
    ⟨‖x‖⁻¹ • x, by simp only [Metric.mem_closedBall, dist_zero_right, hnorm, le_refl]⟩
  have hw : ‖x‖ • (w : H) = x := by
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  obtain ⟨b, hb, hb'⟩ := Metric.mem_closure_iff.mp (hd w) (1 / 2) (by norm_num)
  obtain ⟨n, rfl⟩ := hb
  have hdist : ‖(w : H) - v n‖ ≤ 1 / 2 := by
    rw [← dist_eq_norm]
    change dist w (d n) ≤ 1 / 2
    first | exact hb'.le | simpa only [dist_comm] using hb'.le
  refine ⟨‖x‖ • e 1 n, by simp [norm_smul, norm_e], ?_⟩
  calc
    ‖x - seriesMap v hv (‖x‖ • e 1 n)‖ = ‖‖x‖ • ((w : H) - v n)‖ := by
      rw [map_smul, seriesMap_e, smul_sub, hw]
    _ = ‖x‖ * ‖(w : H) - v n‖ := by simp [norm_smul]
    _ ≤ ‖x‖ * (1 / 2) := mul_le_mul_of_nonneg_left hdist (norm_nonneg x)
    _ = _ := mul_comm _ _

private theorem separated (i j : ℕ) (h : i ≠ j) : 1 ≤ dist (e 2 i) (e 2 j) := by
  let z := e 2 i - e 2 j
  have hz : z i = 1 := by
    change (Pi.single i (1 : ℝ) : ℕ → ℝ) i - (Pi.single j (1 : ℝ) : ℕ → ℝ) i = 1
    simp [Pi.single_eq_of_ne h]
  have hp : (0 : ℝ≥0∞) < 2 := by norm_num
  have hp' := hp.ne'
  have hle : ‖z i‖ ≤ ‖z‖ := by
    first | apply lp.norm_apply_le_norm <;> norm_num <;> done | exact?
  rw [hz, norm_one] at hle
  simpa only [dist_eq_norm] using hle

private theorem not_compact_ball : ¬ IsCompact (Metric.closedBall (0 : H) 1) := by
  intro hc
  have he (n : ℕ) : e 2 n ∈ Metric.closedBall (0 : H) 1 := by
    simp [Metric.mem_closedBall, norm_e]
  obtain ⟨x, _, f, hf, hl⟩ := hc.tendsto_subseq he
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl (1 / 2) (by norm_num)
  have ha : dist (e 2 (f N)) x < 1 / 2 := hN N le_rfl
  have hb : dist (e 2 (f (N + 1))) x < 1 / 2 := hN _ (Nat.le_succ N)
  have ht := dist_triangle (e 2 (f N)) x (e 2 (f (N + 1)))
  rw [dist_comm x (e 2 (f (N + 1)))] at ht
  linarith [separated (f N) (f (N + 1)) (hf (Nat.lt_succ_self N)).ne]

private theorem counterexample : ¬ (type_of% @OMA.S_mo_218553.main) := by
  intro h
  obtain ⟨q, hq⟩ := exists_onto
  have hc := h ℝ 1 2 (by norm_num) (by norm_num) H q hq (ContinuousLinearMap.id ℝ H)
  change IsCompact (closure (id '' Metric.closedBall (0 : H) 1)) at hc
  apply not_compact_ball
  simpa [isClosed_closedBall.closure_eq] using hc

end OMA.P_mo_218553

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218553.main) := by
  exact OMA.P_mo_218553.counterexample
