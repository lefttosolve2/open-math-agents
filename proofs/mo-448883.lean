import OMAStatements.S_mo_448883
import Mathlib

open Filter MeasureTheory Set OMA.S_mo_448883
open scoped Topology

private noncomputable def weight (n : ℕ) : ℝ := (1 / 2) ^ n

private noncomputable def term (q : ℕ → ℚ) (x : ℝ) (n : ℕ) : ℝ :=
  if (q n : ℝ) ≤ x then weight n else 0

private noncomputable def staircase (q : ℕ → ℚ) (x : ℝ) : ℝ :=
  ∑' n, term q x n

private theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private theorem summable_term (q : ℕ → ℚ) (x : ℝ) : Summable (term q x) := by
  refine (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).of_nonneg_of_le ?_ ?_
  · intro n
    unfold term
    split
    · exact (weight_pos _).le
    · rfl
  · intro n
    unfold term
    split
    · rfl
    · exact (weight_pos _).le

private theorem term_mono (q : ℕ → ℚ) (n : ℕ) : Monotone (fun x => term q x n) := by
  intro x y hxy
  unfold term
  by_cases h : (q n : ℝ) ≤ x
  · simp [h, h.trans hxy]
  · by_cases h' : (q n : ℝ) ≤ y
    · simpa [h, h'] using (weight_pos n).le
    · simp [h, h']

private theorem staircase_mono (q : ℕ → ℚ) : Monotone (staircase q) :=
  fun _ _ h => (summable_term q _).tsum_le_tsum (fun n => term_mono q n h) (summable_term q _)

private theorem jump (q : ℕ → ℚ) (n : ℕ) (x : ℝ) (hx : x < (q n : ℝ)) :
    staircase q x + weight n ≤ staircase q (q n) := by
  classical
  have hs : Summable (fun i => if i = n then weight n else 0) := (hasSum_ite_eq n (weight n)).summable
  have hsum := ((summable_term q x).add hs).tsum_le_tsum
    (g := term q (q n)) (fun i => ?_) (summable_term q (q n))
  · rw [(summable_term q x).tsum_add hs, tsum_ite_eq] at hsum
    exact hsum
  · by_cases hi : i = n
    · subst i
      simp [term, not_le_of_gt hx]
    · simpa [hi] using term_mono q i hx.le

private theorem jump_discontinuous (q : ℕ → ℚ) (n : ℕ) :
    ¬ ContinuousAt (staircase q) (q n : ℝ) := by
  intro h
  have hlim : Tendsto (staircase q) (𝓝[<] (q n : ℝ)) (𝓝 (staircase q (q n))) :=
    h.mono_left nhdsWithin_le_nhds
  have hlim' := hlim.add (tendsto_const_nhds (x := weight n))
  have hl := le_of_tendsto hlim' (eventually_mem_nhdsWithin.mono fun x hx => jump q n x hx)
  linarith [weight_pos n]

private theorem not_baire_one_of_dense (g : ℝ → ℝ)
    (hz : Dense {x | g x = 0}) (hp : Dense {x | 1 ≤ g x}) :
    ¬ BaireOne g := by
  rintro ⟨u, hu, hlim⟩
  let C (N : ℕ) : Set ℝ := ⋂ n ≥ N, {x | |u n x - u N x| ≤ 1 / 4}
  have hclosed (N : ℕ) : IsClosed (C N) :=
    isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_le ((hu n).sub (hu N)).abs continuous_const
  have hcover : ⋃ N, C N = univ := by
    apply eq_univ_of_forall
    intro x
    have h := (Metric.tendsto_atTop.mp (hlim x)) (1 / 8) (by norm_num)
    obtain ⟨N, hN⟩ := h
    refine mem_iUnion.mpr ⟨N, mem_iInter.mpr fun n => mem_iInter.mpr fun hn => ?_⟩
    have h1 := hN n hn
    have h2 := hN N le_rfl
    rw [Real.dist_eq] at h1 h2
    exact (abs_sub_le (u n x) (g x) (u N x)).trans (by rw [abs_sub_comm (g x)]; linarith)
  have hD : Dense (⋃ N, interior (C N)) :=
    dense_iUnion_interior_of_closed hclosed hcover
  obtain ⟨x, hx⟩ := hD.nonempty
  obtain ⟨N, hxN⟩ := mem_iUnion.mp hx
  have happrox (y : ℝ) (hy : y ∈ interior (C N)) : |g y - u N y| ≤ 1 / 4 := by
    apply le_of_tendsto (((hlim y).sub tendsto_const_nhds).abs)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (mem_iInter.mp (mem_iInter.mp (interior_subset hy) n) hn)
  have hU : {y | |u N y - u N x| < 1 / 8} ∩ interior (C N) ∈ 𝓝 x :=
    inter_mem ((isOpen_lt ((hu N).sub continuous_const).abs continuous_const).mem_nhds
      (by simp)) (isOpen_interior.mem_nhds hxN)
  obtain ⟨y, hy0, hy⟩ := hz.inter_nhds_nonempty hU
  obtain ⟨z, hz1, hz'⟩ := hp.inter_nhds_nonempty hU
  have hAy := happrox y hy.2
  have hAz := happrox z hz'.2
  have hy' := hy.1
  have hz'' := hz'.1
  change g y = 0 at hy0
  change 1 ≤ g z at hz1
  change |u N y - u N x| < 1 / 8 at hy'
  change |u N z - u N x| < 1 / 8 at hz''
  rw [abs_le] at hAy hAz
  rw [abs_lt] at hy' hz''
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_448883.main := by
  refine ⟨fun f _ => measurable_deriv f, ?_⟩
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  let f (x : ℝ) := x + staircase q x
  have hm : Monotone f := monotone_id.add (staircase_mono q)
  refine ⟨f, hm.ae_differentiableAt, not_baire_one_of_dense _ ?_ ?_⟩
  · have hd : DenseRange (fun n => (q n : ℝ)) := by
      change Dense (range ((fun r : ℚ => (r : ℝ)) ∘ q))
      rw [range_comp, hq.range_eq, image_univ]
      exact Rat.denseRange_cast
    refine hd.mono ?_
    rintro _ ⟨n, rfl⟩
    apply deriv_zero_of_not_differentiableAt
    intro he
    apply jump_discontinuous q n
    have hf := he.continuousAt.sub (continuousAt_id (x := (q n : ℝ)))
    have heq : f - id = staircase q := by
      funext z
      change z + staircase q z - z = _
      ring
    rwa [heq] at hf
  · apply Measure.dense_of_ae (μ := volume)
    filter_upwards [hm.ae_differentiableAt] with x hx
    have hd : DifferentiableAt ℝ (staircase q) x := by
      have heq : f - id = staircase q := by
        funext z
        change z + staircase q z - z = _
        ring
      simpa only [heq] using hx.sub (differentiableAt_id (x := x))
    have hf := ((hasDerivAt_id x).add hd.hasDerivAt).deriv
    change deriv f x = 1 + deriv (staircase q) x at hf
    rw [hf]
    linarith [(staircase_mono q).deriv_nonneg (x := x)]
