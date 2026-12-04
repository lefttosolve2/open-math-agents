import OMAStatements.S_mo_448883

namespace OMA.X_mo_448883

open Filter MeasureTheory Set
open scoped Topology
open OMA.S_mo_448883

private def ratAt (n : ℕ) : ℚ := (Encodable.decode (α := ℚ) n).getD 0

private theorem ratAt_surj : Function.Surjective ratAt := fun q =>
  ⟨Encodable.encode q, by simp [ratAt]⟩

private noncomputable def amp (n : ℕ) : ℝ := (1/2)^n

private theorem amp_pos (n : ℕ) : 0 < amp n := by unfold amp; positivity

private theorem amp_summable : Summable amp := by
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

private noncomputable def jump (x : ℝ) (n : ℕ) : ℝ :=
  if (ratAt n : ℝ) ≤ x then amp n else 0

private theorem jump_nonneg (x : ℝ) (n : ℕ) : 0 ≤ jump x n := by
  unfold jump
  split_ifs
  exacts [(amp_pos n).le, le_rfl]

private theorem jump_le (x : ℝ) (n : ℕ) : jump x n ≤ amp n := by
  unfold jump
  split_ifs
  exacts [le_rfl, (amp_pos n).le]

private theorem jump_summable (x : ℝ) : Summable (jump x) :=
  Summable.of_nonneg_of_le (jump_nonneg x) (jump_le x) amp_summable

private theorem jump_monotone (n : ℕ) : Monotone (fun x => jump x n) := by
  intro x y h
  by_cases hx : (ratAt n : ℝ) ≤ x
  · simp [jump, hx, hx.trans h]
  · change (if (ratAt n : ℝ) ≤ x then amp n else 0) ≤ jump y n
    rw [if_neg hx]
    exact jump_nonneg y n

private noncomputable def staircase (x : ℝ) : ℝ := ∑' n, jump x n

private theorem staircase_mono : Monotone staircase := by
  intro x y h
  exact (jump_summable x).tsum_le_tsum (fun n => jump_monotone n h) (jump_summable y)

private noncomputable def exampleFun (x : ℝ) : ℝ := x + staircase x

private theorem example_mono : Monotone exampleFun :=
  monotone_id.add staircase_mono

private theorem jump_gap (n : ℕ) {y : ℝ} (hy : y < (ratAt n : ℝ)) :
    exampleFun y ≤ exampleFun (ratAt n) - amp n := by
  let x : ℝ := ratAt n
  have hsub := (jump_summable x).sub (jump_summable y)
  have hterm : amp n ≤ ∑' j, (jump x j - jump y j) := by
    have he := hsub.le_tsum n fun j _ => sub_nonneg.mpr (jump_monotone j hy.le)
    simpa [jump, x, hy.not_ge] using he
  rw [(jump_summable x).tsum_sub (jump_summable y)] at hterm
  change amp n ≤ staircase x - staircase y at hterm
  change y + staircase y ≤ x + staircase x - amp n
  linarith

private theorem not_cont_rat (q : ℚ) : ¬ ContinuousAt exampleFun (q:ℝ) := by
  obtain ⟨n,rfl⟩ := ratAt_surj q
  intro h
  have hlim : Tendsto exampleFun (𝓝[<] (ratAt n : ℝ))
      (𝓝 (exampleFun (ratAt n))) := h.tendsto.mono_left inf_le_left
  have hle : ∀ᶠ y in 𝓝[<] (ratAt n : ℝ),
      exampleFun y ≤ exampleFun (ratAt n) - amp n :=
    eventually_nhdsWithin_of_forall fun _ hy => jump_gap n hy
  have hh := le_of_tendsto hlim hle
  linarith [amp_pos n]

private theorem deriv_zero_dense : Dense {x : ℝ | deriv exampleFun x = 0} := by
  apply (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).mono
  rintro _ ⟨q,rfl⟩
  exact deriv_zero_of_not_differentiableAt fun h => not_cont_rat q h.continuousAt

private theorem deriv_lower {x : ℝ} (h : DifferentiableAt ℝ exampleFun x) :
    1 ≤ deriv exampleFun x := by
  have he : (fun x => exampleFun x - id x) = staircase := by
    funext x
    simp [exampleFun]
  have hd : DifferentiableAt ℝ staircase x := he ▸ h.sub differentiableAt_id
  change 1 ≤ deriv (fun y => id y + staircase y) x
  rw [deriv_fun_add differentiableAt_id hd, deriv_id]
  linarith [staircase_mono.deriv_nonneg (x := x)]

private theorem deriv_high_dense : Dense {x : ℝ | 1 ≤ deriv exampleFun x} :=
  volume.dense_of_ae (example_mono.ae_differentiableAt.mono fun _ h => deriv_lower h)

private theorem not_baire :
    ¬ BaireOne (deriv exampleFun) := by
  rintro ⟨u,hu,hlim⟩
  let A (b : Bool) (N : ℕ) := ⋂ k : ℕ, if b then
      {x : ℝ | (2/3 : ℝ) ≤ u (N+k) x} else {x : ℝ | u (N+k) x ≤ (1/3 : ℝ)}
  have hclosed (i : Bool × ℕ) : IsClosed (A i.1 i.2) := by
    apply isClosed_iInter
    intro k
    cases i.1
    · exact isClosed_le (hu _) continuous_const
    · exact isClosed_le continuous_const (hu _)
  have hcover : (⋃ i : Bool × ℕ, A i.1 i.2) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hx : DifferentiableAt ℝ exampleFun x
    · have hh := (tendsto_order.mp (hlim x)).1 (2/3) (by linarith [deriv_lower hx])
      obtain ⟨N,hN⟩ := eventually_atTop.mp hh
      refine ⟨(true,N), mem_iInter.mpr fun k => ?_⟩
      exact (hN _ (by omega)).le
    · have he := deriv_zero_of_not_differentiableAt hx
      have hh := (tendsto_order.mp (hlim x)).2 (1/3) (by rw [he]; norm_num)
      obtain ⟨N,hN⟩ := eventually_atTop.mp hh
      refine ⟨(false,N), mem_iInter.mpr fun k => ?_⟩
      exact (hN _ (by omega)).le
  obtain ⟨⟨b,N⟩,hN⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  cases b
  · obtain ⟨x,hx,hux⟩ := deriv_high_dense.exists_mem_open isOpen_interior hN
    have hb := mem_iInter.mp (interior_subset hux)
    have hle : ∀ᶠ n in atTop, u n x ≤ 1/3 := eventually_atTop.mpr
      ⟨N, fun n hn => by simpa [Nat.add_sub_of_le hn] using hb (n-N)⟩
    change 1 ≤ deriv exampleFun x at hx
    linarith [le_of_tendsto (hlim x) hle]
  · obtain ⟨x,hx,hux⟩ := deriv_zero_dense.exists_mem_open isOpen_interior hN
    have hb := mem_iInter.mp (interior_subset hux)
    have hle : ∀ᶠ n in atTop, (2/3 : ℝ) ≤ u n x := eventually_atTop.mpr
      ⟨N, fun n hn => by simpa [Nat.add_sub_of_le hn] using hb (n-N)⟩
    change deriv exampleFun x = 0 at hx
    linarith [ge_of_tendsto (hlim x) hle]

end OMA.X_mo_448883

open OMA.X_mo_448883 in
theorem OMA.solution : type_of% @OMA.S_mo_448883.main := by
  exact ⟨fun f _ => measurable_deriv f, ⟨exampleFun, example_mono.ae_differentiableAt, not_baire⟩⟩
