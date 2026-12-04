import OMAStatements.S_arxiv_1911_03687

namespace OMA.X_arxiv_1911_03687

open OMA.S_arxiv_1911_03687 Filter Topology

-- The unit-rate reactions are 2A → 3A and 2A → A.
def cancellationNetwork : Network 1 2 where
  input := fun _ _ => 2
  output := fun i _ => if i = 0 then 3 else 1
  rate := fun _ => 1
  rate_pos := fun _ => zero_lt_one
  changes := by
    intro i h
    have h₀ := congrFun h (0 : Fin 1)
    fin_cases i <;> norm_num at h₀

lemma cancellationField (x : State 1) : field cancellationNetwork x = 0 := by
  ext j
  fin_cases j
  simp [field, Fin.sum_univ_two, flux, change, cancellationNetwork]
  ring

lemma one_mem_stoich : (fun _ : Fin 1 => (1 : ℝ)) ∈ stoich cancellationNetwork := by
  have hchange : change cancellationNetwork 0 = (fun _ : Fin 1 => (1 : ℝ)) := by
    funext j
    norm_num [change, cancellationNetwork]
  rw [← hchange]
  exact Submodule.subset_span (Set.mem_range_self 0)

lemma cancellationStable (a : State 1) : IsStable cancellationNetwork a := by
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro T _ u hu _ hstart t ht
  have hzero : ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt u 0 (Set.Icc 0 T) s := by
    intro s hs
    simpa only [cancellationField] using (hu s hs).2
  have hnorm : ‖u t - u 0‖ ≤ 0 * (t - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' hzero (fun _ _ => by simp) t ht
  have heq : u t = u 0 := by
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hnorm
  rwa [heq]

lemma cancellationNotAttracting : ¬ IsLocallyAttracting cancellationNetwork (fun _ => 1) := by
  rintro ⟨δ, hδ, hclose⟩
  let x : State 1 := fun _ => 1 + δ / 2
  have hdiff : x - (fun _ => 1) = fun _ => δ / 2 := by
    ext j
    change 1 + δ / 2 - 1 = δ / 2
    ring
  have hx : x ∈ positiveClass cancellationNetwork (fun _ => 1) := by
    constructor
    · intro j
      change 0 < 1 + δ / 2
      positivity
    · rw [hdiff]
      simpa only [Pi.smul_def, smul_eq_mul, mul_one] using
        (stoich cancellationNetwork).smul_mem (δ / 2) one_mem_stoich
  have hdist : ‖x - (fun _ => 1)‖ < δ := by
    rw [hdiff, pi_norm_const, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hforward : IsForwardSolution cancellationNetwork x (fun _ => x) := by
    refine ⟨rfl, fun t _ => ⟨hx.1, ?_⟩⟩
    rw [cancellationField]
    exact (hasDerivAt_const t x).hasDerivWithinAt
  have heq := tendsto_const_nhds_iff.mp ((hclose x hx hdist).2 _ hforward)
  have hval := congrFun heq (0 : Fin 1)
  change 1 + δ / 2 = 1 at hval
  linarith

end OMA.X_arxiv_1911_03687

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_03687.main) := by
  open OMA.X_arxiv_1911_03687 in
  intro h
  obtain ⟨_, _, _, _, _, hattract⟩ :=
    h 1 2 (by decide) (by decide) cancellationNetwork (fun _ => 1)
      (fun _ => zero_lt_one) (cancellationField _) (cancellationStable _)
  exact cancellationNotAttracting hattract
