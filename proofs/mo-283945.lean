import OMAStatements.S_mo_283945
open OMA.S_mo_283945
open Filter
open scoped Topology
namespace OMAAux_S_mo_283945
open Filter
open scoped Topology
theorem main_aux : (∀ (ι : Type) [Fintype ι] (a b : ι → ℂ) (K : ℝ),
    (∀ i, ‖a i‖ ≤ K) →
    RootContraction K (fun z => ∏ i, (Polynomial.X - Polynomial.C (a i * z + b i)))) ∧
  ∀ (P : ℂ → Polynomial ℂ) (K : ℝ), 0 ≤ K → K < 1 →
    (∀ z, P z ≠ 0) → RootContraction K P →
    (∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → ∀ u ∈ (P z).roots, ‖u‖ < ‖z‖) ∧
    ∀ w : ℂ, (P w).eval w = 0 → ∀ z : ℂ,
      ∃ x : ℕ → ℂ, x 0 = z ∧ (∀ n, x (n + 1) ∈ (P (x n)).roots) ∧
        Tendsto x atTop (𝓝 w)  := by
  refine ⟨?_, ?_⟩
  · intro ι _ a b K hK z w
    have hroots : ∀ y : ℂ, (∏ i, (Polynomial.X - Polynomial.C (a i * y + b i))).roots
        = Finset.univ.val.map (fun i => a i * y + b i) := by
      intro y
      have h : (∏ i, (Polynomial.X - Polynomial.C (a i * y + b i)))
          = ((Finset.univ.val.map (fun i => a i * y + b i)).map
              (fun c => Polynomial.X - Polynomial.C c)).prod := by
        rw [Multiset.map_map]
        rfl
      rw [h, Polynomial.roots_multiset_prod_X_sub_C]
    show Multiset.Rel _ _ _
    rw [hroots z, hroots w, Multiset.rel_map]
    refine Multiset.rel_refl_of_refl_on fun i _ => ?_
    rw [dist_eq_norm, dist_eq_norm,
      show a i * z + b i - (a i * w + b i) = a i * (z - w) by ring, norm_mul]
    exact mul_le_mul_of_nonneg_right (hK i) (norm_nonneg _)
  · intro P K hK0 hK1 hP0 hP
    refine ⟨?_, ?_⟩
    · set M : ℝ := ((P 0).roots.map (fun v => ‖v‖)).sum with hM
      refine ⟨M / (1 - K), fun z hz u hu => ?_⟩
      obtain ⟨v, hv, huv⟩ := Multiset.exists_mem_of_rel_of_mem (hP z 0) hu
      have hvM : ‖v‖ ≤ M := by
        refine Multiset.single_le_sum (fun y hy => ?_) _ (Multiset.mem_map_of_mem _ hv)
        obtain ⟨t, _, rfl⟩ := Multiset.mem_map.1 hy
        exact norm_nonneg t
      rw [dist_zero_right] at huv
      have h1 : ‖u‖ ≤ ‖v‖ + K * ‖z‖ := by
        have := dist_triangle u v 0
        rw [dist_zero_right, dist_zero_right] at this
        linarith
      have h2 : M < (1 - K) * ‖z‖ := by
        have := (div_lt_iff₀ (by linarith : (0 : ℝ) < 1 - K)).1 hz
        linarith
      nlinarith
    · intro w hw z
      have hwr : w ∈ (P w).roots := (Polynomial.mem_roots (hP0 w)).2 hw
      have step : ∀ y : ℂ, ∃ v ∈ (P y).roots, dist w v ≤ K * dist w y := fun y =>
        Multiset.exists_mem_of_rel_of_mem (hP w y) hwr
      choose f hf hfd using step
      refine ⟨fun n => f^[n] z, rfl, fun n => ?_, ?_⟩
      · simp only [Function.iterate_succ_apply']
        exact hf _
      · have hb : ∀ n, dist (f^[n] z) w ≤ K ^ n * dist z w := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Function.iterate_succ_apply']
            have := hfd (f^[n] z)
            rw [dist_comm w, dist_comm w] at this
            calc dist (f (f^[n] z)) w ≤ K * dist (f^[n] z) w := this
              _ ≤ K * (K ^ n * dist z w) := mul_le_mul_of_nonneg_left ih hK0
              _ = K ^ (n + 1) * dist z w := by ring
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ => dist_nonneg) hb ?_
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK1).mul_const (dist z w)
end OMAAux_S_mo_283945

theorem OMA.solution : type_of% @OMA.S_mo_283945.main := by exact @OMAAux_S_mo_283945.main_aux
