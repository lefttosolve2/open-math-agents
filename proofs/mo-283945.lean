import OMAStatements.S_mo_283945
import Mathlib

namespace OMA.X_mo_283945
open OMA.S_mo_283945 Filter Topology

theorem roots_eq {ι : Type} [Fintype ι] (c : ι → ℂ) :
    (∏ i, (Polynomial.X - Polynomial.C (c i))).roots = (Finset.univ.val.map c) := by
  have : (∏ i, (Polynomial.X - Polynomial.C (c i))) =
      ((Finset.univ.val.map c).map (fun a => Polynomial.X - Polynomial.C a)).prod := by
    rw [Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]

theorem part1 : ∀ (ι : Type) [Fintype ι] (a b : ι → ℂ) (K : ℝ),
    (∀ i, ‖a i‖ ≤ K) →
    RootContraction K (fun z => ∏ i, (Polynomial.X - Polynomial.C (a i * z + b i))) := by
  intro ι _ a b K hK z w
  simp only
  rw [roots_eq (fun i => a i * z + b i), roots_eq (fun i => a i * w + b i), Multiset.rel_map]
  apply Multiset.rel_refl_of_refl_on
  intro i _
  rw [dist_eq_norm, dist_eq_norm]
  have : a i * z + b i - (a i * w + b i) = a i * (z - w) := by ring
  rw [this, norm_mul]
  exact mul_le_mul_of_nonneg_right (hK i) (norm_nonneg _)

theorem part2a (P : ℂ → Polynomial ℂ) (K : ℝ) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hP : RootContraction K P) :
    ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → ∀ u ∈ (P z).roots, ‖u‖ < ‖z‖ := by
  let s := (P 0).roots
  let Mb : ℝ := (s.map (fun v => ‖v‖)).sum
  have hMb : ∀ v ∈ s, ‖v‖ ≤ Mb := fun v hv =>
    Multiset.single_le_sum (fun x hx => by
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _) _
      (Multiset.mem_map_of_mem _ hv)
  refine ⟨Mb / (1 - K), fun z hz u hu => ?_⟩
  obtain ⟨v, hv, huv⟩ := Multiset.exists_mem_of_rel_of_mem (hP z 0) hu
  have h1 : ‖u‖ ≤ ‖v‖ + K * ‖z‖ := by
    have := norm_le_norm_add_norm_sub' u v
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at huv
    linarith [norm_sub_rev u v]
  have h2 : Mb < (1 - K) * ‖z‖ := by
    rw [div_lt_iff₀ (by linarith)] at hz; linarith
  linarith [hMb v hv]

theorem part2b (P : ℂ → Polynomial ℂ) (K : ℝ) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hne : ∀ z, P z ≠ 0) (hP : RootContraction K P) :
    ∀ w : ℂ, (P w).eval w = 0 → ∀ z : ℂ,
      ∃ x : ℕ → ℂ, x 0 = z ∧ (∀ n, x (n + 1) ∈ (P (x n)).roots) ∧
        Tendsto x atTop (𝓝 w) := by
  intro w hw z
  have hwmem : w ∈ (P w).roots := (Polynomial.mem_roots (hne w)).mpr hw
  have hstep : ∀ y : ℂ, ∃ u ∈ (P y).roots, dist u w ≤ K * dist y w := by
    intro y
    have := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.mpr (hP y w)) hwmem
    obtain ⟨u, hu, h⟩ := this
    exact ⟨u, hu, h⟩
  choose g hg1 hg2 using hstep
  let x : ℕ → ℂ := fun n => g^[n] z
  have hx : ∀ n, x (n + 1) = g (x n) := fun n => Function.iterate_succ_apply' g n z
  have hb : ∀ n, dist (x n) w ≤ K ^ n * dist z w := by
    intro n
    induction n with
    | zero => simp [x]
    | succ n ih =>
      rw [hx, pow_succ]
      calc dist (g (x n)) w ≤ K * dist (x n) w := hg2 _
        _ ≤ K * (K ^ n * dist z w) := mul_le_mul_of_nonneg_left ih hK0
        _ = K ^ n * K * dist z w := by ring
  refine ⟨x, rfl, fun n => by rw [hx]; exact hg1 _, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have : Tendsto (fun n : ℕ => K ^ n * dist z w) atTop (𝓝 (0 * dist z w)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK1).mul_const _
  rw [zero_mul] at this
  exact squeeze_zero (fun n => dist_nonneg) hb this

end OMA.X_mo_283945

open OMA.X_mo_283945 in
theorem OMA.solution : type_of% @OMA.S_mo_283945.main := by
  refine ⟨part1, fun P K hK0 hK1 hne hP => ⟨part2a P K hK0 hK1 hP, part2b P K hK0 hK1 hne hP⟩⟩
