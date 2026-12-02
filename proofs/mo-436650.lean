import OMAStatements.S_mo_436650
import Mathlib

open Filter Topology OMA.S_mo_436650

lemma infty_aux (v : ℕ → ℝ) (hv : Tendsto v atTop atTop) :
    Tendsto (fun n => ((v n : ℝ) : Line)) atTop (𝓝 (OnePoint.infty : Line)) := by
  have h1 : Tendsto v atTop (Filter.coclosedCompact ℝ) := by
    rw [coclosedCompact_eq_cocompact]
    exact hv.mono_right atTop_le_cocompact
  exact OnePoint.tendsto_coe_infty.comp h1

lemma coe_tendsto_aux (g : ℕ → ℝ) (t : ℝ) :
    Tendsto (fun n => ((g n : ℝ) : Line)) atTop (𝓝 ((t : ℝ) : Line)) ↔
      Tendsto g atTop (𝓝 t) :=
  (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).symm

theorem OMA.solution : type_of% @OMA.S_mo_436650.main := by
  intro h
  let f : ℝ → ℝ → ℝ := fun x y => x + Real.sin y
  have honto : ∀ t, ∃ x y, f x y = t := fun t => ⟨t, 0, by simp [f]⟩
  let X : Set Line := extend f {((0 : ℝ) : Line)} {OnePoint.infty}
  have hN : Number X := Number.apply f honto (Number.point _) (Number.point _)
  have hpi : Tendsto (fun n : ℕ => (n : ℝ) * Real.pi) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos
  have h2pi : Tendsto (fun n : ℕ => Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  have h0 : ((0 : ℝ) : Line) ∈ X := by
    refine ⟨_, rfl, _, rfl, fun _ => 0, fun n => (n : ℝ) * Real.pi, tendsto_const_nhds,
      infty_aux _ hpi, ?_⟩
    have : (fun n : ℕ => ((f 0 ((n : ℝ) * Real.pi) : ℝ) : Line)) = fun _ => ((0 : ℝ) : Line) := by
      funext n; simp [f, Real.sin_nat_mul_pi]
    rw [this]; exact tendsto_const_nhds
  have h1 : ((1 : ℝ) : Line) ∈ X := by
    refine ⟨_, rfl, _, rfl, fun _ => 0, fun n => Real.pi / 2 + (n : ℝ) * (2 * Real.pi),
      tendsto_const_nhds, infty_aux _ h2pi, ?_⟩
    have : (fun n : ℕ => ((f 0 (Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) : ℝ) : Line)) =
        fun _ => ((1 : ℝ) : Line) := by
      funext n; simp [f, Real.sin_add_nat_mul_two_pi]
    rw [this]; exact tendsto_const_nhds
  have hns : ¬ ∃ a : Line, X = {a} := by
    rintro ⟨a, ha⟩
    rw [ha] at h0 h1
    have : ((0 : ℝ) : Line) = ((1 : ℝ) : Line) := h0.trans h1.symm
    exact zero_ne_one (OnePoint.coe_injective this)
  have hmem : X ∈ {X : Set Line | Number X ∧ ¬ ∃ a : Line, X = {a}} := ⟨hN, hns⟩
  rw [h] at hmem
  have hX : X = Set.univ := hmem
  have h5 : ((5 : ℝ) : Line) ∈ X := hX ▸ Set.mem_univ _
  obtain ⟨a, ha, b, hb, u, v, hu, hv, hf⟩ := h5
  rw [Set.mem_singleton_iff] at ha
  subst ha
  rw [coe_tendsto_aux] at hu hf
  have hg : Tendsto (fun n => f (u n) (v n) - u n) atTop (𝓝 (5 - 0)) := hf.sub hu
  have hle : ∀ n, f (u n) (v n) - u n ≤ 1 := fun n => by simp [f, Real.sin_le_one]
  have := le_of_tendsto' hg hle
  norm_num at this
