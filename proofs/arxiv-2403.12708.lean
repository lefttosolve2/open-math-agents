import OMAStatements.S_arxiv_2403_12708
import Mathlib.Tactic

open OMA.S_arxiv_2403_12708
open Set

private def minNorm : TNorm where
  mul := min
  continuous_mul := continuous_fst.min continuous_snd
  comm := min_comm
  assoc := min_assoc
  mono := min_le_min
  one_mul x := min_eq_right x.property.2

private def dirac {X : Type} [TopologicalSpace X] (x : X) : Measures minNorm X :=
  ⟨fun f => f x, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A max-min combination with the second weight equal to one. -/
private def mix {X : Type} [TopologicalSpace X] (t : Interval)
    (a b : Measures minNorm X) : Measures minNorm X := by
  refine ⟨fun f => max (min t (a.val f)) (b.val f), ?_, ?_, ?_⟩
  · dsimp only
    rw [a.property.1, b.property.1]
    exact max_eq_right (le_trans (min_le_right _ _) le_rfl)
  · intro c f
    dsimp only
    rw [a.property.2.1 c f, b.property.2.1 c f]
    change max (min t (min c (a.val f))) (min c (b.val f)) =
      min c (max (min t (a.val f)) (b.val f))
    rw [min_max_distrib_left, min_left_comm t c]
  · intro f g
    dsimp only
    rw [a.property.2.2 f g, b.property.2.2 f g]
    change max (min t (max (a.val f) (a.val g))) (max (b.val f) (b.val g)) =
      max (max (min t (a.val f)) (b.val f)) (max (min t (a.val g)) (b.val g))
    rw [min_max_distrib_left]
    ac_rfl

private theorem measure_mono {X : Type} [TopologicalSpace X]
    (μ : Measures minNorm X) {f g : Test X} (h : ∀ x, f x ≤ g x) :
    μ.val f ≤ μ.val g := by
  have eq : f ⊔ g = g := ContinuousMap.ext fun x => sup_eq_right.mpr (h x)
  have hm := μ.property.2.2 f g
  rw [eq] at hm
  exact le_sup_left.trans_eq hm.symm

private noncomputable def half : Interval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable def quarter : Interval := ⟨1 / 4, by constructor <;> norm_num⟩

private theorem quarter_lt_half : quarter < half := by
  change (1 / 4 : ℝ) < 1 / 2
  norm_num

private def reflectInterval : C(Interval, Interval) :=
  ⟨fun t => ⟨1 - t.val, sub_nonneg.mpr t.property.2, sub_le_self _ t.property.1⟩,
    (continuous_const.sub continuous_subtype_val).subtype_mk _⟩

private theorem open_mem_has_smaller (S : Set Interval) (hS : IsOpen S)
    (hh : half ∈ S) : ∃ t ∈ S, t < half := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS half hh
  let d : ℝ := min (ε / 2) (1 / 4)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hdq : d ≤ 1 / 4 := min_le_right _ _
  have hdε : d ≤ ε / 2 := min_le_left _ _
  let t : Interval := ⟨1 / 2 - d, by constructor <;> linarith⟩
  refine ⟨t, hball ?_, ?_⟩
  · change dist (1 / 2 - d) (1 / 2 : ℝ) < ε
    rw [Real.dist_eq]
    have heq : (1 / 2 - d : ℝ) - 1 / 2 = -d := by ring
    rw [heq, abs_neg, abs_of_pos hd]
    linarith
  · change (1 / 2 - d : ℝ) < 1 / 2
    linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_12708.main) := by
  intro hopen
  let : TopologicalSpace (Fin 3) := ⊥
  let : DiscreteTopology (Fin 3) := ⟨rfl⟩
  let χ (i : Fin 3) : Test (Fin 3) :=
    ⟨fun j => if j = i then 1 else 0, continuous_of_discreteTopology⟩
  let a : Measures minNorm (Fin 3) := mix 1 (dirac 0) (dirac 1)
  let b : Measures minNorm (Fin 3) := dirac 2
  let μ₀ : Measures minNorm (Measures minNorm (Fin 3)) := mix half (dirac a) (dirac b)
  let ν (t : Interval) : Measures minNorm (Fin 3) :=
    mix half (dirac 0) (mix t (dirac 1) b)
  let φ : Test (Measures minNorm (Fin 3)) := evalAt (χ 0) ⊓ reflectInterval.comp (evalAt (χ 1))
  let U : Set (Measures minNorm (Measures minNorm (Fin 3))) := {μ | μ.val φ < quarter}

  have hχ (t : Interval) : (ν t).val (χ 0) = half ∧ (ν t).val (χ 1) = t := by
    constructor <;>
      simp [ν, mix, b, dirac, χ, show min half (1 : Interval) = half from
        min_eq_left half.property.2,
        show ∀ q : Interval, min q 1 = q from fun q => min_eq_left q.property.2]

  have ha : φ a = 0 := by
    have h : a.val (χ 1) = 1 := by
      change max (min (1 : Interval) (χ 1 0)) (χ 1 1) = 1
      simp [χ]
    change min (a.val (χ 0)) (reflectInterval (a.val (χ 1))) = 0
    rw [h, show reflectInterval 1 = 0 from Subtype.ext (by change (1 : ℝ) - 1 = 0; norm_num)]
    exact min_eq_right (a.val (χ 0)).property.1

  have hb : φ b = 0 := by
    change min (χ 0 2) (reflectInterval (χ 1 2)) = 0
    simp [χ]

  have hμ₀ : μ₀ ∈ U := by
    change max (min half (φ a)) (φ b) < quarter
    rw [ha, hb, show min half (0 : Interval) = 0 from min_eq_right half.property.1, max_self]
    change (0 : ℝ) < 1 / 4
    norm_num

  have hβ : barycenter minNorm μ₀ = ν half := by
    apply Subtype.ext
    funext f
    change max (min half (max (min (1 : Interval) (f 0)) (f 1))) (f 2) =
      max (min half (f 0)) (max (min half (f 1)) (f 2))
    rw [show min (1 : Interval) (f 0) = f 0 from min_eq_right (f 0).property.2, min_max_distrib_left, max_assoc]

  have hν : Continuous ν := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro f
    change Continuous fun t : Interval => max (min half (f 0)) (max (min t (f 1)) (f 2))
    exact continuous_const.max ((continuous_id.min continuous_const).max continuous_const)

  have hU : IsOpen U := isOpen_lt (evalAt φ).continuous continuous_const
  let V : Set Interval := ν ⁻¹' (barycenter minNorm '' U)
  have hV : IsOpen V := (hopen (Fin 3) minNorm U hU).preimage hν
  have hhalf : half ∈ V := ⟨μ₀, hμ₀, hβ⟩
  obtain ⟨t, ⟨μ, hμ, hμt⟩, ht⟩ := open_mem_has_smaller V hV hhalf

  -- A test function separates the two support points from any attempted lift
  -- of the perturbed barycenter.
  have hpt (p : Measures minNorm (Fin 3)) :
      (scale minNorm half (evalAt (χ 0))) p ≤ (evalAt (χ 1) ⊔ φ) p := by
    change min half (p.val (χ 0)) ≤ max (p.val (χ 1))
      (min (p.val (χ 0)) (reflectInterval (p.val (χ 1))))
    by_cases h : p.val (χ 1) ≤ half
    · apply le_max_of_le_right
      have h' : half ≤ reflectInterval (p.val (χ 1)) := by
        change (1 / 2 : ℝ) ≤ 1 - (p.val (χ 1)).val
        change (p.val (χ 1)).val ≤ (1 / 2 : ℝ) at h
        linarith
      rw [min_comm half]
      exact min_le_min_left _ h'
    · exact le_max_of_le_left ((min_le_left _ _).trans (le_of_lt (lt_of_not_ge h)))

  have hm := measure_mono μ hpt
  rw [μ.property.2.1, μ.property.2.2] at hm
  have h0 : μ.val (evalAt (χ 0)) = half :=
    (congrArg (fun p : Measures minNorm (Fin 3) => p.val (χ 0)) hμt).trans (hχ t).1
  have h1 : μ.val (evalAt (χ 1)) = t :=
    (congrArg (fun p : Measures minNorm (Fin 3) => p.val (χ 1)) hμt).trans (hχ t).2
  rw [h0, h1] at hm
  change min half half ≤ max t (μ.val φ) at hm
  rw [min_self] at hm
  exact (not_lt_of_ge hm) (max_lt ht (lt_trans hμ quarter_lt_half))


