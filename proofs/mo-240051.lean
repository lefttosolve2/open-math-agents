import OMAStatements.S_mo_240051

open OMA.S_mo_240051
open MeasureTheory

private lemma disagreement_image_ne_top
    (f g : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1) :
    volume ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
      {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x}) ≠ ⊤ := by
  have hsub :
      (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
          {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x} ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro y ⟨x, _, rfl⟩
    exact x.property
  exact (lt_of_le_of_lt (measure_mono hsub) (by simp)).ne

private lemma d_pos_of_ne
    (f g : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1)
    {x : Set.Icc (0 : ℝ) 1} (hx : f x ≠ g x) : 0 < d f g := by
  classical
  have hopen : IsOpen {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x} :=
    isOpen_ne_fun f.continuous g.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
  let δ : ℝ := ε / 2
  let a : ℝ := max 0 ((x : ℝ) - δ)
  let b : ℝ := min 1 ((x : ℝ) + δ)
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  have hx0 : 0 ≤ (x : ℝ) := x.property.1
  have hx1 : (x : ℝ) ≤ 1 := x.property.2
  have hab : a < b := by
    dsimp [a, b]
    apply max_lt
    · apply lt_min
      · norm_num
      · linarith
    · apply lt_min <;> linarith
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hIoo : Set.Ioo a b ⊆
      (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
        {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x} := by
    intro y hy
    have hya : a < y := hy.1
    have hyb : y < b := hy.2
    have hy0 : 0 ≤ y := ha0.trans hya.le
    have hy1 : y ≤ 1 := hyb.le.trans hb1
    let z : Set.Icc (0 : ℝ) 1 := ⟨y, hy0, hy1⟩
    have hlow : (x : ℝ) - δ < y :=
      (le_max_right (0 : ℝ) ((x : ℝ) - δ)).trans_lt hya
    have hupp : y < (x : ℝ) + δ :=
      hyb.trans_le (min_le_right (1 : ℝ) ((x : ℝ) + δ))
    have hdist : dist z x < ε := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |y - (x : ℝ)| < ε
      rw [abs_lt]
      constructor
      · dsimp [δ] at hlow
        linarith
      · dsimp [δ] at hupp
        linarith
    have hz : z ∈ {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x} := hball hdist
    exact ⟨z, hz, rfl⟩
  have hvol : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hvol' : 0 < volume ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
      {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x}) :=
    hvol.trans_le (measure_mono hIoo)
  exact ENNReal.toReal_pos hvol'.ne' (disagreement_image_ne_top f g)

theorem OMA.solution : type_of% @OMA.S_mo_240051.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f g
    exact ENNReal.toReal_nonneg
  · intro f g
    constructor
    · intro hzero
      apply Homeomorph.ext
      intro x
      by_contra hx
      exact (ne_of_gt (d_pos_of_ne f g hx)) hzero
    · intro hfg
      subst g
      simp [d]
  · intro f g
    unfold d
    have hset : {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x} =
        {x : Set.Icc (0 : ℝ) 1 | g x ≠ f x} := by
      ext x
      exact ne_comm
    rw [hset]
  · intro f g h
    have hfin_fg := disagreement_image_ne_top f g
    have hfin_gh := disagreement_image_ne_top g h
    have hsub :
        (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
            {x : Set.Icc (0 : ℝ) 1 | f x ≠ h x} ⊆
          ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
            {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x}) ∪
          ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
            {x : Set.Icc (0 : ℝ) 1 | g x ≠ h x}) := by
      rintro y ⟨x, hx, rfl⟩
      by_cases hfg : f x = g x
      · right
        refine ⟨x, ?_, rfl⟩
        intro hgh
        exact hx (hfg.trans hgh)
      · left
        exact ⟨x, hfg, rfl⟩
    have hmeasure :
        volume ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
            {x : Set.Icc (0 : ℝ) 1 | f x ≠ h x}) ≤
          volume ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
            {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x}) +
          volume ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
            {x : Set.Icc (0 : ℝ) 1 | g x ≠ h x}) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have hsum :
        volume ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
            {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x}) +
          volume ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
            {x : Set.Icc (0 : ℝ) 1 | g x ≠ h x}) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hfin_fg, hfin_gh⟩
    change
      (volume ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
        {x : Set.Icc (0 : ℝ) 1 | f x ≠ h x})).toReal ≤
      (volume ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
        {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x})).toReal +
      (volume ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ''
        {x : Set.Icc (0 : ℝ) 1 | g x ≠ h x})).toReal
    rw [← ENNReal.toReal_add hfin_fg hfin_gh]
    exact ENNReal.toReal_mono hsum hmeasure
