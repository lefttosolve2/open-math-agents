import OMAStatements.S_mo_209824
import Mathlib

open OMA.S_mo_209824 MeasureTheory

namespace OMA.P_mo_209824

/-- The closed standard triangle. -/
def E : Set (Fin 2 → ℝ) := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}

lemma measurableSet_E : MeasurableSet E := by
  apply IsClosed.measurableSet
  simp only [E, Set.ofPred_and]
  refine IsClosed.inter (isClosed_le continuous_const (continuous_apply 0)) ?_
  refine IsClosed.inter (isClosed_le continuous_const (continuous_apply 1)) ?_
  exact isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const

/-- The reflection `p ↦ (1,1) - p` as translation after a linear map. -/
def negL : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' !![-1, 0; 0, -1]

lemma negL_apply (p : Fin 2 → ℝ) (i : Fin 2) : negL p i = - p i := by
  fin_cases i <;> simp [negL, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

def E' : Set (Fin 2 → ℝ) := (fun p => ![1, 1] + p) '' (negL '' E)

lemma volume_E' : volume E' = volume E := by
  rw [E', Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, negL,
    LinearMap.det_toLin', Matrix.det_fin_two_of]
  norm_num

/-- The line `p 0 + p 1 = 1`. -/
def phi : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 + LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1

def Lline : AffineSubspace ℝ (Fin 2 → ℝ) := AffineSubspace.mk' ![1, 0] (LinearMap.ker phi)

lemma mem_Lline (p : Fin 2 → ℝ) (h : p 0 + p 1 = 1) : p ∈ Lline := by
  rw [Lline, AffineSubspace.mem_mk', LinearMap.mem_ker]
  simp [phi, Matrix.vecHead, Matrix.vecTail]
  linarith

lemma Lline_ne_top : Lline ≠ ⊤ := by
  intro h
  have : (0 : Fin 2 → ℝ) ∈ Lline := by rw [h]; exact AffineSubspace.mem_top _ _ _
  rw [Lline, AffineSubspace.mem_mk', LinearMap.mem_ker] at this
  simp [phi] at this

lemma volume_E_le : volume E + volume E ≤ 1 := by
  have h := measure_union_add_inter (μ := volume) E' measurableSet_E
  rw [volume_E'] at h
  rw [← h]
  have h1 : E' ∪ E ⊆ Set.Icc (0 : Fin 2 → ℝ) 1 := by
    rintro p (⟨q, ⟨r, hr, rfl⟩, rfl⟩ | hp)
    · simp only [E, Set.mem_ofPred_eq] at hr
      constructor <;> intro i <;> fin_cases i <;> simp [negL_apply] <;> linarith
    · simp only [E, Set.mem_ofPred_eq] at hp
      constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
  have h2 : E' ∩ E ⊆ (Lline : Set (Fin 2 → ℝ)) := by
    rintro p ⟨⟨q, ⟨r, hr, rfl⟩, rfl⟩, hp⟩
    simp only [E, Set.mem_ofPred_eq] at hr hp
    apply mem_Lline
    simp [negL_apply] at hp ⊢
    linarith
  have h3 : volume (Set.Icc (0 : Fin 2 → ℝ) 1) = 1 := by
    rw [Real.volume_Icc_pi]; simp
  calc volume (E' ∪ E) + volume (E' ∩ E) ≤ volume (Set.Icc (0 : Fin 2 → ℝ) 1) +
        volume (Lline : Set (Fin 2 → ℝ)) := add_le_add (measure_mono h1) (measure_mono h2)
    _ = 1 := by rw [h3, Measure.addHaar_affineSubspace _ _ Lline_ne_top, add_zero]


def S3 : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1)}

def T : Set (Fin 2 → ℝ) := convexHull ℝ (latticePt '' (S3 : Set (ℤ × ℤ)))

lemma convex_E : Convex ℝ E := by
  intro p hp q hq a b ha hb hab
  simp only [E, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp hq ⊢
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma T_sub_E : T ⊆ E := by
  apply convexHull_min _ convex_E
  rintro _ ⟨z, hz, rfl⟩
  simp only [S3, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl <;> simp [E, latticePt]

lemma pt_mem (z : ℤ × ℤ) (hz : z ∈ S3) : latticePt z ∈ T :=
  subset_convexHull ℝ _ ⟨z, by simpa using hz, rfl⟩

lemma E_sub_T : E ⊆ T := by
  intro p hp
  simp only [E, Set.mem_ofPred_eq] at hp
  have h0 := pt_mem (0, 0) (by simp [S3])
  have h1 := pt_mem (1, 0) (by simp [S3])
  have h2 := pt_mem (0, 1) (by simp [S3])
  have := (convex_convexHull ℝ (latticePt '' (S3 : Set (ℤ × ℤ)))).sum_mem
    (t := Finset.univ) (w := ![1 - p 0 - p 1, p 0, p 1])
    (z := ![latticePt (0, 0), latticePt (1, 0), latticePt (0, 1)])
    (by intro i _; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; ring)
    (by intro i _; fin_cases i <;> assumption)
  have hp' : p = ∑ i, (![1 - p 0 - p 1, p 0, p 1] : Fin 3 → ℝ) i •
      (![latticePt (0, 0), latticePt (1, 0), latticePt (0, 1)] : Fin 3 → Fin 2 → ℝ) i := by
    funext j
    fin_cases j <;> simp [Fin.sum_univ_three, latticePt]
  rw [hp']
  exact this

lemma interior_T : (interior T).Nonempty := by
  refine ⟨![1/4, 1/4], ?_⟩
  have hsub : Metric.ball (![1/4, 1/4] : Fin 2 → ℝ) (1/8) ⊆ T := by
    intro p hp
    apply E_sub_T
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)] at hp
    have h0 := hp 0
    have h1 := hp 1
    simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [abs_lt] at h0 h1
    simp only [E, Set.mem_ofPred_eq]
    refine ⟨by linarith, by linarith, by linarith⟩
  exact interior_mono hsub (Metric.isOpen_ball.subset_interior_iff.2 le_rfl
    (Metric.mem_ball_self (by norm_num)))

lemma area_T_le : area T ≤ 1 / 2 := by
  have h := volume_E_le
  have hfin : volume E ≠ ⊤ := by
    intro h'; rw [h'] at h; simp at h
  have hT : volume T ≤ volume E := measure_mono T_sub_E
  have hTfin : volume T ≠ ⊤ := ne_top_of_le_ne_top hfin hT
  have h2 : (volume E).toReal + (volume E).toReal ≤ 1 := by
    rw [← ENNReal.toReal_add hfin hfin]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)
  have h3 : (volume T).toReal ≤ (volume E).toReal := ENNReal.toReal_mono hfin hT
  rw [area]
  linarith


lemma para_eq (v a b : ℤ × ℤ) : latticeParallelogram v a b =
    (fun p => latticePt v + p) ''
      (Matrix.toLin' !![(a.1 : ℝ), (b.1 : ℝ); (a.2 : ℝ), (b.2 : ℝ)] '' Set.Icc 0 1) := by
  ext p
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨_, ⟨![s, t], ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · intro i; fin_cases i <;> simp [hs.1, ht.1]
    · intro i; fin_cases i <;> simp [hs.2, ht.2]
    · funext i
      fin_cases i <;> simp [latticePt] <;> ring
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x 0, ⟨hx.1 0, hx.2 0⟩, x 1, ⟨hx.1 1, hx.2 1⟩, ?_⟩
    funext i
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, latticePt] <;> ring

lemma area_para (v a b : ℤ × ℤ) :
    area (latticeParallelogram v a b) = |(a.1 : ℝ) * b.2 - b.1 * a.2| := by
  rw [area, para_eq, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    LinearMap.det_toLin', Matrix.det_fin_two_of, Real.volume_Icc_pi]
  simp

end OMA.P_mo_209824

theorem OMA.solution : type_of% @OMA.S_mo_209824.main := by
  intro α h
  obtain ⟨v, a, b, hsub, harea⟩ := h OMA.P_mo_209824.T ⟨OMA.P_mo_209824.S3, rfl,
    OMA.P_mo_209824.interior_T⟩
  rw [OMA.P_mo_209824.area_para] at harea
  obtain ⟨s0, -, t0, -, e0⟩ := hsub (OMA.P_mo_209824.pt_mem (0, 0)
    (by simp [OMA.P_mo_209824.S3]))
  obtain ⟨s1, -, t1, -, e1⟩ := hsub (OMA.P_mo_209824.pt_mem (1, 0)
    (by simp [OMA.P_mo_209824.S3]))
  obtain ⟨s2, -, t2, -, e2⟩ := hsub (OMA.P_mo_209824.pt_mem (0, 1)
    (by simp [OMA.P_mo_209824.S3]))
  have e00 := congrFun e0 0
  have e01 := congrFun e0 1
  have e10 := congrFun e1 0
  have e11 := congrFun e1 1
  have e20 := congrFun e2 0
  have e21 := congrFun e2 1
  simp [latticePt] at e00 e01 e10 e11 e20 e21
  set D : ℝ := (a.1 : ℝ) * b.2 - b.1 * a.2 with hD
  have h1 : (s1 - s0) * a.1 + (t1 - t0) * b.1 = (1 : ℝ) := by linarith
  have h2 : (s1 - s0) * a.2 + (t1 - t0) * b.2 = (0 : ℝ) := by linarith
  have h4 : (s2 - s0) * a.2 + (t2 - t0) * b.2 = (1 : ℝ) := by linarith
  have key : ((s1 - s0) * (t2 - t0) - (t1 - t0) * (s2 - s0)) * D = 1 := by
    rw [hD]
    linear_combination ((s2 - s0) * a.2 + (t2 - t0) * b.2) * h1 + h4 -
      ((s2 - s0) * a.1 + (t2 - t0) * b.1) * h2
  have hD0 : D ≠ 0 := by
    intro h0; rw [h0, mul_zero] at key; exact zero_ne_one key
  have hDz : D = ((a.1 * b.2 - b.1 * a.2 : ℤ) : ℝ) := by rw [hD]; push_cast; ring
  have hD1 : 1 ≤ |D| := by
    rw [hDz] at hD0 ⊢
    have hz : (a.1 * b.2 - b.1 * a.2 : ℤ) ≠ 0 := by exact_mod_cast hD0
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz
  have hT := OMA.P_mo_209824.area_T_le
  have hT0 : 0 ≤ area OMA.P_mo_209824.T := ENNReal.toReal_nonneg
  by_contra hα
  have hα' : α < 2 := lt_of_not_ge hα
  rcases hT0.lt_or_eq with hpos | h0
  · nlinarith [mul_pos (sub_pos.2 hα') hpos]
  · rw [← h0, mul_zero] at harea
    linarith
