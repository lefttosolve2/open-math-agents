import OMAStatements.S_mo_78188
import Mathlib

namespace Mo78188

open Filter OMA.S_mo_78188

noncomputable section

def word3 : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)]
def angles3 (a b c : ℝ) : Fin 3 → ℝ := ![a,b,c]

theorem flat3 (a c t : ℝ) :
    rotations 3 3 word3 (angles3 (a+t) (Real.pi/2) (c-t)) =
    rotations 3 3 word3 (angles3 a (Real.pi/2) c) := by
  funext x i
  change givens 3 0 1 (a+t)
    (givens 3 0 2 (Real.pi/2) (givens 3 1 2 (c-t) x)) i =
    givens 3 0 1 a (givens 3 0 2 (Real.pi/2) (givens 3 1 2 c x)) i
  fin_cases i
  · simp [givens, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
    linear_combination (Real.cos_sq_add_sin_sq t) *
      (-Real.cos a * Real.cos c * x 2 - Real.cos a * Real.sin c * x 1 -
        Real.sin a * Real.cos c * x 1 + Real.sin a * Real.sin c * x 2)
  · simp [givens, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
    linear_combination (Real.cos_sq_add_sin_sq t) *
      (-Real.sin a * Real.cos c * x 2 - Real.sin a * Real.sin c * x 1 +
        Real.cos a * Real.cos c * x 1 - Real.cos a * Real.sin c * x 2)
  · simp [givens]


theorem localSingular_of_curve {n m : ℕ}
  (w : Fin m → Fin n × Fin n) (θ : Fin m → ℝ)
  (curve : ℝ → Fin m → ℝ)
  (hc : ContinuousAt curve 0)
  (h0 : curve 0 = θ)
  (hflat : ∀ t, rotations n m w (curve t) = rotations n m w θ)
  (hinj : ∀ t, curve t = θ → t = 0) :
    LocalSingular n m w θ := by
  intro U hU
  have hpre : curve ⁻¹' U ∈ nhds (0:ℝ) :=
    hc.tendsto (by simpa only [h0] using hU)
  have hpreGT : curve ⁻¹' U ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin_of_mem_nhds hpre
  have hposGT : Set.Ioi (0:ℝ) ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := self_mem_nhdsWithin
  haveI : NeBot (nhdsWithin (0:ℝ) (Set.Ioi 0)) :=
    nhdsGT_neBot_of_exists_gt ⟨1, by norm_num⟩
  obtain ⟨t, ht⟩ := (Filter.nonempty_of_mem (Filter.inter_mem hpreGT hposGT))
  refine ⟨curve t, ht.1, ?_, hflat t⟩
  intro he
  have hzero : t = 0 := hinj t he
  exact (ne_of_gt ht.2) hzero


def baseAngles : Fin 3 → ℝ :=
  angles3 (Real.pi / 2) (Real.pi / 2) (Real.pi / 2)

def movingAngles (t : ℝ) : Fin 3 → ℝ :=
  angles3 (Real.pi / 2 + t) (Real.pi / 2) (Real.pi / 2 - t)

theorem movingAngles_cont : ContinuousAt movingAngles 0 := by
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · change ContinuousAt (fun t : ℝ => Real.pi / 2 + t) 0
    fun_prop
  · change ContinuousAt (fun _ : ℝ => Real.pi / 2) 0
    fun_prop
  · change ContinuousAt (fun t : ℝ => Real.pi / 2 - t) 0
    fun_prop

theorem movingAngles_zero : movingAngles 0 = baseAngles := by
  funext i
  fin_cases i <;> simp [movingAngles, baseAngles, angles3]

theorem movingAngles_eq_base (t : ℝ) (h : movingAngles t = baseAngles) :
    t = 0 := by
  have ht := congrArg (fun f : Fin 3 → ℝ => f 0) h
  change Real.pi/2 + t = Real.pi/2 at ht
  linarith

theorem base_singular : LocalSingular 3 3 word3 baseAngles := by
  refine localSingular_of_curve word3 baseAngles movingAngles
    movingAngles_cont movingAngles_zero ?_ movingAngles_eq_base
  intro t
  exact flat3 (Real.pi / 2) (Real.pi / 2) t

theorem distinctPlanes : Function.Injective word3 := by decide

theorem increasingPlanes : ∀ t : Fin 3, (word3 t).1 < (word3 t).2 := by
  intro t
  fin_cases t <;> decide

theorem base_no_boundary :
    ∀ t : Fin 3, baseAngles t ≠ 0 ∧ baseAngles t ≠ Real.pi := by
  intro t
  fin_cases t <;> simp [baseAngles, angles3]
  all_goals intro h <;> nlinarith [Real.pi_pos]


end

end Mo78188

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78188.main) := by
  intro h
  have hwrong := h 3 3 (by omega) (by norm_num) Mo78188.word3
    Mo78188.increasingPlanes Mo78188.distinctPlanes
    Mo78188.baseAngles Mo78188.base_no_boundary
  exact hwrong Mo78188.base_singular
