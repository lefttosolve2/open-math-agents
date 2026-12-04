import OMAStatements.S_mo_228526
import Mathlib

namespace OMA.MO228526

open OMA.S_mo_228526

abbrev K := Multiplicative (ZMod 2 × ZMod 2)

def ga : K := Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)
def hb : K := Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)

noncomputable def ρ0 : K → Real.Angle := fun x => if x = ga then ((Real.pi / 2 : ℝ) : Real.Angle) else 0

noncomputable def θ0 : K → K → Real.Angle := fun _ _ => 0

lemma θ0_cocycle : IsCocycle θ0 := by
  intro g h k; simp [θ0]

lemma comm_ne : commIntegral (gaugeTransform θ0 ρ0) ga hb ≠ commIntegral θ0 ga hb := by
  have e1 : (1 : K) ≠ ga := by decide
  have e2 : hb ≠ ga := by decide
  have e3 : ga * hb ≠ ga := by decide
  have e4 : ga⁻¹ = ga := by decide
  have e5 : ga * hb * ga⁻¹ = hb := by decide
  have e6 : hb⁻¹ = hb := by decide
  have e7 : hb * hb = 1 := by decide
  have hpi : ((Real.pi / 2 : ℝ) : Real.Angle) + ((Real.pi / 2 : ℝ) : Real.Angle) = (Real.pi : Real.Angle) := by
    rw [← Real.Angle.coe_add]; congr 1; ring
  have r1 : ρ0 1 = 0 := if_neg e1
  have r2 : ρ0 hb = 0 := if_neg e2
  have r3 : ρ0 (ga * hb) = 0 := if_neg e3
  have r4 : ρ0 ga = ((Real.pi / 2 : ℝ) : Real.Angle) := if_pos rfl
  have e8 : ga * hb * ga * hb = 1 := by decide
  have e5' : ga * hb * ga = hb := by decide
  have hval : commIntegral (gaugeTransform θ0 ρ0) ga hb =
      ((Real.pi / 2 : ℝ) : Real.Angle) + ((Real.pi / 2 : ℝ) : Real.Angle) := by
    simp only [commIntegral, gaugeTransform, θ0, e4, e5', e6, e7, one_mul, r1, r2, r3, r4]
    abel
  have hz : commIntegral θ0 ga hb = 0 := by simp [commIntegral, θ0]
  rw [hval, hpi, hz]
  exact Real.Angle.pi_ne_zero

lemma loop_eq_comm (θ : K → K → Real.Angle) (g h : K) :
    loopIntegral θ [g, h, g⁻¹, h⁻¹] = commIntegral θ g h := by
  simp only [loopIntegral, loopAux, commIntegral, one_mul, add_zero, add_assoc]

end OMA.MO228526

open OMA.S_mo_228526 OMA.MO228526 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_228526.main) := by
  rintro (hA | hB)
  · exact comm_ne (hA K θ0 ρ0 ga hb θ0_cocycle (by decide))
  · have hprod : [ga, hb, ga⁻¹, hb⁻¹].prod = 1 := by decide
    have key := hB K θ0 ρ0 [ga, hb, ga⁻¹, hb⁻¹] θ0_cocycle hprod
    rw [loop_eq_comm, loop_eq_comm] at key
    exact comm_ne key
