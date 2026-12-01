import OMAStatements.S_mo_298375
open MeasureTheory ProbabilityTheory Real OMA.S_mo_298375
noncomputable section
namespace CEx
abbrev A := AddCircle (2 * π)
abbrev I := Set.Icc (0:ℝ) 1
abbrev V := C(I, Fin 2 → ℝ)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
abbrev μ : Measure A := AddCircle.haarAddCircle
local instance pb (E : Type) [TopologicalSpace E] : BorelSpace C(I,E) := ⟨rfl⟩
def path (s : ℝ) (x : A) : V := ⟨fun t i => if i = 0 then Angle.cos x - t.val * Angle.sin x else s * (Angle.sin x + t.val * Angle.cos x), by
  apply continuous_pi
  intro i
  split_ifs <;> fun_prop⟩
theorem cp (s : ℝ) : Continuous (path s) := by
  have hc : Continuous (fun p : A × I => Angle.cos p.1) := Angle.continuous_cos.comp continuous_fst
  have hs : Continuous (fun p : A × I => Angle.sin p.1) := Angle.continuous_sin.comp continuous_fst
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  change Continuous fun p : A × I => if i = 0 then _ else _
  split_ifs <;> fun_prop
theorem cq (l : Fin 2 → ℝ) (s : ℝ) : Continuous (fun x => proj l (path s x)) := by
  have hc : Continuous (fun p : A × I => Angle.cos p.1) := Angle.continuous_cos.comp continuous_fst
  have hs : Continuous (fun p : A × I => Angle.sin p.1) := Angle.continuous_sin.comp continuous_fst
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : A × I => ∑ i, l i * path s p.1 p.2 i)
  simp [path,Fin.sum_univ_two]
  fun_prop
theorem shift (f : A → C(I,ℝ)) (hf : Continuous f) (a : A) : Measure.map (fun x => f (a+x)) μ = Measure.map f μ := by
  have h := measurePreserving_add_left μ a
  exact (Measure.map_map hf.measurable h.measurable).symm.trans (by rw [h.map_eq])
theorem laws (l : Fin 2 → ℝ) : IdentDistrib (fun x => proj l (path 1 x)) (fun x => proj l (path (-1) x)) μ μ := by
  refine ⟨(cq l 1).measurable.aemeasurable, (cq l (-1)).measurable.aemeasurable, ?_⟩
  let z : ℂ := ⟨l 0,l 1⟩
  let a : A := (z.arg : Angle)
  have hc : ‖z‖ * Angle.cos a = l 0 := Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * Angle.sin a = l 1 := Complex.norm_mul_sin_arg z
  rw [← shift _ (cq l 1) a, ← shift _ (cq l (-1)) (-a)]
  congr 1
  funext x
  ext t
  have ca (u v : A) : Angle.cos (u+v) = Angle.cos u * Angle.cos v - Angle.sin u * Angle.sin v := Angle.cos_add u v
  have sa (u v : A) : Angle.sin (u+v) = Angle.sin u * Angle.cos v + Angle.cos u * Angle.sin v := Angle.sin_add u v
  have cn : Angle.cos (-a) = Angle.cos a := Angle.cos_neg a
  have sn : Angle.sin (-a) = -Angle.sin a := Angle.sin_neg a
  simp [proj,path,Fin.sum_univ_two,ca,sa,cn,sn]
  rw [← hc, ← hs]
  ring
end CEx
open CEx in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298375.main) := by
  intro h
  letI : Fact (0 < 2 * π) := ⟨by positivity⟩
  letI : BorelSpace V := ⟨rfl⟩
  have hd := h 2 le_rfl A A μ μ inferInstance inferInstance (path 1) (path (-1)) (cp 1).measurable (cp (-1)).measurable laws
  let D (v : V) := v 0 0 * (v 1 1 - v 0 1) - v 0 1 * (v 1 0 - v 0 0)
  have hc : Continuous D := by dsimp [D]; fun_prop
  have hd' (s : ℝ) (x : A) : D (path s x) = s := by
    simp [D,path]
    nlinarith [congrArg (fun y : ℝ => s*y) (Angle.cos_sq_add_sin_sq x)]
  have he := hd.ae_snd (p := fun v => D v = 1) (measurableSet_eq_fun hc.measurable measurable_const) (Filter.Eventually.of_forall (hd' 1))
  obtain ⟨x,hx⟩ := he.exists
  change D (path (-1) x) = 1 at hx
  rw [hd'] at hx
  norm_num at hx
