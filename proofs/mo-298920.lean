import OMAStatements.S_mo_298920
import Mathlib

open OMA.S_mo_298920 MeasureTheory ProbabilityTheory
open scoped NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298920.main) := by
  intro hmain
  obtain ⟨F, hF⟩ := hmain 1
  let m : Fin 2 → ℝ := fun _ => 0
  let v : Fin 2 → ℝ≥0 := fun _ => 1
  let P : Measure ℝ := gaussianReal 0 1
  have hid : HasLaw (fun ω : ℝ => ω) P P := ⟨aemeasurable_id, Measure.map_id⟩
  have hneg : HasLaw (fun ω : ℝ => -ω) P P := by
    have h := gaussianReal_neg (μ := 0) (v := 1) hid
    rw [neg_zero] at h
    exact h
  have h1 := congrArg Prod.fst (hF ℝ P m v (fun _ ω => ω) (fun _ => hid))
  have hm1 : (fun ω : ℝ => sampleMax 1 (fun _ => ω)) = fun ω => ω := by
    ext ω; simp [sampleMax]
  rw [hm1, integral_id_gaussianReal] at h1
  let X2 : Fin 2 → ℝ → ℝ := fun i ω => if i = 0 then ω else -ω
  have hX2 : ∀ i : Fin 2, HasLaw (X2 i) (gaussianReal (m i) (v i)) P := by
    intro i; fin_cases i
    · simpa [X2, m, v] using hid
    · simpa [X2, m, v] using hneg
  have h2 := congrArg Prod.fst (hF ℝ P m v X2 hX2)
  have hm2 : (fun ω : ℝ => sampleMax 1 (fun i => X2 i ω)) = fun ω => |ω| := by
    ext ω
    dsimp [sampleMax, X2]
    rcases le_total 0 ω with h | h
    · rw [abs_of_nonneg h, max_eq_left (by linarith)]
    · rw [abs_of_nonpos h, max_eq_right (by linarith)]
  rw [hm2, h1] at h2
  have hint : Integrable (fun ω : ℝ => |ω|) P :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) (1 : ℝ≥0)).integrable (by simp)).abs
  have h0 : P ({0} : Set ℝ) = 0 := by
    dsimp [P]
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    exact withDensity_absolutelyContinuous _ _ (by simp)
  have hsupp : Function.support (fun ω : ℝ => |ω|) = ({0} : Set ℝ)ᶜ := by
    ext ω; simp
  have hpos : 0 < P (Function.support fun ω : ℝ => |ω|) := by
    rw [hsupp, prob_compl_eq_one_sub (measurableSet_singleton 0), h0, tsub_zero]
    exact zero_lt_one
  have hlt : 0 < ∫ ω : ℝ, |ω| ∂P :=
    (integral_pos_iff_support_of_nonneg_ae (ae_of_all P fun ω => abs_nonneg ω) hint).mpr hpos
  linarith
