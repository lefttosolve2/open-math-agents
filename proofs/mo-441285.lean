import OMAStatements.S_mo_441285

open OMA.S_mo_441285
open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441285.main) := by
  classical
  intro h
  letI : MeasurableSpace Bool := ⊤
  let a : Measure Bool := Measure.dirac false
  let b : Measure Bool := Measure.dirac true
  let μ : Measure Bool := a + b + b + b
  let ν : Measure Bool := a + a + b + b
  letI : SigmaFinite μ := by
    dsimp [μ, a, b]
    infer_instance
  have heval (x : Bool) (s : Set Bool) :
      Measure.dirac x s = if x ∈ s then 1 else 0 := by
    have hs : MeasurableSet s := trivial
    simp [Measure.dirac_apply', hs, Set.indicator_apply]
  have hmass : ν Set.univ = μ Set.univ := by
    simp [ν, μ, a, b, Measure.add_apply, heval]
  have hac : ν ≪ μ := by
    intro s hs
    simp only [μ, Measure.add_apply, add_eq_zero] at hs
    simp only [ν, Measure.add_apply, add_eq_zero]
    tauto
  obtain ⟨T, hm, hmap⟩ := h Bool μ ν hmass hac
  have hs : MeasurableSet ({false} : Set Bool) := trivial
  have he := congrArg (fun m : Measure Bool => m ({false} : Set Bool)) hmap
  change ν {false} = Measure.map T μ {false} at he
  rw [Measure.map_apply hm hs] at he
  by_cases hf : T false = false <;> by_cases ht : T true = false <;>
    norm_num [ν, μ, a, b, Measure.add_apply, heval, hf, ht] at he
