import OMAStatements.S_mo_257332
import Mathlib

noncomputable def OMA.S_mo_257332.ex (t : ℝ) : NNReal := ⟨Real.exp t, (Real.exp_pos t).le⟩

def OMA.S_mo_257332.upS (S : Set ℝ) : Set (Fin 2 → NNReal) :=
  {x | ∃ t ∈ S, OMA.S_mo_257332.ex t ≤ x 0 ∧ OMA.S_mo_257332.ex (-t) ≤ x 1}

theorem OMA.S_mo_257332.ex_le (a b : ℝ) :
    OMA.S_mo_257332.ex a ≤ OMA.S_mo_257332.ex b ↔ a ≤ b := by
  rw [← NNReal.coe_le_coe]
  exact Real.exp_le_exp

theorem OMA.S_mo_257332.upS_inj : Function.Injective OMA.S_mo_257332.upS := by
  intro S S' h
  have key : ∀ S : Set ℝ, ∀ t, (![OMA.S_mo_257332.ex t, OMA.S_mo_257332.ex (-t)] ∈
      OMA.S_mo_257332.upS S ↔ t ∈ S) := by
    intro S t
    constructor
    · rintro ⟨t', ht', h1, h2⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      rw [OMA.S_mo_257332.ex_le] at h1 h2
      have : t' = t := by linarith
      rw [← this]; exact ht'
    · intro ht
      exact ⟨t, ht, by simp, by simp⟩
  ext t
  rw [← key S t, ← key S' t, h]

open Classical in
theorem OMA.S_mo_257332.upS_mono (S : Set ℝ) :
    Monotone (fun x : Fin 2 → NNReal => if x ∈ OMA.S_mo_257332.upS S then (1 : NNReal) else 0) := by
  intro x y hxy
  by_cases hx : x ∈ OMA.S_mo_257332.upS S
  · have hy : y ∈ OMA.S_mo_257332.upS S := by
      obtain ⟨t, ht, h1, h2⟩ := hx
      exact ⟨t, ht, h1.trans (hxy 0), h2.trans (hxy 1)⟩
    simp only [hx, hy, if_true]; exact le_rfl
  · simp only [hx, if_false]; exact zero_le

open Cardinal Classical in
theorem OMA.solution : type_of% @OMA.S_mo_257332.main := by
  intro hmain
  have hmeas : ∀ S : Set ℝ, MeasurableSet (OMA.S_mo_257332.upS S) := by
    intro S
    have hm := hmain 2 _ (OMA.S_mo_257332.upS_mono S)
    have := hm (measurableSet_singleton (1 : NNReal))
    convert this using 1
    ext x
    by_cases hx : x ∈ OMA.S_mo_257332.upS S <;> simp [hx]
  obtain ⟨b, hbc, hb⟩ :=
    (inferInstance : MeasurableSpace.CountablyGenerated (Fin 2 → NNReal)).isCountablyGenerated
  have hle : #{t : Set (Fin 2 → NNReal) | MeasurableSet t} ≤ 𝔠 := by
    have h1 : #b ≤ 𝔠 := (Cardinal.mk_le_aleph0_iff.mpr hbc.to_subtype).trans
      Cardinal.aleph0_le_continuum
    have h2 := MeasurableSpace.cardinal_measurableSet_le_continuum h1
    rw [← hb] at h2
    exact h2
  have hinj : #(Set ℝ) ≤ #{t : Set (Fin 2 → NNReal) | MeasurableSet t} :=
    Cardinal.mk_le_of_injective (f := fun S => ⟨OMA.S_mo_257332.upS S, hmeas S⟩)
      (fun S S' h => OMA.S_mo_257332.upS_inj (congrArg Subtype.val h))
  have hc : #(Set ℝ) ≤ 𝔠 := hinj.trans hle
  rw [Cardinal.mk_set, Cardinal.mk_real] at hc
  exact absurd hc (not_le.mpr (Cardinal.cantor 𝔠))
