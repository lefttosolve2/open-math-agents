import OMAStatements.S_mo_338328
import Mathlib

open OMA.S_mo_338328 Filter Set
open scoped Topology

open Classical in
/-- The indicator of the rational numbers. -/
noncomputable def OMA.f338328 (x : ℝ) : ℝ :=
  if x ∈ Set.range ((↑) : ℚ → ℝ) then 1 else 0

theorem OMA.rat338328 (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    (5 / 4 * x ∈ Set.range ((↑) : ℚ → ℝ) ↔ x ∈ Set.range ((↑) : ℚ → ℝ)) ∧
    (5 / 4 * x / (1 - x) ∈ Set.range ((↑) : ℚ → ℝ) ↔ x ∈ Set.range ((↑) : ℚ → ℝ)) ∧
    (5 / 4 * x / (1 + x) ∈ Set.range ((↑) : ℚ → ℝ) ↔ x ∈ Set.range ((↑) : ℚ → ℝ)) := by
  have h1x : (0 : ℝ) < 1 - x := by linarith
  have h1x' : (0 : ℝ) < 1 + x := by linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨r, hr⟩
    refine ⟨r / (5 / 4), ?_⟩
    push_cast
    rw [hr]
    field_simp
  · rintro ⟨q, rfl⟩
    exact ⟨5 / 4 * q, by push_cast; ring⟩
  · rintro ⟨r, hr⟩
    have hrpos : (0 : ℝ) < r := by
      rw [hr]
      positivity
    have hne : (5 / 4 : ℝ) + r ≠ 0 := by positivity
    refine ⟨r / (5 / 4 + r), ?_⟩
    push_cast
    rw [eq_comm, eq_div_iff hne]
    have h2 : 5 / 4 * x = (r : ℝ) * (1 - x) := by
      rw [hr]
      field_simp
    linarith
  · rintro ⟨q, rfl⟩
    exact ⟨5 / 4 * q / (1 - q), by push_cast; ring⟩
  · rintro ⟨r, hr⟩
    have hrpos : (0 : ℝ) < r := by
      rw [hr]
      positivity
    have h2 : 5 / 4 * x = (r : ℝ) * (1 + x) := by
      rw [hr]
      field_simp
    have hne : (5 / 4 : ℝ) - r ≠ 0 := by
      intro h0
      have h3 : (r : ℝ) = 5 / 4 := by linarith
      rw [h3] at h2
      linarith
    refine ⟨r / (5 / 4 - r), ?_⟩
    push_cast
    rw [eq_comm, eq_div_iff hne]
    linarith
  · rintro ⟨q, rfl⟩
    exact ⟨5 / 4 * q / (1 + q), by push_cast; ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_338328.main := by
  refine ⟨5 / 4, OMA.f338328, OMA.f338328, by norm_num, by norm_num, ⟨fun x _ => rfl, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := OMA.rat338328 x hx.1 hx.2
    by_cases hq : x ∈ Set.range ((↑) : ℚ → ℝ)
    · unfold OMA.f338328
      rw [if_pos hq, if_pos (h1.2 hq), if_pos (h2.2 hq), if_pos (h3.2 hq)]
      ring
    · unfold OMA.f338328
      rw [if_neg hq, if_neg (fun h => hq (h1.1 h)), if_neg (fun h => hq (h2.1 h)),
        if_neg (fun h => hq (h3.1 h))]
      ring
  · rintro ⟨L, hL⟩
    have hu : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
      exact Eventually.of_forall fun n => by
        show (0 : ℝ) < 1 / ((n : ℝ) + 1)
        positivity
    have hw : Tendsto (fun n : ℕ => Real.sqrt 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.sqrt 2)
        rwa [mul_zero] at h
      · exact Eventually.of_forall fun n => by
          show (0 : ℝ) < Real.sqrt 2 * (1 / ((n : ℝ) + 1))
          positivity
    have h1 : ∀ n : ℕ, OMA.f338328 (1 / ((n : ℝ) + 1)) = 1 := by
      intro n
      unfold OMA.f338328
      exact if_pos ⟨1 / ((n : ℚ) + 1), by push_cast; ring⟩
    have h0 : ∀ n : ℕ, OMA.f338328 (Real.sqrt 2 * (1 / ((n : ℝ) + 1))) = 0 := by
      intro n
      unfold OMA.f338328
      refine if_neg ?_
      have hirr : Irrational (Real.sqrt 2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ)) :=
        irrational_sqrt_two.mul_ratCast (by positivity)
      have e : Real.sqrt 2 * (1 / ((n : ℝ) + 1)) = Real.sqrt 2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) := by
        push_cast
        ring
      rw [e]
      exact hirr
    have hL1 := hL.comp hu
    have hL0 := hL.comp hw
    have e1 : (OMA.f338328 ∘ fun n : ℕ => 1 / ((n : ℝ) + 1)) = fun _ => (1 : ℝ) := funext h1
    have e0 : (OMA.f338328 ∘ fun n : ℕ => Real.sqrt 2 * (1 / ((n : ℝ) + 1))) = fun _ => (0 : ℝ) :=
      funext h0
    rw [e1] at hL1
    rw [e0] at hL0
    have hA := tendsto_nhds_unique hL1 tendsto_const_nhds
    have hB := tendsto_nhds_unique hL0 tendsto_const_nhds
    rw [hA] at hB
    exact one_ne_zero hB
