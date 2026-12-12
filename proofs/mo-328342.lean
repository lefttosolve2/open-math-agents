import OMAStatements.S_mo_328342
import Mathlib

namespace OMA.S_mo_328342

theorem bounds_iff (cs : List (ℚ × ℚ)) (t : ℝ) :
    (∀ c ∈ cs, (c.1 : ℝ) * t ≤ c.2) ↔
      feasible cs = true ∧ (∀ l ∈ lower cs, (l : ℝ) ≤ t) ∧ (∀ h ∈ upper cs, t ≤ (h : ℝ)) := by
  constructor
  · intro H
    refine ⟨?_, ?_, ?_⟩
    · simp only [feasible, List.all_eq_true, decide_eq_true_eq]
      intro c hc
      by_cases h0 : c.1 = 0
      · have := H c hc
        rw [h0] at this
        exact Or.inr (by simpa using this)
      · exact Or.inl h0
    · intro l hl
      simp [lower] at hl
      obtain ⟨s, r, hc, hs, rfl⟩ := hl
      have h1 : (s : ℝ) * t ≤ r := H (s, r) hc
      have hs' : (s : ℝ) < 0 := by exact_mod_cast hs
      push_cast
      rw [div_le_iff_of_neg hs']
      linarith
    · intro h hh
      simp [upper] at hh
      obtain ⟨s, r, hc, hs, rfl⟩ := hh
      have h1 : (s : ℝ) * t ≤ r := H (s, r) hc
      have hs' : (0 : ℝ) < s := by exact_mod_cast hs
      push_cast
      rw [le_div_iff₀ hs']
      linarith
  · rintro ⟨hf, hl, hu⟩ ⟨s, r⟩ hc
    simp only
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · have := hl (r / s) (List.mem_filterMap.2 ⟨(s, r), hc, by simp [hs]⟩)
      have hs' : (s : ℝ) < 0 := by exact_mod_cast hs
      push_cast at this
      rw [div_le_iff_of_neg hs'] at this
      linarith
    · simpa [feasible] using List.all_eq_true.1 hf _ hc
    · have := hu (r / s) (List.mem_filterMap.2 ⟨(s, r), hc, by simp [hs]⟩)
      have hs' : (0 : ℝ) < s := by exact_mod_cast hs
      push_cast at this
      rw [le_div_iff₀ hs'] at this
      linarith

theorem key {n : ℕ} (m : Fin n → Term) (i j : Fin n)
    (hb : ((m i).u : ℚ) - (m j).u = 0 → ((m i).v : ℚ) - (m j).v ≠ 0) (t : ℝ) :
    ∃ f : Fin n → ℚ × ℚ, constraints m i j = (List.finRange n).map f ∧ ∀ k,
      value (m k) (chart ((m i).u - (m j).u) ((m i).v - (m j).v) ((m j).c - (m i).c) t) -
        value (m i) (chart ((m i).u - (m j).u) ((m i).v - (m j).v) ((m j).c - (m i).c) t) =
        ((f k).1 : ℝ) * t - (f k).2 := by
  refine ⟨_, rfl, fun k => ?_⟩
  simp only [value, chart]
  split_ifs with ha
  · have hb'' : ((m i).v : ℝ) - (m j).v ≠ 0 := by exact_mod_cast hb ha
    push_cast
    field_simp
    ring
  · have ha' : ((m i).u : ℝ) - (m j).u ≠ 0 := by exact_mod_cast ha
    push_cast
    field_simp
    ring

theorem on_line {n : ℕ} (m : Fin n → Term) (i j : Fin n)
    (hb : ((m i).u : ℚ) - (m j).u = 0 → ((m i).v : ℚ) - (m j).v ≠ 0) (t : ℝ) :
    value (m i) (chart ((m i).u - (m j).u) ((m i).v - (m j).v) ((m j).c - (m i).c) t) =
      value (m j) (chart ((m i).u - (m j).u) ((m i).v - (m j).v) ((m j).c - (m i).c) t) := by
  simp only [value, chart]
  split_ifs with ha
  · have hb'' : ((m i).v : ℝ) - (m j).v ≠ 0 := by exact_mod_cast hb ha
    have ha' : ((m i).u : ℝ) - (m j).u = 0 := by exact_mod_cast ha
    push_cast
    field_simp
    linear_combination (t * (((m i).v : ℝ) - (m j).v)) * ha'
  · have ha' : ((m i).u : ℝ) - (m j).u ≠ 0 := by exact_mod_cast ha
    push_cast
    field_simp
    ring

end OMA.S_mo_328342

open OMA.S_mo_328342 in
theorem OMA.solution : type_of% @OMA.S_mo_328342.main := by
  intro n m hinj p
  have hb : ∀ i j : Fin n, i ≠ j →
      (((m i).u : ℚ) - (m j).u = 0 → ((m i).v : ℚ) - (m j).v ≠ 0) := by
    intro i j hij hu hv
    apply hij
    apply hinj
    have h1 : (m i).u = (m j).u := by exact_mod_cast sub_eq_zero.mp hu
    have h2 : (m i).v = (m j).v := by exact_mod_cast sub_eq_zero.mp hv
    simp [h1, h2]
  constructor
  · rintro ⟨i, j, hij, heq, hmax⟩
    refine ⟨i, j, hij, ?_⟩
    simp only
    have hbij := hb i j hij
    set A : ℚ := (m i).u - (m j).u
    set Bq : ℚ := (m i).v - (m j).v
    set D : ℚ := (m j).c - (m i).c
    have hline : (A : ℝ) * p.1 + (Bq : ℝ) * p.2 = D := by
      simp only [value] at heq
      simp only [A, Bq, D]
      push_cast
      linarith
    have hp : ∃ t : ℝ, p = chart A Bq D t := by
      by_cases ha : A = 0
      · refine ⟨p.1, ?_⟩
        have hb' : (Bq : ℝ) ≠ 0 := by exact_mod_cast hbij ha
        have ha' : (A : ℝ) = 0 := by exact_mod_cast ha
        simp only [chart, if_pos ha]
        ext
        · rfl
        · push_cast
          field_simp
          rw [ha', zero_mul, zero_add] at hline
          linarith
      · refine ⟨p.2, ?_⟩
        have ha' : (A : ℝ) ≠ 0 := by exact_mod_cast ha
        simp only [chart, if_neg ha]
        ext
        · push_cast
          field_simp
          linarith
        · rfl
    obtain ⟨t, rfl⟩ := hp
    obtain ⟨f, hfc, hk⟩ := key m i j hbij t
    refine (bounds_iff _ t).mp ?_ |>.elim (fun hf hr => ⟨hf, t, hr.1, hr.2, rfl⟩)
    rw [hfc]
    simp only [List.forall_mem_map]
    intro k _
    have := hmax k
    have := hk k
    linarith
  · rintro ⟨i, j, hij, hcs⟩
    simp only at hcs
    obtain ⟨hf, t, hl, hu, rfl⟩ := hcs
    have hbij := hb i j hij
    obtain ⟨f, hfc, hk⟩ := key m i j hbij t
    have hall := (bounds_iff (constraints m i j) t).mpr ⟨hf, hl, hu⟩
    refine ⟨i, j, hij, on_line m i j hbij t, fun k => ?_⟩
    have := hall (f k) (hfc ▸ List.mem_map_of_mem (List.mem_finRange k))
    have := hk k
    linarith
