import OMAStatements.S_mo_328342

open OMA.S_mo_328342

lemma mo328342_chart_eq (a b d : ℚ) (p : ℝ × ℝ)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    (a : ℝ) * p.1 + (b : ℝ) * p.2 = (d : ℝ) ↔
      ∃ t : ℝ, p = chart a b d t := by
  rcases p with ⟨x, y⟩
  by_cases ha : a = 0
  · have hb : (b : ℝ) ≠ 0 := by exact_mod_cast (hab.resolve_left (fun h => h ha))
    simp only [chart, if_pos ha, Rat.cast_div, Prod.mk.injEq]
    rw [ha, Rat.cast_zero, zero_mul, zero_add]
    constructor
    · intro h
      exact ⟨x, rfl, (eq_div_iff hb).2 (by simpa only [mul_comm] using h)⟩
    · rintro ⟨t, hx, hy⟩
      rw [hy]
      field_simp
  · have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have aux (t : ℝ) :
        (a : ℝ) * ((d : ℝ) / a - (b : ℝ) / a * t) + (b : ℝ) * t = (d : ℝ) := by
      field_simp <;> ring
    simp only [chart, if_neg ha, Rat.cast_div, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨y, mul_left_cancel₀ ha' ?_, rfl⟩
      linarith only [h, aux y]
    · rintro ⟨t, hx, hy⟩
      rw [hx, hy]
      exact aux t

lemma mo328342_chart_le (a b d u v w : ℚ) (t : ℝ) :
    let sr := if a = 0 then (u, w - v * (d / b))
      else (v - u * (b / a), w - u * (d / a))
    (u : ℝ) * (chart a b d t).1 + (v : ℝ) * (chart a b d t).2 ≤ (w : ℝ) ↔
      (sr.1 : ℝ) * t ≤ (sr.2 : ℝ) := by
  by_cases ha : a = 0
  · simp only [chart, if_pos ha, Rat.cast_div, Rat.cast_sub, Rat.cast_mul]
    constructor <;> intro h <;> linarith only [h]
  · simp only [chart, if_neg ha, Rat.cast_div, Rat.cast_sub, Rat.cast_mul]
    constructor <;> intro h <;> linarith only [h]

lemma mo328342_pair_eq {n : ℕ} (m : Fin n → Term)
    (hm : Function.Injective (fun i => ((m i).u, (m i).v)))
    {i j : Fin n} (hij : i ≠ j) (p : ℝ × ℝ) :
    value (m i) p = value (m j) p ↔
      ∃ t : ℝ, p = chart ((m i).u - (m j).u) ((m i).v - (m j).v)
        ((m j).c - (m i).c) t := by
  have hab : ((m i).u : ℚ) - (m j).u ≠ 0 ∨ ((m i).v : ℚ) - (m j).v ≠ 0 := by
    by_cases ha : ((m i).u : ℚ) - (m j).u = 0
    · right
      intro hb
      apply hij
      apply hm
      apply Prod.ext
      · exact_mod_cast (sub_eq_zero.mp ha)
      · exact_mod_cast (sub_eq_zero.mp hb)
    · exact Or.inl ha
  rw [← mo328342_chart_eq _ _ _ _ hab]
  simp only [value, Rat.cast_sub, Rat.cast_intCast]
  constructor <;> intro h <;> linarith only [h]

lemma mo328342_constraints {n : ℕ} (m : Fin n → Term) (i j : Fin n) (t : ℝ) :
    (∀ sr ∈ constraints m i j, (sr.1 : ℝ) * t ≤ (sr.2 : ℝ)) ↔
      ∀ k : Fin n,
        value (m k) (chart ((m i).u - (m j).u) ((m i).v - (m j).v)
          ((m j).c - (m i).c) t) ≤
        value (m i) (chart ((m i).u - (m j).u) ((m i).v - (m j).v)
          ((m j).c - (m i).c) t) := by
  simp only [constraints, List.forall_mem_map, List.mem_finRange, forall_const]
  apply forall_congr'
  intro k
  have hchart := mo328342_chart_le ((m i).u - (m j).u) ((m i).v - (m j).v)
    ((m j).c - (m i).c) ((m k).u - (m i).u) ((m k).v - (m i).v)
    ((m i).c - (m k).c) t
  dsimp only at hchart
  rw [← hchart]
  simp only [value, Rat.cast_sub, Rat.cast_intCast]
  constructor <;> intro h <;> linarith only [h]

lemma mo328342_bounds (cs : List (ℚ × ℚ)) (t : ℝ) :
    (∀ sr ∈ cs, (sr.1 : ℝ) * t ≤ (sr.2 : ℝ)) ↔
      feasible cs = true ∧ (∀ l ∈ lower cs, (l : ℝ) ≤ t) ∧
        (∀ h ∈ upper cs, t ≤ (h : ℝ)) := by
  simp only [feasible, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hs
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, r⟩ hm
      by_cases hz : s = 0
      · right
        have hr : (0 : ℝ) ≤ (r : ℝ) := by simpa [hz] using hs (s, r) hm
        exact_mod_cast hr
      · exact Or.inl hz
    · intro l hl
      unfold lower at hl
      obtain ⟨⟨s, r⟩, hm, hq⟩ := List.mem_filterMap.mp hl
      change (if s < 0 then some (r / s) else none) = some l at hq
      split at hq
      · rename_i hn
        rw [← Option.some.inj hq, Rat.cast_div]
        exact (div_le_iff_of_neg (by exact_mod_cast hn)).2
          (by simpa only [mul_comm] using hs (s, r) hm)
      · cases hq
    · intro h hh
      unfold upper at hh
      obtain ⟨⟨s, r⟩, hm, hq⟩ := List.mem_filterMap.mp hh
      change (if 0 < s then some (r / s) else none) = some h at hq
      split at hq
      · rename_i hp
        rw [← Option.some.inj hq, Rat.cast_div]
        exact (le_div_iff₀ (by exact_mod_cast hp)).2
          (by simpa only [mul_comm] using hs (s, r) hm)
      · cases hq
  · rintro ⟨hf, hl, hu⟩ ⟨s, r⟩ hm
    change (s : ℝ) * t ≤ (r : ℝ)
    rcases lt_trichotomy s 0 with hn | hz | hp
    · have hmem : r / s ∈ lower cs := by
        unfold lower
        exact List.mem_filterMap.mpr ⟨(s, r), hm, by simp [hn]⟩
      have h := hl (r / s) hmem
      rw [Rat.cast_div] at h
      have h' := (div_le_iff_of_neg (by exact_mod_cast hn : (s : ℝ) < 0)).1 h
      simpa only [mul_comm] using h'
    · have hr : 0 ≤ r := (hf (s, r) hm).resolve_left (by simpa using hz)
      simpa [hz] using (show (0 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr)
    · have hmem : r / s ∈ upper cs := by
        unfold upper
        exact List.mem_filterMap.mpr ⟨(s, r), hm, by simp [hp]⟩
      have h := hu (r / s) hmem
      rw [Rat.cast_div] at h
      have h' := (le_div_iff₀ (by exact_mod_cast hp : (0 : ℝ) < (s : ℝ))).1 h
      simpa only [mul_comm] using h'

theorem OMA.solution : type_of% @OMA.S_mo_328342.main := by
  intro n m hm p
  constructor
  · rintro ⟨i, j, hij, heq, hmax⟩
    obtain ⟨t, ht⟩ := (mo328342_pair_eq m hm hij p).mp heq
    have hs := (mo328342_constraints m i j t).mpr (by simpa only [← ht] using hmax)
    obtain ⟨hf, hl, hu⟩ := (mo328342_bounds (constraints m i j) t).mp hs
    exact ⟨i, j, hij, hf, t, hl, hu, ht⟩
  · rintro ⟨i, j, hij, hf, t, hl, hu, ht⟩
    have hs := (mo328342_bounds (constraints m i j) t).mpr ⟨hf, hl, hu⟩
    have hmax := (mo328342_constraints m i j t).mp hs
    exact ⟨i, j, hij, (mo328342_pair_eq m hm hij p).mpr ⟨t, ht⟩,
      by simpa only [ht] using hmax⟩
