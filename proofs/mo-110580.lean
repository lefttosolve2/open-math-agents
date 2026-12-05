import OMAStatements.S_mo_110580
import Mathlib

/-!
Take R x y : x = y, or x in [0,1] and y in {3,4}, or x in (0,1] and y = 1/2. It is a closed set
union an open-intersect-closed set, so G-delta. Every cone over (3,4) has source in [0,1]; the cones
with positive source form a dense open set and factor through 1/2. No product exists: it would have
to be 0 (as 0 maps to both), but 1/2 does not map to 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_110580.main := by
  let R : ℝ → ℝ → Prop := fun x y =>
    x = y ∨ (x ∈ Set.Icc (0:ℝ) 1 ∧ (y = 3 ∨ y = 4)) ∨ (x ∈ Set.Ioc (0:ℝ) 1 ∧ y = 1 / 2)
  have hr : ∀ x, R x x := fun x => Or.inl rfl
  have ht : ∀ x y z : ℝ, R x y → R y z → R x z := by
    intro x y z h1 h2
    rcases h1 with rfl | ⟨hx, rfl | rfl⟩ | ⟨hx, rfl⟩
    · exact h2
    · rcases h2 with rfl | ⟨hy, _⟩ | ⟨hy, _⟩
      · exact Or.inr (Or.inl ⟨hx, Or.inl rfl⟩)
      · norm_num at hy
      · norm_num at hy
    · rcases h2 with rfl | ⟨hy, _⟩ | ⟨hy, _⟩
      · exact Or.inr (Or.inl ⟨hx, Or.inr rfl⟩)
      · norm_num at hy
      · norm_num at hy
    · rcases h2 with rfl | ⟨_, hz⟩ | ⟨_, hz⟩
      · exact Or.inr (Or.inr ⟨hx, rfl⟩)
      · exact Or.inr (Or.inl ⟨⟨hx.1.le, hx.2⟩, hz⟩)
      · exact Or.inr (Or.inr ⟨hx, hz⟩)
  have hsrc : ∀ s : ℝ, R s 3 → R s 4 → s ∈ Set.Icc (0:ℝ) 1 := by
    intro s h3 h4
    rcases h3 with h | ⟨h, _⟩ | ⟨_, h⟩
    · subst h
      rcases h4 with h | ⟨h, _⟩ | ⟨h, _⟩ <;> norm_num at h
    · exact h
    · norm_num at h
  refine ⟨R, hr, fun {x y z} => ht x y z, ?_, ?_, ?_, 3, 4, 1 / 2,
    Or.inr (Or.inl ⟨by norm_num, Or.inl rfl⟩), Or.inr (Or.inl ⟨by norm_num, Or.inr rfl⟩), ?_, ?_⟩
  · have hset : {q : ℝ × ℝ | R q.1 q.2} = {q : ℝ × ℝ | q.1 = q.2} ∪
        (({q : ℝ × ℝ | 0 ≤ q.1} ∩ {q : ℝ × ℝ | q.1 ≤ 1}) ∩
          ({q : ℝ × ℝ | q.2 = 3} ∪ {q : ℝ × ℝ | q.2 = 4}) ∪
        ({q : ℝ × ℝ | 0 < q.1} ∩ ({q : ℝ × ℝ | q.1 ≤ 1} ∩ {q : ℝ × ℝ | q.2 = 1 / 2}))) := by
      ext q
      constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨h.1.1, h.1.2, h.2⟩)
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
    rw [hset]
    exact (isClosed_eq continuous_fst continuous_snd).isGδ.union
      ((((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_fst continuous_const)).inter
        ((isClosed_eq continuous_snd continuous_const).union
          (isClosed_eq continuous_snd continuous_const))).isGδ.union
      ((isOpen_lt continuous_const continuous_fst).isGδ.inter
        ((isClosed_le continuous_fst continuous_const).inter
          (isClosed_eq continuous_snd continuous_const)).isGδ))
  · apply Continuous.subtype_mk
    fun_prop
  · apply Continuous.subtype_mk
    fun_prop
  · have hcone : ∀ q : OMA.S_mo_110580.Cones R 3 4, q.val.1.val.1 ∈ Set.Icc (0:ℝ) 1 := by
      intro q
      have h3 := q.val.1.property
      have h4 := q.val.2.property
      rw [q.property.2.1] at h3
      rw [q.property.2.2, ← q.property.1] at h4
      exact hsrc _ h3 h4
    let S : Set (OMA.S_mo_110580.Cones R 3 4) := {q | 0 < q.val.1.val.1}
    have hSo : IsOpen S := isOpen_lt continuous_const (by fun_prop)
    have hφc : ∀ x : ℝ, max 0 (min 1 x) ∈ Set.Icc (0:ℝ) 1 :=
      fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    let φ : ℝ → OMA.S_mo_110580.Cones R 3 4 := fun x =>
      ⟨(⟨(max 0 (min 1 x), 3), Or.inr (Or.inl ⟨hφc x, Or.inl rfl⟩)⟩,
        ⟨(max 0 (min 1 x), 4), Or.inr (Or.inl ⟨hφc x, Or.inr rfl⟩)⟩), ⟨rfl, rfl, rfl⟩⟩
    have hφ : Continuous φ := by
      apply Continuous.subtype_mk
      apply Continuous.prodMk
      · apply Continuous.subtype_mk
        fun_prop
      · apply Continuous.subtype_mk
        fun_prop
    have h00 : max (0:ℝ) (min 1 0) = 0 := by norm_num
    have hSd : Dense S := by
      intro q
      by_cases hq : q.val.1.val.1 = 0
      · have hq0 : q = φ 0 := by
          apply Subtype.ext
          apply Prod.ext <;> apply Subtype.ext <;> apply Prod.ext
          · exact hq.trans h00.symm
          · exact q.property.2.1
          · exact q.property.1.symm.trans (hq.trans h00.symm)
          · exact q.property.2.2
        rw [hq0]
        exact mem_closure_of_tendsto
          ((hφ.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
          (Filter.Eventually.of_forall fun n =>
            show (0:ℝ) < max 0 (min 1 (1 / ((n:ℝ) + 1))) from
              lt_max_of_lt_right (lt_min one_pos (by positivity)))
      · exact subset_closure (lt_of_le_of_ne (hcone q).1 (Ne.symm hq))
    exact Filter.mem_of_superset (residual_of_dense_open hSo hSd)
      (fun q hq => Or.inr (Or.inr ⟨⟨hq, (hcone q).2⟩, rfl⟩))
  · rintro ⟨t, ht3, ht4, hu⟩
    have htI := hsrc t ht3 ht4
    have h0 : R 0 t := hu 0 (Or.inr (Or.inl ⟨by norm_num, Or.inl rfl⟩))
      (Or.inr (Or.inl ⟨by norm_num, Or.inr rfl⟩))
    rcases h0 with h | ⟨_, h | h⟩ | ⟨h, _⟩
    · subst h
      have h1 : R (1 / 2) 0 := hu (1 / 2) (Or.inr (Or.inl ⟨by norm_num, Or.inl rfl⟩))
        (Or.inr (Or.inl ⟨by norm_num, Or.inr rfl⟩))
      rcases h1 with h | ⟨_, h | h⟩ | ⟨_, h⟩ <;> norm_num at h
    · linarith [htI.2]
    · linarith [htI.2]
    · norm_num at h
