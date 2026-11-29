import OMAStatements.S_mo_232493

open Function Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_232493.main := by
  constructor
  · intro r hr f
    constructor
    · rintro ⟨hc, he⟩
      have hinj : Injective f := by
        intro x y h
        have e := congrArg f h
        rw [he x, he y, h] at e
        exact (mul_left_cancel₀ (pow_ne_zero 2 hr.ne') (by linarith : r^2 * x = r^2 * y))
      have hmono : StrictMono f := by
        rcases hc.strictMono_of_inj hinj with hm | ha
        · exact hm
        · have h₀ := ha (show (0 : ℝ) < 1 by norm_num)
          have h₁ := ha h₀
          rw [he 0, he 1] at h₁
          nlinarith only [h₁, mul_pos hr (sub_pos.mpr h₀), sq_pos_of_pos hr]
      let g : ℝ → ℝ := fun y => (2 * r * y - f y) / r^2
      have hg : Continuous g := by fun_prop
      have hleft : LeftInverse g f := by
        intro x
        dsimp [g]
        rw [he]
        field_simp
        ring
      have hclosed : IsClosed (range f) := by
        have e : range f = {y | f (g y) = y} := by
          ext y
          constructor
          · rintro ⟨x, rfl⟩
            exact congrArg f (hleft x)
          · intro hy
            exact ⟨g y, hy⟩
        rw [e]
        exact isClosed_eq (hc.comp hg) continuous_id
      have hopen : IsOpen (range f) := by
        apply isOpen_iff_mem_nhds.mpr
        rintro _ ⟨x, rfl⟩
        have h₀ : x - 1 < x := by linarith
        have h₁ : x < x + 1 := by linarith
        refine Filter.mem_of_superset (Ioo_mem_nhds (hmono h₀) (hmono h₁)) ?_
        intro y hy
        obtain ⟨z, _, hz⟩ := intermediate_value_Icc (h₀.le.trans h₁.le)
          hc.continuousOn ⟨hy.1.le, hy.2.le⟩
        exact ⟨z, hz⟩
      have hsurj : Surjective f := range_eq_univ.mp
        (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨f 0, 0, rfl⟩)
      have hright : RightInverse g f := hleft.rightInverse_of_surjective hsurj
      have hgmono : StrictMono g := by
        intro x y hxy
        apply hmono.lt_iff_lt.mp
        simpa only [hright _] using hxy
      let d : ℝ → ℝ := fun x => f x / r - x
      have hfd (x : ℝ) : f x = r * (x + d x) := by
        dsimp [d]
        field_simp
        ring
      have hdf (x : ℝ) : d (f x) = r * d x := by
        simp only [d, he x]
        field_simp
        ring
      have hdg (x : ℝ) : d (g x) = (1 / r) * d x := by
        have e := hdf (g x)
        rw [hright x] at e
        field_simp
        linarith
      have hgd (x : ℝ) : g x = (1 / r) * (x - d x) := by
        have e := hfd (g x)
        rw [hright x, hdg] at e
        field_simp at e ⊢
        linarith
      have forward (n : ℕ) (x : ℝ) : f^[n] x = r^n * (x + n * d x) := by
        induction n generalizing x with
        | zero => simp
        | succ n ih =>
          rw [iterate_succ_apply, ih, hdf, hfd x, pow_succ, Nat.cast_succ]
          ring
      have backward (n : ℕ) (x : ℝ) : g^[n] x = (1 / r)^n * (x - n * d x) := by
        induction n generalizing x with
        | zero => simp
        | succ n ih =>
          rw [iterate_succ_apply, ih, hdg, hgd x, pow_succ, Nat.cast_succ]
          ring
      have same (x y : ℝ) (hxy : x < y) : d x = d y := by
        rcases lt_trichotomy (d x) (d y) with hd | h | hd
        · obtain ⟨n, hn⟩ := exists_nat_gt ((y - x) / (d y - d x))
          have e := hgmono.iterate n hxy
          rw [backward, backward, mul_lt_mul_iff_right₀ (by positivity : 0 < (1 / r)^n)] at e
          have hmul := (div_lt_iff₀ (sub_pos.mpr hd)).mp hn
          nlinarith only [e, hmul]
        · exact h
        · obtain ⟨n, hn⟩ := exists_nat_gt ((y - x) / (d x - d y))
          have e := hmono.iterate n hxy
          rw [forward, forward, mul_lt_mul_iff_right₀ (pow_pos hr _)] at e
          have hmul := (div_lt_iff₀ (sub_pos.mpr hd)).mp hn
          nlinarith only [e, hmul]
      have hconst (x : ℝ) : d x = d 0 := by
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · exact same x 0 hx
        · rfl
        · exact (same 0 x hx).symm
      refine ⟨d 0, ?_, fun x => by rw [← hconst x]; exact hfd x⟩
      rw [← hdf 0, hconst]
    · rintro ⟨c, hrC, he⟩
      constructor
      · have e : f = fun x => r * (x + c) := funext he
        rw [e]
        fun_prop
      · intro x
        rw [he (f x), he x]
        linear_combination -r * hrC
  · let f (x : ℝ) := x + max x 0
    refine ⟨f, by fun_prop, ?_, ?_⟩
    · intro x
      rcases le_total 0 x with hx | hx
      · have hfx : f x = 2 * x := by dsimp [f]; rw [max_eq_left hx]; ring
        have hpos : 0 ≤ f x := by rw [hfx]; positivity
        have hff : f (f x) = 2 * (f x) := by
          change f x + max (f x) 0 = _
          rw [max_eq_left hpos]
          ring
        rw [hff, hfx]
        ring
      · have e : f x = x := by simp [f, max_eq_right hx]
        rw [e, e]
        ring
    · rintro ⟨c, hc⟩
      have ha := hc 1
      have hb := hc (-1)
      norm_num [f] at ha hb
      linarith
