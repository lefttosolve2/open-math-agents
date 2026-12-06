import OMAStatements.S_arxiv_1901_03555

-- Problem: arxiv-1901.03555 (statement written in this run, statements/arxiv-1901.03555.lean)
-- Credit: @julianibarz

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03555.main := by
  intro F R V _ _ _ _ _ _ B ρ hρ hreg _ _ r hlocal
  have hinj : Function.Injective (ρ r) := by
    apply (injective_iff_map_eq_zero (ρ r)).2
    intro v hv
    let U := Submodule.span F ({v} : Set V)
    have hvU : v ∈ U := Submodule.subset_span (Set.mem_singleton v)
    obtain ⟨W, hUW, _, α, _, _, hagree⟩ :=
      hlocal U (Module.Finite.span_of_finite F (Set.finite_singleton v))
    let w : W := ⟨v, hUW hvU⟩
    have hαw : α w = 0 := Subtype.ext ((hagree ⟨v, hvU⟩).1.trans hv)
    have hw : w = 0 := α.injective (hαw.trans α.map_zero.symm)
    exact congrArg Subtype.val hw
  have hinjStar : Function.Injective (ρ (star r)) := by
    apply (injective_iff_map_eq_zero (ρ (star r))).2
    intro v hv
    apply B.nondegenerate v
    intro x
    let U := Submodule.span F ({x, v} : Set V)
    have hxU : x ∈ U := Submodule.subset_span (by simp : x ∈ ({x, v} : Set V))
    have hvU : v ∈ U := Submodule.subset_span (by simp : v ∈ ({x, v} : Set V))
    obtain ⟨W, hUW, _, α, αadj, hadj, hagree⟩ :=
      hlocal U (Module.Finite.span_of_finite F ((Set.finite_singleton v).insert x))
    let xW : W := ⟨x, hUW hxU⟩
    let vW : W := ⟨v, hUW hvU⟩
    have hαv : (αadj vW : V) = 0 := (hagree ⟨v, hvU⟩).2.trans hv
    have hzero (y : V) : B.pair y 0 = 0 := by
      simpa using B.smul_right (0 : F) y (0 : V)
    calc
      B.pair x v = B.pair (α (α.symm xW) : V) (vW : V) := by
        rw [α.apply_symm_apply]
      _ = B.pair (α.symm xW : V) (αadj vW : V) := hadj _ _
      _ = 0 := by rw [hαv, hzero]
  have cancelLeft {a x y : R} (ha : Function.Injective (ρ a))
      (h : a * x = a * y) : x = y := by
    apply hρ
    ext v
    apply ha
    simpa only [map_mul, Module.End.mul_apply] using
      congrArg (fun b : R => ρ b v) h
  obtain ⟨s, hs⟩ := hreg r
  have hsr : s * r = 1 :=
    cancelLeft hinj (by rw [← mul_assoc, hs, mul_one])
  have hstar : star (r * s * r) = star r := congrArg star hs
  have hrs : r * s = 1 := by
    apply star_injective
    rw [star_one]
    apply cancelLeft hinjStar
    simpa only [star_mul, mul_one] using hstar
  exact ⟨⟨r, s, hrs, hsr⟩, rfl⟩
