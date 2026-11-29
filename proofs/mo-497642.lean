import OMAStatements.S_mo_497642

open Prod.Lex

noncomputable section

private abbrev Free := Lex (ℚ →₀ ℤ)
private abbrev Ambient := ℚ ×ₗ (Free ×ₗ ℚ)

private def weight : Free →+ ℚ :=
  Finsupp.liftAddHom (fun r : ℚ =>
    { toFun z := (z : ℚ) * r
      map_zero' := by simp
      map_add' x y := by push_cast; ring })

private def graphDefect : Ambient →+ ℚ where
  toFun x := (ofLex x).1 - weight (ofLex (ofLex x).2).1
  map_zero' := by change (0 : ℚ) - weight 0 = 0; simp
  map_add' x y := by
    change (ofLex x).1 + (ofLex y).1 -
      weight ((ofLex (ofLex x).2).1 + (ofLex (ofLex y).2).1) = _
    rw [map_add]
    change _ = ((ofLex x).1 - weight (ofLex (ofLex x).2).1) +
      ((ofLex y).1 - weight (ofLex (ofLex y).2).1)
    ring

private abbrev A := graphDefect.ker

private def q : A →+ ℚ where
  toFun a := (ofLex a.1).1
  map_zero' := rfl
  map_add' _ _ := rfl

private def make (f : Free) (t : ℚ) : A :=
  ⟨toLex (weight f, toLex (f, t)), by
    change weight f - weight f = 0
    exact sub_self _⟩

private def fpart : A →+ (ℚ →₀ ℤ) where
  toFun a := ofLex (ofLex (ofLex a.1).2).1
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem graph_eq (a : A) : q a = weight (toLex (fpart a)) :=
  sub_eq_zero.mp a.2

private theorem q_mono : Monotone q := fun _ _ h => Prod.Lex.monotone_fst _ _ h

private theorem q_surj : Function.Surjective q := by
  intro r
  refine ⟨make (toLex (Finsupp.single r 1)) 0, ?_⟩
  change weight (Finsupp.single r 1) = r
  change (Finsupp.single r (1 : ℤ)).sum (fun r z => (z : ℚ) * r) = r
  rw [Finsupp.sum_single_index]
  · simp
  · simp

private theorem denseA : DenselyOrdered A where
  dense a b hab := by
    let fa : Free := (ofLex (ofLex a.1).2).1
    let fb : Free := (ofLex (ofLex b.1).2).1
    let ta : ℚ := (ofLex (ofLex a.1).2).2
    let tb : ℚ := (ofLex (ofLex b.1).2).2
    have hqa : (ofLex a.1).1 = weight fa := sub_eq_zero.mp a.2
    have hqb : (ofLex b.1).1 = weight fb := sub_eq_zero.mp b.2
    have lower (t : ℚ) (ht : ta < t) : a < make fa t := by
      change a.1 < (make fa t).1
      exact Prod.Lex.lt_iff.mpr (Or.inr ⟨hqa, Prod.Lex.lt_iff.mpr
        (Or.inr ⟨rfl, ht⟩)⟩)
    have upper (t : ℚ) (ht : weight fa < weight fb ∨ weight fa = weight fb ∧
        (fa < fb ∨ fa = fb ∧ t < tb)) : make fa t < b := by
      change (make fa t).1 < b.1
      rw [Prod.Lex.lt_iff, Prod.Lex.lt_iff]
      change weight fa < (ofLex b.1).1 ∨ (weight fa = (ofLex b.1).1 ∧ _)
      rw [hqb]
      exact ht
    change a.1 < b.1 at hab
    rw [Prod.Lex.lt_iff, Prod.Lex.lt_iff, hqa, hqb] at hab
    change weight fa < weight fb ∨ weight fa = weight fb ∧
      (fa < fb ∨ fa = fb ∧ ta < tb) at hab
    rcases hab with h | ⟨he, h | ⟨hf, h⟩⟩
    · exact ⟨_, lower (ta + 1) (by linarith), upper _ (Or.inl h)⟩
    · exact ⟨_, lower (ta + 1) (by linarith), upper _ (Or.inr ⟨he, Or.inl h⟩)⟩
    · obtain ⟨t, ht, htb⟩ := exists_between h
      exact ⟨_, lower t ht, upper t (Or.inr ⟨he, Or.inr ⟨hf, htb⟩⟩)⟩

private theorem rat_to_int_zero (f : ℚ →+ ℤ) (r : ℚ) : f r = 0 := by
  by_contra h
  let n := (f r).natAbs + 1
  have hr : (n : ℤ) • (r / n) = r := by
    rw [zsmul_eq_mul, Int.cast_natCast]
    field_simp [n]
  have hd : (n : ℤ) ∣ f r := by
    refine ⟨f (r / n), ?_⟩
    calc
      f r = f ((n : ℤ) • (r / n)) := congrArg f hr.symm
      _ = _ := by rw [map_zsmul, Int.zsmul_eq_mul]
  have hd' : n ∣ (f r).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  have hpos : 0 < (f r).natAbs := Int.natAbs_pos.mpr h
  have := Nat.le_of_dvd hpos hd'
  omega

theorem OMA.solution : type_of% @OMA.S_mo_497642.main := by
  refine ⟨A, inferInstance, inferInstance, inferInstance, denseA, q, q_mono, q_surj, ?_, ?_⟩
  · constructor
    intro a ha b hb c hc
    change q a = 0 at ha
    change q b = 0 at hb
    change q c = 0
    exact le_antisymm (hb ▸ q_mono hc.2) (ha ▸ q_mono hc.1)
  · rintro ⟨e, he⟩
    let inc : ℚ →+ (ℚ ×ₗ q.ker) :=
      { toFun r := toLex (r, 0)
        map_zero' := rfl
        map_add' x y := by
          change (x + y, (0 : q.ker)) = (x + y, 0 + 0)
          simp }
    let g := e.toAddMonoidHom.comp inc
    have hg (r : ℚ) : q (g r) = 0 := by
      have hfree : fpart (g r) = 0 := by
        ext i
        exact rat_to_int_zero ((Finsupp.applyAddHom i).comp (fpart.comp g)) r
      simp [graph_eq, hfree]
    obtain ⟨a, ha⟩ := q_surj 1
    let b := e.symm a
    have hb : b ≤ inc ((ofLex b).1 + 1) :=
      Prod.Lex.le_iff.mpr (Or.inl (by change (ofLex b).1 < (ofLex b).1 + 1; linarith))
    have hle : a ≤ g ((ofLex b).1 + 1) := by simpa [b, g] using he hb
    have hq := q_mono hle
    rw [ha, hg] at hq
    norm_num at hq
