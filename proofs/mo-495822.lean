import OMAStatements.S_mo_495822
/-- k is the quotient lift of the map that is e followed by B on W and B on V, well defined because the seams match up; proj g ∘ k - proj f lifts to the real function given by the difference of interval coordinates (plus one on V), and a real lift gives a straight-line homotopy. -/
theorem OMA.solution : type_of% @OMA.S_mo_495822.main := by
  open OMA.S_mo_495822 in
  have lift : ∀ (X : Type) [TopologicalSpace X] (p r : C(X, AddCircle (1 : ℝ))) (u : C(X, ℝ)),
      (∀ x, p x - r x = (u x : AddCircle (1 : ℝ))) → p.Homotopic r := by
    intro X _ p r u h
    let F : C(unitInterval × X, AddCircle (1 : ℝ)) :=
      ⟨fun z => r z.2 + ((((1 : ℝ) - z.1) * u z.2 : ℝ) : AddCircle (1 : ℝ)),
        (r.continuous.comp continuous_snd).add ((AddCircle.continuous_mk' (1 : ℝ)).comp
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (u.continuous.comp continuous_snd)))⟩
    refine ⟨⟨F, ?_, ?_⟩⟩
    · intro x
      show r x + ((((1 : ℝ) - ((0 : unitInterval) : ℝ)) * u x : ℝ) : AddCircle (1 : ℝ)) = p x
      rw [Set.Icc.coe_zero, sub_zero, one_mul, ← h x]
      abel
    · intro x
      show r x + ((((1 : ℝ) - ((1 : unitInterval) : ℝ)) * u x : ℝ) : AddCircle (1 : ℝ)) = r x
      rw [Set.Icc.coe_one, sub_self, zero_mul, AddCircle.coe_zero, add_zero]
  refine ⟨?_, lift⟩
  intro M N W V _ _ _ _ f g a b c d A B e hA0 hA1 hB0 hB1 he1 he2
  have seamL : ∀ y : M, left d a (d y) = right d a (a y) := fun y => Quot.sound ⟨y, rfl, rfl⟩
  have seamR : ∀ y : N, left b c (b y) = right b c (c y) := fun y => Quot.sound ⟨y, rfl, rfl⟩
  have As0 : ∀ x, A.symm (x, 0) = left b c (a x) := fun x => by
    rw [← hA0 x, Homeomorph.symm_apply_apply]
  have As1 : ∀ x, A.symm (x, 1) = right b c (d x) := fun x => by
    rw [← hA1 x, Homeomorph.symm_apply_apply]
  have cl : Continuous (left d a) := continuous_quot_mk.comp continuous_inl
  have cr : Continuous (right d a) := continuous_quot_mk.comp continuous_inr
  -- the map on the join
  let hJ : JoinSpace b c → Torus g :=
    Quot.lift (Sum.elim (fun w => q g (B (right d a (e w)))) (fun v => q g (B (left d a v))))
      (by
        rintro _ _ ⟨y, rfl, rfl⟩
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [he2 y, hB1 (g y), hB0 y]
        exact (Quot.sound ⟨y, rfl, rfl⟩).symm)
  have hJc : Continuous hJ := by
    refine continuous_quot_lift _ (Continuous.sumElim ?_ ?_)
    · exact continuous_quot_mk.comp (B.continuous.comp (cr.comp e.continuous))
    · exact continuous_quot_mk.comp (B.continuous.comp cl)
  have hJl : ∀ w, hJ (left b c w) = q g (B (right d a (e w))) := fun w => rfl
  have hJr : ∀ v, hJ (right b c v) = q g (B (left d a v)) := fun v => rfl
  -- the real lift on the join
  let uJ : JoinSpace b c → ℝ :=
    Quot.lift (Sum.elim (fun w => ((B (right d a (e w))).2 : ℝ) - (A (left b c w)).2)
      (fun v => ((B (left d a v)).2 : ℝ) - (A (right b c v)).2 + 1))
      (by
        rintro _ _ ⟨y, rfl, rfl⟩
        simp only [Sum.elim_inl, Sum.elim_inr]
        have h1 : A (Quot.mk _ (Sum.inl (b y))) = A (Quot.mk _ (Sum.inr (c y))) :=
          congrArg A (seamR y)
        have h2 : (B (right d a (e (b y)))).2 = 1 := by rw [he2 y, hB1 (g y)]
        have h3 : (B (left d a (c y))).2 = 0 := by rw [hB0 y]
        rw [h2, h3]
        change (1 : ℝ) - (A (Quot.mk _ (Sum.inl (b y)))).2 =
          ((0 : unitInterval) : ℝ) - (A (Quot.mk _ (Sum.inr (c y)))).2 + 1
        rw [h1]
        simp only [Set.Icc.coe_zero]
        ring)
  have uJc : Continuous uJ := by
    refine continuous_quot_lift _ (Continuous.sumElim ?_ ?_)
    · exact (continuous_subtype_val.comp (continuous_snd.comp
        (B.continuous.comp (cr.comp e.continuous)))).sub
        (continuous_subtype_val.comp (continuous_snd.comp
          (A.continuous.comp (continuous_quot_mk.comp continuous_inl))))
    · exact ((continuous_subtype_val.comp (continuous_snd.comp
        (B.continuous.comp cl))).sub
        (continuous_subtype_val.comp (continuous_snd.comp
          (A.continuous.comp (continuous_quot_mk.comp continuous_inr))))).add continuous_const
  have uJl : ∀ w, uJ (left b c w) = ((B (right d a (e w))).2 : ℝ) - (A (left b c w)).2 :=
    fun w => rfl
  have uJr : ∀ v, uJ (right b c v) = ((B (left d a v)).2 : ℝ) - (A (right b c v)).2 + 1 :=
    fun v => rfl
  have qind : ∀ (P : Torus f → Prop), (∀ w, P (q f (A (left b c w)))) →
      (∀ v, P (q f (A (right b c v)))) → ∀ z, P z := by
    intro P hl hr z
    induction z using Quot.ind with
    | mk m =>
      rw [← A.apply_symm_apply m]
      generalize A.symm m = j
      induction j using Quot.ind with
      | mk s =>
        rcases s with w | v
        · exact hl w
        · exact hr v
  constructor
  · let k : Torus f → Torus g := Quot.lift (fun z => hJ (A.symm z)) (by
      rintro _ _ ⟨x, rfl, rfl⟩
      rw [As0, As1, hJl, hJr, he1 x, ← seamL])
    have kc : Continuous k := continuous_quot_lift _ (hJc.comp A.symm.continuous)
    refine ⟨⟨k, kc⟩, fun w => ?_, fun v => ?_⟩
    · show hJ (A.symm (A (left b c w))) = _
      rw [A.symm_apply_apply, hJl]
    · show hJ (A.symm (A (right b c v))) = _
      rw [A.symm_apply_apply, hJr]
  · intro k hk1 hk2
    let u : Torus f → ℝ := Quot.lift (fun z => uJ (A.symm z)) (by
      rintro _ _ ⟨x, rfl, rfl⟩
      rw [As0, As1, uJl, uJr, he1 x, ← seamL, hA0, hA1]
      simp)
    have uc : Continuous u := continuous_quot_lift _ (uJc.comp A.symm.continuous)
    refine lift _ _ _ ⟨u, uc⟩ ?_
    refine qind _ (fun w => ?_) (fun v => ?_)
    · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hk1]
      show ((((B (right d a (e w))).2 : ℝ) : AddCircle (1 : ℝ)) -
        (((A (left b c w)).2 : ℝ) : AddCircle (1 : ℝ))) = ((uJ (A.symm (A (left b c w))) : ℝ) : AddCircle (1 : ℝ))
      rw [A.symm_apply_apply, uJl, AddCircle.coe_sub]
    · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hk2]
      show ((((B (left d a v)).2 : ℝ) : AddCircle (1 : ℝ)) -
        (((A (right b c v)).2 : ℝ) : AddCircle (1 : ℝ))) = ((uJ (A.symm (A (right b c v))) : ℝ) : AddCircle (1 : ℝ))
      rw [A.symm_apply_apply, uJr, AddCircle.coe_add, AddCircle.coe_period, add_zero,
        AddCircle.coe_sub]
