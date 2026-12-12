import OMAStatements.S_mo_495822

noncomputable section

open OMA.S_mo_495822
open scoped unitInterval

private theorem liftMethod (X : Type) [TopologicalSpace X]
    (p r : C(X, AddCircle (1 : ℝ))) (u : C(X, ℝ))
    (h : ∀ x, p x - r x = (u x : AddCircle (1 : ℝ))) : p.Homotopic r := by
  refine ⟨{ toFun := fun z : I × X =>
              r z.2 + (((1 - (z.1 : ℝ)) * u z.2 : ℝ) : AddCircle (1 : ℝ))
            continuous_toFun := (r.continuous.comp continuous_snd).add
              ((AddCircle.continuous_mk' (1 : ℝ)).comp
                ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                  (u.continuous.comp continuous_snd)))
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    change r x + (((1 - 0) * u x : ℝ) : AddCircle (1 : ℝ)) = p x
    rw [sub_zero, one_mul, ← h x, add_comm, sub_add_cancel]
  · intro x
    change r x + (((1 - 1) * u x : ℝ) : AddCircle (1 : ℝ)) = r x
    rw [sub_self, zero_mul, AddCircle.coe_zero, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_495822.main := by
  refine ⟨?_, liftMethod⟩
  intro M N W V _ _ _ _ f g a b c d A B e ha hd hc hb ea eb
  constructor
  · -- Check the two formulas for k on both seams before comparing projections.
    let F : W → Torus g := fun w => q g (B (right d a (e w)))
    let G : V → Torus g := fun v => q g (B (left d a v))
    have hq : Continuous (q g) := continuous_quot_mk
    have hF : Continuous F := by
      have h : Continuous (right d a) := continuous_quot_mk.comp continuous_inr
      exact hq.comp (B.continuous.comp (h.comp e.continuous))
    have hG : Continuous G := by
      have h : Continuous (left d a) := continuous_quot_mk.comp continuous_inl
      exact hq.comp (B.continuous.comp h)
    have join : ∀ s t, seam b c s t → Sum.elim F G s = Sum.elim F G t := by
      rintro _ _ ⟨y, rfl, rfl⟩
      change q g (B (right d a (e (b y)))) = q g (B (left d a (c y)))
      rw [eb, hb, hc]
      exact (Quot.sound (show ends g (y, 0) (g y, 1) from ⟨y, rfl, rfl⟩)).symm
    let H : JoinSpace b c → Torus g := Quot.lift (Sum.elim F G) join
    have hH : Continuous H := continuous_quot_lift join (hF.sumElim hG)
    have close : ∀ s t, ends f s t → H (A.symm s) = H (A.symm t) := by
      rintro _ _ ⟨x, rfl, rfl⟩
      rw [← ha x, ← hd (f x), A.symm_apply_apply, A.symm_apply_apply]
      change q g (B (right d a (e (a x)))) = q g (B (left d a (d (f x))))
      rw [ea]
      have eq : left d a (d (f x)) = right d a (a (f x)) :=
        Quot.sound (show seam d a _ _ from ⟨f x, rfl, rfl⟩)
      rw [eq]
    refine ⟨⟨Quot.lift (H ∘ A.symm) close,
      continuous_quot_lift close (hH.comp A.symm.continuous)⟩, ?_, ?_⟩
    · intro w
      change H (A.symm (A (left b c w))) = F w
      rw [A.symm_apply_apply]
      rfl
    · intro v
      change H (A.symm (A (right b c v))) = G v
      rw [A.symm_apply_apply]
      rfl
  intro k kw kv
  -- Unwrap the target height on the cut source cylinder.
  let l : W → ℝ := fun w => ((B (right d a (e w))).2 : ℝ) - 1
  let r : V → ℝ := fun v => ((B (left d a v)).2 : ℝ)
  have hl : Continuous l := by
    have h : Continuous (right d a) := continuous_quot_mk.comp continuous_inr
    exact (continuous_subtype_val.comp
      (continuous_snd.comp (B.continuous.comp (h.comp e.continuous)))).sub continuous_const
  have hr : Continuous r := by
    have h : Continuous (left d a) := continuous_quot_mk.comp continuous_inl
    exact continuous_subtype_val.comp (continuous_snd.comp (B.continuous.comp h))
  have glue : ∀ s t, seam b c s t → Sum.elim l r s = Sum.elim l r t := by
    rintro _ _ ⟨y, rfl, rfl⟩
    change ((B (right d a (e (b y)))).2 : ℝ) - 1 = ((B (left d a (c y))).2 : ℝ)
    rw [eb, hb, hc]
    exact sub_self (1 : ℝ)
  let L : JoinSpace b c → ℝ := Quot.lift (Sum.elim l r) glue
  have hL : Continuous L := continuous_quot_lift glue (hl.sumElim hr)
  let D : M × I → ℝ := fun z => L (A.symm z) - (z.2 : ℝ)
  have hD : Continuous D := (hL.comp A.symm.continuous).sub
    (continuous_subtype_val.comp continuous_snd)
  -- The height changes by one across the outside seam, just as the source height does.
  have periodic : ∀ s t, ends f s t → D s = D t := by
    rintro _ _ ⟨x, rfl, rfl⟩
    change L (A.symm (x, 0)) - 0 = L (A.symm (f x, 1)) - 1
    rw [← ha x, ← hd (f x), A.symm_apply_apply, A.symm_apply_apply, sub_zero]
    change ((B (right d a (e (a x)))).2 : ℝ) - 1 =
      ((B (left d a (d (f x)))).2 : ℝ) - 1
    rw [ea]
    have eq : left d a (d (f x)) = right d a (a (f x)) :=
      Quot.sound (show seam d a _ _ from ⟨f x, rfl, rfl⟩)
    rw [eq]
  let u : C(Torus f, ℝ) := ⟨Quot.lift D periodic, continuous_quot_lift periodic hD⟩
  apply liftMethod _ _ _ u
  intro z
  refine Quot.inductionOn z ?_
  intro t
  change proj g (k (q f t)) - proj f (q f t) = (D t : AddCircle (1 : ℝ))
  obtain ⟨s, rfl⟩ := A.surjective t
  unfold D
  rw [A.symm_apply_apply, AddCircle.coe_sub]
  apply congrArg (fun y : AddCircle (1 : ℝ) => y - proj f (q f (A s))) (show
    proj g (k (q f (A s))) = (L s : AddCircle (1 : ℝ)) from ?_)
  refine Quot.inductionOn s ?_
  rintro (w | v)
  · change proj g (k (q f (A (left b c w)))) = (l w : AddCircle (1 : ℝ))
    rw [kw]
    unfold l
    rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rfl
  · change proj g (k (q f (A (right b c v)))) = (r v : AddCircle (1 : ℝ))
    rw [kv]
    rfl
