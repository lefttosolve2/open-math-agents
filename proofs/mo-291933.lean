import OMAStatements.S_mo_291933

open OMA.S_mo_291933

private lemma same_iff_eq {A B : Container.{u}} (f g : Wire A B) : Same f g ↔ f = g := by
  constructor
  · intro h
    cases f with | mk fs fp =>
    cases g with | mk gs gp =>
    have hshape : fs = gs := funext fun s => (h s).1
    subst hshape
    congr 1
    funext s p
    obtain ⟨hs, hp⟩ := h s
    exact hp p
  · rintro rfl s
    exact ⟨rfl, fun _ => rfl⟩

private lemma wire_eq_of_run {A B : Container.{u}} {f g : Wire A B}
    (h : ∀ X v, run f (X := X) v = run g (X := X) v) : f = g := by
  rw [← same_iff_eq]
  intro s
  have hv := h (A.Pos s) ⟨s, id⟩
  simp only [run, Function.id_comp] at hv
  have hs : f.shape s = g.shape s := congrArg Sigma.fst hv
  refine ⟨hs, fun p => ?_⟩
  cases f with | mk fs fp =>
  cases g with | mk gs gp =>
  dsimp only at hs hv ⊢
  have hcast : ∀ {b₁ b₂ : B.Shape} (e : b₁ = b₂) {k₁ : B.Pos b₁ → A.Pos s} {k₂ : B.Pos b₂ → A.Pos s},
      (⟨b₁, k₁⟩ : (b : B.Shape) × (B.Pos b → A.Pos s)) = ⟨b₂, k₂⟩ → ∀ q : B.Pos b₁, k₁ q = k₂ (e ▸ q) := by
    rintro b₁ _ rfl k₁ k₂ he q
    cases he
    rfl
  exact hcast hs hv p

private lemma same_iff_run {A B : Container.{u}} (f g : Wire A B) :
    Same f g ↔ ∀ X v, run f (X := X) v = run g (X := X) v := by
  rw [same_iff_eq]
  exact ⟨fun h => h ▸ fun _ _ => rfl, wire_eq_of_run⟩

private lemma run_seq {A B C : Container.{u}} (f : Wire A B) (g : Wire B C) {X : Type u} (v : Eval A X) :
    run (seq f g) v = run g (run f v) := by cases v; rfl

private lemma unpack_run_par {A B C D : Container.{u}} (f : Wire A B) (g : Wire C D)
    (X : Type u) (v : Eval (tensor A C) X) :
    unpack B D X (run (par f g) v) = act B (run g) (run f (unpack A C X v)) := by
  rcases v with ⟨⟨s, t⟩, k⟩; rfl

private lemma run_wid {A : Container.{u}} {X : Type u} (v : Eval A X) : run (wid A) v = v := by
  cases v; rfl

private lemma act_id {A : Container.{u}} {X : Type u} (v : Eval A X) : act A id v = v := by
  cases v; rfl

private lemma act_comp {A : Container.{u}} {X Y Z : Type u} (g : Y → Z) (f : X → Y) (v : Eval A X) :
    act A (g ∘ f) v = act A g (act A f v) := by
  cases v; rfl

private lemma run_left_eq {A : Container.{u}} (X : Type u) (v : Eval (tensor I A) X) :
    run (left A) v = unitEval (Eval A X) (unpack I A X v) := by
  rcases v with ⟨⟨s, t⟩, k⟩; rfl

private lemma run_right_eq {A : Container.{u}} (X : Type u) (v : Eval (tensor A I) X) :
    run (right A) v = act A (unitEval X) (unpack A I X v) := by
  rcases v with ⟨⟨s, t⟩, k⟩; rfl

private lemma unpack_leftInv {A : Container.{u}} (X : Type u) (v : Eval A X) :
    unpack I A X (run (leftInv A) v) = (unitEval (Eval A X)).symm v := by
  cases v; rfl

private lemma unpack_rightInv {A : Container.{u}} (X : Type u) (v : Eval A X) :
    unpack A I X (run (rightInv A) v) = act A (unitEval X).symm v := by
  cases v; rfl

private lemma unpack_assoc {A B C : Container.{u}} (X : Type u) (v : Eval (tensor (tensor A B) C) X) :
    act A (unpack B C X) (unpack A (tensor B C) X (run (assoc A B C) v)) =
      unpack A B (Eval C X) (unpack (tensor A B) C X v) := by
  rcases v with ⟨⟨⟨s, t⟩, u⟩, k⟩; rfl

private lemma equiv_forall {α β : Type u} (e : α ≃ β) (P : α → Prop) :
    (∀ a, P a) ↔ (∀ b, P (e.symm b)) :=
  ⟨fun h b => h (e.symm b), fun h a => by simpa using h (e a)⟩

private def act_unitEval_equiv {A : Container.{u}} (X : Type u) :
    Eval A (Eval I X) ≃ Eval A X where
  toFun := act A (unitEval X)
  invFun := act A (unitEval X).symm
  left_inv v := by
    cases v with | mk s k =>
    exact congrArg (Sigma.mk s) (funext fun p => (unitEval X).left_inv (k p))
  right_inv v := by
    cases v with | mk s k =>
    exact congrArg (Sigma.mk s) (funext fun p => (unitEval X).right_inv (k p))

private def act_unpack_equiv {A B C : Container.{u}} (X : Type u) :
    Eval A (Eval (tensor B C) X) ≃ Eval A (Eval B (Eval C X)) where
  toFun := act A (unpack B C X)
  invFun := act A (unpack B C X).symm
  left_inv v := by
    cases v with | mk s k =>
    exact congrArg (Sigma.mk s) (funext fun p => (unpack B C X).left_inv (k p))
  right_inv v := by
    cases v with | mk s k =>
    exact congrArg (Sigma.mk s) (funext fun p => (unpack B C X).right_inv (k p))

theorem OMA.solution : type_of% @OMA.S_mo_291933.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B t
    constructor
    · intro hnat
      refine ⟨⟨fun s => (t (A.Pos s) ⟨s, id⟩).1, fun s => (t (A.Pos s) ⟨s, id⟩).2⟩, ?_, ?_⟩
      · intro X ⟨s, k⟩
        have h := hnat (A.Pos s) X k ⟨s, id⟩
        simpa [act, run] using h
      · intro w hw
        apply wire_eq_of_run
        intro X v
        rw [hw X v]
        cases v with | mk s k =>
        have h := hnat (A.Pos s) X k ⟨s, id⟩
        simpa [act, run] using h.symm
    · rintro ⟨w, hw, _⟩ X Y f ⟨s, k⟩
      rw [← hw X ⟨s, k⟩, ← hw Y (act A f ⟨s, k⟩)]
      rfl
  · exact fun A B f g => same_iff_eq f g
  · exact fun A X v => run_wid v
  · exact fun A B C f g X v => run_seq f g v
  · exact fun A B C D f g X v => unpack_run_par f g X v
  · intro A η μ
    simp only [same_iff_run, MonadLaws, Function.comp_apply]
    refine and_congr ?_ (and_congr ?_ ?_)
    · refine forall_congr' fun X => ?_
      rw [equiv_forall ((unpack I A X).trans (unitEval (Eval A X)))]
      refine forall_congr' fun v => ?_
      simp only [Equiv.symm_trans_apply]
      have h1 : run (par η (wid A)) ((unpack I A X).symm ((unitEval (Eval A X)).symm v)) =
          (unpack A A X).symm (run η ((unitEval (Eval A X)).symm v)) := by
        apply (unpack A A X).injective
        rw [unpack_run_par, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have : run (wid A) = (id : Eval A X → Eval A X) := funext fun u => run_wid u
        rw [this, act_id]
      rw [run_seq, h1, run_left_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · refine forall_congr' fun X => ?_
      rw [equiv_forall ((unpack A I X).trans (act_unitEval_equiv X))]
      refine forall_congr' fun v => ?_
      simp only [Equiv.symm_trans_apply]
      have h1 : run (par (wid A) η) ((unpack A I X).symm ((act_unitEval_equiv X).symm v)) =
          (unpack A A X).symm (act A (run η ∘ (unitEval X).symm) v) := by
        apply (unpack A A X).injective
        rw [unpack_run_par, Equiv.apply_symm_apply, Equiv.apply_symm_apply, run_wid]
        exact (act_comp (run η) (unitEval X).symm v).symm
      rw [run_seq, h1, run_right_eq, Equiv.apply_symm_apply]
      change run μ ((unpack A A X).symm (act A (run η ∘ ⇑(unitEval X).symm) v)) =
        (act_unitEval_equiv X) ((act_unitEval_equiv X).symm v) ↔ _
      rw [Equiv.apply_symm_apply]
    · refine forall_congr' fun X => ?_
      rw [equiv_forall ((unpack (tensor A A) A X).trans (unpack A A (Eval A X)))]
      refine forall_congr' fun v => ?_
      simp only [Equiv.symm_trans_apply]
      have hL : run (par μ (wid A)) ((unpack (tensor A A) A X).symm ((unpack A A (Eval A X)).symm v)) =
          (unpack A A X).symm (run μ ((unpack A A (Eval A X)).symm v)) := by
        apply (unpack A A X).injective
        rw [unpack_run_par, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have : run (wid A) = (id : Eval A X → Eval A X) := funext fun u => run_wid u
        rw [this, act_id]
      have hR1 : unpack A (tensor A A) X (run (assoc A A A)
          ((unpack (tensor A A) A X).symm ((unpack A A (Eval A X)).symm v))) =
          act A (unpack A A X).symm v := by
        apply (act_unpack_equiv X).injective
        change act A (unpack A A X) (unpack A (tensor A A) X (run (assoc A A A)
          ((unpack (tensor A A) A X).symm ((unpack A A (Eval A X)).symm v)))) =
          (act_unpack_equiv X) ((act_unpack_equiv X).symm v)
        rw [unpack_assoc, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hR : run (par (wid A) μ) (run (assoc A A A)
          ((unpack (tensor A A) A X).symm ((unpack A A (Eval A X)).symm v))) =
          (unpack A A X).symm (act A (run μ ∘ (unpack A A X).symm) v) := by
        apply (unpack A A X).injective
        rw [unpack_run_par, Equiv.apply_symm_apply, hR1, run_wid, act_comp]
      rw [run_seq, hL, run_seq, run_seq, hR]
  · intro A ε δ
    simp only [same_iff_run, ComonadLaws, Function.comp_apply]
    refine and_congr ?_ (and_congr ?_ ?_)
    · refine forall_congr' fun X => forall_congr' fun v => ?_
      rw [← ((unpack I A X).trans (unitEval (Eval A X))).apply_eq_iff_eq]
      simp only [Equiv.trans_apply, run_seq, unpack_run_par, unpack_leftInv, Equiv.apply_symm_apply]
      have : run (wid A) = (id : Eval A X → Eval A X) := funext fun u => run_wid u
      rw [this, act_id]
    · refine forall_congr' fun X => forall_congr' fun v => ?_
      rw [← ((unpack A I X).trans (act_unitEval_equiv X)).apply_eq_iff_eq]
      simp only [Equiv.trans_apply, run_seq, unpack_run_par, unpack_rightInv, run_wid]
      change act A (unitEval X) (act A (run ε) (unpack A A X (run δ v))) =
        (act_unitEval_equiv X) ((act_unitEval_equiv X).symm v) ↔ _
      rw [← act_comp, Equiv.apply_symm_apply]
    · refine forall_congr' fun X => forall_congr' fun v => ?_
      rw [← ((unpack A (tensor A A) X).trans (act_unpack_equiv X)).apply_eq_iff_eq]
      simp only [Equiv.trans_apply, run_seq]
      change act A (unpack A A X) (unpack A (tensor A A) X (run (assoc A A A) (run (par δ (wid A)) (run δ v)))) =
        act A (unpack A A X) (unpack A (tensor A A) X (run (par (wid A) δ) (run δ v))) ↔ _
      rw [unpack_assoc, unpack_run_par, unpack_run_par, run_wid, ← act_comp]
      have : run (wid A) = (id : Eval A X → Eval A X) := funext fun u => run_wid u
      rw [this, act_id]
