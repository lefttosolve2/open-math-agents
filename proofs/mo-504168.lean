import OMAStatements.S_mo_504168

open OMA.S_mo_504168

namespace OMA.P_mo_504168

section

variable {C : SmallCat}

theorem rs {V W X Y Z : C.Obj} {a : C.Hom X Y} {b : C.Hom W X} {c : C.Hom Z Y} {d : C.Hom W Z}
    (h : C.comp a b = C.comp c d) (r : C.Hom V W) :
    C.comp a (C.comp b r) = C.comp c (C.comp d r) := by
  rw [C.assoc, h, ← C.assoc]

theorem rsid {V W X : C.Obj} {a : C.Hom X W} {b : C.Hom W X}
    (h : C.comp a b = C.id W) (r : C.Hom V W) : C.comp a (C.comp b r) = r := by
  rw [C.assoc, h, C.id_comp]

theorem coeq_epi {P R Q Z : C.Obj} {f g : C.Hom P R} {q : C.Hom R Q}
    (hq : IsCoequalizer f g q) (u v : C.Hom Q Z) (h : C.comp u q = C.comp v q) : u = v := by
  obtain ⟨w, -, hw⟩ := hq.univ (C.comp u q) (by rw [← C.assoc, ← C.assoc, hq.comm])
  rw [hw u rfl, hw v h.symm]

theorem algHom_ext {T : MonadOn C} {X Y : EMAlg T} {f g : AlgHom X Y} (h : f.val = g.val) :
    f = g := by
  cases f
  cases g
  simp only [AlgHom.mk.injEq]
  exact h

theorem monadHom_ext {A B : MonadOn C} {φ ψ : MonadHom B A} (h : ∀ X, φ.app X = ψ.app X) :
    φ = ψ := by
  cases φ
  cases ψ
  simp only [MonadHom.mk.injEq]
  funext X
  exact h X

theorem fcf_ext {A B : MonadOn C} {F G : ForgetfulCommutingFunctor A B}
    (h : ∀ X, F.onAct X = G.onAct X) : F = G := by
  cases F
  cases G
  simp only [ForgetfulCommutingFunctor.mk.injEq]
  funext X
  exact h X

/-- The free `A`-algebra `(A X, μ_X)`. -/
abbrev freeAlg (A : MonadOn C) (X : C.Obj) : EMAlg A :=
  ⟨A.obj X, A.mu X, A.mu_eta_left X, A.mu_assoc X⟩

/-- Restriction of scalars along a monad morphism, as a functor commuting with the forgetful
functors. -/
def toF {A B : MonadOn C} (φ : MonadHom B A) : ForgetfulCommutingFunctor A B where
  onAct X := (restrictAlg φ X).act
  onUnit X := (restrictAlg φ X).unit
  onAssoc X := (restrictAlg φ X).assoc
  onHom := fun {X Y} f => by
    show C.comp f.val (C.comp X.act (φ.app X.carrier)) =
      C.comp (C.comp Y.act (φ.app Y.carrier)) (B.map f.val)
    rw [C.assoc, f.comm, ← C.assoc, φ.nat, C.assoc]

/-- The monad morphism recovered from a functor commuting with the forgetful functors, by
evaluating it on free algebras. -/
def toPhi {A B : MonadOn C} (F : ForgetfulCommutingFunctor A B) : MonadHom B A where
  app X := C.comp (F.onAct (freeAlg A X)) (B.map (A.eta X))
  nat := fun {X Y} f => by
    have e : C.comp (A.map f) (F.onAct (freeAlg A X)) =
        C.comp (F.onAct (freeAlg A Y)) (B.map (A.map f)) :=
      F.onHom (X := freeAlg A X) (Y := freeAlg A Y) ⟨A.map f, A.mu_nat f⟩
    show C.comp (A.map f) (C.comp (F.onAct (freeAlg A X)) (B.map (A.eta X))) =
      C.comp (C.comp (F.onAct (freeAlg A Y)) (B.map (A.eta Y))) (B.map f)
    rw [rs e, ← B.map_comp, A.eta_nat, B.map_comp, C.assoc]
  map_eta X := by
    have u : C.comp (F.onAct (freeAlg A X)) (B.eta (A.obj X)) = C.id (A.obj X) :=
      F.onUnit (freeAlg A X)
    show C.comp (C.comp (F.onAct (freeAlg A X)) (B.map (A.eta X))) (B.eta X) = A.eta X
    rw [← C.assoc, B.eta_nat, C.assoc, u, C.id_comp]
  map_mu X := by
    have e1 : C.comp (A.mu X) (F.onAct (freeAlg A (A.obj X))) =
        C.comp (F.onAct (freeAlg A X)) (B.map (A.mu X)) :=
      F.onHom (X := freeAlg A (A.obj X)) (Y := freeAlg A X) ⟨A.mu X, A.mu_assoc X⟩
    have e2 : C.comp (B.map (A.mu X)) (B.map (A.eta (A.obj X))) = C.id (B.obj (A.obj X)) := by
      rw [← B.map_comp, A.mu_eta_left, B.map_id]
    have e3 : C.comp (F.onAct (freeAlg A X)) (B.mu (A.obj X)) =
        C.comp (F.onAct (freeAlg A X)) (B.map (F.onAct (freeAlg A X))) :=
      F.onAssoc (freeAlg A X)
    show C.comp (C.comp (F.onAct (freeAlg A X)) (B.map (A.eta X))) (B.mu X) =
      C.comp (A.mu X) (C.comp (C.comp (F.onAct (freeAlg A (A.obj X))) (B.map (A.eta (A.obj X))))
        (B.map (C.comp (F.onAct (freeAlg A X)) (B.map (A.eta X)))))
    simp only [← C.assoc, B.map_comp]
    rw [rs e1, rsid e2, ← rs e3, ← B.mu_nat]

/-- Part 1: monad morphisms `B → A` correspond bijectively to functors `C^A → C^B` commuting with
the forgetful functors. -/
def equiv1 (A B : MonadOn C) : MonadHom B A ≃ ForgetfulCommutingFunctor A B :=
  Equiv.mk toF toPhi
    (fun φ => by
      apply monadHom_ext
      intro X
      show C.comp (C.comp (A.mu X) (φ.app (A.obj X))) (B.map (A.eta X)) = φ.app X
      rw [← C.assoc, ← φ.nat, C.assoc, A.mu_eta_right, C.id_comp])
    (fun F => by
      apply fcf_ext
      intro X
      have e : C.comp X.act (F.onAct (freeAlg A X.carrier)) = C.comp (F.onAct X) (B.map X.act) :=
        F.onHom (X := freeAlg A X.carrier) (Y := X) ⟨X.act, X.assoc⟩
      show C.comp X.act (C.comp (F.onAct (freeAlg A X.carrier)) (B.map (A.eta X.carrier))) =
        F.onAct X
      rw [rs e, ← B.map_comp, X.unit, B.map_id, C.comp_id])

/-- Part 2: extension of scalars by Linton's reflexive coequalizer. -/
theorem part2 {B A : MonadOn C} (φ : MonadHom B A) (Y : EMAlg B)
    (Q : C.Obj) (q : C.Hom (A.obj Y.carrier) Q)
    (h1 : IsCoequalizer (A.map Y.act) (C.comp (A.mu Y.carrier) (A.map (φ.app Y.carrier))) q)
    (h2 : IsCoequalizer (A.map (A.map Y.act))
      (A.map (C.comp (A.mu Y.carrier) (A.map (φ.app Y.carrier)))) (A.map q))
    (h3 : IsCoequalizer (A.map (A.map (A.map Y.act)))
      (A.map (A.map (C.comp (A.mu Y.carrier) (A.map (φ.app Y.carrier))))) (A.map (A.map q))) :
    ∃ QA : EMAlg A, QA.carrier = Q ∧
      ∀ X : EMAlg A, Nonempty (AlgHom QA X ≃ AlgHom Y (restrictAlg φ X)) := by
  have hα : C.comp (C.comp q (A.mu Y.carrier)) (A.map (A.map Y.act)) =
      C.comp (C.comp q (A.mu Y.carrier))
        (A.map (C.comp (A.mu Y.carrier) (A.map (φ.app Y.carrier)))) := by
    simp only [← C.assoc, A.map_comp]
    rw [← A.mu_nat Y.act, rs h1.comm]
    simp only [← C.assoc]
    rw [A.mu_nat (φ.app Y.carrier), rs (A.mu_assoc Y.carrier)]
  obtain ⟨α, hαq, -⟩ := h2.univ (C.comp q (A.mu Y.carrier)) hα
  have hunit : C.comp α (A.eta Q) = C.id Q := by
    apply coeq_epi h1
    rw [C.id_comp, ← C.assoc, ← A.eta_nat q, C.assoc, hαq, ← C.assoc, A.mu_eta_left, C.comp_id]
  have hassoc : C.comp α (A.mu Q) = C.comp α (A.map α) := by
    apply coeq_epi h3
    rw [← C.assoc, ← C.assoc, ← A.mu_nat q, ← A.map_comp, hαq, A.map_comp, C.assoc, C.assoc, hαq,
      ← C.assoc, ← C.assoc, A.mu_assoc]
  refine ⟨⟨Q, α, hunit, hassoc⟩, rfl, fun X => ?_⟩
  have hv : ∀ v : C.Hom Y.carrier X.carrier,
      C.comp v Y.act = C.comp (C.comp X.act (φ.app X.carrier)) (B.map v) →
      C.comp (C.comp X.act (A.map v)) (A.map Y.act) =
      C.comp (C.comp X.act (A.map v)) (C.comp (A.mu Y.carrier) (A.map (φ.app Y.carrier))) := by
    intro v vc
    rw [← C.assoc, ← A.map_comp, vc]
    simp only [← C.assoc, A.map_comp]
    rw [rs (A.mu_nat v), rs X.assoc, ← A.map_comp (A.map v), φ.nat, A.map_comp]
  have back : ∀ v : C.Hom Y.carrier X.carrier,
      C.comp v Y.act = C.comp (C.comp X.act (φ.app X.carrier)) (B.map v) →
      ∃! u : C.Hom Q X.carrier, C.comp u q = C.comp X.act (A.map v) :=
    fun v vc => h1.univ _ (hv v vc)
  have bcomm : ∀ (v : C.Hom Y.carrier X.carrier)
      (vc : C.comp v Y.act = C.comp (C.comp X.act (φ.app X.carrier)) (B.map v)),
      C.comp (Classical.choose (back v vc)) α =
        C.comp X.act (A.map (Classical.choose (back v vc))) := by
    intro v vc
    have hu : C.comp (Classical.choose (back v vc)) q = C.comp X.act (A.map v) :=
      (Classical.choose_spec (back v vc)).1
    apply coeq_epi h2
    rw [← C.assoc, hαq, C.assoc, hu, ← C.assoc, ← C.assoc, ← A.map_comp, hu, A.map_comp,
      A.mu_nat v, rs X.assoc]
  have fcomm : ∀ w : C.Hom Q X.carrier, C.comp w α = C.comp X.act (A.map w) →
      C.comp (C.comp w (C.comp q (A.eta Y.carrier))) Y.act =
      C.comp (restrictAlg φ X).act (B.map (C.comp w (C.comp q (A.eta Y.carrier)))) := by
    intro w hw
    show C.comp (C.comp w (C.comp q (A.eta Y.carrier))) Y.act =
      C.comp (C.comp X.act (φ.app X.carrier)) (B.map (C.comp w (C.comp q (A.eta Y.carrier))))
    simp only [← C.assoc, B.map_comp]
    rw [← A.eta_nat Y.act, rs h1.comm]
    simp only [← C.assoc]
    rw [A.eta_nat (φ.app Y.carrier), rsid (A.mu_eta_left Y.carrier), ← rs (φ.nat w),
      ← rs (φ.nat q), ← φ.nat (A.eta Y.carrier), ← rs hw, rs hαq, rsid (A.mu_eta_right Y.carrier)]
  have lhelp : ∀ w : C.Hom Q X.carrier, C.comp w α = C.comp X.act (A.map w) →
      C.comp w q = C.comp X.act (A.map (C.comp w (C.comp q (A.eta Y.carrier)))) := by
    intro w hw
    simp only [A.map_comp]
    rw [← rs hw, rs hαq, A.mu_eta_right, C.comp_id]
  have rhelp : ∀ (v : C.Hom Y.carrier X.carrier)
      (vc : C.comp v Y.act = C.comp (C.comp X.act (φ.app X.carrier)) (B.map v)),
      C.comp (Classical.choose (back v vc)) (C.comp q (A.eta Y.carrier)) = v := by
    intro v vc
    have hu := (Classical.choose_spec (back v vc)).1
    rw [C.assoc, hu, ← C.assoc, A.eta_nat, C.assoc, X.unit, C.id_comp]
  refine ⟨Equiv.mk (fun u => ⟨C.comp u.val (C.comp q (A.eta Y.carrier)), fcomm u.val u.comm⟩)
    (fun v => ⟨Classical.choose (back v.val v.comm), bcomm v.val v.comm⟩) ?_ ?_⟩
  · intro u
    apply algHom_ext
    exact ((Classical.choose_spec
      (back (C.comp u.val (C.comp q (A.eta Y.carrier))) (fcomm u.val u.comm))).2 u.val
        (lhelp u.val u.comm)).symm
  · intro v
    apply algHom_ext
    exact rhelp v.val v.comm

end

end OMA.P_mo_504168

theorem OMA.solution : type_of% @OMA.S_mo_504168.main := by
  refine ⟨fun A B => ⟨OMA.P_mo_504168.equiv1 A B⟩, ?_, ?_⟩
  · intro C B A φ Y Q q f g h1 h2 h3
    exact OMA.P_mo_504168.part2 φ Y Q q h1 h2 h3
  · intro C D E ψ Y K e f g h1 h2 h3
    exact OMA.P_mo_504168.part2 (C := C.op) ψ Y K e h1 h2 h3
