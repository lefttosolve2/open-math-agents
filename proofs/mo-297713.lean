import OMAStatements.S_mo_297713
import Mathlib

/-!
Explicit isomorphisms: `I1`/`I2` identify the pullback of an object along its own torsor
with the atlas object of `phi` (shear map and its inverse built from `div`), `I3`
identifies the pullback of an atlas object with the atlas object of the composite, and
`I4` trivializes every object of `[G / G]`.  From these, membership in a substack is
tested pointwise on `phi` (`H2b`), which gives invariance of `Z`, the equivalence with
`[Z / G]` (both composites are definitional), and the universal property of the locus.
-/

open OMA.S_mo_297713 in
theorem OMA.solution : type_of% @OMA.S_mo_297713.main := by
  have hdc : ∀ (G : Type) [Group G] (T : Type) (E : GTorsor G T) (p q q' : E.P)
      (h : E.proj p = E.proj q) (h' : E.proj p = E.proj q'), q = q' →
      E.div p q h = E.div p q' h' := by
    intro G _ T E p q q' h h' e
    subst e
    rfl
  have hdivact : ∀ (G : Type) [Group G] (T : Type) (E : GTorsor G T) (p q : E.P) (g : G)
      (h : E.proj p = E.proj q) (h' : E.proj p = E.proj (E.act g q)),
      E.div p (E.act g q) h' = g * E.div p q h := by
    intro G _ T E p q g h h'
    have e : E.act g q = E.act (g * E.div p q h) p := by rw [E.act_mul, E.act_div]
    rw [hdc G T E p _ _ h' (E.proj_act (g * E.div p q h) p).symm e]
    exact E.div_act _ _
  have I1 : ∀ (G X : Type) [Group G] (α : GAction G X) (T : Type) (A : QuotStackObj α T),
      Nonempty (QuotStackIso (pullbackObj A.torsor.proj A) (atlasObj α A.phi)) := by
    intro G X _ α T A
    refine ⟨{ toFun := fun x => (A.torsor.div x.1.1 x.1.2 x.2, x.1.1)
              proj_comp := fun x => rfl
              act_comp := fun g x => ?_
              phi_comp := fun x => ?_
              inj := fun x y h => ?_
              surj := fun q => ?_ }⟩
    · exact Prod.ext (hdivact G T A.torsor _ _ g x.2 _) rfl
    · show α.act (A.torsor.div x.1.1 x.1.2 x.2) (A.phi x.1.1) = A.phi x.1.2
      rw [← A.equivariant, A.torsor.act_div]
    · obtain ⟨⟨p1, q1⟩, h1⟩ := x
      obtain ⟨⟨p2, q2⟩, h2⟩ := y
      have e1 : p1 = p2 := congrArg Prod.snd h
      subst e1
      have e2 : A.torsor.div p1 q1 h1 = A.torsor.div p1 q2 h2 := congrArg Prod.fst h
      have e3 : q1 = q2 :=
        (A.torsor.act_div p1 q1 h1).symm.trans
          ((congrArg (fun d => A.torsor.act d p1) e2).trans (A.torsor.act_div p1 q2 h2))
      subst e3
      rfl
    · exact ⟨⟨(q.2, A.torsor.act q.1 q.2), (A.torsor.proj_act q.1 q.2).symm⟩,
        Prod.ext (A.torsor.div_act q.1 q.2) rfl⟩
  have I2 : ∀ (G X : Type) [Group G] (α : GAction G X) (T : Type) (A : QuotStackObj α T),
      Nonempty (QuotStackIso (atlasObj α A.phi) (pullbackObj A.torsor.proj A)) := by
    intro G X _ α T A
    refine ⟨{ toFun := fun q => ⟨(q.2, A.torsor.act q.1 q.2), (A.torsor.proj_act q.1 q.2).symm⟩
              proj_comp := fun q => rfl
              act_comp := fun g q => Subtype.ext (Prod.ext rfl (A.torsor.act_mul g q.1 q.2))
              phi_comp := fun q => A.equivariant q.1 q.2
              inj := fun q1 q2 h => ?_
              surj := fun x => ⟨(A.torsor.div x.1.1 x.1.2 x.2, x.1.1),
                Subtype.ext (Prod.ext rfl (A.torsor.act_div x.1.1 x.1.2 x.2))⟩ }⟩
    obtain ⟨g1, p1⟩ := q1
    obtain ⟨g2, p2⟩ := q2
    have h' : (p1, A.torsor.act g1 p1) = (p2, A.torsor.act g2 p2) := congrArg Subtype.val h
    have e1 : p1 = p2 := congrArg Prod.fst h'
    subst e1
    have e2 : A.torsor.act g1 p1 = A.torsor.act g2 p1 := congrArg Prod.snd h'
    have e3 : g1 = g2 :=
      (A.torsor.div_act g1 p1).symm.trans
        ((hdc G T A.torsor p1 _ _ _ _ e2).trans (A.torsor.div_act g2 p1))
    rw [e3]
  have I3 : ∀ (G X : Type) [Group G] (α : GAction G X) (T T' : Type) (f : T' → T) (x : T → X),
      Nonempty (QuotStackIso (pullbackObj f (atlasObj α x)) (atlasObj α (fun t' => x (f t')))) := by
    intro G X _ α T T' f x
    refine ⟨{ toFun := fun y => (y.1.2.1, y.1.1)
              proj_comp := fun y => rfl
              act_comp := fun g y => rfl
              phi_comp := fun y => (congrArg (fun t => α.act y.1.2.1 (x t)) y.2)
              inj := fun y1 y2 h => ?_
              surj := fun q => ⟨⟨(q.2, (q.1, f q.2)), rfl⟩, rfl⟩ }⟩
    obtain ⟨⟨t1, g1, s1⟩, h1⟩ := y1
    obtain ⟨⟨t2, g2, s2⟩, h2⟩ := y2
    have e1 : g1 = g2 := congrArg Prod.fst h
    have e2 : t1 = t2 := congrArg Prod.snd h
    subst e1
    subst e2
    have h1' : f t1 = s1 := h1
    have h2' : f t1 = s2 := h2
    have e3 : s1 = s2 := h1'.symm.trans h2'
    subst e3
    rfl
  have I4 : ∀ (G : Type) [Group G] (T : Type) (A : QuotStackObj (leftMulAction G) T),
      Nonempty (QuotStackIso A (atlasObj (leftMulAction G) (fun _ => (1 : G)))) := by
    intro G _ T A
    refine ⟨{ toFun := fun p => (A.phi p, A.torsor.proj p)
              proj_comp := fun p => rfl
              act_comp := fun g p => Prod.ext (A.equivariant g p) (A.torsor.proj_act g p)
              phi_comp := fun p => mul_one (A.phi p)
              inj := fun p1 p2 h => ?_
              surj := fun q => ?_ }⟩
    · have e1 : A.phi p1 = A.phi p2 := congrArg Prod.fst h
      have e2 : A.torsor.proj p1 = A.torsor.proj p2 := congrArg Prod.snd h
      have e3 := A.torsor.act_div p1 p2 e2
      have e4 : A.torsor.div p1 p2 e2 * A.phi p1 = A.phi p1 := by
        have h4 : A.phi (A.torsor.act (A.torsor.div p1 p2 e2) p1) =
            A.torsor.div p1 p2 e2 * A.phi p1 := A.equivariant (A.torsor.div p1 p2 e2) p1
        rw [e3] at h4
        exact h4.symm.trans e1.symm
      have e5 : A.torsor.div p1 p2 e2 = 1 := mul_right_cancel (e4.trans (one_mul _).symm)
      rw [e5, A.torsor.act_one] at e3
      exact e3
    · obtain ⟨g, t⟩ := q
      obtain ⟨p0, hp0⟩ := A.torsor.surj t
      refine ⟨A.torsor.act (g * (A.phi p0)⁻¹) p0, Prod.ext ?_ ?_⟩
      · have h4 : A.phi (A.torsor.act (g * (A.phi p0)⁻¹) p0) = g * (A.phi p0)⁻¹ * A.phi p0 :=
          A.equivariant (g * (A.phi p0)⁻¹) p0
        exact h4.trans (inv_mul_cancel_right g (A.phi p0))
      · exact (A.torsor.proj_act _ p0).trans hp0
  have H2b : ∀ (G X : Type) [Group G] (α : GAction G X) (F : Substack α) (T : Type)
      (A : QuotStackObj α T), F.mem A ↔ ∀ p : A.torsor.P, pullbackSubscheme F (A.phi p) := by
    intro G X _ α F T A
    constructor
    · intro hA p
      have h1 := F.pullback_stable A.torsor.proj A hA
      have h2 := F.iso_closed (I1 G X α T A) h1
      have h3 := F.pullback_stable (fun _ : Unit => p) _ h2
      exact F.iso_closed (I3 G X α A.torsor.P Unit (fun _ => p) A.phi) h3
    · intro h
      apply F.torsor_descent
      exact F.iso_closed (I2 G X α T A) (F.pointwise_triv A.phi h)
  refine ⟨⟨?_, ⟨?_, ?_, ?_⟩, I1⟩, ?_, ?_⟩
  · intro G _ T A
    refine ⟨I4 G T A, ?_⟩
    intro h1 h2 p
    have key : ∀ h : QuotStackIso A (atlasObj (leftMulAction G) (fun _ => (1 : G))),
        h.toFun p = (A.phi p, A.torsor.proj p) := by
      intro h
      have e : (h.toFun p).1 * 1 = A.phi p := h.phi_comp p
      exact Prod.ext ((mul_one _).symm.trans e) (h.proj_comp p)
    rw [key h1, key h2]
  · intro T A
    exact I4 TrivG T A
  · intro T A
    exact I4 Z2 T A
  · rintro ⟨f, g, h⟩
    have h0 := h Z2.zero
    have h1 := h Z2.one
    have e : g Z2.zero = g Z2.one := by
      cases g Z2.zero
      cases g Z2.one
      rfl
    rw [e, h1] at h0
    cases h0
  · intro G X _ α F
    have Zact : ∀ g x, pullbackSubscheme F x → pullbackSubscheme F (α.act g x) := by
      intro g x hx
      exact (H2b G X α F Unit (atlasObj α (fun _ => x))).mp hx (g, ())
    refine ⟨fun g x => ⟨Zact g x, fun h => ?_⟩, H2b G X α F, ?_⟩
    · have h' := Zact g⁻¹ _ h
      rw [← α.act_mul, inv_mul_cancel, α.act_one] at h'
      exact h'
    · intro hZ T
      exact ⟨fun B => ⟨⟨B.torsor, fun p => (B.phi p).1,
            fun g p => congrArg Subtype.val (B.equivariant g p)⟩,
          (H2b G X α F T _).mpr (fun p => (B.phi p).2)⟩,
        fun A => ⟨A.1.torsor, fun p => ⟨A.1.phi p, (H2b G X α F T A.1).mp A.2 p⟩,
          fun g p => Subtype.ext (A.1.equivariant g p)⟩,
        fun B => rfl, fun A => rfl⟩
  · intro G X _ α F U A T f
    have key : F.mem (pullbackObj f A) ↔ ∀ t : T, fiberLocus F A (f t) := by
      refine (H2b G X α F T (pullbackObj f A)).trans ⟨?_, ?_⟩
      · intro h t
        exact (H2b G X α F Unit (pullbackObj (fun _ : Unit => f t) A)).mpr
          (fun p => h ⟨(t, p.1.2), p.2⟩)
      · intro h p
        exact (H2b G X α F Unit (pullbackObj (fun _ : Unit => f p.1.1) A)).mp (h p.1.1)
          ⟨((), p.1.2), p.2⟩
    exact ⟨key, fun hm => ⟨fun t => ⟨f t, key.mp hm t⟩, fun t => rfl,
      fun f'' h t => Subtype.ext (h t)⟩⟩
