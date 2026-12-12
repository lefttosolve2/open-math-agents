import OMAStatements.S_mo_297713
import Mathlib

-- Problem: mo-297713
-- Upstream: https://mathoverflow.net/questions/297713
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P297713
open OMA.S_mo_297713

theorem div_eq {G T : Type} [Group G] (E : GTorsor G T) (p q : E.P) (h : E.proj p = E.proj q)
    (k : G) (hk : E.act k p = q) : E.div p q h = k := by
  subst hk; exact E.div_act k p

theorem iso_symm {G X T : Type} [Group G] {α : GAction G X} {A B : QuotStackObj α T}
    (e : QuotStackIso A B) : Nonempty (QuotStackIso B A) := by
  have spec : ∀ q, e.toFun (Classical.choose (e.surj q)) = q :=
    fun q => Classical.choose_spec (e.surj q)
  exact ⟨{
    toFun := fun q => Classical.choose (e.surj q)
    proj_comp := fun q => by rw [← e.proj_comp, spec]
    act_comp := fun g q => by
      apply e.inj
      rw [spec, e.act_comp, spec]
    phi_comp := fun q => by rw [← e.phi_comp, spec]
    inj := fun q₁ q₂ h => by
      have := congrArg e.toFun h
      rwa [spec, spec] at this
    surj := fun p => ⟨e.toFun p, e.inj _ _ (spec _)⟩ }⟩

theorem pa {G X T T' : Type} [Group G] (α : GAction G X) (x : T → X) (f : T' → T) :
    Nonempty (QuotStackIso (pullbackObj f (atlasObj α x)) (atlasObj α (fun t' => x (f t')))) :=
  ⟨{
    toFun := fun pair => (pair.1.2.1, pair.1.1)
    proj_comp := fun _ => rfl
    act_comp := fun _ _ => rfl
    phi_comp := fun pair => by
      obtain ⟨⟨t', g, t⟩, h⟩ := pair
      show α.act g (x (f t')) = α.act g (x t)
      rw [show f t' = t from h]
    inj := fun p₁ p₂ e => by
      obtain ⟨⟨a, g, t⟩, h⟩ := p₁
      obtain ⟨⟨a2, g2, t2⟩, h2⟩ := p₂
      have e1 : g = g2 := congrArg Prod.fst e
      have e2 : a = a2 := congrArg Prod.snd e
      subst e1; subst e2
      have h' : f a = t := h
      have h2' : f a = t2 := h2
      subst h'; subst h2'; rfl
    surj := fun q => ⟨⟨(q.2, (q.1, f q.2)), rfl⟩, rfl⟩ }⟩

theorem tors {G X T : Type} [Group G] (α : GAction G X) (A : QuotStackObj α T) :
    Nonempty (QuotStackIso (pullbackObj A.torsor.proj A) (atlasObj α A.phi)) :=
  ⟨{
    toFun := fun pair => (A.torsor.div pair.1.1 pair.1.2 pair.2, pair.1.1)
    proj_comp := fun _ => rfl
    act_comp := fun g pair => by
      obtain ⟨⟨a, b⟩, h⟩ := pair
      refine Prod.ext ?_ rfl
      show A.torsor.div a (A.torsor.act g b) _ = g * A.torsor.div a b h
      apply div_eq
      rw [A.torsor.act_mul, A.torsor.act_div]
    phi_comp := fun pair => by
      obtain ⟨⟨a, b⟩, h⟩ := pair
      show α.act (A.torsor.div a b h) (A.phi a) = A.phi b
      rw [← A.equivariant, A.torsor.act_div]
    inj := fun p₁ p₂ e => by
      obtain ⟨⟨a, b⟩, h⟩ := p₁
      obtain ⟨⟨c, d⟩, h'⟩ := p₂
      have e2 : a = c := congrArg Prod.snd e
      subst e2
      have e1 : A.torsor.div a b h = A.torsor.div a d h' := congrArg Prod.fst e
      apply Subtype.ext
      refine Prod.ext rfl ?_
      show b = d
      calc b = A.torsor.act (A.torsor.div a b h) a := (A.torsor.act_div a b h).symm
        _ = A.torsor.act (A.torsor.div a d h') a := by rw [e1]
        _ = d := A.torsor.act_div a d h'
    surj := fun q => ⟨⟨(q.2, A.torsor.act q.1 q.2), (A.torsor.proj_act q.1 q.2).symm⟩,
      Prod.ext (A.torsor.div_act q.1 q.2) rfl⟩ }⟩

theorem gg {G T : Type} [Group G] (A : QuotStackObj (leftMulAction G) T) :
    Nonempty (QuotStackIso A (atlasObj (leftMulAction G) (fun _ => (1 : G)))) :=
  ⟨{
    toFun := fun p => (A.phi p, A.torsor.proj p)
    proj_comp := fun _ => rfl
    act_comp := fun g p => Prod.ext (A.equivariant g p) (A.torsor.proj_act g p)
    phi_comp := fun p => by
      show A.phi p * 1 = A.phi p
      exact mul_one _
    inj := fun p₁ p₂ e => by
      have e1 : A.phi p₁ = A.phi p₂ := congrArg Prod.fst e
      have h : A.torsor.proj p₁ = A.torsor.proj p₂ := congrArg Prod.snd e
      have hh := A.equivariant (A.torsor.div p₁ p₂ h) p₁
      rw [A.torsor.act_div] at hh
      change A.phi p₂ = A.torsor.div p₁ p₂ h * A.phi p₁ at hh
      have hk : A.torsor.div p₁ p₂ h = 1 := mul_right_cancel (b := A.phi p₁) (by
        rw [one_mul, ← hh]; exact e1.symm)
      rw [← A.torsor.act_div p₁ p₂ h, hk, A.torsor.act_one]
    surj := fun q => by
      obtain ⟨p, hp⟩ := A.torsor.surj q.2
      refine ⟨A.torsor.act (q.1 * (A.phi p)⁻¹) p, Prod.ext ?_ ?_⟩
      · show A.phi (A.torsor.act _ p) = q.1
        rw [A.equivariant]
        show q.1 * (A.phi p)⁻¹ * A.phi p = q.1
        exact inv_mul_cancel_right _ _
      · show A.torsor.proj (A.torsor.act _ p) = q.2
        rw [A.torsor.proj_act, hp] }⟩

theorem gg_uniq {G T : Type} [Group G] (A : QuotStackObj (leftMulAction G) T)
    (h₁ h₂ : QuotStackIso A (atlasObj (leftMulAction G) (fun _ => (1 : G))))
    (p : A.torsor.P) : h₁.toFun p = h₂.toFun p := by
  have a1 := h₁.phi_comp p
  have a2 := h₂.phi_comp p
  change (h₁.toFun p).1 * 1 = A.phi p at a1
  change (h₂.toFun p).1 * 1 = A.phi p at a2
  rw [mul_one] at a1 a2
  exact Prod.ext (a1.trans a2.symm) ((h₁.proj_comp p).trans (h₂.proj_comp p).symm)

theorem memAtlas {G X T : Type} [Group G] {α : GAction G X} (F : Substack α) (x : T → X) :
    F.mem (atlasObj α x) ↔ ∀ t, pullbackSubscheme F (x t) := by
  constructor
  · intro h t
    have := F.pullback_stable (fun _ : Unit => t) _ h
    obtain ⟨e⟩ := pa α x (fun _ : Unit => t)
    exact F.iso_closed ⟨e⟩ this
  · exact F.pointwise_triv x

theorem memIff {G X T : Type} [Group G] {α : GAction G X} (F : Substack α)
    (A : QuotStackObj α T) : F.mem A ↔ ∀ p, pullbackSubscheme F (A.phi p) := by
  constructor
  · intro h
    have h1 := F.pullback_stable A.torsor.proj A h
    obtain ⟨e⟩ := tors α A
    exact (memAtlas F A.phi).mp (F.iso_closed ⟨e⟩ h1)
  · intro h
    apply F.torsor_descent
    obtain ⟨e⟩ := tors α A
    obtain ⟨e'⟩ := iso_symm e
    exact F.iso_closed ⟨e'⟩ (F.pointwise_triv _ h)

theorem shiftIso {G X : Type} [Group G] (α : GAction G X) (g : G) (x : X) :
    Nonempty (QuotStackIso (atlasObj α (fun (_ : Unit) => x))
      (atlasObj α (fun (_ : Unit) => α.act g x))) :=
  ⟨{
    toFun := fun p => (p.1 * g⁻¹, p.2)
    proj_comp := fun _ => rfl
    act_comp := fun h p => Prod.ext (mul_assoc _ _ _) rfl
    phi_comp := fun p => by
      show α.act (p.1 * g⁻¹) (α.act g x) = α.act p.1 x
      rw [← α.act_mul, inv_mul_cancel_right]
    inj := fun p₁ p₂ e => by
      have e1 : p₁.1 * g⁻¹ = p₂.1 * g⁻¹ := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      exact Prod.ext (mul_right_cancel e1) e2
    surj := fun q => ⟨(q.1 * g, q.2), Prod.ext (mul_inv_cancel_right q.1 g) rfl⟩ }⟩

end OMA.P297713

open OMA.S_mo_297713 OMA.P297713 in
theorem OMA.solution : type_of% @OMA.S_mo_297713.main := by
  refine ⟨⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro G _ T A
    exact ⟨gg A, gg_uniq A⟩
  · intro T A; exact gg A
  · intro T A; exact gg A
  · rintro ⟨f, g, hfg⟩
    have e : ∀ a b : TrivG, a = b := by
      intro a b; cases a; cases b; rfl
    have := hfg Z2.zero
    rw [e (g Z2.zero) (g Z2.one), hfg Z2.one] at this
    cases this
  · intro G X _ α T A
    exact tors α A
  · intro G X _ α F
    refine ⟨?_, fun T A => memIff F A, ?_⟩
    · intro g x
      obtain ⟨e⟩ := shiftIso α g x
      obtain ⟨e'⟩ := iso_symm e
      exact ⟨fun h => F.iso_closed ⟨e⟩ h, fun h => F.iso_closed ⟨e'⟩ h⟩
    · intro hZ T
      refine ⟨fun B => ⟨⟨B.torsor, fun p => (B.phi p).1,
          fun g p => congrArg Subtype.val (B.equivariant g p)⟩,
          (memIff F _).mpr (fun p => (B.phi p).2)⟩,
        fun A => ⟨A.1.torsor, fun p => ⟨A.1.phi p, (memIff F A.1).mp A.2 p⟩,
          fun g p => Subtype.ext (A.1.equivariant g p)⟩,
        fun B => rfl, fun A => rfl⟩
  · intro G X _ α F U A T f
    have key : F.mem (pullbackObj f A) ↔ ∀ t : T, fiberLocus F A (f t) := by
      rw [memIff]
      constructor
      · intro h t
        unfold fiberLocus
        rw [memIff]
        intro pair
        exact h ⟨(t, pair.1.2), pair.2⟩
      · intro h pair
        exact (memIff F _).mp (h pair.1.1) ⟨((), pair.1.2), pair.2⟩
    exact ⟨key, fun h => ⟨fun t => ⟨f t, key.mp h t⟩, fun t => rfl,
      fun f'' hf t => Subtype.ext (hf t)⟩⟩
