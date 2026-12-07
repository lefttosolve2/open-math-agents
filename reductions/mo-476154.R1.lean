import OMAStatements.S_mo_476154

-- Reduction mo-476154.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_476154_R1

open OMA.S_mo_476154

def H1 : Prop := (∀ {R : Type} [Ring R] (U V : R),
      relations U V ↔ ∃ P Q : R,
        P*P=P ∧ Q*Q=Q ∧ Commute P Q ∧
        U^2=P ∧ V^2=Q ∧ P*U=U ∧ U*P=U ∧ Q*V=V ∧ V*Q=V)

def H2 : Prop := (∀ {R : Type} [Ring R] (P Q : R), P*P=P → Q*Q=Q → Commute P Q →
      (∀ i : BlockIndex, blocks P Q i * blocks P Q i = blocks P Q i) ∧
      (∀ i j : BlockIndex, i ≠ j → blocks P Q i * blocks P Q j = 0) ∧
      (∑ i : BlockIndex, blocks P Q i) = 1 ∧
      blocks P Q (true,false)+blocks P Q (true,true)=P ∧
      blocks P Q (false,true)+blocks P Q (true,true)=Q)

def H3 : Prop := (∀ {R : Type} [Ring R] (U V : R), relations U V →
      let e := blocks (U^2) (V^2) (false,false)
      e*U=0 ∧ U*e=0 ∧ e*V=0 ∧ V*e=0)

def H4 : Prop := (∀ {k E : Type} [Field k] [AddCommGroup E] [Module k E]
        (P Q : Module.End k E), P*P=P → Q*Q=Q → Commute P Q →
      ∃ e : E ≃ₗ[k] ((i : BlockIndex) → blockSpace P Q i),
        (∀ x i, (e x i : E) = blocks P Q i x) ∧
        (∀ y, e.symm y = ∑ i, (y i : E))) ∧ (∀ {k E : Type} [Field k] [AddCommGroup E] [Module k E] (P : Module.End k E), P*P=P →
      (∀ T : Module.End k (LinearMap.range P), T*T=1 →
        (extendInvolution P T)^2 = P ∧
        P*extendInvolution P T = extendInvolution P T ∧
        (extendInvolution P T)*P = extendInvolution P T) ∧
      ∀ U : Module.End k E, U^2=P → P*U=U → U*P=U →
        ∃! T : Module.End k (LinearMap.range P), T*T=1 ∧ extendInvolution P T=U) ∧ (∀ {k E F : Type} [Field k] [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
        (U V : Module.End k E) (U' V' : Module.End k F) (s : E →ₗ[k] F),
      relations U V → relations U' V' →
      (((∀ x, s (U x) = U' (s x)) ∧ (∀ x, s (V x) = V' (s x))) ↔
      ((∀ x, s ((U^2) x) = (U'^2) (s x)) ∧ (∀ x, s ((V^2) x) = (V'^2) (s x)) ∧
        (∀ x ∈ LinearMap.range (U^2), s (U x) = U' (s x)) ∧
        (∀ x ∈ LinearMap.range (V^2), s (V x) = V' (s x))))) ∧ (∀ (k R : Type) [Field k] [Ring R] [Algebra k R],
      relations (generator k false) (generator k true) ∧
      ∀ U V : R, relations U V ↔
        ∃! f : Presented k →ₐ[k] R, f (generator k false) = U ∧ f (generator k true) = V)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_476154.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_476154_R1
