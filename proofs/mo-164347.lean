-- Upstream: statements/mo-164347.lean (declaration OMA.S_mo_164347.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_164347
import Mathlib.Tactic

namespace OMA.S_mo_164347

theorem cutElim (S : GentzenSys) (hwf : WellFounded S.ordLt) (hr : HasReduction S) :
    ∀ π : S.Proof, ∃ π' : S.Proof, S.endForm π' = S.endForm π ∧ S.IsCutFree π' := by
  have key : ∀ o : S.Ord, ∀ π : S.Proof, S.ord π = o →
      ∃ π' : S.Proof, S.endForm π' = S.endForm π ∧ S.IsCutFree π' := by
    intro o
    refine hwf.induction (C := fun o => ∀ π : S.Proof, S.ord π = o →
      ∃ π' : S.Proof, S.endForm π' = S.endForm π ∧ S.IsCutFree π') o ?_
    intro o ih π hπ
    rcases hr π with hc | ⟨he, hlt⟩
    · exact ⟨π, rfl, hc⟩
    · have hlt' : S.ordLt (S.ord (S.reduce π)) o := by rw [← hπ]; exact hlt
      obtain ⟨π', h1, h2⟩ := ih _ hlt' (S.reduce π) rfl
      exact ⟨π', h1.trans he, h2⟩
  intro π
  exact key _ π rfl

theorem part1 :
    (∀ S : GentzenSys, WellFounded S.ordLt → HasReduction S →
        ∀ π : S.Proof, ∃ π' : S.Proof, S.endForm π' = S.endForm π ∧ S.IsCutFree π') ∧
      (∀ S : GentzenSys, WellFounded S.ordLt → HasReduction S →
        (∀ π : S.Proof, S.IsCutFree π → S.endForm π ≠ S.bot) → IsConsistent S) ∧
      (∀ (S : GentzenSys) (C : S.Form → Prop), WellFounded S.ordLt → HasReduction S →
        (∀ π : S.Proof, S.IsCutFree π → C (S.endForm π) → S.TrueF (S.endForm π)) →
        ClassSound S C) ∧
      (∀ S : GentzenSys, WellFounded S.ordLt → HasReduction S →
        (∀ (π : S.Proof) (ψ : S.Form1), S.IsCutFree π → S.endForm π = S.exF ψ →
          ∃ n : Nat, S.TrueF (S.subst ψ n)) →
        (∀ (π : S.Proof) (ψ : S.Form1) (n : Nat), S.IsCutFree π →
          S.endForm π = S.negSubst ψ n → ¬ S.TrueF (S.subst ψ n)) →
        IsOmegaConsistent S) := by
  refine ⟨cutElim, ?_, ?_, ?_⟩
  · intro S hwf hr hcf ⟨π, hπ⟩
    obtain ⟨π', h1, h2⟩ := cutElim S hwf hr π
    exact hcf π' h2 (h1.trans hπ)
  · intro S C hwf hr hs φ hC ⟨π, hπ⟩
    obtain ⟨π', h1, h2⟩ := cutElim S hwf hr π
    have e : S.endForm π' = φ := h1.trans hπ
    rw [← e] at hC ⊢
    exact hs π' h2 hC
  · intro S hwf hr hex hneg ψ ⟨π, hπ⟩ hall
    obtain ⟨π', h1, h2⟩ := cutElim S hwf hr π
    obtain ⟨n, hn⟩ := hex π' ψ h2 (h1.trans hπ)
    obtain ⟨ρ, hρ⟩ := hall n
    obtain ⟨ρ', h3, h4⟩ := cutElim S hwf hr ρ
    exact hneg ρ' ψ n h4 (h3.trans hρ) hn

theorem toy_true : ∀ p : ToyProof, toyTrue p.endF := by
  intro p
  induction p with
  | cfEq a => exact rfl
  | cfNegSuccZero n => exact Nat.succ_ne_zero n
  | cfExConst a => exact ⟨a, rfl⟩
  | cfAllEqSelf => exact fun n => rfl
  | cfAllExSucc => exact fun n => ⟨n + 1, rfl⟩
  | cutStep sub ih => exact ih

theorem gprov {φ : ToyArith} (h : gentzenSys.Prov φ) : toyTrue φ := by
  obtain ⟨π, hπ⟩ := h
  have e : π.endF = φ := hπ
  rw [← e]
  exact toy_true π

theorem part2 : WellFounded gentzenSys.ordLt ∧ HasReduction gentzenSys ∧
      IsConsistent gentzenSys ∧
      ClassSound gentzenSys IsSigma1 ∧
      ClassSound gentzenSys IsPi1 ∧
      ClassSound gentzenSys IsPi2 ∧
      IsOmegaConsistent gentzenSys ∧
      ∃ π : ToyProof, ¬ gentzenSys.IsCutFree π ∧ gentzenSys.endForm π = ToyArith.allExSucc := by
  refine ⟨(wellFounded_lt : WellFounded (fun a b : ℕ => a < b)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π
    cases π with
    | cutStep sub => exact Or.inr ⟨rfl, Nat.lt_succ_self _⟩
    | _ => exact Or.inl trivial
  · intro h
    exact (gprov h : False)
  · intro φ _ h; exact gprov h
  · intro φ _ h; exact gprov h
  · intro φ _ h; exact gprov h
  · intro ψ hex hall
    cases ψ with
    | eqConst a =>
      have := gprov (hall a)
      exact this rfl
    | succEqZero =>
      obtain ⟨n, hn⟩ := (gprov hex : ∃ n : Nat, n + 1 = 0)
      omega
  · exact ⟨ToyProof.cutStep ToyProof.cfAllExSucc, id, rfl⟩

theorem bad_ne (p : BadProof) : p.endF ≠ ToyArith.bot := by
  cases p with
  | ofGood q =>
    intro h
    have t := toy_true q
    have h' : q.endF = ToyArith.bot := h
    rw [h'] at t
    exact t
  | axExSuccZero =>
    intro h
    cases h

theorem part3 : IsConsistent conNotOmegaConSys ∧
      ¬ ClassSound conNotOmegaConSys IsSigma1 ∧
      ¬ IsOmegaConsistent conNotOmegaConSys := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨π, h⟩
    exact bad_ne π h
  · intro h
    have := h (ToyArith.exF ToyForm1.succEqZero) trivial ⟨BadProof.axExSuccZero, rfl⟩
    obtain ⟨n, hn⟩ := (this : ∃ n : Nat, n + 1 = 0)
    omega
  · intro h
    exact h ToyForm1.succEqZero ⟨BadProof.axExSuccZero, rfl⟩
      (fun n => ⟨BadProof.ofGood (ToyProof.cfNegSuccZero n), rfl⟩)

end OMA.S_mo_164347

open OMA.S_mo_164347 in
theorem OMA.solution : type_of% @OMA.S_mo_164347.main := ⟨part1, part2, part3⟩
