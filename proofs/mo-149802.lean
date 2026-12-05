import OMAStatements.S_mo_149802
import Mathlib

namespace MO149802Proof

private lemma dfa_to_congruence (α : Type) (L : Language α) :
    (∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ), M.accepts = L) →
      ∃ r : List α → List α → Prop, Equivalence r ∧
        (∀ x y u v : List α, r u v → r (x ++ u ++ y) (x ++ v ++ y)) ∧
        Finite (Quot r) ∧ (∀ u v : List α, r u v → (u ∈ L ↔ v ∈ L)) := by
  rintro ⟨σ, hfin, M, hacc⟩
  let r : List α → List α → Prop := fun u v => ∀ s : σ, M.evalFrom s u = M.evalFrom s v
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ _ => rfl, fun h s => (h s).symm, fun h1 h2 s => (h1 s).trans (h2 s)⟩
  · intro x y u v huv s
    rw [List.append_assoc, M.evalFrom_of_append, M.evalFrom_of_append,
        M.evalFrom_of_append, M.evalFrom_of_append, huv]
  · let f : Quot r → (σ → σ) :=
      Quot.lift (fun u s => M.evalFrom s u) (fun u v huv => funext huv)
    have hfin_fn : Finite (σ → σ) := @Pi.finite σ (fun _ => σ) (Finite.of_fintype σ) (fun _ => Finite.of_fintype σ)
    have hinj : Function.Injective f := by
      intro q1 q2 hq
      induction q1 using Quot.ind with
      | _ u =>
        induction q2 using Quot.ind with
        | _ v =>
          exact Quot.sound (fun s => congrFun hq s)
    exact @Finite.of_injective (Quot r) (σ → σ) hfin_fn f hinj
  · intro u v huv
    rw [← hacc]
    change M.evalFrom M.start u ∈ M.accept ↔ M.evalFrom M.start v ∈ M.accept
    rw [huv M.start]

private lemma congruence_to_dfa (α : Type) (L : Language α) :
    (∃ r : List α → List α → Prop, Equivalence r ∧
        (∀ x y u v : List α, r u v → r (x ++ u ++ y) (x ++ v ++ y)) ∧
        Finite (Quot r) ∧ (∀ u v : List α, r u v → (u ∈ L ↔ v ∈ L))) →
      ∃ (σ : Type) (_ : Fintype σ) (M : DFA α σ), M.accepts = L := by
  rintro ⟨r, _, hcong, hfin, hsat⟩
  let stepFn : Quot r → α → Quot r := fun q a =>
    Quot.lift (fun u => Quot.mk r (u ++ [a]))
      (fun u v huv => Quot.sound (by simpa using hcong [] [a] u v huv)) q
  let accSet : Set (Quot r) :=
    {q | Quot.lift (fun u => u ∈ L) (fun u v huv => propext (hsat u v huv)) q}
  let M : DFA α (Quot r) :=
    { step := stepFn
      start := Quot.mk r []
      accept := accSet }
  have heval : ∀ (w u : List α), M.evalFrom (Quot.mk r u) w = Quot.mk r (u ++ w) := by
    intro w
    induction w with
    | nil =>
      intro u
      simp [DFA.evalFrom]
    | cons a ws ih =>
      intro u
      change M.evalFrom (M.step (Quot.mk r u) a) ws = Quot.mk r (u ++ a :: ws)
      have hstep : M.step (Quot.mk r u) a = Quot.mk r (u ++ [a]) := rfl
      rw [hstep, ih (u ++ [a]), List.append_assoc]
      rfl
  refine ⟨Quot r, @Fintype.ofFinite (Quot r) hfin, M, ?_⟩
  ext w
  change M.evalFrom M.start w ∈ M.accept ↔ w ∈ L
  have hm : M.evalFrom M.start w = Quot.mk r w := by
    simpa using heval w []
  rw [hm]
  rfl

end MO149802Proof

theorem OMA.solution : type_of% @OMA.S_mo_149802.main := by
  intro α L
  exact ⟨MO149802Proof.dfa_to_congruence α L, MO149802Proof.congruence_to_dfa α L⟩
