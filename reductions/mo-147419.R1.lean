import OMAStatements.S_mo_147419

open MeasureTheory OMA.S_mo_147419

namespace OMA.R_mo_147419_R1

def H1 : Prop :=
  ∀ (d k : Nat) (T : Matrix (Fin d) (Fin d) Complex) (x : Samples d) (i j : Fin d),
    ((scaled d T x) ^ k) i j =
      (Finset.univ.filter (fun a : Fin (k + 1) → Fin d =>
        a 0 = i ∧ a (Fin.last k) = j)).sum (fun a =>
        Finset.univ.prod (fun t : Fin k =>
          star (z d x (a t.castSucc)) * T (a t.castSucc) (a t.succ) * z d x (a t.succ)))

def H2 : Prop :=
  ∀ (d k : Nat) (T : Matrix (Fin d) (Fin d) Complex) (v : NNReal) (i j : Fin d),
    integral (sampleMeasure d v) (fun x =>
      (Finset.univ.filter (fun a : Fin (k + 1) → Fin d =>
        a 0 = i ∧ a (Fin.last k) = j)).sum (fun a =>
        Finset.univ.prod (fun t : Fin k =>
          star (z d x (a t.castSucc)) * T (a t.castSucc) (a t.succ) * z d x (a t.succ)))) =
      if i = j then closedWalkMoment d k T v i else 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_147419.main := by
  intro h1 h2 d k T v i j
  refine Eq.trans (congrArg (integral (sampleMeasure d v)) ?_) (h2 d k T v i j)
  funext x
  exact h1 d k T x i j

end OMA.R_mo_147419_R1
