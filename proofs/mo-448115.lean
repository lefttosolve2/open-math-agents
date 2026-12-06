import OMAStatements.S_mo_448115
import Mathlib

/-!
# Proof of `OMA.S_mo_448115.main`

We exhibit an explicit equivalence `PerfectMatchings (doubleSubdivision G) ≃ PerfectMatchings G`:
a perfect matching `m` of `G` corresponds to pairing each `u : V` with the dart `(u, m u)` and
pairing every unmatched dart `(u, v)` (`m u ≠ v`) with its reversed dart `(v, u)`.
-/

namespace OMA.P_mo_448115

open OMA.S_mo_448115

private def dartOf {V : Type} {G : SimpleGraph V}
    (m' : PerfectMatchings (doubleSubdivision G)) (u : V) : G.Dart :=
  match hm : m'.1 (Sum.inl u) with
  | Sum.inl _ => False.elim (by
      have hadj : SubAdj G (Sum.inl u) (m'.1 (Sum.inl u)) := (m'.2 (Sum.inl u)).1
      rw [hm] at hadj
      exact hadj)
  | Sum.inr d => d

private lemma m'_inl_eq {V : Type} {G : SimpleGraph V}
    (m' : PerfectMatchings (doubleSubdivision G)) (u : V) :
    m'.1 (Sum.inl u) = Sum.inr (dartOf m' u) := by
  unfold dartOf
  split <;> rename_i heq
  · exfalso
    have hadj : SubAdj G (Sum.inl u) (m'.1 (Sum.inl u)) := (m'.2 (Sum.inl u)).1
    rw [heq] at hadj
    exact hadj
  · exact heq

private lemma dartOf_fst {V : Type} {G : SimpleGraph V}
    (m' : PerfectMatchings (doubleSubdivision G)) (u : V) :
    (dartOf m' u).fst = u := by
  have hadj : SubAdj G (Sum.inl u) (m'.1 (Sum.inl u)) := (m'.2 (Sum.inl u)).1
  rw [m'_inl_eq] at hadj
  exact hadj

private lemma m'_inr_dartOf {V : Type} {G : SimpleGraph V}
    (m' : PerfectMatchings (doubleSubdivision G)) (u : V) :
    m'.1 (Sum.inr (dartOf m' u)) = Sum.inl u := by
  have h := (m'.2 (Sum.inl u)).2
  rw [m'_inl_eq] at h
  exact h

private lemma dartOf_snd {V : Type} {G : SimpleGraph V}
    (m' : PerfectMatchings (doubleSubdivision G)) (u : V) :
    dartOf m' (dartOf m' u).snd = (dartOf m' u).symm := by
  set d := dartOf m' u
  have hadj : SubAdj G (Sum.inr d.symm) (m'.1 (Sum.inr d.symm)) := (m'.2 (Sum.inr d.symm)).1
  cases hm : m'.1 (Sum.inr d.symm) with
  | inl v =>
    rw [hm] at hadj
    change d.symm.fst = v at hadj
    have hvs : v = d.snd := hadj.symm
    have hinv := (m'.2 (Sum.inr d.symm)).2
    rw [hm, hvs, m'_inl_eq] at hinv
    exact Sum.inr.inj hinv
  | inr e =>
    rw [hm] at hadj
    change e = d.symm.symm at hadj
    rw [SimpleGraph.Dart.symm_symm] at hadj
    have hinv := (m'.2 (Sum.inr d.symm)).2
    rw [hm, hadj, m'_inr_dartOf] at hinv
    exact absurd hinv (by simp)

private def toPM {V : Type} {G : SimpleGraph V}
    (m' : PerfectMatchings (doubleSubdivision G)) : PerfectMatchings G :=
  ⟨fun u => (dartOf m' u).snd, fun u => by
    refine ⟨?_, ?_⟩
    · have hadj : G.Adj (dartOf m' u).fst (dartOf m' u).snd := by
        rcases dartOf m' u with ⟨⟨a, b⟩, hab⟩
        exact hab
      rwa [dartOf_fst] at hadj
    · dsimp only
      rw [dartOf_snd]
      exact dartOf_fst m' u⟩

open Classical in
private noncomputable def fromPM {V : Type} {G : SimpleGraph V}
    (m : PerfectMatchings G) : PerfectMatchings (doubleSubdivision G) :=
  ⟨fun w => match w with
    | Sum.inl u => Sum.inr ⟨(u, m.1 u), (m.2 u).1⟩
    | Sum.inr d => if m.1 d.fst = d.snd then Sum.inl d.fst else Sum.inr d.symm, fun w => by
  cases w with
  | inl u =>
    refine ⟨rfl, ?_⟩
    simp
  | inr d =>
    by_cases h : m.1 d.fst = d.snd
    · refine ⟨?_, ?_⟩
      · change SubAdj G (Sum.inr d) (if m.1 d.fst = d.snd then Sum.inl d.fst else Sum.inr d.symm)
        rw [if_pos h]
        rfl
      · simp only [if_pos h]
        congr 1
        ext
        · rfl
        · exact h
    · have hsymm : m.1 d.symm.fst ≠ d.symm.snd := by
        intro heq
        change m.1 d.snd = d.fst at heq
        have heq2 := congrArg m.1 heq
        rw [(m.2 d.snd).2] at heq2
        exact h heq2.symm
      refine ⟨?_, ?_⟩
      · change SubAdj G (Sum.inr d) (if m.1 d.fst = d.snd then Sum.inl d.fst else Sum.inr d.symm)
        rw [if_neg h]
        rfl
      · simp only [if_neg h, if_neg hsymm, SimpleGraph.Dart.symm_symm]⟩

private noncomputable def pmEquiv {V : Type} (G : SimpleGraph V) :
    PerfectMatchings (doubleSubdivision G) ≃ PerfectMatchings G where
  toFun := toPM
  invFun := fromPM
  left_inv m' := by
    classical
    apply Subtype.ext
    funext w
    cases w with
    | inl u =>
      change Sum.inr ⟨(u, (dartOf m' u).snd), _⟩ = m'.1 (Sum.inl u)
      rw [m'_inl_eq]
      congr 1
      ext
      · exact (dartOf_fst m' u).symm
      · rfl
    | inr d =>
      change (if (dartOf m' d.fst).snd = d.snd then Sum.inl d.fst else Sum.inr d.symm) =
        m'.1 (Sum.inr d)
      by_cases h : (dartOf m' d.fst).snd = d.snd
      · rw [if_pos h]
        have hd : dartOf m' d.fst = d := by
          ext
          · exact dartOf_fst m' d.fst
          · exact h
        rw [← hd, m'_inr_dartOf, dartOf_fst]
      · rw [if_neg h]
        have hadj : SubAdj G (Sum.inr d) (m'.1 (Sum.inr d)) := (m'.2 (Sum.inr d)).1
        cases hm : m'.1 (Sum.inr d) with
        | inl v =>
          rw [hm] at hadj
          change d.fst = v at hadj
          have hinv := (m'.2 (Sum.inr d)).2
          rw [hm, ← hadj, m'_inl_eq] at hinv
          have hd : dartOf m' d.fst = d := Sum.inr.inj hinv
          exact False.elim (h (congrArg (fun x : G.Dart => x.snd) hd))
        | inr e =>
          rw [hm] at hadj
          change e = d.symm at hadj
          exact congrArg Sum.inr hadj.symm
  right_inv m := by
    apply Subtype.ext
    funext u
    change (dartOf (fromPM m) u).snd = m.1 u
    have heq : (fromPM m).1 (Sum.inl u) = Sum.inr ⟨(u, m.1 u), (m.2 u).1⟩ := rfl
    rw [m'_inl_eq] at heq
    exact congrArg (fun x : G.Dart => x.snd) (Sum.inr.inj heq)

end OMA.P_mo_448115

/-- Complete proof of `OMA.S_mo_448115.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_448115.main := by
  intro V _ G
  exact Nat.card_congr (OMA.P_mo_448115.pmEquiv G)
