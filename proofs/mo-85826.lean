import OMAStatements.S_mo_85826
import Mathlib

/-!
# Proof of MathOverflow 85826 (Realizing any bounded degree distribution via regular bipartite graphs)

For each `k : Fin (n + 1)` (so `0 ≤ k.val ≤ n`), we construct the deterministic `k`-regular
bipartite graph `regBip n k` on `Sum (ZMod n) (ZMod n)` in which `Sum.inl i` is adjacent to
`Sum.inr (i + t)` for `0 ≤ t < k.val`. Every vertex has degree exactly `k.val`. Pushing
forward `p : PMF (Fin (n + 1))` along `regBip n` gives `P` whose degree distribution at every
vertex equals `p.map Fin.val`.
-/

namespace OMA.P_mo_85826

open OMA.S_mo_85826

private def regBip (n : ℕ) [NeZero n] (k : Fin (n + 1)) :
    SimpleGraph (Sum (ZMod n) (ZMod n)) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => ∃ t : ℕ, t < k.val ∧ j = i + (t : ZMod n)
    | Sum.inr j, Sum.inl i => ∃ t : ℕ, t < k.val ∧ j = i + (t : ZMod n)
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

private lemma regBip_inl_inr {n : ℕ} [NeZero n] (k : Fin (n + 1)) (i j : ZMod n) :
    (regBip n k).Adj (Sum.inl i) (Sum.inr j) ↔ ∃ t : ℕ, t < k.val ∧ j = i + (t : ZMod n) :=
  Iff.rfl

private lemma regBip_inr_inl {n : ℕ} [NeZero n] (k : Fin (n + 1)) (j i : ZMod n) :
    (regBip n k).Adj (Sum.inr j) (Sum.inl i) ↔ ∃ t : ℕ, t < k.val ∧ j = i + (t : ZMod n) :=
  Iff.rfl

private lemma regBip_inl_inl {n : ℕ} [NeZero n] (k : Fin (n + 1)) (i j : ZMod n) :
    ¬ (regBip n k).Adj (Sum.inl i) (Sum.inl j) := fun h => h

private lemma regBip_inr_inr {n : ℕ} [NeZero n] (k : Fin (n + 1)) (i j : ZMod n) :
    ¬ (regBip n k).Adj (Sum.inr i) (Sum.inr j) := fun h => h

private lemma regBip_degree {n : ℕ} [NeZero n] (k : Fin (n + 1))
    (v : Sum (ZMod n) (ZMod n)) :
    degreeOf (regBip n k) v = k.val := by
  have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  have hcast_inj : ∀ {a b : ℕ}, a < k.val → b < k.val →
      (a : ZMod n) = (b : ZMod n) → a = b := by
    intro a b ha hb h
    have ha_lt : a < n := lt_of_lt_of_le ha hk
    have hb_lt : b < n := lt_of_lt_of_le hb hk
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hv
  cases v with
  | inl i =>
    let f : Fin k.val → (regBip n k).neighborSet (Sum.inl i) :=
      fun t => ⟨Sum.inr (i + (t.val : ZMod n)), (regBip_inl_inr k i _).mpr ⟨t.val, t.isLt, rfl⟩⟩
    have hf : Function.Bijective f := by
      constructor
      · intro a b hab
        have h1 : Sum.inr (i + (a.val : ZMod n)) = (Sum.inr (i + (b.val : ZMod n)) :
            Sum (ZMod n) (ZMod n)) := congrArg Subtype.val hab
        have h2 : i + (a.val : ZMod n) = i + (b.val : ZMod n) := Sum.inr.inj h1
        exact Fin.ext (hcast_inj a.isLt b.isLt (add_left_cancel h2))
      · rintro ⟨w, hw⟩
        cases w with
        | inl i' => exact False.elim (regBip_inl_inl k i i' hw)
        | inr j =>
          rcases (regBip_inl_inr k i j).mp hw with ⟨t, ht, rfl⟩
          exact ⟨⟨t, ht⟩, rfl⟩
    have hcard : Nat.card (Fin k.val) = Nat.card ((regBip n k).neighborSet (Sum.inl i)) :=
      Nat.card_congr (Equiv.ofBijective f hf)
    simpa [degreeOf, Nat.card_fin] using hcard.symm
  | inr j =>
    let f : Fin k.val → (regBip n k).neighborSet (Sum.inr j) :=
      fun t => ⟨Sum.inl (j - (t.val : ZMod n)),
        (regBip_inr_inl k j _).mpr ⟨t.val, t.isLt, (sub_add_cancel _ _).symm⟩⟩
    have hf : Function.Bijective f := by
      constructor
      · intro a b hab
        have h1 : Sum.inl (j - (a.val : ZMod n)) = (Sum.inl (j - (b.val : ZMod n)) :
            Sum (ZMod n) (ZMod n)) := congrArg Subtype.val hab
        have h2 : j - (a.val : ZMod n) = j - (b.val : ZMod n) := Sum.inl.inj h1
        have h3 : (a.val : ZMod n) = (b.val : ZMod n) := by
          have := congrArg (fun z => j - z) h2
          simpa using this
        exact Fin.ext (hcast_inj a.isLt b.isLt h3)
      · rintro ⟨w, hw⟩
        cases w with
        | inr j' => exact False.elim (regBip_inr_inr k j j' hw)
        | inl i =>
          rcases (regBip_inr_inl k j i).mp hw with ⟨t, ht, hj⟩
          refine ⟨⟨t, ht⟩, Subtype.ext ?_⟩
          exact congrArg Sum.inl (eq_sub_of_add_eq hj.symm).symm
    have hcard : Nat.card (Fin k.val) = Nat.card ((regBip n k).neighborSet (Sum.inr j)) :=
      Nat.card_congr (Equiv.ofBijective f hf)
    simpa [degreeOf, Nat.card_fin] using hcard.symm

theorem proof_main : ∀ (n : ℕ) [NeZero n] (p : PMF (Fin (n + 1))),
    ∃ P : PMF (SimpleGraph (Sum (ZMod n) (ZMod n))),
      ∀ v, P.map (degreeOf · v) = p.map Fin.val := by
  intro n _ p
  refine ⟨p.map (regBip n), fun v => ?_⟩
  rw [PMF.map_comp]
  congr 1
  funext k
  exact regBip_degree k v

end OMA.P_mo_85826

theorem OMA.solution : type_of% @OMA.S_mo_85826.main := @OMA.P_mo_85826.proof_main
