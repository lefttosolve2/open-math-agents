import OMAStatements.S_mo_31174
import Mathlib

/-!
# Proof of MO 31174: Uncountably many associative binary operations on ℕ and ℕ+

Embeds `ℕ → Bool` injectively into the associative operations on `ℕ` via
`op g a b := if 2 ≤ a ∧ a = b ∧ g (a - 2) then 1 else 0` (whose values lie in `{0, 1}` so all
iterates vanish), and analogously into associative operations on `ℕ+` using values `{1, 2}` and
`3 ≤ a`. Contradicts countability via Cantor's diagonal argument (`exists_surjective_nat`).
-/

private lemma not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := by
  intro _
  obtain ⟨s, hs⟩ := exists_surjective_nat (ℕ → Bool)
  let d : ℕ → Bool := fun n => !(s n n)
  obtain ⟨n, hn⟩ := hs d
  have h := congrFun hn n
  dsimp [d] at h
  cases hsn : s n n <;> simp [hsn] at h

private def natOp (g : ℕ → Bool) (a b : ℕ) : ℕ :=
  if 2 ≤ a ∧ a = b ∧ g (a - 2) then 1 else 0

private def pnatOp (g : ℕ → Bool) (a b : ℕ+) : ℕ+ :=
  if 3 ≤ (a : ℕ) ∧ a = b ∧ g ((a : ℕ) - 3) then 2 else 1

theorem OMA.solution : type_of% @OMA.S_mo_31174.main := by
  refine ⟨?_, ?_⟩
  · intro hcount
    have : Countable {op : ℕ → ℕ → ℕ | ∀ a b c, op (op a b) c = op a (op b c)} :=
      hcount.to_subtype
    let f : (ℕ → Bool) → {op : ℕ → ℕ → ℕ | ∀ a b c, op (op a b) c = op a (op b c)} :=
      fun g =>
        ⟨natOp g, by
          intro a b c
          have hlt : ∀ x y, natOp g x y < 2 := fun x y => by unfold natOp; split_ifs <;> omega
          have hL : ∀ u v, u < 2 → natOp g u v = 0 := fun u v hu => by
            unfold natOp; rw [if_neg (by omega)]
          have hR : ∀ u v, v < 2 → natOp g u v = 0 := fun u v hv => by
            unfold natOp; rw [if_neg (by omega)]
          exact (hL _ c (hlt a b)).trans (hR a _ (hlt b c)).symm⟩
    have hinj : Function.Injective f := by
      intro g₁ g₂ h
      funext n
      have hval := congrFun (congrFun (congrArg Subtype.val h) (n + 2)) (n + 2)
      dsimp only [f] at hval
      unfold natOp at hval
      simp only [show 2 ≤ n + 2 by omega, true_and, Nat.add_sub_cancel] at hval
      cases h1 : g₁ n <;> cases h2 : g₂ n <;> simp [h1, h2] at hval ⊢
    exact not_countable_nat_to_bool hinj.countable
  · intro hcount
    have : Countable {op : ℕ+ → ℕ+ → ℕ+ | ∀ a b c, op (op a b) c = op a (op b c)} :=
      hcount.to_subtype
    let f : (ℕ → Bool) → {op : ℕ+ → ℕ+ → ℕ+ | ∀ a b c, op (op a b) c = op a (op b c)} :=
      fun g =>
        ⟨pnatOp g, by
          intro a b c
          have hle : ∀ x y : ℕ+, (pnatOp g x y : ℕ) ≤ 2 := fun x y => by
            dsimp only [pnatOp]; split_ifs <;> norm_num
          have hL : ∀ u v : ℕ+, (u : ℕ) ≤ 2 → pnatOp g u v = 1 := fun u v hu => by
            dsimp only [pnatOp]; rw [if_neg (fun h => by have := h.1; omega)]
          have hR : ∀ u v : ℕ+, (v : ℕ) ≤ 2 → pnatOp g u v = 1 := fun u v hv => by
            dsimp only [pnatOp]
            rw [if_neg (fun h => by have := h.1; have := congrArg PNat.val h.2.1; omega)]
          exact (hL _ c (hle a b)).trans (hR a _ (hle b c)).symm⟩
    have hinj : Function.Injective f := by
      intro g₁ g₂ h
      funext n
      let x : ℕ+ := ⟨n + 3, by omega⟩
      have hval := congrArg PNat.val (congrFun (congrFun (congrArg Subtype.val h) x) x)
      have hx : (x : ℕ) = n + 3 := rfl
      dsimp only [f, pnatOp] at hval
      rw [hx] at hval
      simp only [show 3 ≤ n + 3 by omega, true_and, Nat.add_sub_cancel] at hval
      cases h1 : g₁ n <;> cases h2 : g₂ n <;> simp [h1, h2] at hval ⊢
    exact not_countable_nat_to_bool hinj.countable
