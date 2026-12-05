import OMAStatements.S_mo_436350
import Mathlib

/-!
# Proof of MO 436350

For pairwise coprime positive moduli `p : Fin k → ℕ` with product `N = (List.ofFn p).prod` and any
`0 < z < N`, each table entry `lookup p hp hc i (z % p i)` is bounded by `N` and satisfies
`lookup ... ≡ z [MOD p i]` while being `≡ 0 [MOD p j]` for `j ≠ i`. Summing modulo `N` via `combine`
therefore yields `combine N ... % N = z % N`, hence `combine N ... = z`, and `z < (N + 1) / 2 ↔ 2 * z < N`
for every natural number `N`.
-/

namespace OMA.P_mo_436350

open OMA.S_mo_436350

private lemma combine_lt (N : ℕ) (hN : 0 < N) :
    ∀ xs : List ℕ, (∀ a ∈ xs, a < N) → combine N xs < N
  | [], _ => hN
  | a :: tail, h => by
    have ha : a < N := h a (by simp)
    have htail : combine N tail < N := combine_lt N hN tail fun b hb => h b (by simp [hb])
    dsimp [combine]
    split_ifs <;> omega

private lemma combine_mod (N : ℕ) :
    ∀ xs : List ℕ, combine N xs % N = xs.sum % N
  | [] => rfl
  | a :: tail => by
    dsimp [combine]
    have htail := combine_mod N tail
    split_ifs with h
    · rw [← Nat.mod_eq_sub_mod h, Nat.add_mod, htail, ← Nat.add_mod]
    · rw [Nat.add_mod, htail, ← Nat.add_mod]

private lemma coprime_list_map_prod {p : Fin k → ℕ} (i : Fin k) :
    ∀ l : List (Fin k), (∀ j ∈ l, (p i).Coprime (p j)) → (p i).Coprime (l.map p).prod
  | [], _ => Nat.coprime_one_right (p i)
  | j :: t, h => by
    simp only [List.map_cons, List.prod_cons]
    exact (h j (by simp)).mul_right (coprime_list_map_prod i t fun x hx => h x (by simp [hx]))

private lemma modEq_list_map_prod {p : Fin k → ℕ} (a b : ℕ) :
    ∀ l : List (Fin k),
      l.Pairwise (fun i j => (p i).Coprime (p j)) →
      (∀ i ∈ l, a ≡ b [MOD p i]) →
      a ≡ b [MOD (l.map p).prod]
  | [], _, _ => Nat.modEq_one
  | i :: t, hpair, hmod => by
    rw [List.pairwise_cons] at hpair
    simp only [List.map_cons, List.prod_cons]
    have hcop : (p i).Coprime (t.map p).prod := coprime_list_map_prod i t hpair.1
    have hi : a ≡ b [MOD p i] := hmod i (by simp)
    have ht : a ≡ b [MOD (t.map p).prod] :=
      modEq_list_map_prod a b t hpair.2 fun j hj => hmod j (by simp [hj])
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hi, ht⟩

private lemma solution_aux : type_of% @OMA.S_mo_436350.main := by
  intro k p hp hc _ N z hz0 hzN
  have hN : 0 < N := lt_trans hz0 hzN
  have hN_eq : N = ((List.finRange k).map p).prod := by
    dsimp [N]
    rw [List.ofFn_eq_map]
  set xs : List ℕ := List.ofFn (fun i => lookup p hp hc i (z % p i))
  have hlookup_lt : ∀ i : Fin k, lookup p hp hc i (z % p i) < N := by
    intro i
    rw [hN_eq]
    exact Nat.chineseRemainderOfList_lt_prod _ p (List.finRange k) hc (fun j _ => hp j)
  have hxs_lt : ∀ a ∈ xs, a < N := by
    intro a ha
    rw [List.mem_ofFn] at ha
    rcases ha with ⟨i, rfl⟩
    exact hlookup_lt i
  have hcomb_lt : combine N xs < N := combine_lt N hN xs hxs_lt
  have hcomb_mod : combine N xs % N = xs.sum % N := combine_mod N xs
  have hmod_each : ∀ j : Fin k, xs.sum ≡ z [MOD p j] := by
    intro j
    rw [← ZMod.natCast_eq_natCast_iff]
    have hxs_sum : xs.sum = ∑ i : Fin k, lookup p hp hc i (z % p i) := by
      dsimp [xs]
      exact List.sum_ofFn
    rw [hxs_sum, Nat.cast_sum]
    have hterm : ∀ i : Fin k,
        ((lookup p hp hc i (z % p i) : ℕ) : ZMod (p j)) =
          if i = j then (z : ZMod (p j)) else 0 := by
      intro i
      have hcr : lookup p hp hc i (z % p i) ≡ (if j = i then z % p i else 0) [MOD p j] :=
        (Nat.chineseRemainderOfList (fun j => if j = i then z % p i else 0) p (List.finRange k) hc).prop
          j (List.mem_finRange j)
      rw [← ZMod.natCast_eq_natCast_iff] at hcr
      rw [hcr]
      by_cases hij : i = j
      · subst hij
        simp [ZMod.natCast_mod]
      · simp [hij, Ne.symm hij]
    simp_rw [hterm]
    simp
  have hsum_modEq : xs.sum ≡ z [MOD N] := by
    rw [hN_eq]
    exact modEq_list_map_prod xs.sum z (List.finRange k) hc fun j _ => hmod_each j
  have hcomb_eq_z : combine N xs = z := by
    calc combine N xs
        = combine N xs % N := (Nat.mod_eq_of_lt hcomb_lt).symm
      _ = xs.sum % N := hcomb_mod
      _ = z % N := hsum_modEq
      _ = z := Nat.mod_eq_of_lt hzN
  rw [hcomb_eq_z]
  omega

end OMA.P_mo_436350

theorem OMA.solution : type_of% @OMA.S_mo_436350.main := OMA.P_mo_436350.solution_aux
