import OMAStatements.S_oeis_a332998
import Mathlib

/-!
OEIS A332998. Reading the binary digits of `x ≥ 1` after the leading one, a digit `0` turns the
state `(other, threes, hits)` into `(other + 1, threes, hits)` and a digit `1` turns it into
`(threes, other, hits + other % 2)`, while `y = x + 1` becomes `2 y - 1`, respectively `2 y`.
The numbers `7 * 2 ^ k - 1` have state `(1, 1, k + 1)`, which gives the value. For the minimality
we keep, for each of the four parities of `(other, threes)`, a lower bound for `y` in terms of
`hits`; the bounds are preserved by both kinds of digit, and for `hits = n ≥ 2` each of them
gives `y ≥ 7 * 2 ^ (n - 1)`.
-/

namespace OMA.A332998

open OMA.S_oeis_a332998

/-- Lower bounds for `y = x + 1` in terms of the parities `a`, `b` of `other`, `threes` and of
`h = hits`. -/
def Inv (a b h y : ℕ) : Prop :=
  (a = 1 ∧ b = 0 → (h = 0 → 2 ≤ y) ∧ (1 ≤ h → 7 * 2 ^ (h - 1) + 1 ≤ y)) ∧
  (a = 1 ∧ b = 1 → 1 ≤ h ∧ 7 * 2 ^ (h - 1) ≤ y) ∧
  (a = 0 ∧ b = 0 → (h = 0 → 3 ≤ y) ∧ (1 ≤ h → 7 * 2 ^ h + 1 ≤ y)) ∧
  (a = 0 ∧ b = 1 → 1 ≤ h ∧ (h = 1 → 4 ≤ y) ∧ (2 ≤ h → 7 * 2 ^ (h - 1) + 2 ≤ y))

lemma step0 (a b h y : ℕ) (ha : a < 2) (hb : b < 2) (hy : 1 ≤ y) (hI : Inv a b h y) :
    Inv (1 - a) b h (2 * y - 1) := by
  interval_cases a <;> interval_cases b <;> rcases h with _ | _ | g
  all_goals simp [Inv, pow_succ] at hI ⊢
  all_goals first
    | omega
    | (have hp : 1 ≤ 2 ^ g := Nat.one_le_two_pow
       omega)

lemma step1 (a b h y : ℕ) (ha : a < 2) (hb : b < 2) (hI : Inv a b h y) :
    Inv b a (h + a) (2 * y) := by
  interval_cases a <;> interval_cases b <;> rcases h with _ | _ | g
  all_goals simp [Inv, pow_succ] at hI ⊢
  all_goals first
    | omega
    | (have hp : 1 ≤ 2 ^ g := Nat.one_le_two_pow
       omega)

lemma final (a b h y : ℕ) (ha : a < 2) (hb : b < 2) (hh : 2 ≤ h) (hI : Inv a b h y) :
    7 * 2 ^ (h - 1) ≤ y := by
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 2 := ⟨h - 2, by omega⟩
  have hp : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  interval_cases a <;> interval_cases b <;> simp [Inv, pow_succ] at hI ⊢ <;> omega

lemma node_one : node 1 = ⟨1, 0, 0⟩ := by
  rw [node]
  simp

lemma node_zero : node 0 = ⟨0, 0, 0⟩ := by
  rw [node]
  simp

lemma node_even (x : ℕ) (hx : 1 ≤ x) : node (2 * x) = twice (node x) := by
  rw [node]
  have h1 : ¬ 2 * x < 2 := by omega
  have h2 : 2 * x % 2 = 0 := by omega
  have h3 : 2 * x / 2 = x := by omega
  rw [if_neg h1, if_pos h2, h3]

lemma node_odd (x : ℕ) (hx : 1 ≤ x) : node (2 * x + 1) = shifted (node x) := by
  rw [node]
  have h1 : ¬ 2 * x + 1 < 2 := by omega
  have h2 : ¬ (2 * x + 1) % 2 = 0 := by omega
  have h3 : (2 * x + 1) / 2 = x := by omega
  rw [if_neg h1, if_neg h2, h3]

theorem inv : ∀ x : ℕ, 1 ≤ x →
    Inv ((node x).other % 2) ((node x).threes % 2) (node x).hits (x + 1) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases Nat.lt_or_ge x 2 with h2 | h2
    · have h1 : x = 1 := by omega
      subst h1
      rw [node_one]
      simp [Inv]
    · obtain ⟨x', hx'⟩ : ∃ x', x = 2 * x' ∨ x = 2 * x' + 1 := ⟨x / 2, by omega⟩
      have hx1 : 1 ≤ x' := by omega
      have ih' := ih x' (by omega) hx1
      rcases hx' with rfl | rfl
      · rw [node_even x' hx1]
        have hs := step0 _ _ _ (x' + 1) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
          (by omega) ih'
        show Inv (((node x').other + 1) % 2) ((node x').threes % 2) (node x').hits (2 * x' + 1)
        have e1 : ((node x').other + 1) % 2 = 1 - (node x').other % 2 := by omega
        have e2 : 2 * x' + 1 = 2 * (x' + 1) - 1 := by omega
        rw [e1, e2]
        exact hs
      · rw [node_odd x' hx1]
        have hs := step1 _ _ _ (x' + 1) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
          ih'
        show Inv ((node x').threes % 2) ((node x').other % 2)
          ((node x').hits + (node x').other % 2) (2 * x' + 1 + 1)
        have e2 : 2 * x' + 1 + 1 = 2 * (x' + 1) := by omega
        rw [e2]
        exact hs

lemma node_special (k : ℕ) : node (7 * 2 ^ k - 1) = ⟨1, 1, k + 1⟩ := by
  induction k with
  | zero =>
    have e : 7 * 2 ^ 0 - 1 = 2 * 3 := by norm_num
    have e3 : (3 : ℕ) = 2 * 1 + 1 := by norm_num
    rw [e, node_even 3 (by norm_num), e3, node_odd 1 (by norm_num), node_one]
    rfl
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e : 7 * 2 ^ (k + 1) - 1 = 2 * (7 * 2 ^ k - 1) + 1 := by
      rw [pow_succ]
      omega
    rw [e, node_odd _ (by omega), ih]
    rfl

end OMA.A332998

open OMA.S_oeis_a332998 OMA.A332998 in
theorem OMA.solution : type_of% @OMA.S_oeis_a332998.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  constructor
  · show (node (7 * 2 ^ (k + 1 - 1) - 1)).hits = k + 1
    rw [Nat.add_sub_cancel, node_special]
  · intro j hj hjn
    have hjn' : (node j).hits = k + 1 := hjn
    have hj1 : 1 ≤ j := by
      by_contra h0
      have hz : j = 0 := by omega
      rw [hz, node_zero] at hjn'
      simp at hjn'
    have hI := inv j hj1
    rw [hjn'] at hI
    have hf := final _ _ _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
      (by omega) hI
    omega
