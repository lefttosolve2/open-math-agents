import Mathlib

/-!
# Comparing chronological paths by relabeling contacts

The definitions in `OMA.S_mo_264127` are those of the Left to Solve statement for
MathOverflow 264127, distributed under Apache 2.0. A contact is an ordered
pair of vertices. A successful word contains a chronological path from the
source to the target. The counting results below allow a step to disappear
when both its endpoints are sent to the same vertex.
-/

namespace OMA.S_mo_264127

/-- Whether an increasing subsequence of the contacts joins x to y. -/
def hit {V : Type} (R : V → V → Prop) (x y : V) :
    (k : ℕ) → (Fin k → V × V) → Prop
  | 0, _ => x=y
  | k+1, w => hit R x y k (Fin.tail w) ∨
      (x=(w 0).1 ∧ R (w 0).1 (w 0).2 ∧ hit R (w 0).2 y k (Fin.tail w))

noncomputable def successes {V : Type} [Fintype V] (R : V → V → Prop) (x y : V) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun w => hit R x y k w).card

noncomputable def prob {V : Type} [Fintype V] (R : V → V → Prop) (x y : V) (t : ℝ) : ℝ :=
  Real.exp (-(Fintype.card V:ℝ)^2*t) *
    ∑' k : ℕ, (successes R x y k:ℝ)*t^k/(k.factorial:ℝ)

def clique {V : Type} (R : V → V → Prop) (i x y : V) : Prop :=
  x≠y ∧ (x=i ∨ R i x) ∧ (y=i ∨ R i y)

def comparison {V : Type} (G : SimpleGraph V) (S : Finset V) (i j : S) (t : ℝ) : Prop :=
  let R : S → S → Prop := fun x y => G.Adj x.val y.val
  prob R i j t ≤ prob (clique R i) i j t

end OMA.S_mo_264127

namespace ChronologicalContacts

open OMA.S_mo_264127
variable {V : Type}

/-- Each allowed step is either collapsed by q or sent to the relabeled contact. -/
def Folds (R T : V → V → Prop) (q : V → V) (e : V × V ≃ V × V) : Prop :=
  ∀ x y, R x y → q x = q y ∨ (e (x,y) = (q x,q y) ∧ T (q x) (q y))

theorem lift_hit {R T : V → V → Prop} {q : V → V} {e : V × V ≃ V × V}
    (h : Folds R T q e) {x y : V} {k : ℕ} {w : Fin k → V × V} :
    hit R x y k w → hit T (q x) (q y) k (fun j => e (w j)) := by
  induction k generalizing x with
  | zero => exact congrArg q
  | succ k ih =>
    rintro (skip | ⟨rfl,edge,rest⟩)
    · exact Or.inl (ih skip)
    · rcases h _ _ edge with heq | ⟨heq,ht⟩
      · exact Or.inl (heq ▸ ih rest)
      · have hr := ih rest
        have hl : e (w 0) = (q (w 0).1, q (w 0).2) := heq
        refine Or.inr ⟨(congrArg Prod.fst hl).symm, by simpa [hl] using ht, ?_⟩
        change hit T (e (w 0)).2 (q y) k (fun j => e (Fin.tail w j))
        rw [hl]
        exact hr

private theorem count_relabel [Fintype V] (T : V → V → Prop) (x y : V) (k : ℕ)
    (e : V × V ≃ V × V) [DecidablePred (fun w : Fin k → V × V => hit T x y k (fun j => e (w j)))] :
    (Finset.univ.filter (fun w : Fin k → V × V => hit T x y k (fun j => e (w j)))).card =
      successes T x y k := by
  classical
  let E : (Fin k → V × V) ≃ (Fin k → V × V) := Equiv.piCongrRight (fun _ => e)
  unfold successes
  rw [Finset.card_filter, Finset.card_filter]
  refine Eq.trans ?_ (E.sum_comp (fun w => if hit T x y k w then (1:ℕ) else 0))
  apply Finset.sum_congr rfl
  intro w _
  have ew : E w = fun j => e (w j) := rfl
  by_cases h : hit T x y k (fun j => e (w j)) <;> simp [ew, h]

theorem count_le [Fintype V] {R T : V → V → Prop} {q : V → V} {e : V × V ≃ V × V}
    (h : Folds R T q e) (x y : V) (k : ℕ) :
    successes R x y k ≤ successes T (q x) (q y) k := by
  classical
  rw [← count_relabel T (q x) (q y) k e]
  unfold successes
  apply Finset.card_le_card
  exact Finset.monotone_filter_right _ (fun w _ hR => lift_hit h hR)

theorem count_lt [Fintype V] {R T : V → V → Prop} {q : V → V} {e : V × V ≃ V × V}
    (h : Folds R T q e) {x y : V} {k : ℕ} (w : Fin k → V × V)
    (yes : hit T (q x) (q y) k (fun j => e (w j))) (no : ¬ hit R x y k w) :
    successes R x y k < successes T (q x) (q y) k := by
  classical
  rw [← count_relabel T (q x) (q y) k e]
  unfold successes
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.monotone_filter_right _ (fun v _ hR => lift_hit h hR), ?_⟩
  intro eq
  have mem : w ∈ Finset.univ.filter (fun v : Fin k → V × V => hit T (q x) (q y) k (fun j => e (v j))) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, yes⟩
  rw [← eq] at mem
  exact no (Finset.mem_filter.mp mem).2

theorem summable_terms [Fintype V] (R : V → V → Prop) (x y : V) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun k : ℕ => (successes R x y k : ℝ)*t^k/k.factorial) := by
  classical
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ (Real.summable_pow_div_factorial
    ((Fintype.card V : ℝ)^2 * t))
  intro k
  rw [mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : successes R x y k ≤ ((Fintype.card V)^2)^k := by
    unfold successes
    simpa [Fintype.card_fun, Fintype.card_prod, pow_two] using
      (Finset.card_filter_le (s := Finset.univ) (p := fun w => hit R x y k w))
  exact_mod_cast h

/-- A single strictly better coefficient suffices at every positive real time. -/
theorem prob_lt [Fintype V] {R T : V → V → Prop} {x y u v : V}
    (hle : ∀ k, successes R x y k ≤ successes T u v k)
    {m : ℕ} (hlt : successes R x y m < successes T u v m) {t : ℝ} (ht : 0 < t) :
    prob R x y t < prob T u v t := by
  unfold prob
  apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
  apply (summable_terms R x y ht.le).tsum_lt_tsum (i := m) _ _ (summable_terms T u v ht.le)
  · intro k
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hle k))
      (pow_nonneg ht.le k)) (by positivity)
  · apply div_lt_div_of_pos_right _ (by positivity)
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) (pow_pos ht _)

end ChronologicalContacts
