import OMAStatements.S_mo_341578
import Mathlib

/-!
Disproof on `K₄` with symmetric costs `c(0, x) = 1` and `c(x, y) = 10` for `x, y ∈ {1, 2, 3}`.
The closed walk `0 1 2 0 2 3 0 3 1 (0)` covers every edge, uses each expensive edge once and
each edge at `0` twice, and costs `36`; its repeated edges form a star at `0`, not a matching.
It is optimal: in any closed walk covering `K₄`, write `n_e` for the number of traversals of the
edge `e`. Each vertex is entered as often as it is left, so `∑_{e ∋ x} n_e` is even. If the
expensive edges are traversed `≥ 4` times in total the cost is `≥ 43`; otherwise each is
traversed once, and parity at `x ∈ {1, 2, 3}` forces `n_{0x} ≥ 2`, so the cost is `≥ 36`.
-/

open OMA.S_mo_341578

namespace PF12_mo_341578

def cc (u v : Fin 4) : ℝ := if u = 0 ∨ v = 0 then 1 else 10

def P (a b x y : Fin 4) : ℕ := if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then 1 else 0

def I (a x : Fin 4) : ℕ := if a = x then 1 else 0

theorem count_eq {m : ℕ} (w : Fin (m + 1) → Fin 4) (x y : Fin 4) :
    count w x y = ∑ i, P (w i) (w (i + 1)) x y := by
  unfold count target P
  rw [Finset.card_filter]

theorem step_cost (a b : Fin 4) (h : a ≠ b) :
    cc a b = ((10 * (P a b 1 2 + P a b 1 3 + P a b 2 3) +
      (P a b 0 1 + P a b 0 2 + P a b 0 3) : ℕ) : ℝ) := by
  fin_cases a <;> fin_cases b <;> simp_all [cc, P] <;> norm_num

theorem step_touch (a b : Fin 4) (h : a ≠ b) :
    I a 1 + I b 1 = P a b 1 2 + P a b 1 3 + P a b 0 1 ∧
    I a 2 + I b 2 = P a b 1 2 + P a b 2 3 + P a b 0 2 ∧
    I a 3 + I b 3 = P a b 1 3 + P a b 2 3 + P a b 0 3 := by
  fin_cases a <;> fin_cases b <;> simp_all [I, P]

theorem shift {m : ℕ} (w : Fin (m + 1) → Fin 4) (x : Fin 4) :
    ∑ i, I (w (i + 1)) x = ∑ i, I (w i) x :=
  Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)

theorem cost_eq {m : ℕ} (w : Fin (m + 1) → Fin 4) (hw : ∀ i, w i ≠ w (i + 1)) :
    cost cc w = ((10 * (count w 1 2 + count w 1 3 + count w 2 3) +
      (count w 0 1 + count w 0 2 + count w 0 3) : ℕ) : ℝ) := by
  unfold cost target
  simp only [count_eq]
  rw [Finset.sum_congr rfl fun i _ => step_cost _ _ (hw i)]
  push_cast
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

theorem lower {m : ℕ} (w : Fin (m + 1) → Fin 4) (ht : tour w) : (36 : ℝ) ≤ cost cc w := by
  have hw : ∀ i, w i ≠ w (i + 1) := ht.1
  have hc := cost_eq w hw
  have par : ∀ x, ∑ i, (I (w i) x + I (w (i + 1)) x) = 2 * ∑ i, I (w i) x := by
    intro x
    rw [Finset.sum_add_distrib, shift]
    ring
  have t1 : count w 1 2 + count w 1 3 + count w 0 1 = 2 * ∑ i, I (w i) 1 := by
    rw [← par, count_eq, count_eq, count_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (step_touch _ _ (hw i)).1.symm
  have t2 : count w 1 2 + count w 2 3 + count w 0 2 = 2 * ∑ i, I (w i) 2 := by
    rw [← par, count_eq, count_eq, count_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (step_touch _ _ (hw i)).2.1.symm
  have t3 : count w 1 3 + count w 2 3 + count w 0 3 = 2 * ∑ i, I (w i) 3 := by
    rw [← par, count_eq, count_eq, count_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (step_touch _ _ (hw i)).2.2.symm
  have p12 := ht.2 1 2 (by decide)
  have p13 := ht.2 1 3 (by decide)
  have p23 := ht.2 2 3 (by decide)
  have p01 := ht.2 0 1 (by decide)
  have p02 := ht.2 0 2 (by decide)
  have p03 := ht.2 0 3 (by decide)
  rw [hc]
  have : 36 ≤ 10 * (count w 1 2 + count w 1 3 + count w 2 3) +
      (count w 0 1 + count w 0 2 + count w 0 3) := by omega
  exact_mod_cast this

def W : Fin 9 → Fin 4 := ![0, 1, 2, 0, 2, 3, 0, 3, 1]

theorem W_tour : tour W := by unfold tour count target; decide

theorem W_not : ¬ matchingRepeat W := by
  intro h
  obtain ⟨v, -, hu⟩ := h.1 0
  have c1 : 1 < count W 0 1 := by unfold count target; decide
  have c2 : 1 < count W 0 2 := by unfold count target; decide
  have e1 := hu 1 ⟨by decide, c1⟩
  have e2 := hu 2 ⟨by decide, c2⟩
  exact absurd (e1.trans e2.symm) (by decide)

theorem W_cost : cost cc W = 36 := by
  rw [cost_eq W W_tour.1]
  have : count W 1 2 = 1 ∧ count W 1 3 = 1 ∧ count W 2 3 = 1 ∧ count W 0 1 = 2 ∧
      count W 0 2 = 2 ∧ count W 0 3 = 2 := by unfold count target; decide
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := this
  rw [h1, h2, h3, h4, h5, h6]
  norm_num

end PF12_mo_341578

open PF12_mo_341578

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_341578.main) := by
  intro H
  have hpos : ∀ u v : Fin 4, u ≠ v → 0 < cc u v := by
    intro u v _
    unfold cc
    split_ifs <;> norm_num
  exact W_not (H 4 (by norm_num) (by decide) cc hpos 8 W W_tour fun l alt ht => by
    rw [W_cost]; exact lower alt ht)
