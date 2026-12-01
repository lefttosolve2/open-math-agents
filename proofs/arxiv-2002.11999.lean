import OMAStatements.S_arxiv_2002_11999
import Mathlib

namespace OMA.P2002

/-- The arithmetic progression sum: `∑_{i ≤ n} (c - 2 i + 1) = (n + 1) (c + 1 - n)` when `2 n ≤ c`. -/
theorem sum_aux (c : ℕ) : ∀ n : ℕ, 2 * n ≤ c →
    ∑ i ∈ Finset.range (n + 1), (c - 2 * i + 1) = (n + 1) * (c + 1 - n) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro h
    rw [Finset.sum_range_succ, ih (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, c = 2 * (k + 1) + d := ⟨c - 2 * (k + 1), by omega⟩
    have e1 : 2 * (k + 1) + d + 1 - k = k + d + 3 := by omega
    have e2 : 2 * (k + 1) + d - 2 * (k + 1) + 1 = d + 1 := by omega
    have e3 : 2 * (k + 1) + d + 1 - (k + 1) = k + d + 2 := by omega
    rw [e1, e2, e3]
    ring

/-- The critical points as an explicit finite set: `(i, j, i)` with `i ≤ min a b`, `j ≤ a + b - 2 i`. -/
def pts (a b : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (min a b + 1)).biUnion
    (fun i => (Finset.range (a + b - 2 * i + 1)).image (fun j => (i, j, i)))

theorem coe_pts (a b : ℕ) :
    OMA.S_arxiv_2002_11999.criticalPoints a b = ((pts a b : Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)) := by
  ext ⟨x, y, z⟩
  simp only [OMA.S_arxiv_2002_11999.criticalPoints, pts, Set.mem_ofPred_eq, Finset.mem_coe,
    Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hx : x ≤ min a b := le_min h1 (by omega)
    refine ⟨x, ?_, y, ?_, rfl, rfl, h4⟩
    · omega
    · omega
  · rintro ⟨i, hi, j, hj, rfl, rfl, rfl⟩
    have h1 : i ≤ a := le_trans (Nat.lt_succ_iff.mp hi) (min_le_left a b)
    have h2 : i ≤ b := le_trans (Nat.lt_succ_iff.mp hi) (min_le_right a b)
    refine ⟨h1, h2, ?_, rfl⟩
    omega

theorem card_pts (a b : ℕ) : (pts a b).card = (a + 1) * (b + 1) := by
  unfold pts
  rw [Finset.card_biUnion]
  · have hc : ∀ i ∈ Finset.range (min a b + 1),
        ((Finset.range (a + b - 2 * i + 1)).image (fun j => (i, j, i))).card
          = a + b - 2 * i + 1 := by
      intro i _
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro j1 j2 h
      exact (Prod.mk.inj (Prod.mk.inj h).2).1
    have hm : 2 * min a b ≤ a + b := by
      have h1 : min a b ≤ a := min_le_left a b
      have h2 : min a b ≤ b := min_le_right a b
      omega
    rw [Finset.sum_congr rfl hc, sum_aux (a + b) (min a b) hm]
    rcases le_total a b with h | h
    · rw [min_eq_left h]
      have e : a + b + 1 - a = b + 1 := by omega
      rw [e]
    · rw [min_eq_right h]
      have e : a + b + 1 - b = a + 1 := by omega
      rw [e]
      ring
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    simp only [Finset.mem_image, Finset.mem_range] at hp hq
    obtain ⟨_, _, rfl⟩ := hp
    obtain ⟨_, _, h⟩ := hq
    exact hij (Prod.mk.inj h).1.symm

end OMA.P2002

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_11999.main := by
  intro a b
  rw [OMA.P2002.coe_pts, Set.ncard_coe_finset, OMA.P2002.card_pts]
