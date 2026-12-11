import OMAReductions.R_opg_exact_colorings_of_graphs_R2_H2_R1

/-!
If `k` exceeds 3147, a triangular number minus `k` can be written as `3*a + 8*b`
using at most `4*a + 6*b` vertices. Use the least triangular number at least `k`
unless its deficit is below 14, in which case use the next triangular number.
The two remaining coloring problems have bounded target palette sizes, with one
hypothesis for each of the tail shifts in the parent reduction.
-/

namespace OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1_H2_R1

open OMA.S_opg_exact_colorings_of_graphs

private theorem triangle_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.choose_succ_succ', Nat.choose_one_right, add_comm]

private theorem represent_deficit {d n : ℕ} (hd : 14 ≤ d)
    (hbudget : 3 * d + 7 * ((3 * d) % 8) ≤ 4 * n) :
    ∃ a b : ℕ, 4 * a + 6 * b ≤ n ∧ 3 * a + 8 * b = d := by
  let a := (3 * d) % 8
  have hmod : (3 * a) % 8 = d % 8 := by
    dsimp [a]
    rw [Nat.mul_mod_mod]
    omega
  have ha : 3 * a ≤ d := by
    have ha_lt : a < 8 := Nat.mod_lt _ (by decide)
    by_cases h : 21 ≤ d
    · omega
    · dsimp only [a]
      interval_cases d <;> decide
  let b := (d - 3 * a) / 8
  have heq : 3 * a + 8 * b = d := by
    dsimp only [b]
    omega
  refine ⟨a, b, ?_, heq⟩
  change 3 * d + 7 * a ≤ 4 * n at hbudget
  omega

private theorem small_deficit_budget {n d : ℕ} (hn : 80 ≤ n) (hd : d < 14)
    (h80 : n = 80 → d ≤ 12) :
    3 * (n + d) + 7 * ((3 * (n + d)) % 8) ≤ 4 * (n + 1) := by
  by_cases hn' : 84 ≤ n
  · have := Nat.mod_lt (3 * (n + d)) (by decide : 0 < 8)
    omega
  · interval_cases n <;> interval_cases d <;> first | contradiction | decide

private theorem count_representable {k : ℕ} (hk : 3147 < k) :
    ∃ n a b : ℕ, 4 * a + 6 * b ≤ n ∧ k + 3 * a + 8 * b = n * (n - 1) / 2 := by
  classical
  have hex : ∃ n : ℕ, k ≤ n.choose 2 := by
    refine ⟨k + 1, ?_⟩
    rw [triangle_succ]
    omega
  let n := Nat.find hex
  have hn : k ≤ n.choose 2 := Nat.find_spec hex
  have hn80 : 80 ≤ n := by
    by_contra h
    have hmono : n.choose 2 ≤ (79 : ℕ).choose 2 := Nat.choose_mono 2 (by omega : n ≤ 79)
    rw [show (79 : ℕ).choose 2 = 3081 by decide] at hmono
    omega
  have hnprev : (n - 1).choose 2 < k := by
    exact Nat.lt_of_not_ge (Nat.find_min hex (by change n - 1 < n; omega))
  have hstep : n.choose 2 = (n - 1).choose 2 + (n - 1) := by
    have hs : n - 1 + 1 = n := by omega
    simpa only [hs] using triangle_succ (n - 1)
  let d := n.choose 2 - k
  have hsum : k + d = n.choose 2 := by dsimp [d]; omega
  have hdn : d + 2 ≤ n := by omega
  by_cases hd : 14 ≤ d
  · have hmod := Nat.mod_lt (3 * d) (by decide : 0 < 8)
    obtain ⟨a, b, hbudget, hdef⟩ := represent_deficit hd (n := n) (by omega)
    exact ⟨n, a, b, hbudget, by rw [← Nat.choose_two_right]; omega⟩
  · have h80 : n = 80 → d ≤ 12 := by
      intro h
      rw [h, show (80 : ℕ).choose 2 = 3160 by decide] at hsum
      omega
    obtain ⟨a, b, hbudget, hdef⟩ :=
      represent_deficit (d := n + d) (by omega) (small_deficit_budget hn80 (by omega) h80)
    refine ⟨n + 1, a, b, hbudget, ?_⟩
    rw [← Nat.choose_two_right, triangle_succ]
    omega

/-- The shift using one additional color on the marked tail. -/
def H1 : Prop := ∀ c k : ℕ, 10 < c → 3 ≤ k + 1 → 5 * (k + 1) < 2 * c → k ≤ 3147 →
  (¬ ∃ n a b : ℕ, 4 * a + 6 * b ≤ n ∧ k + 3 * a + 8 * b = n * (n - 1) / 2) → ¬ P c (k + 1)

/-- The shift using two additional colors on the marked tail and its joining edges. -/
def H2 : Prop := ∀ c k : ℕ, 10 < c → 3 ≤ k + 2 → 5 * (k + 2) < 2 * c → k ≤ 3147 →
  (¬ ∃ n a b : ℕ, 4 * a + 6 * b ≤ n ∧ k + 3 * a + 8 * b = n * (n - 1) / 2) → ¬ P c (k + 2)

theorem main : H1 → H2 → OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1.H2 := by
  rintro h1 h2 c m hc hm hcm ⟨k, hshift, hmissing⟩
  have hk : k ≤ 3147 := Nat.le_of_not_gt (fun h => hmissing (count_representable h))
  rcases hshift with rfl | rfl
  · exact h1 c k hc hm hcm hk hmissing
  · exact h2 c k hc hm hcm hk hmissing

end OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1_H2_R1
