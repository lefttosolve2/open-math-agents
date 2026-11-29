import OMAStatements.S_oeis_a314259

/-!
# Proof of OEIS A314259 (Coordination sequence Gal.3.60.1)

We prove that the coordination sequence `a n` of the 3-uniform tiling graph `G`
from vertex `v0 = (0, 0, 0)` satisfies Chai Wah Wu's degree-14 linear recurrence
for all `n > 14` and has the conjectured rational generating function.

## Proof outline
1. **Exact distance potential**: We exhibit 12 antisymmetric integer linear forms
   `L k x y s = formA k * x + formB k * y + potC k s` and prove
   `G.dist v0 (x, y, s) = (F x y s).toNat` where `F x y s = max_k L k x y s`.
   - Lower bound: `F v0 = 0` and every directed edge in `E` increases each `L k` by at most `1`.
   - Upper bound: Every vertex with `F > 0` has an adjacent vertex with strictly smaller `F`,
     proved universally for `F >= 38` via linear convexity certificates and verified for the
     bounded box `F < 38` by finite decider checks.
2. **Exact 1D facet parameterization**: Partitioning each distance shell `F = n` into 12
   disjoint ordered facets parameterized along integer lines gives a computable exact count
   `a n = aFast n`.
3. **Shift-by-24 bijection**: For all `n >= 30`, shifting each facet by its corresponding
   vertex `(vertX k, vertY k)` embeds `S_k(s, n)` into `S_k(s, n + 24)` with complement of
   size `1` iff `facetGcd k | (n - potC k s)` and `0` otherwise. Summing over `s` and `k`
   yields `a (n + 24) = a n + stepD n` with period-4 increment `stepD` (`134, 135, 136, 135`),
   extended down to `n >= 7` via finite verification.
4. **Recurrence and generating function**: Strong induction using the `+24` shift identity
   establishes the degree-14 recurrence for all `n > 14`, and coefficient extraction on
   `PowerSeries ℚ` establishes the rational generating function.
-/

namespace OMA.A314259

open OMA.S_oeis_a314259

/-! ### Section 1: The 12 linear forms, adjacency table, and exact potential -/

private def adjList (s : Fin 18) : List (Fin 18 × ℤ × ℤ) :=
  match s.val with
  | 0 => [(1, 0, -1), (5, -1, 0), (6, 0, -1), (11, -1, 0), (12, -1, -1)]
  | 1 => [(0, 0, 1), (2, 0, 0), (6, 0, 0), (7, 0, 0), (13, 0, 0)]
  | 2 => [(1, 0, 0), (3, 0, 1), (7, 0, 0), (8, 0, 1), (14, 0, 0)]
  | 3 => [(2, 0, -1), (4, 0, 0), (8, 0, 0), (9, 0, 0), (15, 0, 0)]
  | 4 => [(3, 0, 0), (5, -1, 0), (9, 0, 0), (10, -1, 0), (16, -1, 0)]
  | 5 => [(0, 1, 0), (4, 1, 0), (10, 0, 0), (11, 0, 0), (17, 0, 0)]
  | 6 => [(0, 0, 1), (1, 0, 0), (9, 0, 0), (12, -1, 0), (13, 0, 0), (16, -1, 0)]
  | 7 => [(1, 0, 0), (2, 0, 0), (10, 0, 0), (13, 0, 0), (14, 0, 0), (17, 0, 0)]
  | 8 => [(2, 0, -1), (3, 0, 0), (11, 0, 0), (12, 0, -1), (14, 0, -1), (15, 0, 0)]
  | 9 => [(3, 0, 0), (4, 0, 0), (6, 0, 0), (13, 0, 0), (15, 0, 0), (16, -1, 0)]
  | 10 => [(4, 1, 0), (5, 0, 0), (7, 0, 0), (14, 0, 0), (16, 0, 0), (17, 0, 0)]
  | 11 => [(0, 1, 0), (5, 0, 0), (8, 0, 0), (12, 0, -1), (15, 0, 0), (17, 0, 0)]
  | 12 => [(0, 1, 1), (6, 1, 0), (8, 0, 1), (11, 0, 1), (14, 0, 0), (16, 0, 0)]
  | 13 => [(1, 0, 0), (6, 0, 0), (7, 0, 0), (9, 0, 0), (15, 0, 0), (17, 0, 0)]
  | 14 => [(2, 0, 0), (7, 0, 0), (8, 0, 1), (10, 0, 0), (12, 0, 0), (16, 0, 0)]
  | 15 => [(3, 0, 0), (8, 0, 0), (9, 0, 0), (11, 0, 0), (13, 0, 0), (17, 0, 0)]
  | 16 => [(4, 1, 0), (6, 1, 0), (9, 1, 0), (10, 0, 0), (12, 0, 0), (14, 0, 0)]
  | _ => [(5, 0, 0), (7, 0, 0), (10, 0, 0), (11, 0, 0), (13, 0, 0), (15, 0, 0)]

private lemma E_eq_flatMap :
    E = (List.finRange 18).flatMap (fun s => (adjList s).map (fun e => (s, e))) := by
  decide

private lemma mem_E_iff (s : Fin 18) (e : Fin 18 × ℤ × ℤ) :
    (s, e) ∈ E ↔ e ∈ adjList s := by
  rw [E_eq_flatMap, List.mem_flatMap]
  constructor
  · rintro ⟨s', _, hs'⟩
    rw [List.mem_map] at hs'
    rcases hs' with ⟨e', he', hpair⟩
    cases hpair
    exact he'
  · intro he
    exact ⟨s, List.mem_finRange s, List.mem_map.mpr ⟨e, he, rfl⟩⟩

private def formA (k : Fin 12) : ℤ :=
  match k.val with
  | 0 => -5 | 1 => -4 | 2 => -3 | 3 => 0 | 4 => 2 | 5 => 4
  | 6 => 5  | 7 => 4  | 8 => 3  | 9 => 0 | 10 => -2 | _ => -4

private def formB (k : Fin 12) : ℤ :=
  match k.val with
  | 0 => -2 | 1 => -4 | 2 => -5 | 3 => -4 | 4 => -3 | 5 => 0
  | 6 => 2  | 7 => 4  | 8 => 5  | 9 => 4  | 10 => 3 | _ => 0

private def potC (k : Fin 12) (s : Fin 18) : ℤ :=
  match k.val with
  | 0 => match s.val with
    | 0 => 0 | 1 => -3 | 2 => -4 | 3 => -2 | 4 => -1 | 5 => -5 | 6 => -2 | 7 => -4 | 8 => -3
    | 9 => -2 | 10 => -5 | 11 => -4 | 12 => -6 | 13 => -3 | 14 => -5 | 15 => -3 | 16 => -6 | _ => -4
  | 1 => match s.val with
    | 0 => 0 | 1 => -5 | 2 => -6 | 3 => -3 | 4 => -2 | 5 => -5 | 6 => -4 | 7 => -5 | 8 => -3
    | 9 => -3 | 10 => -6 | 11 => -4 | 12 => -7 | 13 => -4 | 14 => -6 | 15 => -4 | 16 => -7 | _ => -5
  | 2 => match s.val with
    | 0 => 0 | 1 => -5 | 2 => -6 | 3 => -2 | 4 => -2 | 5 => -4 | 6 => -4 | 7 => -5 | 8 => -2
    | 9 => -3 | 10 => -5 | 11 => -3 | 12 => -7 | 13 => -4 | 14 => -6 | 15 => -3 | 16 => -6 | _ => -4
  | 3 => match s.val with
    | 0 => 0 | 1 => -3 | 2 => -4 | 3 => -1 | 4 => -2 | 5 => -1 | 6 => -3 | 7 => -3 | 8 => 0
    | 9 => -2 | 10 => -2 | 11 => -1 | 12 => -4 | 13 => -2 | 14 => -3 | 15 => -1 | 16 => -3 | _ => -2
  | 4 => match s.val with
    | 0 => 0 | 1 => -2 | 2 => -2 | 3 => 0 | 4 => -1 | 5 => 1 | 6 => -2 | 7 => -1 | 8 => 1
    | 9 => -1 | 10 => 0 | 11 => 1 | 12 => -1 | 13 => -1 | 14 => -1 | 15 => 0 | 16 => 0 | _ => 0
  | 5 => match s.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 0 | 5 => 3 | 6 => 0 | 7 => 2 | 8 => 2
    | 9 => 1 | 10 => 3 | 11 => 3 | 12 => 3 | 13 => 1 | 14 => 3 | 15 => 2 | 16 => 4 | _ => 2
  | 6 => match s.val with
    | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 2 | 4 => 1 | 5 => 5 | 6 => 2 | 7 => 4 | 8 => 3
    | 9 => 2 | 10 => 5 | 11 => 4 | 12 => 6 | 13 => 3 | 14 => 5 | 15 => 3 | 16 => 6 | _ => 4
  | 7 => match s.val with
    | 0 => 0 | 1 => 5 | 2 => 6 | 3 => 3 | 4 => 2 | 5 => 5 | 6 => 4 | 7 => 5 | 8 => 3
    | 9 => 3 | 10 => 6 | 11 => 4 | 12 => 7 | 13 => 4 | 14 => 6 | 15 => 4 | 16 => 7 | _ => 5
  | 8 => match s.val with
    | 0 => 0 | 1 => 5 | 2 => 6 | 3 => 2 | 4 => 2 | 5 => 4 | 6 => 4 | 7 => 5 | 8 => 2
    | 9 => 3 | 10 => 5 | 11 => 3 | 12 => 7 | 13 => 4 | 14 => 6 | 15 => 3 | 16 => 6 | _ => 4
  | 9 => match s.val with
    | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 2 | 5 => 1 | 6 => 3 | 7 => 3 | 8 => 0
    | 9 => 2 | 10 => 2 | 11 => 1 | 12 => 4 | 13 => 2 | 14 => 3 | 15 => 1 | 16 => 3 | _ => 2
  | 10 => match s.val with
    | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 0 | 4 => 1 | 5 => -1 | 6 => 2 | 7 => 1 | 8 => -1
    | 9 => 1 | 10 => 0 | 11 => -1 | 12 => 1 | 13 => 1 | 14 => 1 | 15 => 0 | 16 => 0 | _ => 0
  | _ => match s.val with
    | 0 => 0 | 1 => -1 | 2 => -2 | 3 => -1 | 4 => 0 | 5 => -3 | 6 => 0 | 7 => -2 | 8 => -2
    | 9 => -1 | 10 => -3 | 11 => -3 | 12 => -3 | 13 => -1 | 14 => -3 | 15 => -2 | 16 => -4 | _ => -2

private def L (k : Fin 12) (x y : ℤ) (s : Fin 18) : ℤ :=
  formA k * x + formB k * y + potC k s

private def F (x y : ℤ) (s : Fin 18) : ℤ :=
  max (max (max (L 0 x y s) (L 1 x y s)) (max (L 2 x y s) (L 3 x y s)))
    (max (max (max (L 4 x y s) (L 5 x y s)) (max (L 6 x y s) (L 7 x y s)))
      (max (max (L 8 x y s) (L 9 x y s)) (max (L 10 x y s) (L 11 x y s))))

private lemma L_le_F (k : Fin 12) (x y : ℤ) (s : Fin 18) : L k x y s ≤ F x y s := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by
    rcases k with ⟨v, hv⟩
    interval_cases v <;> simp
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  · exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)
  · exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)
  · exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_right _ _)
  · exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_right _ _)
  · exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)
  · exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)
  · exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  · exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)

private lemma F_le_iff (x y : ℤ) (s : Fin 18) (m : ℤ) :
    F x y s ≤ m ↔ ∀ k : Fin 12, L k x y s ≤ m := by
  constructor
  · intro h k; exact le_trans (L_le_F k x y s) h
  · intro h
    exact max_le (max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3)))
      (max_le (max_le (max_le (h 4) (h 5)) (max_le (h 6) (h 7)))
        (max_le (max_le (h 8) (h 9)) (max_le (h 10) (h 11))))

private lemma exists_L_eq_F (x y : ℤ) (s : Fin 18) : ∃ k : Fin 12, L k x y s = F x y s := by
  by_contra h
  push Not at h
  have hlt : F x y s ≤ F x y s - 1 := by
    rw [F_le_iff]
    intro k
    have hle := L_le_F k x y s
    have hne := h k
    omega
  omega

private lemma L_opp_add (k : Fin 12) (x y : ℤ) (s : Fin 18) :
    L k x y s + L ⟨(k.val + 6) % 12, Nat.mod_lt _ (by omega)⟩ x y s = 0 := by
  have h1 : formA k + formA ⟨(k.val + 6) % 12, Nat.mod_lt _ (by omega)⟩ = 0 := by
    revert k; decide
  have h2 : formB k + formB ⟨(k.val + 6) % 12, Nat.mod_lt _ (by omega)⟩ = 0 := by
    revert k; decide
  have h3 : potC k s + potC ⟨(k.val + 6) % 12, Nat.mod_lt _ (by omega)⟩ s = 0 := by
    revert k s; decide
  simp only [L]
  linear_combination x * h1 + y * h2 + h3

private lemma F_nonneg (x y : ℤ) (s : Fin 18) : 0 ≤ F x y s := by
  have h0 := L_le_F 0 x y s
  have h6 := L_le_F 6 x y s
  have hsum := L_opp_add 0 x y s
  change L 0 x y s + L 6 x y s = 0 at hsum
  omega

private lemma F_v0 : F 0 0 0 = 0 := by decide

private lemma potC_zero_char :
    ∀ s : Fin 18,
      potC 5 s % 4 = 0 → potC 9 s % 4 = 0 →
      4 * potC 0 s + 5 * potC 5 s + 2 * potC 9 s = 0 → s = 0 := by
  decide

private lemma F_eq_zero_iff (x y : ℤ) (s : Fin 18) :
    F x y s = 0 ↔ x = 0 ∧ y = 0 ∧ s = 0 := by
  constructor
  · intro h
    have hle : ∀ k : Fin 12, L k x y s ≤ 0 := (F_le_iff x y s 0).mp (le_of_eq h)
    have h5 := hle 5; have h11 := hle 11
    have h9 := hle 9; have h3 := hle 3
    have h0 := hle 0; have h6 := hle 6
    have ho5 := L_opp_add 5 x y s; change L 5 x y s + L 11 x y s = 0 at ho5
    have ho3 := L_opp_add 3 x y s; change L 3 x y s + L 9 x y s = 0 at ho3
    have ho0 := L_opp_add 0 x y s; change L 0 x y s + L 6 x y s = 0 at ho0
    have he5 : 4 * x + potC 5 s = 0 := by
      have : L 5 x y s = 0 := by omega
      change 4 * x + 0 * y + potC 5 s = 0 at this; omega
    have he9 : 4 * y + potC 9 s = 0 := by
      have : L 9 x y s = 0 := by omega
      change 0 * x + 4 * y + potC 9 s = 0 at this; omega
    have he0 : -5 * x + -2 * y + potC 0 s = 0 := by
      have : L 0 x y s = 0 := by omega
      change -5 * x + -2 * y + potC 0 s = 0 at this; omega
    have hs : s = 0 := potC_zero_char s (by omega) (by omega) (by omega)
    subst hs
    have h50 : potC 5 0 = 0 := rfl
    have h90 : potC 9 0 = 0 := rfl
    omega
  · rintro ⟨rfl, rfl, rfl⟩
    exact F_v0

/-! ### Section 2: Lower bound `F v ≤ G.dist v0 v` via 1-Lipschitz potential -/

private lemma adj_delta_le_one_bool :
    (List.finRange 18).all (fun s =>
      (adjList s).all (fun e =>
        (List.finRange 12).all (fun k =>
          decide (formA k * e.2.1 + formB k * e.2.2 + potC k e.1 - potC k s ≤ 1)))) = true := by
  decide

private lemma edge_delta_le_one (s : Fin 18) (e : Fin 18 × ℤ × ℤ) (he : e ∈ adjList s) (k : Fin 12) :
    formA k * e.2.1 + formB k * e.2.2 + potC k e.1 - potC k s ≤ 1 := by
  have h := adj_delta_le_one_bool
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h s (List.mem_finRange s) e he k (List.mem_finRange k)

private lemma adj_symm_bool :
    (List.finRange 18).all (fun s =>
      (adjList s).all (fun e =>
        (adjList e.1).any (fun e' => decide (e' = (s, -e.2.1, -e.2.2))))) = true := by
  decide

private lemma adj_irrefl_bool :
    (List.finRange 18).all (fun s =>
      (adjList s).all (fun e =>
        decide (¬ (s = e.1 ∧ e.2.1 = 0 ∧ e.2.2 = 0)))) = true := by
  decide

private lemma R_symm {u v : ℤ × ℤ × Fin 18} (h : R u v) : R v u := by
  rcases h with ⟨⟨s, sp, dx, dy⟩, he, h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  have he' : (sp, dx, dy) ∈ adjList s := (mem_E_iff s (sp, dx, dy)).mp he
  have hsym := adj_symm_bool
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hsym
  obtain ⟨e', he', heq⟩ := hsym s (List.mem_finRange s) (sp, dx, dy) he'
  dsimp only at heq
  subst heq
  refine ⟨(sp, s, -dx, -dy), (mem_E_iff sp (s, -dx, -dy)).mpr he', h2, h1, ?_, ?_⟩
  · dsimp only; omega
  · dsimp only; omega

private lemma R_ne {u v : ℤ × ℤ × Fin 18} (h : R u v) : u ≠ v := by
  intro heq
  subst heq
  rcases h with ⟨⟨s, sp, dx, dy⟩, he, h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  have he' : (sp, dx, dy) ∈ adjList s := (mem_E_iff s (sp, dx, dy)).mp he
  have hirr := adj_irrefl_bool
  simp only [List.all_eq_true, decide_eq_true_eq] at hirr
  exact hirr s (List.mem_finRange s) (sp, dx, dy) he' ⟨h1.symm.trans h2, by dsimp; omega, by dsimp; omega⟩

private lemma G_adj_iff {u v : ℤ × ℤ × Fin 18} : G.Adj u v ↔ R u v := by
  simp only [G, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact R_symm h
  · intro h
    exact ⟨R_ne h, Or.inl h⟩

private lemma F_step_le {u v : ℤ × ℤ × Fin 18} (h : G.Adj u v) :
    F v.1 v.2.1 v.2.2 ≤ F u.1 u.2.1 u.2.2 + 1 := by
  rcases G_adj_iff.mp h with ⟨⟨s, sp, dx, dy⟩, he, h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  have he' : (sp, dx, dy) ∈ adjList s := (mem_E_iff s (sp, dx, dy)).mp he
  rw [F_le_iff]
  intro k
  have hlip := edge_delta_le_one s (sp, dx, dy) he' k
  have hle := L_le_F k u.1 u.2.1 u.2.2
  simp only [L] at hle ⊢
  rw [h2, h3, h4, h1]
  rw [h1] at hle
  linarith

private lemma F_le_walk_length {u v : ℤ × ℤ × Fin 18} (w : G.Walk u v) :
    F v.1 v.2.1 v.2.2 ≤ F u.1 u.2.1 u.2.2 + (w.length : ℤ) := by
  induction w with
  | nil => simp
  | @cons a b c hab wbc ih =>
    have hstep := F_step_le hab
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private lemma F_le_dist {x y : ℤ} {s : Fin 18} (hr : G.Reachable v0 (x, y, s)) :
    F x y s ≤ (G.dist v0 (x, y, s) : ℤ) := by
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  have h := F_le_walk_length w
  dsimp only at h
  rw [hw] at h
  have hv0 : F v0.1 v0.2.1 v0.2.2 = 0 := F_v0
  rw [hv0, zero_add] at h
  exact h

/-! ### Section 3: Convexity bounds and decreasing neighbors -/

private def prevF (k : Fin 12) : Fin 12 := ⟨(k.val + 11) % 12, Nat.mod_lt _ (by omega)⟩
private def nextF (k : Fin 12) : Fin 12 := ⟨(k.val + 1) % 12, Nat.mod_lt _ (by omega)⟩

private def nonadjM (k j : Fin 12) : Fin 12 :=
  let dk := (j.val + 12 - k.val) % 12
  if dk = 6 then k else if dk < 6 then nextF k else prevF k

private def nonadjAl (k j : Fin 12) : ℤ :=
  let dk := (j.val + 12 - k.val) % 12
  if k.val % 2 = 0 then
    match dk with
    | 2 => 8 | 3 => 4 | 4 => 20 | 5 => 4 | 6 => 1 | 7 => 4 | 8 => 20 | 9 => 4 | 10 => 12 | _ => 0
  else
    match dk with
    | 2 => 3 | 3 => 19 | 4 => 5 | 5 => 19 | 6 => 1 | 7 => 19 | 8 => 5 | 9 => 19 | 10 => 2 | _ => 0

private def nonadjBe (k j : Fin 12) : ℤ :=
  let dk := (j.val + 12 - k.val) % 12
  if k.val % 2 = 0 then
    match dk with
    | 2 => 12 | 3 => 3 | 4 => 12 | 5 => 3 | 6 => 1 | 7 => 2 | 8 => 8 | 9 => 2 | 10 => 8 | _ => 0
  else
    match dk with
    | 2 => 2 | 3 => 8 | 4 => 2 | 5 => 8 | 6 => 1 | 7 => 12 | 8 => 3 | 9 => 12 | 10 => 3 | _ => 0

private def nonadjGa (k j : Fin 12) : ℤ :=
  let dk := (j.val + 12 - k.val) % 12
  if k.val % 2 = 0 then
    match dk with
    | 2 => 19 | 3 => 5 | 4 => 19 | 5 => 2 | 6 => 0 | 7 => 3 | 8 => 19 | 9 => 5 | 10 => 19 | _ => 0
  else
    match dk with
    | 2 => 4 | 3 => 20 | 4 => 4 | 5 => 12 | 6 => 0 | 7 => 8 | 8 => 4 | 9 => 20 | 10 => 4 | _ => 0

private lemma nonadjCert_forms_bool :
    (List.finRange 12).all (fun k =>
      (List.finRange 12).all (fun j =>
        if j == k || j == prevF k || j == nextF k then true
        else
          let m := nonadjM k j
          let al := nonadjAl k j
          let be := nonadjBe k j
          let ga := nonadjGa k j
          decide (m = prevF k ∨ m = nextF k ∨ ga = 0) &&
          decide (0 < be) && decide (0 ≤ ga) && decide (0 < al + be - ga) &&
          decide (al * formA k + be * formA j = ga * formA m) &&
          decide (al * formB k + be * formB j = ga * formB m))) = true := by
  decide

private def checkNonadjC (k : Fin 12) : Bool :=
  (List.finRange 12).all fun j =>
    if j == k || j == prevF k || j == nextF k then true
    else
      let m := nonadjM k j
      let al := nonadjAl k j
      let be := nonadjBe k j
      let ga := nonadjGa k j
      let lim := 30 * (al + be - ga) - be
      (List.finRange 18).all fun s =>
        decide (al * potC k s + be * potC j s - ga * potC m s < lim)

private lemma nonadjCert_C_bool : (List.finRange 12).all checkNonadjC = true := by decide

private lemma nonadj_le_sub_two {k j : Fin 12} {x y : ℤ} {s : Fin 18} {n : ℤ}
    (hn : 30 ≤ n) (hk : L k x y s = n)
    (hprev : L (prevF k) x y s ≤ n) (hnext : L (nextF k) x y s ≤ n)
    (hjk : j ≠ k) (hjprev : j ≠ prevF k) (hjnext : j ≠ nextF k) :
    L j x y s ≤ n - 2 := by
  have hf := nonadjCert_forms_bool
  simp only [List.all_eq_true] at hf
  have hcell := hf k (List.mem_finRange k) j (List.mem_finRange j)
  have hcond : (j == k || j == prevF k || j == nextF k) = false := by
    simp [hjk, hjprev, hjnext]
  rw [hcond] at hcell
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcell
  rcases hcell with ⟨⟨⟨⟨⟨hm, hbe⟩, hga⟩, hgap⟩, hA⟩, hB⟩
  have hc := nonadjCert_C_bool
  simp only [List.all_eq_true, checkNonadjC] at hc
  have hcs := hc k (List.mem_finRange k) j (List.mem_finRange j)
  rw [hcond] at hcs
  simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, decide_eq_true_eq] at hcs
  have hC := hcs s (List.mem_finRange s)
  have hid : nonadjAl k j * L k x y s + nonadjBe k j * L j x y s - nonadjGa k j * L (nonadjM k j) x y s =
      nonadjAl k j * potC k s + nonadjBe k j * potC j s - nonadjGa k j * potC (nonadjM k j) s := by
    simp only [L]
    linear_combination x * hA + y * hB
  have hgaLm : nonadjGa k j * L (nonadjM k j) x y s ≤ nonadjGa k j * n := by
    rcases hm with hm1 | hm2 | hga0
    · rw [hm1]; exact mul_le_mul_of_nonneg_left hprev hga
    · rw [hm2]; exact mul_le_mul_of_nonneg_left hnext hga
    · simp [hga0]
  have h1 : nonadjAl k j * n + nonadjBe k j * L j x y s ≤
      nonadjGa k j * n + (nonadjAl k j * potC k s + nonadjBe k j * potC j s - nonadjGa k j * potC (nonadjM k j) s) := by
    rw [hk] at hid; linarith
  have h2 : 30 * (nonadjAl k j + nonadjBe k j - nonadjGa k j) ≤
      n * (nonadjAl k j + nonadjBe k j - nonadjGa k j) :=
    mul_le_mul_of_nonneg_right hn (le_of_lt hgap)
  nlinarith

private def bothL1 (k : Fin 12) : ℤ := if k.val % 2 = 0 then 3 else 8
private def bothL2 (k : Fin 12) : ℤ := if k.val % 2 = 0 then 2 else 12
private def bothCk (k : Fin 12) : ℤ := if k.val % 2 = 0 then 4 else 19

private lemma bothCert_ok_bool :
    (List.finRange 12).all (fun k =>
      (List.finRange 18).all (fun s =>
        decide (0 < bothL1 k) && decide (0 ≤ bothL2 k) &&
        decide (bothL1 k + bothL2 k = bothCk k + 1) &&
        decide (bothL1 k * formA (prevF k) + bothL2 k * formA (nextF k) = bothCk k * formA k) &&
        decide (bothL1 k * formB (prevF k) + bothL2 k * formB (nextF k) = bothCk k * formB k) &&
        decide (bothL1 k + bothL2 k +
          (bothL1 k * potC (prevF k) s + bothL2 k * potC (nextF k) s - bothCk k * potC k s) < 38))) = true := by
  decide

private lemma not_both_neighbors_ge_sub_one {k : Fin 12} {x y : ℤ} {s : Fin 18}
    (h38 : 38 ≤ L k x y s) :
    L (prevF k) x y s ≤ L k x y s - 2 ∨ L (nextF k) x y s ≤ L k x y s - 2 := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2⟩
  have hall := bothCert_ok_bool
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
  rcases hall k (List.mem_finRange k) s (List.mem_finRange s) with ⟨⟨⟨⟨⟨hl1, hl2⟩, hsum⟩, hA⟩, hB⟩, hC⟩
  have hid : bothL1 k * L (prevF k) x y s + bothL2 k * L (nextF k) x y s - bothCk k * L k x y s =
      bothL1 k * potC (prevF k) s + bothL2 k * potC (nextF k) s - bothCk k * potC k s := by
    simp only [L]
    linear_combination x * hA + y * hB
  have h1' : bothL1 k * (L k x y s - 1) ≤ bothL1 k * L (prevF k) x y s :=
    mul_le_mul_of_nonneg_left (by omega) (le_of_lt hl1)
  have h2' : bothL2 k * (L k x y s - 1) ≤ bothL2 k * L (nextF k) x y s :=
    mul_le_mul_of_nonneg_left (by omega) hl2
  nlinarith

private lemma exists_edge_dec_prev_bool :
    (List.finRange 18).all (fun s =>
      (List.finRange 12).all (fun k =>
        (adjList s).any (fun e =>
          decide (formA k * e.2.1 + formB k * e.2.2 + potC k e.1 - potC k s = -1) &&
          decide (formA (prevF k) * e.2.1 + formB (prevF k) * e.2.2 +
            potC (prevF k) e.1 - potC (prevF k) s = -1)))) = true := by
  decide

private lemma exists_edge_dec_next_bool :
    (List.finRange 18).all (fun s =>
      (List.finRange 12).all (fun k =>
        (adjList s).any (fun e =>
          decide (formA k * e.2.1 + formB k * e.2.2 + potC k e.1 - potC k s = -1) &&
          decide (formA (nextF k) * e.2.1 + formB (nextF k) * e.2.2 +
            potC (nextF k) e.1 - potC (nextF k) s = -1)))) = true := by
  decide

private lemma exists_edge_dec_prev (s : Fin 18) (k : Fin 12) :
    ∃ e ∈ adjList s,
      formA k * e.2.1 + formB k * e.2.2 + potC k e.1 - potC k s = -1 ∧
      formA (prevF k) * e.2.1 + formB (prevF k) * e.2.2 +
        potC (prevF k) e.1 - potC (prevF k) s = -1 := by
  have h := exists_edge_dec_prev_bool
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h s (List.mem_finRange s) k (List.mem_finRange k)

private lemma exists_edge_dec_next (s : Fin 18) (k : Fin 12) :
    ∃ e ∈ adjList s,
      formA k * e.2.1 + formB k * e.2.2 + potC k e.1 - potC k s = -1 ∧
      formA (nextF k) * e.2.1 + formB (nextF k) * e.2.2 +
        potC (nextF k) e.1 - potC (nextF k) s = -1 := by
  have h := exists_edge_dec_next_bool
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h s (List.mem_finRange s) k (List.mem_finRange k)

private def analyticalOkAt (k : Fin 12) (x y : ℤ) (s : Fin 18) (fx : ℤ) : Bool :=
  (L k x y s == fx) &&
    (decide (L (prevF k) x y s ≤ fx - 2) || decide (L (nextF k) x y s ≤ fx - 2)) &&
    (List.finRange 12).all fun j =>
      (j == k) || (j == prevF k) || (j == nextF k) || decide (L j x y s ≤ fx - 2)

private def analyticalOk (x y : ℤ) (s : Fin 18) (fx : ℤ) : Bool :=
  (List.finRange 12).any fun k => analyticalOkAt k x y s fx

private def hasDecEdge (x y : ℤ) (s : Fin 18) (fx : ℤ) : Bool :=
  (adjList s).any fun e =>
    (List.finRange 12).all fun j => decide (L j (x + e.2.1) (y + e.2.2) e.1 ≤ fx - 1)

private def checkSmallFor (s : Fin 18) : Bool :=
  (List.range 21).all fun ix =>
    (List.range 21).all fun iy =>
      let x : ℤ := (ix : ℤ) - 10
      let y : ℤ := (iy : ℤ) - 10
      let fx := F x y s
      decide (fx ≤ 0) || decide (38 ≤ fx) || analyticalOk x y s fx || hasDecEdge x y s fx

private lemma checkSmall_0 : checkSmallFor 0 = true := by decide
private lemma checkSmall_1 : checkSmallFor 1 = true := by decide
private lemma checkSmall_2 : checkSmallFor 2 = true := by decide
private lemma checkSmall_3 : checkSmallFor 3 = true := by decide
private lemma checkSmall_4 : checkSmallFor 4 = true := by decide
private lemma checkSmall_5 : checkSmallFor 5 = true := by decide
private lemma checkSmall_6 : checkSmallFor 6 = true := by decide
private lemma checkSmall_7 : checkSmallFor 7 = true := by decide
private lemma checkSmall_8 : checkSmallFor 8 = true := by decide
private lemma checkSmall_9 : checkSmallFor 9 = true := by decide
private lemma checkSmall_10 : checkSmallFor 10 = true := by decide
private lemma checkSmall_11 : checkSmallFor 11 = true := by decide
private lemma checkSmall_12 : checkSmallFor 12 = true := by decide
private lemma checkSmall_13 : checkSmallFor 13 = true := by decide
private lemma checkSmall_14 : checkSmallFor 14 = true := by decide
private lemma checkSmall_15 : checkSmallFor 15 = true := by decide
private lemma checkSmall_16 : checkSmallFor 16 = true := by decide
private lemma checkSmall_17 : checkSmallFor 17 = true := by decide

private lemma checkSmallFor_all (s : Fin 18) : checkSmallFor s = true := by
  have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨
      s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 := by
    rcases s with ⟨v, hv⟩
    interval_cases v <;> simp
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkSmall_0
  · exact checkSmall_1
  · exact checkSmall_2
  · exact checkSmall_3
  · exact checkSmall_4
  · exact checkSmall_5
  · exact checkSmall_6
  · exact checkSmall_7
  · exact checkSmall_8
  · exact checkSmall_9
  · exact checkSmall_10
  · exact checkSmall_11
  · exact checkSmall_12
  · exact checkSmall_13
  · exact checkSmall_14
  · exact checkSmall_15
  · exact checkSmall_16
  · exact checkSmall_17

private lemma potC_5_bounds (s : Fin 18) : -4 ≤ potC 5 s ∧ potC 5 s ≤ 4 := by
  revert s; decide

private lemma potC_9_bounds (s : Fin 18) : -4 ≤ potC 9 s ∧ potC 9 s ≤ 4 := by
  revert s; decide

private lemma abs_le_of_F_le {x y : ℤ} {s : Fin 18} {m : ℤ} (hm : F x y s ≤ m) :
    -m - 4 ≤ 4 * x ∧ 4 * x ≤ m + 4 ∧ -m - 4 ≤ 4 * y ∧ 4 * y ≤ m + 4 := by
  have h5 := le_trans (L_le_F 5 x y s) hm
  have h11 := le_trans (L_le_F 11 x y s) hm
  have h9 := le_trans (L_le_F 9 x y s) hm
  have h3 := le_trans (L_le_F 3 x y s) hm
  have h5o := L_opp_add 5 x y s; change L 5 x y s + L 11 x y s = 0 at h5o
  have h3o := L_opp_add 3 x y s; change L 3 x y s + L 9 x y s = 0 at h3o
  have hc5 := potC_5_bounds s
  have hc9 := potC_9_bounds s
  have hL5 : L 5 x y s = 4 * x + potC 5 s := by change 4 * x + 0 * y + potC 5 s = _; ring
  have hL9 : L 9 x y s = 4 * y + potC 9 s := by change 0 * x + 4 * y + potC 9 s = _; ring
  omega

private lemma exists_dec_of_analytical {x y : ℤ} {s : Fin 18} {k : Fin 12}
    (hk : L k x y s = F x y s)
    (hadj : L (prevF k) x y s ≤ F x y s - 2 ∨ L (nextF k) x y s ≤ F x y s - 2)
    (hna : ∀ j : Fin 12, j ≠ k → j ≠ prevF k → j ≠ nextF k → L j x y s ≤ F x y s - 2) :
    ∃ u : ℤ × ℤ × Fin 18, G.Adj (x, y, s) u ∧ F u.1 u.2.1 u.2.2 < F x y s := by
  have hle : ∀ j : Fin 12, L j x y s ≤ F x y s := fun j => L_le_F j x y s
  rcases hadj with hprev_lt | hnext_lt
  · obtain ⟨e, he, hdk, hdn⟩ := exists_edge_dec_next s k
    refine ⟨(x + e.2.1, y + e.2.2, e.1),
      G_adj_iff.mpr ⟨(s, e), (mem_E_iff s e).mpr he, rfl, rfl, rfl, rfl⟩, ?_⟩
    have hFlt : F (x + e.2.1) (y + e.2.2) e.1 ≤ F x y s - 1 := by
      rw [F_le_iff]
      intro j
      have hstep : L j (x + e.2.1) (y + e.2.2) e.1 =
          L j x y s + (formA j * e.2.1 + formB j * e.2.2 + potC j e.1 - potC j s) := by
        simp only [L]; ring
      rw [hstep]
      by_cases hjk : j = k
      · subst hjk; rw [hdk]; omega
      · by_cases hjn : j = nextF k
        · subst hjn; rw [hdn]; have := hle (nextF k); omega
        · by_cases hjp : j = prevF k
          · subst hjp; have := edge_delta_le_one s e he (prevF k); omega
          · have := hna j hjk hjp hjn
            have hlip := edge_delta_le_one s e he j
            omega
    dsimp only; omega
  · obtain ⟨e, he, hdk, hdp⟩ := exists_edge_dec_prev s k
    refine ⟨(x + e.2.1, y + e.2.2, e.1),
      G_adj_iff.mpr ⟨(s, e), (mem_E_iff s e).mpr he, rfl, rfl, rfl, rfl⟩, ?_⟩
    have hFlt : F (x + e.2.1) (y + e.2.2) e.1 ≤ F x y s - 1 := by
      rw [F_le_iff]
      intro j
      have hstep : L j (x + e.2.1) (y + e.2.2) e.1 =
          L j x y s + (formA j * e.2.1 + formB j * e.2.2 + potC j e.1 - potC j s) := by
        simp only [L]; ring
      rw [hstep]
      by_cases hjk : j = k
      · subst hjk; rw [hdk]; omega
      · by_cases hjp : j = prevF k
        · subst hjp; rw [hdp]; have := hle (prevF k); omega
        · by_cases hjn : j = nextF k
          · subst hjn; have := edge_delta_le_one s e he (nextF k); omega
          · have := hna j hjk hjp hjn
            have hlip := edge_delta_le_one s e he j
            omega
    dsimp only; omega

private lemma exists_dec_neighbor (x y : ℤ) (s : Fin 18) (hpos : 0 < F x y s) :
    ∃ u : ℤ × ℤ × Fin 18, G.Adj (x, y, s) u ∧ F u.1 u.2.1 u.2.2 < F x y s := by
  by_cases h38 : 38 ≤ F x y s
  · obtain ⟨k, hk⟩ := exists_L_eq_F x y s
    refine exists_dec_of_analytical hk ?_ ?_
    · rw [← hk]; exact not_both_neighbors_ge_sub_one (hk.symm ▸ h38)
    · intro j hjk hjp hjn
      exact nonadj_le_sub_two (n := F x y s) (by omega) hk (L_le_F _ x y s) (L_le_F _ x y s) hjk hjp hjn
  · have hbox := abs_le_of_F_le (x := x) (y := y) (s := s) (m := 37) (by omega)
    have hix : (x + 10).toNat ∈ List.range 21 := by rw [List.mem_range]; omega
    have hiy : (y + 10).toNat ∈ List.range 21 := by rw [List.mem_range]; omega
    have hcs := checkSmallFor_all s
    simp only [checkSmallFor, List.all_eq_true] at hcs
    have hcell := hcs (x + 10).toNat hix (y + 10).toNat hiy
    have hx_eq : ((x + 10).toNat : ℤ) - 10 = x := by omega
    have hy_eq : ((y + 10).toNat : ℤ) - 10 = y := by omega
    rw [hx_eq, hy_eq] at hcell
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hcell
    have hcell' : analyticalOk x y s (F x y s) = true ∨ hasDecEdge x y s (F x y s) = true := by
      rcases hcell with ((h1 | h2) | h3) | h4
      · omega
      · omega
      · exact Or.inl h3
      · exact Or.inr h4
    rcases hcell' with han | hdec
    · simp only [analyticalOk, analyticalOkAt, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at han
      obtain ⟨k, _, ⟨⟨hk, hadj⟩, hna⟩⟩ := han
      refine exists_dec_of_analytical hk hadj ?_
      intro j hjk hjp hjn
      have hj := hna j (List.mem_finRange j)
      rcases hj with ((h1 | h2) | h3) | h4
      · exact absurd h1 hjk
      · exact absurd h2 hjp
      · exact absurd h3 hjn
      · exact h4
    · simp only [hasDecEdge, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at hdec
      obtain ⟨e, he, hall⟩ := hdec
      refine ⟨(x + e.2.1, y + e.2.2, e.1),
        G_adj_iff.mpr ⟨(s, e), (mem_E_iff s e).mpr he, rfl, rfl, rfl, rfl⟩, ?_⟩
      have hFle : F (x + e.2.1) (y + e.2.2) e.1 ≤ F x y s - 1 := by
        rw [F_le_iff]
        intro j
        exact hall j (List.mem_finRange j)
      dsimp only; omega

private lemma exists_walk_le_F (d : ℕ) :
    ∀ (x y : ℤ) (s : Fin 18), F x y s = d → ∃ w : G.Walk v0 (x, y, s), w.length ≤ d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro x y s hF
    cases d with
    | zero =>
      have h0 := (F_eq_zero_iff x y s).mp hF
      rcases h0 with ⟨rfl, rfl, rfl⟩
      exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
    | succ d =>
      obtain ⟨⟨x', y', s'⟩, hadj, hlt⟩ := exists_dec_neighbor x y s (by omega)
      dsimp only at hlt
      have hnn := F_nonneg x' y' s'
      set d' := (F x' y' s').toNat
      have hd' : d' < d + 1 := by omega
      have hFd' : F x' y' s' = d' := by omega
      obtain ⟨w, hw⟩ := ih d' hd' x' y' s' hFd'
      refine ⟨w.append (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil), ?_⟩
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil]
      omega

private lemma G_dist_eq_F (x y : ℤ) (s : Fin 18) :
    G.dist v0 (x, y, s) = (F x y s).toNat := by
  have hnn := F_nonneg x y s
  have hFd : F x y s = ((F x y s).toNat : ℤ) := (Int.toNat_of_nonneg hnn).symm
  obtain ⟨w, hw⟩ := exists_walk_le_F (F x y s).toNat x y s hFd
  have hreach : G.Reachable v0 (x, y, s) := ⟨w⟩
  have hle : G.dist v0 (x, y, s) ≤ (F x y s).toNat := le_trans (SimpleGraph.dist_le w) hw
  have hge : F x y s ≤ (G.dist v0 (x, y, s) : ℤ) := F_le_dist hreach
  have hge' : (F x y s).toNat ≤ G.dist v0 (x, y, s) := by
    rw [hFd] at hge
    exact Int.ofNat_le.mp hge
  exact Nat.le_antisymm hle hge'

/-! ### Section 4: Computable 1D facet parameterization and exact count `a n = aFast n` -/

private def facetGcd (k : Fin 12) : ℤ := if k.val % 2 = 0 then 1 else 4
private def facetDNext (k : Fin 12) : ℤ := if k.val % 2 = 0 then 12 else 2
private def facetDPrev (k : Fin 12) : ℤ := if k.val % 2 = 0 then 8 else 3

private def bezU (k : Fin 12) : ℤ :=
  match k.val with
  | 0 => -1 | 1 => -1 | 2 => -2 | 3 => 0 | 4 => -1 | 5 => 1
  | 6 => 1  | 7 => 1  | 8 => 2  | 9 => 0 | 10 => 1 | _ => -1

private def bezW (k : Fin 12) : ℤ :=
  match k.val with
  | 0 => 2  | 1 => 0  | 2 => 1  | 3 => -1 | 4 => -1 | 5 => 0
  | 6 => -2 | 7 => 0  | 8 => -1 | 9 => 1  | 10 => 1 | _ => 0

private def primX (k : Fin 12) : ℤ :=
  match k.val with
  | 0 => 2  | 1 => 1  | 2 => 5  | 3 => 1  | 4 => 3  | 5 => 0
  | 6 => -2 | 7 => -1 | 8 => -5 | 9 => -1 | 10 => -3 | _ => 0

private def primY (k : Fin 12) : ℤ :=
  match k.val with
  | 0 => -5 | 1 => -1 | 2 => -3 | 3 => 0  | 4 => 2  | 5 => 1
  | 6 => 5  | 7 => 1  | 8 => 3  | 9 => 0  | 10 => -2 | _ => -1

private def vertX (k : Fin 12) : ℤ :=
  match k.val with
  | 0 => -6 | 1 => -4 | 2 => -3 | 3 => 2  | 4 => 3  | 5 => 6
  | 6 => 6  | 7 => 4  | 8 => 3  | 9 => -2 | 10 => -3 | _ => -6

private def vertY (k : Fin 12) : ℤ :=
  match k.val with
  | 0 => 3  | 1 => -2 | 2 => -3 | 3 => -6 | 4 => -6 | 5 => -4
  | 6 => -3 | 7 => 2  | 8 => 3  | 9 => 6  | 10 => 6 | _ => 4

private lemma facet_geom_ok (k : Fin 12) :
    formA k * bezU k + formB k * bezW k = facetGcd k ∧
    formA k * primX k + formB k * primY k = 0 ∧
    formA (nextF k) * primX k + formB (nextF k) * primY k = facetDNext k ∧
    formA (prevF k) * primX k + formB (prevF k) * primY k = -facetDPrev k ∧
    formA k * vertX k + formB k * vertY k = 24 ∧
    formA (prevF k) * vertX k + formB (prevF k) * vertY k = 24 ∧
    formA (nextF k) * vertX k + formB (nextF k) * vertY k = 24 - facetDNext k ∧
    (∀ j : Fin 12, formA j * vertX k + formB j * vertY k ≤ 24) := by
  revert k; decide

private lemma facet_div_param (k : Fin 12) :
    (formA k / facetGcd k) * facetGcd k = formA k ∧
    (formB k / facetGcd k) * facetGcd k = formB k ∧
    primX k = -(formB k / facetGcd k) ∧
    primY k = formA k / facetGcd k ∧
    (formA k / facetGcd k) * bezU k + (formB k / facetGcd k) * bezW k = 1 := by
  revert k; decide

private lemma prim_ne_zero (k : Fin 12) : primX k ≠ 0 ∨ primY k ≠ 0 := by revert k; decide
private lemma nextF_ne_self (k : Fin 12) : nextF k ≠ k := by revert k; decide
private lemma prevF_ne_self (k : Fin 12) : prevF k ≠ k := by revert k; decide
private lemma bothCert_q_bound (k : Fin 12) (s : Fin 18) :
    bothL1 k + bothL2 k * facetDNext k +
      (bothL1 k * potC (prevF k) s + bothL2 k * potC (nextF k) s - bothCk k * potC k s) < 54 := by
  revert k s; decide

private def inFacet (k : Fin 12) (s : Fin 18) (n : ℕ) (x y : ℤ) : Prop :=
  L k x y s = n ∧ (∀ j : Fin 12, j < k → L j x y s < n) ∧ (∀ j : Fin 12, k < j → L j x y s ≤ n)

private def inFacetBool (k : Fin 12) (s : Fin 18) (n : ℕ) (x y : ℤ) : Bool :=
  (L k x y s == (n : ℤ)) &&
    (List.finRange 12).all fun j =>
      if j.val < k.val then decide (L j x y s < (n : ℤ))
      else if k.val < j.val then decide (L j x y s ≤ (n : ℤ))
      else true

private lemma inFacetBool_iff (k : Fin 12) (s : Fin 18) (n : ℕ) (x y : ℤ) :
    inFacetBool k s n x y = true ↔ inFacet k s n x y := by
  simp only [inFacetBool, inFacet, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j hjk => ?_, fun j hkj => ?_⟩
    · have hj := h2 j (List.mem_finRange j)
      rw [if_pos (show j.val < k.val from hjk)] at hj
      exact of_decide_eq_true hj
    · have hj := h2 j (List.mem_finRange j)
      rw [if_neg (show ¬ j.val < k.val from not_lt_of_gt hkj),
        if_pos (show k.val < j.val from hkj)] at hj
      exact of_decide_eq_true hj
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun j _ => ?_⟩
    split_ifs with hjk hkj
    · exact decide_eq_true (h2 j hjk)
    · exact decide_eq_true (h3 j hkj)
    · rfl

private def baseX (k : Fin 12) (s : Fin 18) (n : ℕ) : ℤ :=
  (((n : ℤ) - potC k s) / facetGcd k) * bezU k

private def baseY (k : Fin 12) (s : Fin 18) (n : ℕ) : ℤ :=
  (((n : ℤ) - potC k s) / facetGcd k) * bezW k

private def tHi (k : Fin 12) (s : Fin 18) (n : ℕ) : ℤ :=
  ((n : ℤ) - L (nextF k) (baseX k s n) (baseY k s n) s) / facetDNext k

private def tLo (k : Fin 12) (s : Fin 18) (n : ℕ) : ℤ :=
  -(((n : ℤ) - L (prevF k) (baseX k s n) (baseY k s n) s) / facetDPrev k)

private def paramX (k : Fin 12) (s : Fin 18) (n : ℕ) (t : ℤ) : ℤ :=
  baseX k s n + t * primX k

private def paramY (k : Fin 12) (s : Fin 18) (n : ℕ) (t : ℤ) : ℤ :=
  baseY k s n + t * primY k

private def intRange (lo hi : ℤ) : List ℤ :=
  (List.range ((hi - lo + 1).toNat)).map fun (i : ℕ) => lo + (i : ℤ)

private lemma mem_intRange_iff {lo hi t : ℤ} :
    t ∈ intRange lo hi ↔ lo ≤ t ∧ t ≤ hi := by
  simp only [intRange, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi', rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨(t - lo).toNat, ?_, ?_⟩ <;> omega

private lemma intRange_nodup (lo hi : ℤ) : (intRange lo hi).Nodup := by
  unfold intRange
  refine List.Nodup.map ?_ List.nodup_range
  intro a b hab
  dsimp only at hab
  omega

private def facetList (k : Fin 12) (s : Fin 18) (n : ℕ) : List ℤ :=
  if ((n : ℤ) - potC k s) % facetGcd k = 0 then
    (intRange (tLo k s n) (tHi k s n)).filter fun t =>
      inFacetBool k s n (paramX k s n t) (paramY k s n t)
  else []

private lemma facetList_nodup (k : Fin 12) (s : Fin 18) (n : ℕ) : (facetList k s n).Nodup := by
  unfold facetList
  split_ifs
  · exact (intRange_nodup _ _).filter _
  · exact List.nodup_nil

private def facetCount (k : Fin 12) (s : Fin 18) (n : ℕ) : ℕ :=
  (facetList k s n).length

private lemma param_L_k {k : Fin 12} {s : Fin 18} {n : ℕ}
    (hdiv : ((n : ℤ) - potC k s) % facetGcd k = 0) (t : ℤ) :
    L k (paramX k s n t) (paramY k s n t) s = n := by
  have hg := facet_geom_ok k
  have h1 := hg.1
  have h2 := hg.2.1
  have hq : facetGcd k * (((n : ℤ) - potC k s) / facetGcd k) = (n : ℤ) - potC k s := by
    have := Int.mul_ediv_add_emod ((n : ℤ) - potC k s) (facetGcd k)
    linarith
  simp only [L, paramX, paramY, baseX, baseY]
  linear_combination (((n : ℤ) - potC k s) / facetGcd k) * h1 + t * h2 + hq

private lemma param_L_next (k : Fin 12) (s : Fin 18) (n : ℕ) (t : ℤ) :
    L (nextF k) (paramX k s n t) (paramY k s n t) s =
      L (nextF k) (baseX k s n) (baseY k s n) s + t * facetDNext k := by
  have h := (facet_geom_ok k).2.2.1
  simp only [L, paramX, paramY]
  linear_combination t * h

private lemma param_L_prev (k : Fin 12) (s : Fin 18) (n : ℕ) (t : ℤ) :
    L (prevF k) (paramX k s n t) (paramY k s n t) s =
      L (prevF k) (baseX k s n) (baseY k s n) s - t * facetDPrev k := by
  have h := (facet_geom_ok k).2.2.2.1
  simp only [L, paramX, paramY]
  linear_combination t * h

private lemma param_inj {k : Fin 12} {s : Fin 18} {n : ℕ} {t₁ t₂ : ℤ}
    (hx : paramX k s n t₁ = paramX k s n t₂) (hy : paramY k s n t₁ = paramY k s n t₂) :
    t₁ = t₂ := by
  have h1 : (t₁ - t₂) * primX k = 0 := by simp only [paramX] at hx; linarith
  have h2 : (t₁ - t₂) * primY k = 0 := by simp only [paramY] at hy; linarith
  rcases prim_ne_zero k with hpx | hpy
  · have := mul_eq_zero.mp h1; omega
  · have := mul_eq_zero.mp h2; omega

private lemma param_surj {k : Fin 12} {s : Fin 18} {n : ℕ} {x y : ℤ}
    (hLk : L k x y s = n) :
    ((n : ℤ) - potC k s) % facetGcd k = 0 ∧
      ∃ t : ℤ, paramX k s n t = x ∧ paramY k s n t = y := by
  have hp := facet_div_param k
  rcases hp with ⟨hA, hB, hpx, hpy, hbez⟩
  have hU : (n : ℤ) - potC k s = facetGcd k * ((formA k / facetGcd k) * x + (formB k / facetGcd k) * y) := by
    simp only [L] at hLk
    linear_combination -hLk - x * hA - y * hB
  have hdiv : ((n : ℤ) - potC k s) % facetGcd k = 0 := by
    rw [hU]; exact Int.mul_emod_right _ _
  have hq : ((n : ℤ) - potC k s) / facetGcd k = (formA k / facetGcd k) * x + (formB k / facetGcd k) * y := by
    have hg0 : facetGcd k ≠ 0 := by simp only [facetGcd]; split_ifs <;> omega
    rw [hU, Int.mul_ediv_cancel_left _ hg0]
  refine ⟨hdiv, bezU k * y - bezW k * x, ?_, ?_⟩
  · simp only [paramX, baseX, hq, hpx]
    linear_combination x * hbez
  · simp only [paramY, baseY, hq, hpy]
    linear_combination y * hbez

private lemma inFacet_iff_mem_facetList {k : Fin 12} {s : Fin 18} {n : ℕ} {x y : ℤ} :
    inFacet k s n x y ↔
      ∃ t ∈ facetList k s n, paramX k s n t = x ∧ paramY k s n t = y := by
  constructor
  · intro hf
    obtain ⟨hdiv, t, hx, hy⟩ := param_surj hf.1
    refine ⟨t, ?_, hx, hy⟩
    simp only [facetList, hdiv, ↓reduceIte, List.mem_filter, mem_intRange_iff, inFacetBool_iff]
    have hle_all : ∀ j : Fin 12, L j x y s ≤ n := by
      intro j
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · exact le_of_lt (hf.2.1 j hlt)
      · exact le_of_eq hf.1
      · exact hf.2.2 j hgt
    have hnext_le : L (nextF k) (paramX k s n t) (paramY k s n t) s ≤ n := by
      rw [hx, hy]; exact hle_all (nextF k)
    have hprev_le : L (prevF k) (paramX k s n t) (paramY k s n t) s ≤ n := by
      rw [hx, hy]; exact hle_all (prevF k)
    rw [param_L_next] at hnext_le
    rw [param_L_prev] at hprev_le
    have hdn : 0 < facetDNext k := by simp [facetDNext]; split_ifs <;> omega
    have hdp : 0 < facetDPrev k := by simp [facetDPrev]; split_ifs <;> omega
    have ht_hi : t ≤ tHi k s n := by
      simp only [tHi]
      exact (Int.le_ediv_iff_mul_le hdn).mpr (by linarith)
    have ht_lo : tLo k s n ≤ t := by
      simp only [tLo]
      have : -t ≤ ((n : ℤ) - L (prevF k) (baseX k s n) (baseY k s n) s) / facetDPrev k :=
        (Int.le_ediv_iff_mul_le hdp).mpr (by linarith)
      omega
    exact ⟨⟨ht_lo, ht_hi⟩, hx.symm ▸ hy.symm ▸ hf⟩
  · rintro ⟨t, ht, rfl, rfl⟩
    simp only [facetList] at ht
    split_ifs at ht with hdiv
    · exact (inFacetBool_iff k s n _ _).mp (List.mem_filter.mp ht).2
    · exact False.elim (List.not_mem_nil ht)

private def allVerticesAt (n : ℕ) : Finset (ℤ × ℤ × Fin 18) :=
  (Finset.univ : Finset (Fin 18)).biUnion fun s =>
    (Finset.univ : Finset (Fin 12)).biUnion fun k =>
      (facetList k s n).toFinset.image fun t => (paramX k s n t, paramY k s n t, s)

private lemma mem_allVerticesAt_iff (n : ℕ) (v : ℤ × ℤ × Fin 18) :
    v ∈ allVerticesAt n ↔ G.dist v0 v = n := by
  rcases v with ⟨x, y, s⟩
  rw [G_dist_eq_F]
  have hnn := F_nonneg x y s
  have hF_iff : (F x y s).toNat = n ↔ F x y s = n := by omega
  rw [hF_iff]
  simp only [allVerticesAt, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    List.mem_toFinset, Prod.mk.injEq]
  constructor
  · rintro ⟨s', k, t, ht, hx, hy, hs⟩
    subst hs
    have hf : inFacet k s' n x y := inFacet_iff_mem_facetList.mpr ⟨t, ht, hx, hy⟩
    have hle : F x y s' ≤ n := by
      rw [F_le_iff]
      intro j
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · exact le_of_lt (hf.2.1 j hlt)
      · exact le_of_eq hf.1
      · exact hf.2.2 j hgt
    have hge : (n : ℤ) ≤ F x y s' := hf.1 ▸ L_le_F k x y s'
    omega
  · intro hF
    have hex : ∃ k : Fin 12, L k x y s = n := by
      obtain ⟨k, hk⟩ := exists_L_eq_F x y s
      exact ⟨k, hk.trans hF⟩
    classical
    let S := (Finset.univ : Finset (Fin 12)).filter fun k => L k x y s = n
    have hSne : S.Nonempty := by
      obtain ⟨k, hk⟩ := hex
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let k0 : Fin 12 := S.min' hSne
    have hk0_eq : L k0 x y s = n := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hle_all : ∀ j : Fin 12, L j x y s ≤ n := fun j => hF ▸ L_le_F j x y s
    have hf : inFacet k0 s n x y := by
      refine ⟨hk0_eq, ?_, fun j _ => hle_all j⟩
      intro j hjk
      have hjle := hle_all j
      have hjne : L j x y s ≠ n := by
        intro hjeq
        have hjmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjeq⟩
        exact not_lt_of_ge (Finset.min'_le S j hjmem) hjk
      omega
    obtain ⟨t, ht, hx, hy⟩ := inFacet_iff_mem_facetList.mp hf
    exact ⟨s, k0, t, ht, hx, hy, rfl⟩

private def aFast (n : ℕ) : ℕ :=
  ((List.finRange 18).map fun s => ((List.finRange 12).map fun k => facetCount k s n).sum).sum

private lemma aFast_eq_sum (n : ℕ) :
    aFast n = ∑ s : Fin 18, ∑ k : Fin 12, facetCount k s n := by
  unfold aFast
  rw [← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Fin.sum_univ_def]

private lemma a_eq_aFast (n : ℕ) : a n = aFast n := by
  rw [aFast_eq_sum]
  have hset : {v : ℤ × ℤ × Fin 18 | G.dist v0 v = n} = (allVerticesAt n : Set (ℤ × ℤ × Fin 18)) := by
    ext v; exact (mem_allVerticesAt_iff n v).symm
  rw [a, hset, Set.ncard_coe_finset]
  unfold allVerticesAt
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.card_image_of_injOn]
      · rw [List.toFinset_card_of_nodup (facetList_nodup k s n)]; rfl
      · intro t₁ _ t₂ _ heq
        exact param_inj (congrArg Prod.fst heq) (congrArg (fun p => p.2.1) heq)
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨x, y, s'⟩ h1 h2
      simp only [Finset.mem_image, List.mem_toFinset, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨t₁, ht₁, hx₁, hy₁, rfl⟩
      rcases h2 with ⟨t₂, ht₂, hx₂, hy₂, _⟩
      have hf1 := inFacet_iff_mem_facetList.mpr ⟨t₁, ht₁, hx₁, hy₁⟩
      have hf2 := inFacet_iff_mem_facetList.mpr ⟨t₂, ht₂, hx₂, hy₂⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hf1.1; have := hf2.2.1 k₁ hlt; omega
      · have := hf2.1; have := hf1.2.1 k₂ hgt; omega
  · intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨x, y, s'⟩ h1 h2
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      List.mem_toFinset, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨_, _, _, _, _, rfl⟩
    rcases h2 with ⟨_, _, _, _, _, hs⟩
    exact hne hs.symm

/-! ### Section 5: The +24 facet-shift bijection for `n ≥ 30` -/

private lemma facet_shift_bijection (k : Fin 12) (s : Fin 18) (n : ℕ) (hn : 30 ≤ n) :
    facetCount k s (n + 24) =
      facetCount k s n + if ((n : ℤ) - potC k s) % facetGcd k = 0 then 1 else 0 := by
  have hmod24 : (((n + 24 : ℕ) : ℤ) - potC k s) % facetGcd k =
      ((n : ℤ) - potC k s) % facetGcd k := by
    have h24 : (24 : ℤ) % facetGcd k = 0 := by revert k; decide
    push_cast
    have : (n : ℤ) + 24 - potC k s = ((n : ℤ) - potC k s) + 24 := by ring
    rw [this, Int.add_emod, h24, add_zero, Int.emod_emod]
  by_cases hdiv : ((n : ℤ) - potC k s) % facetGcd k = 0
  · simp only [hdiv, ↓reduceIte]
    have hdiv24 : (((n + 24 : ℕ) : ℤ) - potC k s) % facetGcd k = 0 := hmod24.trans hdiv
    let Sn : Finset (ℤ × ℤ) :=
      (facetList k s n).toFinset.image fun t => (paramX k s n t, paramY k s n t)
    let Sn24 : Finset (ℤ × ℤ) :=
      (facetList k s (n + 24)).toFinset.image fun t => (paramX k s (n + 24) t, paramY k s (n + 24) t)
    have hcard_n : Sn.card = facetCount k s n := by
      rw [Finset.card_image_of_injOn]
      · rw [List.toFinset_card_of_nodup (facetList_nodup k s n)]; rfl
      · intro t₁ _ t₂ _ heq; exact param_inj (congrArg Prod.fst heq) (congrArg Prod.snd heq)
    have hcard_n24 : Sn24.card = facetCount k s (n + 24) := by
      rw [Finset.card_image_of_injOn]
      · rw [List.toFinset_card_of_nodup (facetList_nodup k s (n + 24))]; rfl
      · intro t₁ _ t₂ _ heq; exact param_inj (congrArg Prod.fst heq) (congrArg Prod.snd heq)
    have hmem_Sn : ∀ p : ℤ × ℤ, p ∈ Sn ↔ inFacet k s n p.1 p.2 := by
      intro ⟨x, y⟩
      simp only [Sn, Finset.mem_image, List.mem_toFinset, Prod.mk.injEq]
      exact inFacet_iff_mem_facetList.symm
    have hmem_Sn24 : ∀ p : ℤ × ℤ, p ∈ Sn24 ↔ inFacet k s (n + 24) p.1 p.2 := by
      intro ⟨x, y⟩
      simp only [Sn24, Finset.mem_image, List.mem_toFinset, Prod.mk.injEq]
      exact inFacet_iff_mem_facetList.symm
    let δR : ℤ := if nextF k < k then 1 else 0
    let M : ℤ := (n : ℤ) + 24 - δR
    let tq : ℤ := (M - L (nextF k) (baseX k s (n + 24)) (baseY k s (n + 24)) s) / facetDNext k
    let q : ℤ × ℤ := (paramX k s (n + 24) tq, paramY k s (n + 24) tq)
    have hdn : 0 < facetDNext k := by simp [facetDNext]; split_ifs <;> omega
    have hLq_k : L k q.1 q.2 s = (n + 24 : ℕ) := param_L_k hdiv24 tq
    have hLq_next_bounds : M - facetDNext k < L (nextF k) q.1 q.2 s ∧ L (nextF k) q.1 q.2 s ≤ M := by
      have hLn := param_L_next k s (n + 24) tq
      have hdiv_mod := Int.mul_ediv_add_emod
        (M - L (nextF k) (baseX k s (n + 24)) (baseY k s (n + 24)) s) (facetDNext k)
      have hmod_nn := Int.emod_nonneg
        (M - L (nextF k) (baseX k s (n + 24)) (baseY k s (n + 24)) s) (ne_of_gt hdn)
      have hmod_lt := Int.emod_lt_of_pos
        (M - L (nextF k) (baseX k s (n + 24)) (baseY k s (n + 24)) s) hdn
      have hmul : tq * facetDNext k = facetDNext k * tq := mul_comm _ _
      change L (nextF k) (paramX k s (n + 24) tq) (paramY k s (n + 24) tq) s = _ at hLn
      dsimp only [q, tq] at hLn hmul ⊢
      omega
    have hLq_prev_lt : L (prevF k) q.1 q.2 s < (n + 24 : ℕ) := by
      have hall := bothCert_ok_bool
      simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
      rcases hall k (List.mem_finRange k) s (List.mem_finRange s) with ⟨⟨⟨⟨⟨hl1, hl2⟩, hsum⟩, hA⟩, hB⟩, _⟩
      have hbound := bothCert_q_bound k s
      have hid : bothL1 k * L (prevF k) q.1 q.2 s + bothL2 k * L (nextF k) q.1 q.2 s -
          bothCk k * L k q.1 q.2 s =
          bothL1 k * potC (prevF k) s + bothL2 k * potC (nextF k) s - bothCk k * potC k s := by
        simp only [L]; linear_combination q.1 * hA + q.2 * hB
      have hln_ge : (n : ℤ) + 24 - facetDNext k ≤ L (nextF k) q.1 q.2 s := by
        dsimp only [M, δR] at hLq_next_bounds; split_ifs at hLq_next_bounds <;> omega
      have h1 : bothL2 k * ((n : ℤ) + 24 - facetDNext k) ≤ bothL2 k * L (nextF k) q.1 q.2 s :=
        mul_le_mul_of_nonneg_left hln_ge hl2
      push_cast at hLq_k ⊢
      nlinarith
    have hq_in : q ∈ Sn24 := by
      rw [hmem_Sn24]
      refine ⟨hLq_k, ?_, ?_⟩
      · intro j hjk
        by_cases hjp : j = prevF k
        · subst hjp; exact hLq_prev_lt
        · by_cases hjn : j = nextF k
          · subst hjn
            dsimp only [M, δR] at hLq_next_bounds
            rw [if_pos hjk] at hLq_next_bounds
            push_cast; omega
          · have hna := nonadj_le_sub_two (n := (n + 24 : ℕ)) (by omega) hLq_k
              (le_of_lt hLq_prev_lt)
              (by dsimp only [M, δR] at hLq_next_bounds; split_ifs at hLq_next_bounds <;> push_cast <;> omega)
              (ne_of_lt hjk) hjp hjn
            omega
      · intro j hkj
        by_cases hjp : j = prevF k
        · subst hjp; exact le_of_lt hLq_prev_lt
        · by_cases hjn : j = nextF k
          · subst hjn
            dsimp only [M, δR] at hLq_next_bounds
            rw [if_neg (not_lt_of_gt hkj)] at hLq_next_bounds
            push_cast; omega
          · have hna := nonadj_le_sub_two (n := (n + 24 : ℕ)) (by omega) hLq_k
              (le_of_lt hLq_prev_lt)
              (by dsimp only [M, δR] at hLq_next_bounds; split_ifs at hLq_next_bounds <;> push_cast <;> omega)
              (ne_of_gt hkj) hjp hjn
            omega
    let shift : ℤ × ℤ → ℤ × ℤ := fun p => (p.1 + vertX k, p.2 + vertY k)
    have hshift_L : ∀ j : Fin 12, ∀ x y : ℤ,
        L j (x + vertX k) (y + vertY k) s = L j x y s + (formA j * vertX k + formB j * vertY k) := by
      intro j x y; simp only [L]; ring
    have hq_not_mem : q ∉ Sn.image shift := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨p, hp, hpq⟩
      have hpf := (hmem_Sn p).mp hp
      have hLnext_p : L (nextF k) p.1 p.2 s ≤ (n : ℤ) - δR := by
        dsimp only [δR]
        split_ifs with hlt
        · have := hpf.2.1 (nextF k) hlt; omega
        · have hgt : k < nextF k := lt_of_le_of_ne (not_lt.mp hlt) (nextF_ne_self k).symm
          have := hpf.2.2 (nextF k) hgt; omega
      have hstep := hshift_L (nextF k) p.1 p.2
      have hgn := (facet_geom_ok k).2.2.2.2.2.2.1
      have hqx : p.1 + vertX k = q.1 := congrArg Prod.fst hpq
      have hqy : p.2 + vertY k = q.2 := congrArg Prod.snd hpq
      rw [hqx, hqy, hgn] at hstep
      dsimp only [M] at hLq_next_bounds
      omega
    have hSn24_eq : Sn24 = insert q (Sn.image shift) := by
      ext p
      rw [hmem_Sn24, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hp24
        by_cases hhi : M - facetDNext k < L (nextF k) p.1 p.2 s
        · left
          obtain ⟨_, tp, hpx, hpy⟩ := param_surj hp24.1
          have hLn_p := param_L_next k s (n + 24) tp
          rw [hpx, hpy] at hLn_p
          have hLp_le_M : L (nextF k) p.1 p.2 s ≤ M := by
            dsimp only [M, δR]
            split_ifs with hlt
            · have := hp24.2.1 (nextF k) hlt; push_cast at this; omega
            · have hgt : k < nextF k := lt_of_le_of_ne (not_lt.mp hlt) (nextF_ne_self k).symm
              have := hp24.2.2 (nextF k) hgt; push_cast at this; omega
          have htp_eq : tp = tq := by
            have h1 : tp * facetDNext k ≤ M - L (nextF k) (baseX k s (n + 24)) (baseY k s (n + 24)) s := by
              linarith
            have h2 : M - L (nextF k) (baseX k s (n + 24)) (baseY k s (n + 24)) s < (tp + 1) * facetDNext k := by
              linarith
            have hle1 : tp ≤ tq := (Int.le_ediv_iff_mul_le hdn).mpr h1
            have hlt2 : tq < tp + 1 := (Int.ediv_lt_iff_lt_mul hdn).mpr h2
            omega
          ext
          · exact hpx.symm.trans (by rw [htp_eq])
          · exact hpy.symm.trans (by rw [htp_eq])
        · right
          refine ⟨(p.1 - vertX k, p.2 - vertY k), ?_, by ext <;> simp [shift]⟩
          rw [hmem_Sn]
          dsimp only
          have hsh : ∀ j : Fin 12, L j (p.1 - vertX k) (p.2 - vertY k) s =
              L j p.1 p.2 s - (formA j * vertX k + formB j * vertY k) := by
            intro j; simp only [L]; ring
          have hLk_p : L k (p.1 - vertX k) (p.2 - vertY k) s = n := by
            rw [hsh k, hp24.1, (facet_geom_ok k).2.2.2.2.1]; push_cast; omega
          have hLprev_p : L (prevF k) (p.1 - vertX k) (p.2 - vertY k) s ≤
              (n : ℤ) - if prevF k < k then 1 else 0 := by
            rw [hsh (prevF k), (facet_geom_ok k).2.2.2.2.2.1]
            split_ifs with hlt
            · have := hp24.2.1 (prevF k) hlt; push_cast at this; omega
            · have hgt : k < prevF k := lt_of_le_of_ne (not_lt.mp hlt) (prevF_ne_self k).symm
              have := hp24.2.2 (prevF k) hgt; push_cast at this; omega
          have hLnext_p : L (nextF k) (p.1 - vertX k) (p.2 - vertY k) s ≤ (n : ℤ) - δR := by
            rw [hsh (nextF k), (facet_geom_ok k).2.2.2.2.2.2.1]
            dsimp only [M] at hhi; omega
          refine ⟨hLk_p, ?_, ?_⟩
          · intro j hjk
            by_cases hjp : j = prevF k
            · subst hjp; rw [if_pos hjk] at hLprev_p; omega
            · by_cases hjn : j = nextF k
              · subst hjn; dsimp only [δR] at hLnext_p; rw [if_pos hjk] at hLnext_p; omega
              · have hna := nonadj_le_sub_two (n := (n : ℤ)) (by omega) hLk_p
                  (by split_ifs at hLprev_p <;> omega)
                  (by dsimp only [δR] at hLnext_p; split_ifs at hLnext_p <;> omega)
                  (ne_of_lt hjk) hjp hjn
                omega
          · intro j hkj
            by_cases hjp : j = prevF k
            · subst hjp; rw [if_neg (not_lt_of_gt hkj)] at hLprev_p; omega
            · by_cases hjn : j = nextF k
              · subst hjn; dsimp only [δR] at hLnext_p; rw [if_neg (not_lt_of_gt hkj)] at hLnext_p; omega
              · have hna := nonadj_le_sub_two (n := (n : ℤ)) (by omega) hLk_p
                  (by split_ifs at hLprev_p <;> omega)
                  (by dsimp only [δR] at hLnext_p; split_ifs at hLnext_p <;> omega)
                  (ne_of_gt hkj) hjp hjn
                omega
      · rintro (rfl | ⟨p0, hp0, rfl⟩)
        · exact (hmem_Sn24 q).mp hq_in
        · have hp0f := (hmem_Sn p0).mp hp0
          refine ⟨?_, ?_, ?_⟩
          · rw [hshift_L k, hp0f.1, (facet_geom_ok k).2.2.2.2.1]; push_cast; ring
          · intro j hjk
            rw [hshift_L j]
            have hle24 := (facet_geom_ok k).2.2.2.2.2.2.2 j
            have hlt := hp0f.2.1 j hjk
            push_cast; omega
          · intro j hkj
            rw [hshift_L j]
            have hle24 := (facet_geom_ok k).2.2.2.2.2.2.2 j
            have hle := hp0f.2.2 j hkj
            push_cast; omega
    have hinj : Function.Injective shift := by
      intro p₁ p₂ heq
      ext
      · have := congrArg Prod.fst heq; dsimp [shift] at this; omega
      · have := congrArg Prod.snd heq; dsimp [shift] at this; omega
    rw [← hcard_n24, hSn24_eq, Finset.card_insert_of_notMem hq_not_mem,
      Finset.card_image_of_injective _ hinj, hcard_n]
  · simp only [hdiv, ↓reduceIte, add_zero, facetCount, facetList]
    have hdiv24 : (((n + 24 : ℕ) : ℤ) - potC k s) % facetGcd k ≠ 0 := by rw [hmod24]; exact hdiv
    rw [if_neg hdiv24]

private def stepD (r : ℕ) : ℕ :=
  match r % 4 with
  | 0 => 134
  | 1 => 135
  | 2 => 136
  | _ => 135

private lemma sum_stepD_list (r : Fin 4) :
    ((List.finRange 18).map fun s =>
      ((List.finRange 12).map fun k =>
        if ((r.val : ℤ) - potC k s) % facetGcd k == 0 then 1 else 0).sum).sum = stepD r.val := by
  revert r; decide

private lemma sum_stepD_eq (r : Fin 4) :
    (∑ s : Fin 18, ∑ k : Fin 12,
      if ((r.val : ℤ) - potC k s) % facetGcd k = 0 then 1 else 0) = stepD r.val := by
  have h := sum_stepD_list r
  simp only [beq_iff_eq] at h
  rw [← h, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Fin.sum_univ_def]

private lemma a_shift24_ge30 (n : ℕ) (hn : 30 ≤ n) :
    a (n + 24) = a n + stepD n := by
  rw [a_eq_aFast, a_eq_aFast, aFast_eq_sum, aFast_eq_sum]
  have hsum : (∑ s : Fin 18, ∑ k : Fin 12, facetCount k s (n + 24)) =
      (∑ s : Fin 18, ∑ k : Fin 12, facetCount k s n) +
        ∑ s : Fin 18, ∑ k : Fin 12,
          if ((n : ℤ) - potC k s) % facetGcd k = 0 then 1 else 0 := by
    simp_rw [facet_shift_bijection _ _ n hn, Finset.sum_add_distrib]
  rw [hsum, Nat.add_left_cancel_iff]
  have hmod : ∀ s : Fin 18, ∀ k : Fin 12,
      (((n : ℤ) - potC k s) % facetGcd k = 0) ↔
        ((((n % 4 : ℕ) : ℤ) - potC k s) % facetGcd k = 0) := by
    intro s k
    have hfg : facetGcd k ∣ (4 : ℤ) := by revert k; decide
    have hcon : (n : ℤ) % facetGcd k = ((n % 4 : ℕ) : ℤ) % facetGcd k := by
      have hdiv4 : (n : ℤ) = ((n % 4 : ℕ) : ℤ) + 4 * ((n / 4 : ℕ) : ℤ) := by omega
      obtain ⟨c, hc⟩ := hfg
      rw [hdiv4, hc]
      have : ((n % 4 : ℕ) : ℤ) + facetGcd k * c * (n / 4 : ℕ) =
          ((n % 4 : ℕ) : ℤ) + facetGcd k * (c * (n / 4 : ℕ)) := by ring
      rw [this, Int.add_mul_emod_self_left]
    rw [Int.sub_emod, hcon, ← Int.sub_emod]
  have hstep : (∑ s : Fin 18, ∑ k : Fin 12,
        if ((n : ℤ) - potC k s) % facetGcd k = 0 then 1 else 0) =
      ∑ s : Fin 18, ∑ k : Fin 12,
        if (((n % 4 : ℕ) : ℤ) - potC k s) % facetGcd k = 0 then 1 else 0 := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [hmod s k]
  rw [hstep]
  have h4 := sum_stepD_eq ⟨n % 4, Nat.mod_lt n (by omega)⟩
  simpa [stepD, Nat.mod_mod] using h4

/-! ### Section 6: Base values, recurrence, and generating function -/

private def aTable (n : ℕ) : ℕ :=
  match n with
  | 0 => 1 | 1 => 5 | 2 => 11 | 3 => 18 | 4 => 22 | 5 => 28 | 6 => 34 | 7 => 40 | 8 => 45
  | 9 => 49 | 10 => 57 | 11 => 62 | 12 => 67 | 13 => 73 | 14 => 79 | 15 => 86 | 16 => 89
  | 17 => 95 | 18 => 102 | 19 => 107 | 20 => 112 | 21 => 117 | 22 => 125 | 23 => 130
  | 24 => 134 | 25 => 140 | 26 => 147 | 27 => 153 | 28 => 156 | 29 => 163 | 30 => 170
  | 31 => 175 | 32 => 179 | 33 => 184 | 34 => 193 | 35 => 197 | 36 => 201 | 37 => 208
  | 38 => 215 | 39 => 221 | 40 => 223 | 41 => 230 | 42 => 238 | 43 => 242 | 44 => 246
  | 45 => 252 | 46 => 261 | 47 => 265 | 48 => 268 | 49 => 275 | 50 => 283 | 51 => 288
  | 52 => 290 | 53 => 298 | _ => 0

private lemma aFast_table_0 : (List.range 9).all (fun i => aFast i == aTable i) = true := by decide
private lemma aFast_table_1 : (List.range 9).all (fun i => aFast (i + 9) == aTable (i + 9)) = true := by decide
private lemma aFast_table_2 : (List.range 9).all (fun i => aFast (i + 18) == aTable (i + 18)) = true := by decide
private lemma aFast_table_3 : (List.range 9).all (fun i => aFast (i + 27) == aTable (i + 27)) = true := by decide
private lemma aFast_table_4 : (List.range 9).all (fun i => aFast (i + 36) == aTable (i + 36)) = true := by decide
private lemma aFast_table_5 : (List.range 9).all (fun i => aFast (i + 45) == aTable (i + 45)) = true := by decide

private lemma a_eq_aTable (n : ℕ) (hn : n < 54) : a n = aTable n := by
  rw [a_eq_aFast]
  by_cases h9 : n < 9
  · have h := aFast_table_0
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
    exact h n h9
  · by_cases h18 : n < 18
    · have h := aFast_table_1
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
      have hi := h (n - 9) (by omega); rwa [show n - 9 + 9 = n by omega] at hi
    · by_cases h27 : n < 27
      · have h := aFast_table_2
        simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
        have hi := h (n - 18) (by omega); rwa [show n - 18 + 18 = n by omega] at hi
      · by_cases h36 : n < 36
        · have h := aFast_table_3
          simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
          have hi := h (n - 27) (by omega); rwa [show n - 27 + 27 = n by omega] at hi
        · by_cases h45 : n < 45
          · have h := aFast_table_4
            simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
            have hi := h (n - 36) (by omega); rwa [show n - 36 + 36 = n by omega] at hi
          · have h := aFast_table_5
            simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
            have hi := h (n - 45) (by omega); rwa [show n - 45 + 45 = n by omega] at hi

private def recCheckTable (n : ℕ) : Bool :=
  decide ((aTable n : ℤ) =
    2 * aTable (n - 1) - 2 * aTable (n - 2) + 2 * aTable (n - 3) - 2 * aTable (n - 4) +
    2 * aTable (n - 5) - 3 * aTable (n - 6) + 4 * aTable (n - 7) - 3 * aTable (n - 8) +
    2 * aTable (n - 9) - 2 * aTable (n - 10) + 2 * aTable (n - 11) - 2 * aTable (n - 12) +
    2 * aTable (n - 13) - aTable (n - 14))

private lemma aTable_shift24_small :
    (List.range 23).all (fun i => aTable (i + 7 + 24) == aTable (i + 7) + stepD (i + 7)) = true := by
  decide

private lemma a_shift24 (n : ℕ) (hn : 7 ≤ n) : a (n + 24) = a n + stepD n := by
  by_cases h30 : 30 ≤ n
  · exact a_shift24_ge30 n h30
  · have hsmall := aTable_shift24_small
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hsmall
    have hi := hsmall (n - 7) (by omega)
    have heq : n - 7 + 7 = n := by omega
    rw [heq] at hi
    rw [a_eq_aTable (n + 24) (by omega), a_eq_aTable n (by omega)]
    exact hi

private lemma aTable_rec_small :
    (List.range 30).all (fun i => recCheckTable (i + 15)) = true := by
  decide

private lemma stepD_rec_zero (n : ℕ) (hn : 14 ≤ n) :
    (stepD n : ℤ) - (2 * stepD (n - 1) - 2 * stepD (n - 2) + 2 * stepD (n - 3) -
      2 * stepD (n - 4) + 2 * stepD (n - 5) - 3 * stepD (n - 6) + 4 * stepD (n - 7) -
      3 * stepD (n - 8) + 2 * stepD (n - 9) - 2 * stepD (n - 10) + 2 * stepD (n - 11) -
      2 * stepD (n - 12) + 2 * stepD (n - 13) - stepD (n - 14)) = 0 := by
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;>
    simp only [stepD, (show (n - 1) % 4 = (n % 4 + 3) % 4 by omega),
      (show (n - 2) % 4 = (n % 4 + 2) % 4 by omega),
      (show (n - 3) % 4 = (n % 4 + 1) % 4 by omega),
      (show (n - 4) % 4 = n % 4 by omega),
      (show (n - 5) % 4 = (n % 4 + 3) % 4 by omega),
      (show (n - 6) % 4 = (n % 4 + 2) % 4 by omega),
      (show (n - 7) % 4 = (n % 4 + 1) % 4 by omega),
      (show (n - 8) % 4 = n % 4 by omega),
      (show (n - 9) % 4 = (n % 4 + 3) % 4 by omega),
      (show (n - 10) % 4 = (n % 4 + 2) % 4 by omega),
      (show (n - 11) % 4 = (n % 4 + 1) % 4 by omega),
      (show (n - 12) % 4 = n % 4 by omega),
      (show (n - 13) % 4 = (n % 4 + 3) % 4 by omega),
      (show (n - 14) % 4 = (n % 4 + 2) % 4 by omega), h] <;> norm_num

private lemma a_rec :
    ∀ n : ℕ, 14 < n →
      (a n : ℤ) = 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - 2 * a (n - 4) +
        2 * a (n - 5) - 3 * a (n - 6) + 4 * a (n - 7) - 3 * a (n - 8) +
        2 * a (n - 9) - 2 * a (n - 10) + 2 * a (n - 11) - 2 * a (n - 12) +
        2 * a (n - 13) - a (n - 14) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h45 : n < 45
    · have hsmall := aTable_rec_small
      simp only [List.all_eq_true, List.mem_range, recCheckTable, decide_eq_true_eq] at hsmall
      have hi := hsmall (n - 15) (by omega)
      have heq : n - 15 + 15 = n := by omega
      rw [heq] at hi
      rw [a_eq_aTable n (by omega), a_eq_aTable (n - 1) (by omega), a_eq_aTable (n - 2) (by omega),
        a_eq_aTable (n - 3) (by omega), a_eq_aTable (n - 4) (by omega), a_eq_aTable (n - 5) (by omega),
        a_eq_aTable (n - 6) (by omega), a_eq_aTable (n - 7) (by omega), a_eq_aTable (n - 8) (by omega),
        a_eq_aTable (n - 9) (by omega), a_eq_aTable (n - 10) (by omega), a_eq_aTable (n - 11) (by omega),
        a_eq_aTable (n - 12) (by omega), a_eq_aTable (n - 13) (by omega), a_eq_aTable (n - 14) (by omega)]
      exact hi
    · set m := n - 24
      have hm14 : 14 < m := by omega
      have hih := ih m (by omega) hm14
      have hsh : ∀ k : ℕ, k ≤ 14 → a (n - k) = a (m - k) + stepD (m - k) := by
        intro k hk
        have h1 : n - k = (m - k) + 24 := by omega
        rw [h1]
        exact a_shift24 (m - k) (by omega)
      have h0 := hsh 0 (by omega); simp only [Nat.sub_zero] at h0
      have h1 := hsh 1 (by omega); have h2 := hsh 2 (by omega)
      have h3 := hsh 3 (by omega); have h4 := hsh 4 (by omega)
      have h5 := hsh 5 (by omega); have h6 := hsh 6 (by omega)
      have h7 := hsh 7 (by omega); have h8 := hsh 8 (by omega)
      have h9 := hsh 9 (by omega); have h10 := hsh 10 (by omega)
      have h11 := hsh 11 (by omega); have h12 := hsh 12 (by omega)
      have h13 := hsh 13 (by omega); have h14 := hsh 14 (by omega)
      have hD := stepD_rec_zero m (by omega)
      omega

private lemma a_init :
    a 0 = 1 ∧ a 1 = 5 ∧ a 2 = 11 ∧ a 3 = 18 ∧ a 4 = 22 ∧
    a 5 = 28 ∧ a 6 = 34 ∧ a 7 = 40 ∧ a 8 = 45 ∧ a 9 = 49 ∧
    a 10 = 57 ∧ a 11 = 62 ∧ a 12 = 67 ∧ a 13 = 73 ∧ a 14 = 79 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact a_eq_aTable _ (by omega)

private lemma gf_eq :
    PowerSeries.mk (fun n => (a n : ℚ)) *
        ((PowerSeries.X - 1) ^ 2 * (PowerSeries.X ^ 2 + 1) ^ 2 *
          (PowerSeries.X ^ 4 + 1) * (PowerSeries.X ^ 4 - PowerSeries.X ^ 2 + 1)) =
      (PowerSeries.X ^ 2 + PowerSeries.X + 1) *
        (PowerSeries.X ^ 12 + 2 * PowerSeries.X ^ 11 + 2 * PowerSeries.X ^ 9 -
          2 * PowerSeries.X ^ 8 + 6 * PowerSeries.X ^ 7 - 3 * PowerSeries.X ^ 6 +
          6 * PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 +
          2 * PowerSeries.X + 1) := by
  open PowerSeries in
  have hden : ((X - 1) ^ 2 * (X ^ 2 + 1) ^ 2 * (X ^ 4 + 1) * (X ^ 4 - X ^ 2 + 1) : PowerSeries ℚ) =
      1 - 2 * X + 2 * X ^ 2 - 2 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 5 + 3 * X ^ 6 - 4 * X ^ 7 +
        3 * X ^ 8 - 2 * X ^ 9 + 2 * X ^ 10 - 2 * X ^ 11 + 2 * X ^ 12 - 2 * X ^ 13 + X ^ 14 := by
    ring
  have hnum : ((X ^ 2 + X + 1) * (X ^ 12 + 2 * X ^ 11 + 2 * X ^ 9 - 2 * X ^ 8 + 6 * X ^ 7 -
        3 * X ^ 6 + 6 * X ^ 5 - 2 * X ^ 4 + 2 * X ^ 3 + 2 * X + 1) : PowerSeries ℚ) =
      1 + 3 • X + 3 • X ^ 2 + 4 • X ^ 3 + 6 • X ^ 5 + X ^ 6 + 9 • X ^ 7 + X ^ 8 +
        6 • X ^ 9 + 4 • X ^ 11 + 3 • X ^ 12 + 3 • X ^ 13 + X ^ 14 := by
    simp only [nsmul_eq_mul]; ring
  rw [hden, hnum]
  ext n
  have hcoeff_mul_X_pow : ∀ (k : ℕ) (A : PowerSeries ℚ),
      coeff n (A * X ^ k) = if k ≤ n then coeff (n - k) A else 0 := by
    intro k A
    rw [mul_comm, coeff_X_pow_mul']
  have hcoeff_mul_X : ∀ (A : PowerSeries ℚ),
      coeff n (A * X) = if 1 ≤ n then coeff (n - 1) A else 0 := by
    intro A
    simpa [pow_one] using hcoeff_mul_X_pow 1 A
  set A : PowerSeries ℚ := PowerSeries.mk (fun k => (a k : ℚ))
  have hmul : A * (1 - 2 * X + 2 * X ^ 2 - 2 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 5 + 3 * X ^ 6 -
      4 * X ^ 7 + 3 * X ^ 8 - 2 * X ^ 9 + 2 * X ^ 10 - 2 * X ^ 11 + 2 * X ^ 12 - 2 * X ^ 13 + X ^ 14) =
      A - 2 • (A * X) + 2 • (A * X ^ 2) - 2 • (A * X ^ 3) + 2 • (A * X ^ 4) -
        2 • (A * X ^ 5) + 3 • (A * X ^ 6) - 4 • (A * X ^ 7) + 3 • (A * X ^ 8) -
        2 • (A * X ^ 9) + 2 • (A * X ^ 10) - 2 • (A * X ^ 11) + 2 • (A * X ^ 12) -
        2 • (A * X ^ 13) + A * X ^ 14 := by
    simp only [nsmul_eq_mul]; ring
  rw [hmul]
  simp only [map_add, map_sub, map_nsmul, hcoeff_mul_X, hcoeff_mul_X_pow,
    coeff_X_pow, coeff_X, coeff_one]
  simp only [A, coeff_mk, nsmul_eq_mul, Nat.cast_ofNat]
  by_cases hn : 14 < n
  · have hrec := a_rec n hn
    have hrec_q : (a n : ℚ) = 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - 2 * a (n - 4) +
        2 * a (n - 5) - 3 * a (n - 6) + 4 * a (n - 7) - 3 * a (n - 8) +
        2 * a (n - 9) - 2 * a (n - 10) + 2 * a (n - 11) - 2 * a (n - 12) +
        2 * a (n - 13) - a (n - 14) := by exact_mod_cast hrec
    have h1 : 1 ≤ n := by omega
    have h2 : 2 ≤ n := by omega
    have h3 : 3 ≤ n := by omega
    have h4 : 4 ≤ n := by omega
    have h5 : 5 ≤ n := by omega
    have h6 : 6 ≤ n := by omega
    have h7 : 7 ≤ n := by omega
    have h8 : 8 ≤ n := by omega
    have h9 : 9 ≤ n := by omega
    have h10 : 10 ≤ n := by omega
    have h11 : 11 ≤ n := by omega
    have h12 : 12 ≤ n := by omega
    have h13 : 13 ≤ n := by omega
    have h14 : 14 ≤ n := by omega
    have hne : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7 ∧ n ≠ 8 ∧
        n ≠ 9 ∧ n ≠ 11 ∧ n ≠ 12 ∧ n ≠ 13 ∧ n ≠ 14 := by omega
    rcases hne with ⟨e0, e1, e2, e3, e5, e6, e7, e8, e9, e11, e12, e13, e14⟩
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      e0, e1, e2, e3, e5, e6, e7, e8, e9, e11, e12, e13, e14, ↓reduceIte]
    linarith
  · have hinit := a_init
    rcases hinit with ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14⟩
    interval_cases n <;> simp [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14] <;> norm_num

end OMA.A314259

theorem OMA.solution : type_of% @OMA.S_oeis_a314259.main :=
  ⟨OMA.A314259.gf_eq, OMA.A314259.a_rec⟩
