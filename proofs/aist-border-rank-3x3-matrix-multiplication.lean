import OMAStatements.S_aist_border_rank_3x3_matrix_multiplication
import Mathlib

section
/-!
# Upper Bound: `HasBorderRankLE 20` for `⟨3,3,3⟩` (Smirnov 2013)

Explicit 20-term polynomial APA decomposition of `⟨3,3,3⟩` over `ℤ[ε]` (Smirnov,
*Comput. Math. Math. Phys.* 53(12), 2013), verifying:
  `∑_{r=0}^{19} A_r(ε) ⊗ B_r(ε) ⊗ C_r(ε) = ε^6 · matMul + O(ε^7)`
purely in the Lean kernel (`decide`), and taking `ε_n = 1 / (n + 1 : ℂ) → 0`
to conclude `matMul ∈ closure (RankLE 20)`.
-/

open OMA.S_aist_border_rank_3x3_matrix_multiplication

namespace OMA.BR3Upper20

/-- Sparse shifted polynomial tables: `(idx9, deg, coeff)` for each of the 20 rank-1 terms. -/
def smirnovA : List (List (Nat × Nat × Int)) :=
[
  [(0, 3, 1), (2, 5, -1), (6, 1, 1), (8, 0, 1)],
  [(2, 5, 1), (3, 0, 1), (4, 1, -1), (8, 3, -1)],
  [(3, 1, -1), (4, 2, 1), (7, 0, -1)],
  [(0, 2, -1), (1, 3, 1), (6, 0, -1), (7, 1, 1)],
  [(2, 5, -1), (3, 0, 1), (8, 0, 1)],
  [(6, 0, 1), (7, 1, -1)],
  [(0, 3, 1), (1, 4, -2), (6, 0, 1), (7, 1, -1)],
  [(0, 3, 1), (2, 5, -1), (3, 0, -1), (5, 2, 1), (6, 1, 1)],
  [(3, 0, -1), (4, 1, 1)],
  [(7, 0, 1)],
  [(3, 0, 1), (5, 2, -1)],
  [(1, 4, 1), (3, 0, -1), (5, 2, 1), (7, 2, 1)],
  [(3, 2, -1), (4, 3, 1), (6, 0, 1), (7, 1, -1)],
  [(0, 2, -1), (1, 3, 1), (2, 4, 1), (6, 0, -1), (7, 1, 1)],
  [(8, 0, 1)],
  [(1, 4, -1), (3, 0, 1), (7, 2, -1)],
  [(6, 1, 1)],
  [(3, 1, -1), (4, 2, 1), (5, 3, 1)],
  [(3, 2, -1), (5, 4, 1), (8, 0, 1)],
  [(3, 0, 1)]
]

def smirnovB : List (List (Nat × Nat × Int)) :=
[
  [(0, 2, 1), (1, 3, 1), (3, 1, 1), (6, 0, 1), (8, 5, 2)],
  [(5, 5, 1), (8, 1, 1)],
  [(3, 1, 1), (4, 2, 1), (5, 4, -1)],
  [(0, 3, 1), (3, 2, 1), (6, 1, 1)],
  [(0, 2, 1), (1, 3, 1), (3, 1, 1), (6, 0, 1), (7, 1, 1), (8, 5, 1)],
  [(2, 4, 1), (3, 0, 1)],
  [(0, 3, 1), (2, 5, 1), (3, 1, 1)],
  [(2, 3, 1), (6, 0, 1)],
  [(4, 3, 1), (8, 1, 1)],
  [(2, 5, 1), (3, 1, 1), (4, 2, 1)],
  [(2, 3, 1), (5, 2, 1), (7, 2, 1)],
  [(5, 2, -1), (6, 0, 1)],
  [(3, 0, 1)],
  [(6, 1, 1)],
  [(7, 0, 1), (8, 4, -1)],
  [(0, 2, 1), (3, 1, 1), (4, 2, -1), (6, 0, 1)],
  [(1, 3, -1), (2, 5, 1), (3, 1, 1), (8, 5, -2)],
  [(5, 2, 1), (8, 1, 1)],
  [(7, 0, 1)],
  [(1, 3, 1), (4, 2, 1), (7, 1, 1), (8, 5, 1)]
]

def smirnovC : List (List (Nat × Nat × Int)) :=
[
  [(1, 4, -1), (2, 6, 1), (3, 0, 1)],
  [(0, 3, -1), (1, 3, -1), (4, 2, 1), (6, 0, 1), (7, 3, 1), (8, 2, -1)],
  [(0, 3, 1), (1, 3, 1), (1, 6, -1), (6, 0, -1), (8, 2, 1)],
  [(0, 1, -1), (2, 6, 1), (3, 0, 1)],
  [(1, 4, 1), (3, 0, -1)],
  [(0, 2, 1), (2, 4, -1), (2, 5, -1), (3, 2, -1), (5, 4, 1), (6, 0, -1), (8, 2, 1)],
  [(0, 1, -1), (2, 3, 1)],
  [(1, 3, -1), (1, 4, 1), (6, 0, 1)],
  [(0, 3, -1), (1, 3, -1), (4, 2, 1), (4, 5, -1), (6, 0, 1), (8, 2, -1)],
  [(0, 3, 1), (1, 3, 1), (3, 2, -1), (5, 4, 1), (6, 0, -1), (8, 2, 1)],
  [(1, 3, -1), (6, 0, 1), (7, 3, 1)],
  [(1, 3, 1), (6, 0, -1)],
  [(0, 3, -1), (1, 6, 1), (6, 0, 1), (8, 2, -1)],
  [(0, 1, 1), (1, 3, -1), (6, 0, 1)],
  [(1, 5, -1), (3, 1, 1), (4, 2, -1), (5, 6, 1), (6, 0, -1), (7, 3, -1)],
  [(3, 0, 1)],
  [(2, 3, 1), (3, 0, 1), (5, 2, -1)],
  [(4, 4, 1), (7, 2, 1)],
  [(4, 2, 1), (6, 0, 1), (7, 3, 1)],
  [(3, 0, 1), (4, 3, 1)]
]

/-- Index encoding `Fin 3 × Fin 3 → Nat` in `0..8`. -/
def pairIdx (p : Fin 3 × Fin 3) : Nat := 3 * p.1.1 + p.2.1

/-- Evaluate a sparse `(idx9, deg, coeff)` list at `(idx, ε)` using `List.sum`. -/
def evalSparse (tbl : List (Nat × Nat × Int)) (idx : Nat) (ε : ℂ) : ℂ :=
  (tbl.map fun t => if t.1 = idx then (t.2.2 : ℂ) * ε ^ t.2.1 else 0).sum

/-- Coefficient of `ε^m` in `∑_{r=0}^{19} A_r(p) B_r(q) C_r(s)` using `List.sum`. -/
def termCoeff (la lb lc : List (Nat × Nat × Int)) (p q s m : Nat) : Int :=
  (la.map fun ta =>
    if ta.1 == p && ta.2.1 <= m then
      (lb.map fun tb =>
        if tb.1 == q && ta.2.1 + tb.2.1 <= m then
          (lc.map fun tc =>
            if tc.1 == s && ta.2.1 + tb.2.1 + tc.2.1 == m then
              ta.2.2 * tb.2.2 * tc.2.2
            else 0).sum
        else 0).sum
    else 0).sum

def tensorCoeff (p q s m : Nat) : Int :=
  ((List.range 20).map fun r =>
    termCoeff (smirnovA.getD r []) (smirnovB.getD r []) (smirnovC.getD r []) p q s m).sum

/-- Target `matMul` indicator on `0..8` indices. -/
def matMulInt (p q s : Nat) : Int :=
  if p % 3 == q / 3 && q % 3 == s / 3 && s % 3 == p / 3 then 1 else 0

/-- Pure-kernel check for fixed `p`: for all `q, s < 9` and all `m ≤ 6`:
`tensorCoeff p q s m = if m == 6 then matMulInt p q s else 0`. -/
def checkForP (p : Nat) : Bool :=
  (List.range 9).all fun q =>
    (List.range 9).all fun s =>
      (List.range (6 + 1)).all fun m =>
        tensorCoeff p q s m == (if m == 6 then matMulInt p q s else 0)

/-- Also check all degrees in `smirnovA, smirnovB, smirnovC` satisfy `dA + dB + dC ≤ 16`. -/
def checkMaxDeg : Bool :=
  smirnovA.all (fun l => l.all fun t => t.2.1 <= 5) &&
  smirnovB.all (fun l => l.all fun t => t.2.1 <= 5) &&
  smirnovC.all (fun l => l.all fun t => t.2.1 <= 6)

private theorem checkForP_0 : checkForP 0 = true := by decide
private theorem checkForP_1 : checkForP 1 = true := by decide
private theorem checkForP_2 : checkForP 2 = true := by decide
private theorem checkForP_3 : checkForP 3 = true := by decide
private theorem checkForP_4 : checkForP 4 = true := by decide
private theorem checkForP_5 : checkForP 5 = true := by decide
private theorem checkForP_6 : checkForP 6 = true := by decide
private theorem checkForP_7 : checkForP 7 = true := by decide
private theorem checkForP_8 : checkForP 8 = true := by decide

theorem checkMaxDeg_true : checkMaxDeg = true := by decide

private lemma tensorCoeff_eq_target {p q s m : Nat}
    (hp : p < 9) (hq : q < 9) (hs : s < 9) (hm : m ≤ 6) :
    tensorCoeff p q s m = if m = 6 then matMulInt p q s else 0 := by
  have hP : checkForP p = true := by
    match p, hp with
    | 0, _ => exact checkForP_0
    | 1, _ => exact checkForP_1
    | 2, _ => exact checkForP_2
    | 3, _ => exact checkForP_3
    | 4, _ => exact checkForP_4
    | 5, _ => exact checkForP_5
    | 6, _ => exact checkForP_6
    | 7, _ => exact checkForP_7
    | 8, _ => exact checkForP_8
  simp only [checkForP, List.all_eq_true, List.mem_range, beq_iff_eq] at hP
  exact hP q hq s hs m (Nat.lt_succ_of_le hm)

private lemma matMulInt_cast (p q s : Fin 3 × Fin 3) :
    (matMulInt (pairIdx p) (pairIdx q) (pairIdx s) : ℂ) = matMul p q s := by
  unfold matMulInt pairIdx matMul
  have hp1 : (3 * p.1.1 + p.2.1) / 3 = p.1.1 := by omega
  have hp2 : (3 * p.1.1 + p.2.1) % 3 = p.2.1 := by omega
  have hq1 : (3 * q.1.1 + q.2.1) / 3 = q.1.1 := by omega
  have hq2 : (3 * q.1.1 + q.2.1) % 3 = q.2.1 := by omega
  have hs1 : (3 * s.1.1 + s.2.1) / 3 = s.1.1 := by omega
  have hs2 : (3 * s.1.1 + s.2.1) % 3 = s.2.1 := by omega
  simp only [hp1, hp2, hq1, hq2, hs1, hs2, Bool.and_eq_true, beq_iff_eq]
  split_ifs with h1 h2 h2
  · simp
  · exfalso; exact h2 ⟨Fin.ext h1.1.1, Fin.ext h1.1.2, Fin.ext h1.2⟩
  · exfalso; exact h1 ⟨⟨congr_arg Fin.val h2.1, congr_arg Fin.val h2.2.1⟩, congr_arg Fin.val h2.2.2⟩
  · simp

private lemma list_sum_mul {α : Type*} (l : List α) (f : α → ℂ) (c : ℂ) :
    (l.map f).sum * c = (l.map fun x => f x * c).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [add_mul, ih]

private lemma mul_list_sum {α : Type*} (c : ℂ) (l : List α) (f : α → ℂ) :
    c * (l.map f).sum = (l.map fun x => c * f x).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [mul_add, ih]

private lemma list_sum_int_cast {α : Type*} (l : List α) (f : α → Int) :
    (((l.map f).sum : Int) : ℂ) = (l.map fun x => (f x : ℂ)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

private lemma finset_sum_list_sum {α : Type*} (l : List α) (s : Finset ℕ) (f : α → ℕ → ℂ) :
    ∑ m ∈ s, (l.map fun x => f x m).sum = (l.map fun x => ∑ m ∈ s, f x m).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [Finset.sum_add_distrib, ih]

/-- Exact polynomial expansion of a single term `evalSparse la p ε * evalSparse lb q ε * evalSparse lc s ε`. -/
private lemma evalSparse_triple_eq (la lb lc : List (Nat × Nat × Int))
    (ha : ∀ t ∈ la, t.2.1 ≤ 5)
    (hb : ∀ t ∈ lb, t.2.1 ≤ 5)
    (hc : ∀ t ∈ lc, t.2.1 ≤ 6)
    (p q s : Nat) (ε : ℂ) :
    evalSparse la p ε * evalSparse lb q ε * evalSparse lc s ε =
      ∑ m ∈ Finset.range (16 + 1), (termCoeff la lb lc p q s m : ℂ) * ε ^ m := by
  simp only [termCoeff, list_sum_int_cast, list_sum_mul]
  rw [finset_sum_list_sum]
  simp only [evalSparse]
  have hlhs :
      ((la.map fun ta => if ta.1 = p then (ta.2.2 : ℂ) * ε ^ ta.2.1 else 0).sum *
       (lb.map fun tb => if tb.1 = q then (tb.2.2 : ℂ) * ε ^ tb.2.1 else 0).sum) *
       (lc.map fun tc => if tc.1 = s then (tc.2.2 : ℂ) * ε ^ tc.2.1 else 0).sum =
      (la.map fun ta =>
        (lb.map fun tb =>
          (lc.map fun tc =>
            (if ta.1 = p then (ta.2.2 : ℂ) * ε ^ ta.2.1 else 0) *
            (if tb.1 = q then (tb.2.2 : ℂ) * ε ^ tb.2.1 else 0) *
            (if tc.1 = s then (tc.2.2 : ℂ) * ε ^ tc.2.1 else 0)).sum).sum).sum := by
    rw [list_sum_mul, list_sum_mul]
    congr 1; refine List.map_congr_left fun ta _ => ?_
    rw [mul_list_sum (l := lb), list_sum_mul]
    congr 1; refine List.map_congr_left fun tb _ => ?_
    rw [mul_list_sum (l := lc)]
  rw [hlhs]
  congr 1
  refine List.map_congr_left fun ta hta => ?_
  have hda := ha ta hta
  have h1 : ∀ m : ℕ,
      ((if (ta.1 == p && ta.2.1 <= m) = true then
          (lb.map fun tb => if (tb.1 == q && ta.2.1 + tb.2.1 <= m) = true then
            (lc.map fun tc => if (tc.1 == s && ta.2.1 + tb.2.1 + tc.2.1 == m) = true then
              ta.2.2 * tb.2.2 * tc.2.2 else 0).sum else 0).sum else 0 : Int) : ℂ) * ε ^ m =
      (lb.map fun tb =>
        (lc.map fun tc =>
          if ta.1 = p ∧ tb.1 = q ∧ tc.1 = s ∧ ta.2.1 + tb.2.1 + tc.2.1 = m then
            (ta.2.2 : ℂ) * (tb.2.2 : ℂ) * (tc.2.2 : ℂ) * ε ^ m else 0).sum).sum := by
    intro m
    split_ifs with hcond
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rw [list_sum_int_cast, list_sum_mul]
      congr 1; refine List.map_congr_left fun tb _ => ?_
      split_ifs with hcond2
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond2
        rw [list_sum_int_cast, list_sum_mul]
        congr 1; refine List.map_congr_left fun tc _ => ?_
        split_ifs with hcond3 hcond4 hcond4
        · push_cast; rfl
        · simp only [Bool.and_eq_true, beq_iff_eq] at hcond3
          exfalso; exact hcond4 ⟨hcond.1, hcond2.1, hcond3.1, hcond3.2⟩
        · exfalso; apply hcond3
          simp only [Bool.and_eq_true, beq_iff_eq]
          exact ⟨hcond4.2.2.1, hcond4.2.2.2⟩
        · simp
      · simp only [Int.cast_zero, zero_mul]
        symm
        refine List.sum_eq_zero fun x hx => ?_
        rw [List.mem_map] at hx; rcases hx with ⟨tc, _, rfl⟩
        split_ifs with h4
        · exfalso; apply hcond2
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          exact ⟨h4.2.1, by omega⟩
        · rfl
    · simp only [Int.cast_zero, zero_mul]
      symm
      refine List.sum_eq_zero fun x hx => ?_
      rw [List.mem_map] at hx; rcases hx with ⟨tb, _, rfl⟩
      refine List.sum_eq_zero fun y hy => ?_
      rw [List.mem_map] at hy; rcases hy with ⟨tc, _, rfl⟩
      split_ifs with h4
      · exfalso; apply hcond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨h4.1, by omega⟩
      · rfl
  simp_rw [h1]
  rw [finset_sum_list_sum]
  congr 1; refine List.map_congr_left fun tb htb => ?_
  have hdb := hb tb htb
  rw [finset_sum_list_sum]
  congr 1; refine List.map_congr_left fun tc htc => ?_
  have hdc := hc tc htc
  have hdeg_lt : ta.2.1 + tb.2.1 + tc.2.1 ∈ Finset.range (16 + 1) := by
    rw [Finset.mem_range]; omega
  by_cases hpq : ta.1 = p ∧ tb.1 = q ∧ tc.1 = s
  · rcases hpq with ⟨h1p, h2q, h3s⟩
    rw [if_pos h1p, if_pos h2q, if_pos h3s]
    symm
    rw [Finset.sum_eq_single (ta.2.1 + tb.2.1 + tc.2.1)]
    · rw [if_pos ⟨h1p, h2q, h3s, rfl⟩, pow_add, pow_add]; ring
    · intro m _ hm; rw [if_neg (fun h => hm h.2.2.2.symm)]
    · intro hna; exact absurd hdeg_lt hna
  · have hzero_lhs : (if ta.1 = p then (ta.2.2 : ℂ) * ε ^ ta.2.1 else 0) *
        (if tb.1 = q then (tb.2.2 : ℂ) * ε ^ tb.2.1 else 0) *
        (if tc.1 = s then (tc.2.2 : ℂ) * ε ^ tc.2.1 else 0) = 0 := by
      by_cases h1p : ta.1 = p
      · by_cases h2q : tb.1 = q
        · have h3s : tc.1 ≠ s := fun h => hpq ⟨h1p, h2q, h⟩
          simp [h3s]
        · simp [h2q]
      · simp [h1p]
    rw [hzero_lhs]
    symm
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg (fun h => hpq ⟨h.1, h.2.1, h.2.2.1⟩)]

/-- Exact polynomial identity summed over all `r : Fin 20`. -/
lemma smirnov_sum_eq (p q s : Fin 3 × Fin 3) (ε : ℂ) :
    ∑ r : Fin 20, evalSparse (smirnovA.getD r.1 []) (pairIdx p) ε *
      evalSparse (smirnovB.getD r.1 []) (pairIdx q) ε *
      evalSparse (smirnovC.getD r.1 []) (pairIdx s) ε =
    ∑ m ∈ Finset.range (16 + 1), (tensorCoeff (pairIdx p) (pairIdx q) (pairIdx s) m : ℂ) * ε ^ m := by
  have hdeg := checkMaxDeg_true
  simp only [checkMaxDeg, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdeg
  have hterm : ∀ r : Fin 20,
      evalSparse (smirnovA.getD r.1 []) (pairIdx p) ε *
        evalSparse (smirnovB.getD r.1 []) (pairIdx q) ε *
        evalSparse (smirnovC.getD r.1 []) (pairIdx s) ε =
      ∑ m ∈ Finset.range (16 + 1),
        (termCoeff (smirnovA.getD r.1 []) (smirnovB.getD r.1 []) (smirnovC.getD r.1 [])
          (pairIdx p) (pairIdx q) (pairIdx s) m : ℂ) * ε ^ m := by
    intro r
    refine evalSparse_triple_eq _ _ _ ?_ ?_ ?_ _ _ _ _
    · intro t ht
      have hlen : smirnovA.length = 20 := by decide
      rw [List.getD_eq_getElem _ _ (by omega)] at ht
      exact hdeg.1.1 _ (List.getElem_mem _) t ht
    · intro t ht
      have hlen : smirnovB.length = 20 := by decide
      rw [List.getD_eq_getElem _ _ (by omega)] at ht
      exact hdeg.1.2 _ (List.getElem_mem _) t ht
    · intro t ht
      have hlen : smirnovC.length = 20 := by decide
      rw [List.getD_eq_getElem _ _ (by omega)] at ht
      exact hdeg.2 _ (List.getElem_mem _) t ht
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  unfold tensorCoeff
  rw [list_sum_int_cast]
  have hr : ∀ (n : Nat) (f : Nat → ℂ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ, ih]
  rw [hr 20, ← Fin.sum_univ_eq_sum_range]

/-- **Upper Bound Theorem:** `⟨3,3,3⟩` has border rank at most `20` (Smirnov 2013). -/
theorem upper20 : HasBorderRankLE 20 := by
  unfold HasBorderRankLE
  let seq : ℕ → Tensor := fun n p q s =>
    let ε : ℂ := ((n : ℂ) + 1)⁻¹
    ∑ r : Fin 20,
      evalSparse (smirnovA.getD r.1 []) (pairIdx p) ε *
      evalSparse (smirnovB.getD r.1 []) (pairIdx q) ε *
      (ε⁻¹ ^ 6 * evalSparse (smirnovC.getD r.1 []) (pairIdx s) ε)
  have hmem : ∀ n : ℕ, seq n ∈ RankLE 20 := by
    intro n
    let ε : ℂ := ((n : ℂ) + 1)⁻¹
    refine ⟨fun r p => evalSparse (smirnovA.getD r.1 []) (pairIdx p) ε,
            fun r q => evalSparse (smirnovB.getD r.1 []) (pairIdx q) ε,
            fun r s => ε⁻¹ ^ 6 * evalSparse (smirnovC.getD r.1 []) (pairIdx s) ε,
            fun p q s => rfl⟩
  refine mem_closure_of_tendsto (b := Filter.atTop) ?_ (Filter.Eventually.of_forall hmem)
  rw [tendsto_pi_nhds]; intro p
  rw [tendsto_pi_nhds]; intro q
  rw [tendsto_pi_nhds]; intro s
  have hε_tend : Filter.Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) Filter.atTop (nhds 0) := by
    have hR : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hC := (Complex.continuous_ofReal.tendsto 0).comp hR
    simpa [Function.comp_def] using hC
  have hseq_eq : ∀ n : ℕ, seq n p q s =
      matMul p q s + ∑ k ∈ Finset.range (10),
        (tensorCoeff (pairIdx p) (pairIdx q) (pairIdx s) (6 + 1 + k) : ℂ) *
          (((n : ℂ) + 1)⁻¹) ^ (k + 1) := by
    intro n
    let ε : ℂ := ((n : ℂ) + 1)⁻¹
    have hε_ne : ε ≠ 0 := inv_ne_zero (by exact_mod_cast (Nat.cast_add_one_ne_zero n : ((n : ℝ) + 1) ≠ 0))
    have hpull : seq n p q s = ε⁻¹ ^ 6 *
        ∑ r : Fin 20, evalSparse (smirnovA.getD r.1 []) (pairIdx p) ε *
          evalSparse (smirnovB.getD r.1 []) (pairIdx q) ε *
          evalSparse (smirnovC.getD r.1 []) (pairIdx s) ε := by
      simp only [seq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hpull, smirnov_sum_eq]
    have hsplit : Finset.range (16 + 1) =
        Finset.range (6 + 1) ∪ (Finset.range (10)).image (fun k => 6 + 1 + k) := by
      ext m; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
      constructor
      · intro hm
        by_cases hle : m < 6 + 1
        · exact Or.inl hle
        · exact Or.inr ⟨m - (6 + 1), by omega, by omega⟩
      · rintro (hm | ⟨k, hk, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range (6 + 1)) ((Finset.range (10)).image (fun k => 6 + 1 + k)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_range, Finset.mem_image] at hm1 hm2
      rcases hm2 with ⟨k, _, rfl⟩; omega
    rw [hsplit, Finset.sum_union hdisj, mul_add]
    have hlow : ε⁻¹ ^ 6 * ∑ m ∈ Finset.range (6 + 1),
        (tensorCoeff (pairIdx p) (pairIdx q) (pairIdx s) m : ℂ) * ε ^ m = matMul p q s := by
      have hp9 : pairIdx p < 9 := by unfold pairIdx; omega
      have hq9 : pairIdx q < 9 := by unfold pairIdx; omega
      have hs9 : pairIdx s < 9 := by unfold pairIdx; omega
      rw [Finset.sum_eq_single 6]
      · rw [tensorCoeff_eq_target hp9 hq9 hs9 le_rfl, if_pos rfl, matMulInt_cast]
        rw [← mul_assoc, mul_comm (ε⁻¹ ^ 6), mul_assoc, ← mul_pow, inv_mul_cancel₀ hε_ne, one_pow, mul_one]
      · intro m hm hne
        rw [Finset.mem_range] at hm
        rw [tensorCoeff_eq_target hp9 hq9 hs9 (by omega), if_neg hne, Int.cast_zero, zero_mul]
      · intro hna; exfalso; exact hna (Finset.mem_range.mpr (by omega))
    have hhigh : ε⁻¹ ^ 6 * ∑ m ∈ (Finset.range (10)).image (fun k => 6 + 1 + k),
        (tensorCoeff (pairIdx p) (pairIdx q) (pairIdx s) m : ℂ) * ε ^ m =
        ∑ k ∈ Finset.range (10),
          (tensorCoeff (pairIdx p) (pairIdx q) (pairIdx s) (6 + 1 + k) : ℂ) * ε ^ (k + 1) := by
      rw [Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpow : ε ^ (6 + 1 + k) = ε ^ 6 * ε ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      calc ε⁻¹ ^ 6 * ((tensorCoeff (pairIdx p) (pairIdx q) (pairIdx s) (6 + 1 + k) : ℂ) * (ε ^ 6 * ε ^ (k + 1)))
          = (tensorCoeff (pairIdx p) (pairIdx q) (pairIdx s) (6 + 1 + k) : ℂ) * ((ε⁻¹ * ε) ^ 6 * ε ^ (k + 1)) := by
            rw [mul_pow]; ring
        _ = (tensorCoeff (pairIdx p) (pairIdx q) (pairIdx s) (6 + 1 + k) : ℂ) * ε ^ (k + 1) := by
            rw [inv_mul_cancel₀ hε_ne, one_pow, one_mul]
    rw [hlow, hhigh]
  simp_rw [hseq_eq]
  have htail : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (10),
      (tensorCoeff (pairIdx p) (pairIdx q) (pairIdx s) (6 + 1 + k) : ℂ) *
        (((n : ℂ) + 1)⁻¹) ^ (k + 1)) Filter.atTop (nhds 0) := by
    have h0 : (0 : ℂ) = ∑ _k ∈ Finset.range (10), (0 : ℂ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun k _ => ?_
    have hp : Filter.Tendsto (fun n : ℕ => (((n : ℂ) + 1)⁻¹) ^ (k + 1)) Filter.atTop (nhds 0) := by
      simpa [zero_pow (Nat.succ_ne_zero k)] using hε_tend.pow (k + 1)
    simpa using hp.const_mul (tensorCoeff (pairIdx p) (pairIdx q) (pairIdx s) (6 + 1 + k) : ℂ)
  simpa using tendsto_const_nhds.add htail

end OMA.BR3Upper20
end

section
open scoped BigOperators Topology
open Filter

namespace OMA.BR3Apolarity

noncomputable section

/-!
# Section 1: Stiefel Manifold & Subspace Compactness over `ℂ`

We represent `k`-dimensional subspaces of `ι → ℂ` (for finite `ι`) by orthonormal frames
`U : Fin k → ι → ℂ`. The Stiefel manifold `{U | IsONFrame U}` is closed and bounded, hence
compact. Orthogonal projection `frameProj U v = ∑ i, ⟨U i, v⟩ • U i` is continuous in `(U, v)`
and characterizes membership `v ∈ frameSpan U ↔ frameProj U v = v`, making subspace containment,
dimension lower bounds on intersections, and group-invariance closed conditions.
-/

/-- Hermitian inner product `⟨u, v⟩ = ∑ x, star (u x) * v x` on `ι → ℂ`. -/
def innerC {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ :=
  ∑ x : ι, star (u x) * v x

/-- Orthonormal `k`-frame in `ι → ℂ`. -/
def IsONFrame {k : ℕ} {ι : Type*} [Fintype ι] (U : Fin k → ι → ℂ) : Prop :=
  ∀ i j : Fin k, innerC (U i) (U j) = if i = j then 1 else 0

/-- Subspace spanned by a `k`-frame. -/
def frameSpan {k : ℕ} {ι : Type*} (U : Fin k → ι → ℂ) : Submodule ℂ (ι → ℂ) :=
  Submodule.span ℂ (Set.range U)

/-- Orthogonal projection onto `frameSpan U` (valid when `IsONFrame U`). -/
def frameProj {k : ℕ} {ι : Type*} [Fintype ι] (U : Fin k → ι → ℂ) (v : ι → ℂ) : ι → ℂ :=
  ∑ i : Fin k, innerC (U i) v • U i

lemma innerC_add_right {ι : Type*} [Fintype ι] (u v w : ι → ℂ) :
    innerC u (v + w) = innerC u v + innerC u w := by
  simp [innerC, mul_add, Finset.sum_add_distrib]

lemma innerC_smul_right {ι : Type*} [Fintype ι] (u v : ι → ℂ) (c : ℂ) :
    innerC u (c • v) = c * innerC u v := by
  simp only [innerC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma innerC_sum_right {ι α : Type*} [Fintype ι] (u : ι → ℂ) (s : Finset α) (f : α → ι → ℂ) :
    innerC u (∑ a ∈ s, f a) = ∑ a ∈ s, innerC u (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [innerC]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, innerC_add_right, ih]

lemma innerC_self_eq_sum_normSq {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    innerC u u = ((∑ x : ι, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [innerC, Complex.star_def, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]

lemma innerC_self_eq_zero {ι : Type*} [Fintype ι] {u : ι → ℂ} (h : innerC u u = 0) : u = 0 := by
  rw [innerC_self_eq_sum_normSq, Complex.ofReal_eq_zero] at h
  ext x
  have hle : ‖u x‖ ^ 2 ≤ 0 := by
    calc ‖u x‖ ^ 2 ≤ ∑ y : ι, ‖u y‖ ^ 2 :=
          Finset.single_le_sum (f := fun y => ‖u y‖ ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)
      _ = 0 := h
  have h0 : ‖u x‖ = 0 := by nlinarith [norm_nonneg (u x)]
  exact norm_eq_zero.mp h0

lemma continuous_innerC {ι : Type*} [Fintype ι] :
    Continuous (fun p : (ι → ℂ) × (ι → ℂ) => innerC p.1 p.2) := by
  unfold innerC; fun_prop

lemma continuous_frameProj {k : ℕ} {ι : Type*} [Fintype ι] :
    Continuous (fun p : (Fin k → ι → ℂ) × (ι → ℂ) => frameProj p.1 p.2) := by
  unfold frameProj innerC; fun_prop

/-- The Stiefel manifold `{U : Fin k → ι → ℂ | IsONFrame U}` is compact. -/
lemma isCompact_isONFrame {k : ℕ} {ι : Type*} [Fintype ι] :
    IsCompact {U : Fin k → ι → ℂ | IsONFrame U} := by
  have hclosed : IsClosed {U : Fin k → ι → ℂ | IsONFrame U} := by
    have heq : {U : Fin k → ι → ℂ | IsONFrame U} =
        ⋂ i : Fin k, ⋂ j : Fin k, {U | innerC (U i) (U j) = if i = j then 1 else 0} := by
      ext U; simp [IsONFrame]
    rw [heq]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ continuous_const
    exact continuous_innerC.comp
      ((continuous_apply i : Continuous fun U : Fin k → ι → ℂ => U i).prodMk (continuous_apply j))
  have hbdd : Bornology.IsBounded {U : Fin k → ι → ℂ | IsONFrame U} := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun U hU => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    have h1 := hU i i
    simp only [↓reduceIte, innerC_self_eq_sum_normSq] at h1
    have h1R : ∑ y : ι, ‖U i y‖ ^ 2 = 1 := by exact_mod_cast h1
    have hsq : ‖U i x‖ ^ 2 ≤ 1 := by
      calc ‖U i x‖ ^ 2 ≤ ∑ y : ι, ‖U i y‖ ^ 2 :=
            Finset.single_le_sum (f := fun y => ‖U i y‖ ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)
        _ = 1 := h1R
    nlinarith [norm_nonneg (U i x)]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

lemma isONFrame_linearIndependent {k : ℕ} {ι : Type*} [Fintype ι] {U : Fin k → ι → ℂ}
    (hU : IsONFrame U) : LinearIndependent ℂ U := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : innerC (U i) (∑ j : Fin k, c j • U j) = 0 := by rw [hc]; simp [innerC]
  rw [innerC_sum_right] at h0
  simp_rw [innerC_smul_right, hU i] at h0
  simpa using h0

lemma finrank_frameSpan_eq {k : ℕ} {ι : Type*} [Fintype ι] {U : Fin k → ι → ℂ}
    (hU : IsONFrame U) : Module.finrank ℂ (frameSpan U) = k := by
  unfold frameSpan
  rw [finrank_span_eq_card (isONFrame_linearIndependent hU), Fintype.card_fin]

lemma mem_frameSpan_iff_proj_eq {k : ℕ} {ι : Type*} [Fintype ι] {U : Fin k → ι → ℂ}
    (hU : IsONFrame U) (v : ι → ℂ) : v ∈ frameSpan U ↔ frameProj U v = v := by
  constructor
  · intro hv
    rw [frameSpan, Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨c, rfl⟩
    unfold frameProj
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [innerC_sum_right]
    simp_rw [innerC_smul_right, hU i]
    simp
  · intro hproj
    rw [← hproj]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma exists_isONFrame_of_finrank_eq {k : ℕ} {ι : Type*} [Fintype ι]
    (S : Submodule ℂ (ι → ℂ)) (hdim : Module.finrank ℂ S = k) :
    ∃ U : Fin k → ι → ℂ, IsONFrame U ∧ frameSpan U = S := by
  let e : (ι → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ ι := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm
  let S' : Submodule ℂ (EuclideanSpace ℂ ι) := S.map e.toLinearMap
  have hdim' : Module.finrank ℂ S' = k := by
    rw [← hdim]; exact e.finrank_map_eq S
  let b : OrthonormalBasis (Fin (Module.finrank ℂ S')) ℂ S' := stdOrthonormalBasis ℂ S'
  let U : Fin k → ι → ℂ := fun i => e.symm (b (Fin.cast hdim'.symm i) : EuclideanSpace ℂ ι)
  have hU_on : IsONFrame U := by
    intro i j
    have horth := b.orthonormal
    have hinner := horth.2 (i := Fin.cast hdim'.symm i) (j := Fin.cast hdim'.symm j)
    have h1 : inner ℂ (b (Fin.cast hdim'.symm i) : EuclideanSpace ℂ ι)
        (b (Fin.cast hdim'.symm j) : EuclideanSpace ℂ ι) = innerC (U i) (U j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      unfold innerC U
      refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    have h2 : inner ℂ (b (Fin.cast hdim'.symm i)) (b (Fin.cast hdim'.symm j)) =
        inner ℂ (b (Fin.cast hdim'.symm i) : EuclideanSpace ℂ ι)
          (b (Fin.cast hdim'.symm j) : EuclideanSpace ℂ ι) := rfl
    by_cases hij : i = j
    · subst hij
      have hn : ‖(b (Fin.cast hdim'.symm i) : EuclideanSpace ℂ ι)‖ = 1 := horth.1 (Fin.cast hdim'.symm i)
      simp only [↓reduceIte, ← h1]
      have hsq : inner ℂ (b (Fin.cast hdim'.symm i) : EuclideanSpace ℂ ι)
          (b (Fin.cast hdim'.symm i) : EuclideanSpace ℂ ι) =
          ((‖(b (Fin.cast hdim'.symm i) : EuclideanSpace ℂ ι)‖ : ℂ) ^ 2) :=
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
      rw [hsq, hn]; simp
    · simp only [hij, ↓reduceIte, ← h1, ← h2]
      exact hinner (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
  have hU_sub : frameSpan U ≤ S := by
    rw [frameSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hmem : (b (Fin.cast hdim'.symm i) : EuclideanSpace ℂ ι) ∈ S' := (b (Fin.cast hdim'.symm i)).2
    rcases hmem with ⟨v, hv, hveq⟩
    have : U i = v := by
      dsimp only [U]; rw [← hveq]; exact e.symm_apply_apply v
    rw [this]; exact hv
  refine ⟨U, hU_on, Submodule.eq_of_le_of_finrank_eq hU_sub ?_⟩
  rw [finrank_frameSpan_eq hU_on, hdim]

lemma exists_isONFrame_of_finrank_ge {k : ℕ} {ι : Type*} [Fintype ι]
    (S : Submodule ℂ (ι → ℂ)) (hdim : k ≤ Module.finrank ℂ S) :
    ∃ U : Fin k → ι → ℂ, IsONFrame U ∧ ∀ i, U i ∈ S := by
  obtain ⟨V, hV_on, hV_span⟩ := exists_isONFrame_of_finrank_eq S rfl
  refine ⟨fun i => V (Fin.castLE hdim i), ?_, ?_⟩
  · intro i j
    have := hV_on (Fin.castLE hdim i) (Fin.castLE hdim j)
    by_cases hij : i = j
    · subst hij; simpa using this
    · have hne : Fin.castLE hdim i ≠ Fin.castLE hdim j := fun h => hij (Fin.castLE_injective hdim h)
      simpa [hij, hne] using this
  · intro i
    have hmem : V (Fin.castLE hdim i) ∈ frameSpan V := Submodule.subset_span ⟨Fin.castLE hdim i, rfl⟩
    rwa [hV_span] at hmem

lemma finrank_ge_of_isONFrame {k : ℕ} {ι : Type*} [Fintype ι]
    {S : Submodule ℂ (ι → ℂ)} {U : Fin k → ι → ℂ}
    (hU : IsONFrame U) (hmem : ∀ i, U i ∈ S) : k ≤ Module.finrank ℂ S := by
  have hle : frameSpan U ≤ S := by
    rw [frameSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩; exact hmem i
  rw [← finrank_frameSpan_eq hU]
  exact Submodule.finrank_mono hle

/-!
# Section 2: Elementary 1-Parameter Polynomial Subspace Limit (No Exterior Powers!)

Given a `k`-frame of polynomials `V : Fin k → ι → Polynomial ℂ` whose evaluations at every `t ≠ 0`
are linearly independent, we construct a polynomial `k`-frame `W : Fin k → ι → Polynomial ℂ` with
the exact same span at every `t ≠ 0` AND linearly independent at `t = 0`.
The proof is a 30-line strong induction on `natDegree (det (V_σ))` for a nonvanishing `k × k` minor!
Gram-Schmidt on `W(t)` is then continuous at `t = 0`, giving a convergent orthonormal frame
`U(t) → U(0)` as `t → 0`!
-/

/-- If `v : Fin k → ι → ℂ` is linearly independent, there is a `k × k` minor with nonzero det. -/
lemma exists_det_ne_zero_of_linearIndependent {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Fin k → ι → ℂ} (hli : LinearIndependent ℂ v) :
    ∃ σ : Fin k → ι, Matrix.det (Matrix.of fun i j : Fin k => v i (σ j)) ≠ 0 := by
  -- Columns `fun j => fun i => v i j` span `Fin k → ℂ` since rows `v` are linearly independent
  have hspan : Submodule.span ℂ (Set.range fun x : ι => (fun i : Fin k => v i x)) = ⊤ := by
    by_contra hne
    let S := Submodule.span ℂ (Set.range fun x : ι => (fun i : Fin k => v i x))
    obtain ⟨φ, hφ_ne, hφ_le⟩ := Submodule.exists_le_ker_of_lt_top S (lt_top_iff_ne_top.mpr hne)
    let c : Fin k → ℂ := fun i => φ (Pi.single i 1)
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hφ_ne
      apply LinearMap.ext; intro w
      have hw : w = ∑ i : Fin k, w i • Pi.single i (1 : ℂ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have h0 : ∀ i : Fin k, φ (Pi.single i 1) = 0 := fun i => congrFun hc0 i
      rw [hw, map_sum]
      simp [h0]
    have hlin : ∑ i : Fin k, c i • v i = 0 := by
      ext x
      have hx : (fun i : Fin k => v i x) ∈ S := Submodule.subset_span ⟨x, rfl⟩
      have h0 : φ (fun i : Fin k => v i x) = 0 := hφ_le hx
      have hdecomp : (fun i : Fin k => v i x) = ∑ i : Fin k, v i x • Pi.single i (1 : ℂ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum] at h0
      simp only [map_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h0 ⊢
      simpa [c, mul_comm] using h0
    have hzero := Fintype.linearIndependent_iff.mp hli c hlin
    exact hc_ne (funext hzero)
  -- Extract a basis of `Fin k → ℂ` from `Set.range (fun x => fun i => v i x)`
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℂ (Set.range fun x : ι => (fun i : Fin k => v i x))
  rw [hspan] at hs_span
  have hfin : s.Finite := Set.Finite.subset (Set.finite_range _) hs_sub
  have hcard : hfin.toFinset.card = k := by
    have hli' : LinearIndependent ℂ (fun x : hfin.toFinset => (x : Fin k → ℂ)) := by
      exact hs_li.comp (fun x : hfin.toFinset => (⟨x.1, hfin.mem_toFinset.mp x.2⟩ : s))
        (fun a b h => Subtype.ext (congrArg (fun z : s => z.1) h))
    have hsp' : Submodule.span ℂ (Set.range fun x : hfin.toFinset => (x : Fin k → ℂ)) = ⊤ := by
      rw [← hs_span]; congr 1; ext w; simp [hfin.mem_toFinset]
    have hdim := finrank_span_eq_card hli'
    rw [hsp', finrank_top, Module.finrank_fin_fun] at hdim
    simpa using hdim.symm
  let e : Fin k ≃ hfin.toFinset := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  have hmem_range : ∀ j : Fin k, (e j : Fin k → ℂ) ∈ Set.range (fun x : ι => (fun i : Fin k => v i x)) :=
    fun j => hs_sub (hfin.mem_toFinset.mp (e j).2)
  choose σ hσ using hmem_range
  refine ⟨σ, ?_⟩
  have hcols_li : LinearIndependent ℂ (fun j : Fin k => fun i : Fin k => v i (σ j)) := by
    have heq : (fun j : Fin k => fun i : Fin k => v i (σ j)) = fun j => (e j : Fin k → ℂ) :=
      funext hσ
    rw [heq]
    exact hs_li.comp (fun j : Fin k => (⟨(e j : Fin k → ℂ), hfin.mem_toFinset.mp (e j).2⟩ : s))
      (fun a b h => e.injective (Subtype.ext (congrArg (fun z : s => z.1) h)))
  have hdet_tr := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.transpose (Matrix.of fun i j : Fin k => v i (σ j)))).mp hcols_li
  have hunit_det : IsUnit (Matrix.transpose (Matrix.of fun i j : Fin k => v i (σ j))).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hdet_tr
  rw [Matrix.det_transpose] at hunit_det
  exact isUnit_iff_ne_zero.mp hunit_det

/-- Elementary row-reduction over `ℂ[X]`: if `V : Fin k → ι → Polynomial ℂ` has linearly independent
evaluations at every `t ≠ 0`, then there is a polynomial frame `W` with the exact same span for
every `t ≠ 0` and linearly independent evaluations at `t = 0`! -/
lemma exists_poly_frame_indep_at_zero {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Fin k → ι → Polynomial ℂ)
    (hli_ne : ∀ t : ℂ, t ≠ 0 → LinearIndependent ℂ (fun i x => (V i x).eval t)) :
    ∃ W : Fin k → ι → Polynomial ℂ,
      (∀ t : ℂ, t ≠ 0 →
        Submodule.span ℂ (Set.range fun i x => (W i x).eval t) =
        Submodule.span ℂ (Set.range fun i x => (V i x).eval t)) ∧
      LinearIndependent ℂ (fun i x => (W i x).eval 0) := by
  obtain ⟨σ, hdet1⟩ := exists_det_ne_zero_of_linearIndependent (hli_ne 1 one_ne_zero)
  have hdet_ne : ∀ (W : Fin k → ι → Polynomial ℂ),
      (Matrix.det (Matrix.of fun i j : Fin k => W i (σ j))).eval 1 ≠ 0 →
      Matrix.det (Matrix.of fun i j : Fin k => W i (σ j)) ≠ 0 := by
    intro W h1 h0; apply h1; rw [h0, Polynomial.eval_zero]
  -- Strong induction on `d = natDegree (det (W_σ))`
  suffices hmain : ∀ d : ℕ, ∀ W : Fin k → ι → Polynomial ℂ,
      (Matrix.det (Matrix.of fun i j : Fin k => W i (σ j))) ≠ 0 →
      (Matrix.det (Matrix.of fun i j : Fin k => W i (σ j))).natDegree ≤ d →
      ∃ W' : Fin k → ι → Polynomial ℂ,
        (∀ t : ℂ, t ≠ 0 →
          Submodule.span ℂ (Set.range fun i x => (W' i x).eval t) =
          Submodule.span ℂ (Set.range fun i x => (W i x).eval t)) ∧
        LinearIndependent ℂ (fun i x => (W' i x).eval 0) by
    have hV_det : Matrix.det (Matrix.of fun i j : Fin k => V i (σ j)) ≠ 0 := by
      apply hdet_ne V
      have heval : (Matrix.det (Matrix.of fun i j : Fin k => V i (σ j))).eval 1 =
          Matrix.det (Matrix.of fun i j : Fin k => (V i (σ j)).eval 1) := by
        rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
        rfl
      rw [heval]; exact hdet1
    exact hmain _ V hV_det le_rfl
  intro d
  induction d with
  | zero =>
    intro W hW_ne hW_deg
    refine ⟨W, fun _ _ => rfl, ?_⟩
    -- `det(W_σ)` is a nonzero constant polynomial, so `det(W_σ(0)) ≠ 0`!
    have hconst : (Matrix.det (Matrix.of fun i j : Fin k => W i (σ j))).eval 0 ≠ 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hW_deg)] at hW_ne ⊢
      simpa using hW_ne
    have hdet0 : Matrix.det (Matrix.of fun i j : Fin k => (W i (σ j)).eval 0) ≠ 0 := by
      have heval : (Matrix.det (Matrix.of fun i j : Fin k => W i (σ j))).eval 0 =
          Matrix.det (Matrix.of fun i j : Fin k => (W i (σ j)).eval 0) := by
        rw [← Polynomial.coe_evalRingHom, RingHom.map_det]; rfl
      rw [← heval]; exact hconst
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hrow : Matrix.vecMul c (Matrix.of fun i j : Fin k => (W i (σ j)).eval 0) = 0 := by
      ext j
      have := congrFun hc (σ j)
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply] using this
    have hli_rows := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of fun i j : Fin k => (W i (σ j)).eval 0)).mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet0))
    exact Fintype.linearIndependent_iff.mp hli_rows c (by
      ext j; simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply] using congrFun hrow j)
  | succ d ih =>
    intro W hW_ne hW_deg
    by_cases hli0 : LinearIndependent ℂ (fun i x => (W i x).eval 0)
    · exact ⟨W, fun _ _ => rfl, hli0⟩
    · -- Linear dependence at `t = 0`: `∑ i, c i • W_i(0) = 0` with some `c j₀ ≠ 0`
      rw [Fintype.linearIndependent_iff] at hli0
      push Not at hli0
      rcases hli0 with ⟨c, hc_sum, j₀, hcj₀⟩
      -- For every `x`, `P x := ∑ i, C (c i) * W i x` vanishes at `0`, so `X ∣ P x`
      have hdvd : ∀ x : ι, Polynomial.X ∣ ∑ i : Fin k, Polynomial.C (c i) * W i x := fun x => by
        rw [show (Polynomial.X : Polynomial ℂ) = Polynomial.X - Polynomial.C 0 by simp,
          Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_finsetSum]
        have hx := congrFun hc_sum x
        simpa [Finset.sum_apply, Pi.smul_apply] using hx
      choose Q hQ using hdvd
      let W₁ : Fin k → ι → Polynomial ℂ := fun i x => if i = j₀ then Q x else W i x
      -- Step 1: for all `t ≠ 0`, `span(W₁(t)) = span(W(t))`
      have hspan_eq : ∀ t : ℂ, t ≠ 0 →
          Submodule.span ℂ (Set.range fun i x => (W₁ i x).eval t) =
          Submodule.span ℂ (Set.range fun i x => (W i x).eval t) := fun t ht => by
        have hQ_eval : ∀ x : ι, (Q x).eval t = t⁻¹ * ∑ i : Fin k, c i * (W i x).eval t := fun x => by
          have h1 := congrArg (fun p => p.eval t) (hQ x)
          simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_finsetSum,
            Polynomial.eval_C] at h1
          rw [eq_inv_mul_iff_mul_eq₀ ht]; exact h1.symm
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          by_cases hi : i = j₀
          · rcases hi with rfl
            have heq : (fun x => (W₁ i x).eval t) =
                ∑ l : Fin k, (t⁻¹ * c l) • (fun x => (W l x).eval t) := by
              ext x; simp [W₁, hQ_eval x, Finset.mul_sum, mul_assoc]
            dsimp only; rw [heq]
            exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
          · have heq : (fun x => (W₁ i x).eval t) = fun x => (W i x).eval t := by ext x; simp [W₁, hi]
            dsimp only; rw [heq]; exact Submodule.subset_span ⟨i, rfl⟩
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          by_cases hi : i = j₀
          · rcases hi with rfl
            have heq : (fun x => (W i x).eval t) =
                (c i)⁻¹ • (t • (fun x => (W₁ i x).eval t) -
                  ∑ l ∈ Finset.univ.erase i, c l • (fun x => (W₁ l x).eval t)) := by
              ext x
              have h1 : t * (W₁ i x).eval t = ∑ l : Fin k, c l * (W l x).eval t := by
                simp only [W₁, ↓reduceIte, hQ_eval x, mul_inv_cancel_left₀ ht]
              have h2 : ∑ l ∈ Finset.univ.erase i, c l * (W₁ l x).eval t =
                  ∑ l ∈ Finset.univ.erase i, c l * (W l x).eval t := by
                refine Finset.sum_congr rfl fun l hl => ?_
                simp [W₁, (Finset.mem_erase.mp hl).1]
              have h3 : ∑ l : Fin k, c l * (W l x).eval t =
                  c i * (W i x).eval t + ∑ l ∈ Finset.univ.erase i, c l * (W l x).eval t :=
                (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
              simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
              rw [h1, h2, h3, add_sub_cancel_right, inv_mul_cancel_left₀ hcj₀]
            dsimp only; rw [heq]
            refine Submodule.smul_mem _ _ (Submodule.sub_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
              (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)))
          · have heq : (fun x => (W i x).eval t) = fun x => (W₁ i x).eval t := by ext x; simp [W₁, hi]
            dsimp only; rw [heq]; exact Submodule.subset_span ⟨i, rfl⟩
      -- Step 2: `X * det(W₁_σ) = C (c j₀) * det(W_σ)`!
      have hdet_rel : Polynomial.X * Matrix.det (Matrix.of fun i j : Fin k => W₁ i (σ j)) =
          Polynomial.C (c j₀) * Matrix.det (Matrix.of fun i j : Fin k => W i (σ j)) := by
        let M₁ : Matrix (Fin k) (Fin k) (Polynomial ℂ) := Matrix.of fun i j => W₁ i (σ j)
        let M : Matrix (Fin k) (Fin k) (Polynomial ℂ) := Matrix.of fun i j => W i (σ j)
        change Polynomial.X * M₁.det = Polynomial.C (c j₀) * M.det
        have hstep : Polynomial.X * M₁.det = (M₁.updateRow j₀ ((Polynomial.X : Polynomial ℂ) • M₁ j₀)).det := by
          rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
        rw [hstep]
        have hrow_eq : M₁.updateRow j₀ ((Polynomial.X : Polynomial ℂ) • M₁ j₀) =
            M.updateRow j₀ (∑ i : Fin k, Polynomial.C (c i) • M i) := by
          refine Matrix.ext fun i j => ?_
          by_cases hi : i = j₀
          · subst hi
            simp only [Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, M₁, M,
              Matrix.of_apply, W₁, ↓reduceIte]
            exact (hQ (σ j)).symm
          · simp [M₁, M, W₁, hi]
        rw [hrow_eq, Matrix.det_updateRow_sum]
        rfl
      have hW₁_ne : Matrix.det (Matrix.of fun i j : Fin k => W₁ i (σ j)) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hdet_rel
        have hC_ne : Polynomial.C (c j₀) ≠ 0 := Polynomial.C_ne_zero.mpr hcj₀
        exact mul_ne_zero hC_ne hW_ne hdet_rel.symm
      have hW₁_deg : (Matrix.det (Matrix.of fun i j : Fin k => W₁ i (σ j))).natDegree ≤ d := by
        have hdeg_lhs : (Polynomial.X * Matrix.det (Matrix.of fun i j : Fin k => W₁ i (σ j))).natDegree =
            1 + (Matrix.det (Matrix.of fun i j : Fin k => W₁ i (σ j))).natDegree := by
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hW₁_ne, Polynomial.natDegree_X]
        have hdeg_rhs : (Polynomial.C (c j₀) * Matrix.det (Matrix.of fun i j : Fin k => W i (σ j))).natDegree =
            (Matrix.det (Matrix.of fun i j : Fin k => W i (σ j))).natDegree := by
          rw [Polynomial.natDegree_C_mul hcj₀]
        rw [hdet_rel] at hdeg_lhs
        omega
      obtain ⟨W', hW'_span, hW'_li⟩ := ih W₁ hW₁_ne hW₁_deg
      exact ⟨W', fun t ht => (hW'_span t ht).trans (hspan_eq t ht), hW'_li⟩

/-- Explicit Gram-Schmidt orthonormalization of a `k`-frame `v : Fin k → ι → ℂ`. -/
def gramSchmidtAux {ι : Type*} [Fintype ι] :
    (k : ℕ) → (Fin k → ι → ℂ) → (Fin k → ι → ℂ)
  | 0, _ => Fin.elim0
  | k + 1, v =>
    let prev := gramSchmidtAux k (fun i => v i.castSucc)
    let raw : ι → ℂ := v (Fin.last k) - ∑ i : Fin k, innerC (prev i) (v (Fin.last k)) • prev i
    let normR : ℝ := Real.sqrt (∑ x : ι, ‖raw x‖ ^ 2)
    Fin.snoc prev ((normR : ℂ)⁻¹ • raw)

lemma gramSchmidtAux_isONFrame_and_span {ι : Type*} [Fintype ι] :
    ∀ (k : ℕ) (v : Fin k → ι → ℂ), LinearIndependent ℂ v →
      IsONFrame (gramSchmidtAux k v) ∧ frameSpan (gramSchmidtAux k v) = frameSpan v
  | 0, v, _ => by
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    simp [frameSpan, gramSchmidtAux, Set.range_eq_empty]
  | k + 1, v, hli => by
    have hli_prev : LinearIndependent ℂ (fun i : Fin k => v i.castSucc) :=
      hli.comp Fin.castSucc (Fin.castSucc_injective k)
    obtain ⟨hprev_on, hprev_span⟩ := gramSchmidtAux_isONFrame_and_span k (fun i => v i.castSucc) hli_prev
    set prev := gramSchmidtAux k (fun i => v i.castSucc)
    set raw : ι → ℂ := v (Fin.last k) - ∑ i : Fin k, innerC (prev i) (v (Fin.last k)) • prev i
    set normR : ℝ := Real.sqrt (∑ x : ι, ‖raw x‖ ^ 2)
    have hraw_ne : raw ≠ 0 := by
      intro h0
      have hv_mem : v (Fin.last k) ∈ frameSpan prev := by
        have heq : v (Fin.last k) = ∑ i : Fin k, innerC (prev i) (v (Fin.last k)) • prev i :=
          sub_eq_zero.mp h0
        rw [heq]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [hprev_span, frameSpan, Submodule.mem_span_range_iff_exists_fun] at hv_mem
      rcases hv_mem with ⟨c, hc⟩
      let c' : Fin (k + 1) → ℂ := Fin.snoc c (-1)
      have hsum0 : ∑ i : Fin (k + 1), c' i • v i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [c', Fin.snoc_castSucc, Fin.snoc_last, neg_one_smul, hc, add_neg_cancel]
      have hlast := Fintype.linearIndependent_iff.mp hli c' hsum0 (Fin.last k)
      simp [c'] at hlast
    have hnorm_sq_pos : 0 < ∑ x : ι, ‖raw x‖ ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : ∑ x : ι, ‖raw x‖ ^ 2 = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact hraw_ne (innerC_self_eq_zero (by rw [innerC_self_eq_sum_normSq, h0]; simp))
    have hnormR_pos : 0 < normR := Real.sqrt_pos.mpr hnorm_sq_pos
    have hnormC_ne : (normR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnormR_pos)
    have hraw_orth : ∀ i : Fin k, innerC (prev i) raw = 0 := fun i => by
      dsimp only [raw]
      rw [sub_eq_add_neg, innerC_add_right]
      have hneg : innerC (prev i) (-(∑ j : Fin k, innerC (prev j) (v (Fin.last k)) • prev j)) =
          -innerC (prev i) (v (Fin.last k)) := by
        have hsm : -(∑ j : Fin k, innerC (prev j) (v (Fin.last k)) • prev j) =
            (-1 : ℂ) • (∑ j : Fin k, innerC (prev j) (v (Fin.last k)) • prev j) := by simp
        rw [hsm, innerC_smul_right, innerC_sum_right]
        simp_rw [innerC_smul_right, hprev_on i]
        simp
      rw [hneg, add_neg_cancel]
    have hraw_self : innerC ((normR : ℂ)⁻¹ • raw) ((normR : ℂ)⁻¹ • raw) = 1 := by
      have h1 : innerC ((normR : ℂ)⁻¹ • raw) ((normR : ℂ)⁻¹ • raw) =
          (star (normR : ℂ)⁻¹ * (normR : ℂ)⁻¹) * innerC raw raw := by
        simp only [innerC, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1, innerC_self_eq_sum_normSq]
      have hst : star (normR : ℂ)⁻¹ = (normR : ℂ)⁻¹ := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [hst, ← Real.sq_sqrt (le_of_lt hnorm_sq_pos)]
      change ((normR : ℂ)⁻¹ * (normR : ℂ)⁻¹) * ((normR ^ 2 : ℝ) : ℂ) = 1
      push_cast; field_simp [hnormC_ne]
    constructor
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [gramSchmidtAux, Fin.snoc_last, ↓reduceIte]; exact hraw_self
        · have hne : Fin.last k ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
          simp only [gramSchmidtAux, Fin.snoc_last, Fin.snoc_castSucc, hne, ↓reduceIte]
          have hconj : innerC ((normR : ℂ)⁻¹ • raw) (prev j') =
              star (innerC (prev j') ((normR : ℂ)⁻¹ • raw)) := by
            simp [innerC, mul_comm]
          rw [hconj, innerC_smul_right, hraw_orth j', mul_zero, star_zero]
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · have hne : i'.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last i').ne
          simp only [gramSchmidtAux, Fin.snoc_last, Fin.snoc_castSucc, hne, ↓reduceIte]
          rw [innerC_smul_right, hraw_orth i', mul_zero]
        · simp only [gramSchmidtAux, Fin.snoc_castSucc]
          have heq : (i'.castSucc = j'.castSucc) ↔ (i' = j') := Fin.castSucc_inj
          simpa [heq] using hprev_on i' j'
    · apply le_antisymm
      · rw [frameSpan, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [gramSchmidtAux, Fin.snoc_last]
          refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨Fin.last k, rfl⟩) ?_)
          refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
          have hmem : prev j ∈ frameSpan (fun l : Fin k => v l.castSucc) := by
            rw [← hprev_span]; exact Submodule.subset_span ⟨j, rfl⟩
          exact Submodule.span_mono (by rintro _ ⟨l, rfl⟩; exact ⟨l.castSucc, rfl⟩) hmem
        · simp only [gramSchmidtAux, Fin.snoc_castSucc]
          have hmem : prev i' ∈ frameSpan (fun l : Fin k => v l.castSucc) := by
            rw [← hprev_span]; exact Submodule.subset_span ⟨i', rfl⟩
          exact Submodule.span_mono (by rintro _ ⟨l, rfl⟩; exact ⟨l.castSucc, rfl⟩) hmem
      · rw [frameSpan, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · have heq : v (Fin.last k) =
              (normR : ℂ) • ((normR : ℂ)⁻¹ • raw) +
                ∑ j : Fin k, innerC (prev j) (v (Fin.last k)) • prev j := by
            rw [smul_smul, mul_inv_cancel₀ hnormC_ne, one_smul]; dsimp only [raw]; abel
          rw [heq]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
          · exact Submodule.subset_span ⟨Fin.last k, by simp [gramSchmidtAux, prev, raw, normR]⟩
          · exact Submodule.subset_span ⟨j.castSucc, by simp [gramSchmidtAux, prev]⟩
        · have hmem : v i'.castSucc ∈ frameSpan prev := by
            rw [hprev_span]; exact Submodule.subset_span ⟨i', rfl⟩
          exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, by simp [gramSchmidtAux, prev]⟩) hmem

lemma continuousAt_gramSchmidtAux {ι : Type*} [Fintype ι] :
    ∀ (k : ℕ) (v : Fin k → ι → ℂ), LinearIndependent ℂ v →
      ContinuousAt (gramSchmidtAux k) v
  | 0, _, _ => continuousAt_const
  | k + 1, v, hli => by
    have hli_prev : LinearIndependent ℂ (fun i : Fin k => v i.castSucc) :=
      hli.comp Fin.castSucc (Fin.castSucc_injective k)
    have hcont_prev : ContinuousAt (fun w : Fin (k + 1) → ι → ℂ => gramSchmidtAux k (fun i => w i.castSucc)) v :=
      (continuousAt_gramSchmidtAux k (fun i => v i.castSucc) hli_prev).comp
        (continuous_pi fun i => continuous_apply i.castSucc).continuousAt
    -- Abstract `F` as a universally quantified function to prevent `whnf` from unfolding `gramSchmidtAux`
    have hstep : ∀ (F : (Fin (k + 1) → ι → ℂ) → Fin k → ι → ℂ), ContinuousAt F v →
        (v (Fin.last k) - ∑ i : Fin k, innerC (F v i) (v (Fin.last k)) • F v i) ≠ 0 →
        ContinuousAt (fun w : Fin (k + 1) → ι → ℂ =>
          let raw := w (Fin.last k) - ∑ i : Fin k, innerC (F w i) (w (Fin.last k)) • F w i
          let normR := Real.sqrt (∑ x : ι, ‖raw x‖ ^ 2)
          Fin.snoc (α := fun _ => ι → ℂ) (F w) ((normR : ℂ)⁻¹ • raw)) v := by
      intro F hF hraw0_ne
      have hFi : ∀ i : Fin k, ContinuousAt (fun w => F w i) v := fun i => continuousAt_pi.mp hF i
      have hlast : ContinuousAt (fun w : Fin (k + 1) → ι → ℂ => w (Fin.last k)) v :=
        (continuous_apply (Fin.last k)).continuousAt
      have hterm : ∀ i : Fin k, ContinuousAt (fun w => innerC (F w i) (w (Fin.last k)) • F w i) v := fun i =>
        (continuous_innerC.continuousAt.comp ((hFi i).prodMk hlast)).smul (hFi i)
      have hraw : ContinuousAt (fun w : Fin (k + 1) → ι → ℂ =>
          w (Fin.last k) - ∑ i : Fin k, innerC (F w i) (w (Fin.last k)) • F w i) v :=
        hlast.sub (tendsto_finsetSum Finset.univ fun i _ => hterm i)
      have hnorm0_pos : 0 < Real.sqrt (∑ x : ι, ‖(v (Fin.last k) - ∑ i : Fin k, innerC (F v i) (v (Fin.last k)) • F v i) x‖ ^ 2) := by
        refine Real.sqrt_pos.mpr ?_
        by_contra hle; push Not at hle
        have h0 : ∑ x : ι, ‖(v (Fin.last k) - ∑ i : Fin k, innerC (F v i) (v (Fin.last k)) • F v i) x‖ ^ 2 = 0 :=
          le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        exact hraw0_ne (innerC_self_eq_zero (by rw [innerC_self_eq_sum_normSq, h0]; simp))
      have hnorm : ContinuousAt (fun w : Fin (k + 1) → ι → ℂ =>
          ((Real.sqrt (∑ x : ι, ‖(w (Fin.last k) - ∑ i : Fin k, innerC (F w i) (w (Fin.last k)) • F w i) x‖ ^ 2) : ℝ) : ℂ)⁻¹) v := by
        refine ContinuousAt.inv₀ ?_ (Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm0_pos))
        refine Complex.continuous_ofReal.continuousAt.comp (Real.continuous_sqrt.continuousAt.comp ?_)
        exact tendsto_finsetSum Finset.univ fun x _ => (((continuousAt_pi.mp hraw x).norm).pow 2)
      have hlast_vec := hnorm.smul hraw
      rw [continuousAt_pi]; intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [Fin.snoc_last]; exact hlast_vec
      · simp only [Fin.snoc_castSucc]; exact hFi i'
    obtain ⟨_, hprev_span⟩ := gramSchmidtAux_isONFrame_and_span k (fun i => v i.castSucc) hli_prev
    have hraw0_ne : (v (Fin.last k) - ∑ i : Fin k,
        innerC (gramSchmidtAux k (fun j => v j.castSucc) i) (v (Fin.last k)) •
          gramSchmidtAux k (fun j => v j.castSucc) i) ≠ 0 := by
      intro h0
      have hv_mem : v (Fin.last k) ∈ frameSpan (gramSchmidtAux k (fun j => v j.castSucc)) := by
        have heq : v (Fin.last k) = ∑ i : Fin k, innerC (gramSchmidtAux k (fun j => v j.castSucc) i) (v (Fin.last k)) •
            gramSchmidtAux k (fun j => v j.castSucc) i := sub_eq_zero.mp h0
        rw [heq]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [hprev_span, frameSpan, Submodule.mem_span_range_iff_exists_fun] at hv_mem
      rcases hv_mem with ⟨c, hc⟩
      have hlast := Fintype.linearIndependent_iff.mp hli (Fin.snoc c (-1)) (by
        rw [Fin.sum_univ_castSucc]; simp [hc]) (Fin.last k)
      simp at hlast
    exact hstep (fun w => gramSchmidtAux k (fun i => w i.castSucc)) hcont_prev hraw0_ne

/-- **Master 1-Parameter Polynomial Subspace Limit Theorem:**
Given `V : Fin k → ι → Polynomial ℂ` linearly independent at every `t ≠ 0`, there exist an
orthonormal `k`-frame `U₀` and a family `U : ℂ → Fin k → ι → ℂ` such that:
1. For all `t ≠ 0`, `IsONFrame (U t)` and `frameSpan (U t) = span(V(t))`;
2. `Tendsto U (𝓝 0) (𝓝 U₀)`! -/
theorem exists_poly_limit_frame {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Fin k → ι → Polynomial ℂ)
    (hli_ne : ∀ t : ℂ, t ≠ 0 → LinearIndependent ℂ (fun i x => (V i x).eval t)) :
    ∃ (U₀ : Fin k → ι → ℂ) (U : ℂ → Fin k → ι → ℂ),
      IsONFrame U₀ ∧
      (∀ t : ℂ, t ≠ 0 →
        IsONFrame (U t) ∧
        frameSpan (U t) = Submodule.span ℂ (Set.range fun i x => (V i x).eval t)) ∧
      Tendsto U (𝓝 0) (𝓝 U₀) := by
  obtain ⟨W, hW_span, hW_li0⟩ := exists_poly_frame_indep_at_zero V hli_ne
  let evalW : ℂ → Fin k → ι → ℂ := fun t i x => (W i x).eval t
  let U : ℂ → Fin k → ι → ℂ := fun t => gramSchmidtAux k (evalW t)
  have hli_W : ∀ t : ℂ, t ≠ 0 → LinearIndependent ℂ (evalW t) := fun t ht => by
    have hsp := hW_span t ht
    have hdim : Module.finrank ℂ (Submodule.span ℂ (Set.range (evalW t))) = k := by
      rw [hsp, finrank_span_eq_card (hli_ne t ht), Fintype.card_fin]
    have hcard : Fintype.card (Fin k) = Module.finrank ℂ (Submodule.span ℂ (Set.range (evalW t))) := by
      rw [hdim, Fintype.card_fin]
    -- `k` vectors spanning a `k`-dimensional space are linearly independent
    have htop : Submodule.span ℂ (Set.range (fun i : Fin k => (⟨evalW t i, Submodule.subset_span ⟨i, rfl⟩⟩ :
        Submodule.span ℂ (Set.range (evalW t))))) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨w, hw⟩ _
      rw [Submodule.mem_span_range_iff_exists_fun] at hw ⊢
      rcases hw with ⟨c, rfl⟩
      exact ⟨c, Subtype.ext (by simp)⟩
    have hli_sub := linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge hcard
    rw [Fintype.linearIndependent_iff] at hli_sub ⊢
    intro c hc
    exact hli_sub c (Subtype.ext (by simpa using hc))
  have hU0_on : IsONFrame (U 0) := (gramSchmidtAux_isONFrame_and_span k (evalW 0) hW_li0).1
  have hcont_evalW : Continuous evalW :=
    continuous_pi fun i => continuous_pi fun x => (W i x).continuous
  have htend : Tendsto U (𝓝 0) (𝓝 (U 0)) :=
    (continuousAt_gramSchmidtAux k (evalW 0) hW_li0).comp hcont_evalW.continuousAt
  refine ⟨U 0, U, hU0_on, fun t ht => ?_, htend⟩
  obtain ⟨hon, hsp⟩ := gramSchmidtAux_isONFrame_and_span k (evalW t) (hli_W t ht)
  exact ⟨hon, hsp.trans (hW_span t ht)⟩

end

end OMA.BR3Apolarity

/-!
# Section 3: Border Apolarity for `3 × 3` Matrix Multiplication

We prove that if `HasBorderRankLE r` (for `r ≤ 16`, in fact for any `r ≤ 16` using our explicit
16-point generic basis configuration), then there exist three `r`-dimensional subspaces
`E₁₁₀, E₁₀₁, E₀₁₁ ⊆ (Idx × Idx) → ℂ` satisfying all border-apolarity conditions:
1. Containment of the `matMul` flattenings (`sliceC`, `sliceB`, `sliceA`);
2. The `(210)` and `(120)` symmetry-kernel dimension tests on each of `E₁₁₀, E₁₀₁, E₀₁₁`;
3. The `(111)` triple-intersection test `r ≤ finrank (tens110 E₁₁₀ ⊓ tens101 E₁₀₁ ⊓ tens011 E₀₁₁)`.
-/

namespace OMA.BR3Apolarity

noncomputable section

abbrev Idx : Type := Fin 3 × Fin 3
abbrev Pair : Type := Idx × Idx
abbrev Triple : Type := Idx × Idx × Idx

/-- Outer product of two vectors in `ℂ⁹` as a vector in `ℂ⁸¹`. -/
def vecProd (u v : Idx → ℂ) : Pair → ℂ := fun pq => u pq.1 * v pq.2

/-- Outer product of three vectors in `ℂ⁹` as a vector in `ℂ⁷²⁹`. -/
def vecProd3 (u v w : Idx → ℂ) : Triple → ℂ := fun pqs => u pqs.1 * v pqs.2.1 * w pqs.2.2

/-- Flattening slices of `matMul` in `A ⊗ B`, `A ⊗ C`, `B ⊗ C`. -/
def matMulSliceC (s : Idx) : Pair → ℂ :=
  fun pq => OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul pq.1 pq.2 s

def matMulSliceB (q : Idx) : Pair → ℂ :=
  fun ps => OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul ps.1 q ps.2

def matMulSliceA (p : Idx) : Pair → ℂ :=
  fun qs => OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul p qs.1 qs.2

/-- `E ⊗ C ⊆ A ⊗ B ⊗ C`: tensors whose `s`-slices `(p, q) ↦ T(p, q, s)` lie in `E`. -/
def tens110 (E : Submodule ℂ (Pair → ℂ)) : Submodule ℂ (Triple → ℂ) where
  carrier := {T | ∀ s : Idx, (fun pq : Pair => T (pq.1, pq.2, s)) ∈ E}
  add_mem' ha hb s := E.add_mem (ha s) (hb s)
  zero_mem' _ := E.zero_mem
  smul_mem' c _ ha s := E.smul_mem c (ha s)

/-- `E ⊗ B ⊆ A ⊗ B ⊗ C`: tensors whose `q`-slices `(p, s) ↦ T(p, q, s)` lie in `E`. -/
def tens101 (E : Submodule ℂ (Pair → ℂ)) : Submodule ℂ (Triple → ℂ) where
  carrier := {T | ∀ q : Idx, (fun ps : Pair => T (ps.1, q, ps.2)) ∈ E}
  add_mem' ha hb q := E.add_mem (ha q) (hb q)
  zero_mem' _ := E.zero_mem
  smul_mem' c _ ha q := E.smul_mem c (ha q)

/-- `E ⊗ A ⊆ A ⊗ B ⊗ C`: tensors whose `p`-slices `(q, s) ↦ T(p, q, s)` lie in `E`. -/
def tens011 (E : Submodule ℂ (Pair → ℂ)) : Submodule ℂ (Triple → ℂ) where
  carrier := {T | ∀ p : Idx, (fun qs : Pair => T (p, qs.1, qs.2)) ∈ E}
  add_mem' ha hb p := E.add_mem (ha p) (hb p)
  zero_mem' _ := E.zero_mem
  smul_mem' c _ ha p := E.smul_mem c (ha p)

/-- `S²A ⊗ B ⊆ A ⊗ B ⊗ A`: symmetric in slots 1 and 3. -/
def sym210 : Submodule ℂ (Triple → ℂ) where
  carrier := {T | ∀ p₁ q p₂ : Idx, T (p₁, q, p₂) = T (p₂, q, p₁)}
  add_mem' ha hb p₁ q p₂ := by simp [ha p₁ q p₂, hb p₁ q p₂]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ ha p₁ q p₂ := by simp [ha p₁ q p₂]

/-- `A ⊗ S²B ⊆ A ⊗ B ⊗ B`: symmetric in slots 2 and 3. -/
def sym120 : Submodule ℂ (Triple → ℂ) where
  carrier := {T | ∀ p q₁ q₂ : Idx, T (p, q₁, q₂) = T (p, q₂, q₁)}
  add_mem' ha hb p q₁ q₂ := by simp [ha p q₁ q₂, hb p q₁ q₂]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ ha p q₁ q₂ := by simp [ha p q₁ q₂]

/-- Unified `(210)` and `(120)` border-apolarity tests for a subspace `E ⊆ Pair → ℂ`. -/
def Passes210120 (r : ℕ) (E : Submodule ℂ (Pair → ℂ)) : Prop :=
  r ≤ Module.finrank ℂ (tens110 E ⊓ sym210 : Submodule ℂ (Triple → ℂ)) ∧
  r ≤ Module.finrank ℂ (tens110 E ⊓ sym120 : Submodule ℂ (Triple → ℂ))

/-- Full border-apolarity witness triple `(E₁₁₀, E₁₀₁, E₀₁₁)` for `matMul` at border rank `r`. -/
structure IsApolarTriple (r : ℕ) (E₁₁₀ E₁₀₁ E₀₁₁ : Submodule ℂ (Pair → ℂ)) : Prop where
  dim110 : Module.finrank ℂ E₁₁₀ = r
  dim101 : Module.finrank ℂ E₁₀₁ = r
  dim011 : Module.finrank ℂ E₀₁₁ = r
  sliceC : ∀ s : Idx, matMulSliceC s ∈ E₁₁₀
  sliceB : ∀ q : Idx, matMulSliceB q ∈ E₁₀₁
  sliceA : ∀ p : Idx, matMulSliceA p ∈ E₀₁₁
  pass110 : Passes210120 r E₁₁₀
  pass101 : Passes210120 r E₁₀₁
  pass011 : Passes210120 r E₀₁₁
  pass111 : r ≤ Module.finrank ℂ (tens110 E₁₁₀ ⊓ tens101 E₁₀₁ ⊓ tens011 E₀₁₁ : Submodule ℂ (Triple → ℂ))

/-- Closedness of `frameSpan` membership under simultaneous convergence `U_n → U`, `v_n → v`. -/
lemma mem_frameSpan_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {k : ℕ} {ι : Type*} [Fintype ι]
    {U : α → Fin k → ι → ℂ} {U₀ : Fin k → ι → ℂ} {v : α → ι → ℂ} {v₀ : ι → ℂ}
    (hU : ∀ᶠ a in l, IsONFrame (U a)) (hU₀ : IsONFrame U₀)
    (htU : Tendsto U l (𝓝 U₀)) (htv : Tendsto v l (𝓝 v₀))
    (hmem : ∀ᶠ a in l, v a ∈ frameSpan (U a)) :
    v₀ ∈ frameSpan U₀ := by
  rw [mem_frameSpan_iff_proj_eq hU₀]
  have hproj : ∀ᶠ a in l, frameProj (U a) (v a) = v a :=
    (hU.and hmem).mono fun a ⟨h1, h2⟩ => (mem_frameSpan_iff_proj_eq h1 (v a)).mp h2
  have ht1 : Tendsto (fun a => frameProj (U a) (v a)) l (𝓝 (frameProj U₀ v₀)) := by
    unfold frameProj
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    have htUi : Tendsto (fun a => U a i) l (𝓝 (U₀ i)) := tendsto_pi_nhds.mp htU i
    have htinn : Tendsto (fun a => innerC (U a i) (v a)) l (𝓝 (innerC (U₀ i) v₀)) := by
      unfold innerC
      refine tendsto_finsetSum Finset.univ fun x _ => ?_
      exact ((tendsto_pi_nhds.mp htUi x).star).mul (tendsto_pi_nhds.mp htv x)
    exact htinn.smul htUi
  have ht2 : Tendsto (fun a => frameProj (U a) (v a)) l (𝓝 v₀) :=
    htv.congr' (hproj.mono fun _ h => h.symm)
  exact tendsto_nhds_unique ht1 ht2

/-- Helper: lift a cluster point of `l.map W` to a finer filter `l' ≤ l` with `Tendsto W l' (𝓝 W₀)`. -/
lemma neBot_inf_comap_of_clusterPt {α β : Type*} [TopologicalSpace β] {l : Filter α}
    {W : α → β} {W₀ : β} (hcl : ClusterPt W₀ (l.map W)) :
    (l ⊓ comap W (𝓝 W₀)).NeBot := by
  rw [← Filter.map_neBot_iff W, Filter.push_pull, inf_comm]
  exact hcl

/-- Closedness of `Passes210120 r (frameSpan U)` along any filter with `NeBot` (compactness of `St(r, 729)`). -/
lemma passes210120_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {r : ℕ}
    {U : α → Fin r → Pair → ℂ} {U₀ : Fin r → Pair → ℂ}
    (hU : ∀ᶠ a in l, IsONFrame (U a)) (hU₀ : IsONFrame U₀)
    (htU : Tendsto U l (𝓝 U₀))
    (hpass : ∀ᶠ a in l, Passes210120 r (frameSpan (U a))) :
    Passes210120 r (frameSpan U₀) := by
  constructor
  · have hex : ∀ᶠ a in l, ∃ W : Fin r → Triple → ℂ, IsONFrame W ∧
        ∀ i, W i ∈ (tens110 (frameSpan (U a)) ⊓ sym210 : Submodule ℂ (Triple → ℂ)) :=
      hpass.mono fun a ha => exists_isONFrame_of_finrank_ge _ ha.1
    classical
    let good : Set α := {a | IsONFrame (U a) ∧ ∃ W : Fin r → Triple → ℂ, IsONFrame W ∧
      ∀ i, W i ∈ (tens110 (frameSpan (U a)) ⊓ sym210 : Submodule ℂ (Triple → ℂ))}
    have hgood : good ∈ l := hU.and hex
    rcases Filter.nonempty_of_mem hgood with ⟨a₀, ha₀⟩
    let W : α → Fin r → Triple → ℂ := fun a =>
      if h : a ∈ good then Classical.choose h.2 else Classical.choose ha₀.2
    have hW_mem_K : ∀ a, W a ∈ {W : Fin r → Triple → ℂ | IsONFrame W} := fun a => by
      dsimp only [W]; split_ifs with h
      · exact (Classical.choose_spec h.2).1
      · exact (Classical.choose_spec ha₀.2).1
    obtain ⟨W₀, hW₀_on, hcl⟩ := isCompact_isONFrame.exists_clusterPt (f := l.map W)
      (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall hW_mem_K)))
    let l' : Filter α := l ⊓ comap W (𝓝 W₀)
    have hl' : l'.NeBot := neBot_inf_comap_of_clusterPt hcl
    have hle : l' ≤ l := inf_le_left
    have htW : Tendsto W l' (𝓝 W₀) := tendsto_comap.mono_left inf_le_right
    have htU' : Tendsto U l' (𝓝 U₀) := htU.mono_left hle
    have hgood' : ∀ᶠ a in l', a ∈ good := hle hgood
    refine finrank_ge_of_isONFrame hW₀_on fun i => ⟨?_, ?_⟩
    · intro s
      refine mem_frameSpan_of_tendsto (hgood'.mono fun a ha => ha.1) hU₀ htU'
        (tendsto_pi_nhds.mpr fun pq => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htW i) (pq.1, pq.2, s))
        (hgood'.mono fun a ha => ?_)
      have hWeq : W a = Classical.choose ha.2 := dif_pos ha
      rw [hWeq]
      exact ((Classical.choose_spec ha.2).2 i).1 s
    · intro p₁ q p₂
      have heq : ∀ᶠ a in l', W a i (p₁, q, p₂) = W a i (p₂, q, p₁) :=
        hgood'.mono fun a ha => by
          have hWeq : W a = Classical.choose ha.2 := dif_pos ha
          rw [hWeq]
          exact ((Classical.choose_spec ha.2).2 i).2 p₁ q p₂
      have ht1 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htW i) (p₁, q, p₂)
      have ht2 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htW i) (p₂, q, p₁)
      exact tendsto_nhds_unique ht1 (ht2.congr' (heq.mono fun _ h => h.symm))
  · have hex : ∀ᶠ a in l, ∃ W : Fin r → Triple → ℂ, IsONFrame W ∧
        ∀ i, W i ∈ (tens110 (frameSpan (U a)) ⊓ sym120 : Submodule ℂ (Triple → ℂ)) :=
      hpass.mono fun a ha => exists_isONFrame_of_finrank_ge _ ha.2
    classical
    let good : Set α := {a | IsONFrame (U a) ∧ ∃ W : Fin r → Triple → ℂ, IsONFrame W ∧
      ∀ i, W i ∈ (tens110 (frameSpan (U a)) ⊓ sym120 : Submodule ℂ (Triple → ℂ))}
    have hgood : good ∈ l := hU.and hex
    rcases Filter.nonempty_of_mem hgood with ⟨a₀, ha₀⟩
    let W : α → Fin r → Triple → ℂ := fun a =>
      if h : a ∈ good then Classical.choose h.2 else Classical.choose ha₀.2
    have hW_mem_K : ∀ a, W a ∈ {W : Fin r → Triple → ℂ | IsONFrame W} := fun a => by
      dsimp only [W]; split_ifs with h
      · exact (Classical.choose_spec h.2).1
      · exact (Classical.choose_spec ha₀.2).1
    obtain ⟨W₀, hW₀_on, hcl⟩ := isCompact_isONFrame.exists_clusterPt (f := l.map W)
      (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall hW_mem_K)))
    let l' : Filter α := l ⊓ comap W (𝓝 W₀)
    have hl' : l'.NeBot := neBot_inf_comap_of_clusterPt hcl
    have hle : l' ≤ l := inf_le_left
    have htW : Tendsto W l' (𝓝 W₀) := tendsto_comap.mono_left inf_le_right
    have htU' : Tendsto U l' (𝓝 U₀) := htU.mono_left hle
    have hgood' : ∀ᶠ a in l', a ∈ good := hle hgood
    refine finrank_ge_of_isONFrame hW₀_on fun i => ⟨?_, ?_⟩
    · intro s
      refine mem_frameSpan_of_tendsto (hgood'.mono fun a ha => ha.1) hU₀ htU'
        (tendsto_pi_nhds.mpr fun pq => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htW i) (pq.1, pq.2, s))
        (hgood'.mono fun a ha => ?_)
      have hWeq : W a = Classical.choose ha.2 := dif_pos ha
      rw [hWeq]
      exact ((Classical.choose_spec ha.2).2 i).1 s
    · intro p q₁ q₂
      have heq : ∀ᶠ a in l', W a i (p, q₁, q₂) = W a i (p, q₂, q₁) :=
        hgood'.mono fun a ha => by
          have hWeq : W a = Classical.choose ha.2 := dif_pos ha
          rw [hWeq]
          exact ((Classical.choose_spec ha.2).2 i).2 p q₁ q₂
      have ht1 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htW i) (p, q₁, q₂)
      have ht2 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htW i) (p, q₂, q₁)
      exact tendsto_nhds_unique ht1 (ht2.congr' (heq.mono fun _ h => h.symm))

/-- Closedness of the `(111)` intersection test along any filter with `NeBot`. -/
lemma pass111_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {r : ℕ}
    {U₁₁₀ U₁₀₁ U₀₁₁ : α → Fin r → Pair → ℂ} {U110₀ U101₀ U011₀ : Fin r → Pair → ℂ}
    (h110 : ∀ᶠ a in l, IsONFrame (U₁₁₀ a)) (h101 : ∀ᶠ a in l, IsONFrame (U₁₀₁ a))
    (h011 : ∀ᶠ a in l, IsONFrame (U₀₁₁ a))
    (h110₀ : IsONFrame U110₀) (h101₀ : IsONFrame U101₀) (h011₀ : IsONFrame U011₀)
    (ht110 : Tendsto U₁₁₀ l (𝓝 U110₀)) (ht101 : Tendsto U₁₀₁ l (𝓝 U101₀)) (ht011 : Tendsto U₀₁₁ l (𝓝 U011₀))
    (hpass : ∀ᶠ a in l, r ≤ Module.finrank ℂ
      (tens110 (frameSpan (U₁₁₀ a)) ⊓ tens101 (frameSpan (U₁₀₁ a)) ⊓ tens011 (frameSpan (U₀₁₁ a)) :
        Submodule ℂ (Triple → ℂ))) :
    r ≤ Module.finrank ℂ
      (tens110 (frameSpan U110₀) ⊓ tens101 (frameSpan U101₀) ⊓ tens011 (frameSpan U011₀) :
        Submodule ℂ (Triple → ℂ)) := by
  classical
  have hex : ∀ᶠ a in l, ∃ W : Fin r → Triple → ℂ, IsONFrame W ∧
      ∀ i, W i ∈ (tens110 (frameSpan (U₁₁₀ a)) ⊓ tens101 (frameSpan (U₁₀₁ a)) ⊓ tens011 (frameSpan (U₀₁₁ a)) :
        Submodule ℂ (Triple → ℂ)) :=
    hpass.mono fun a ha => exists_isONFrame_of_finrank_ge _ ha
  let good : Set α := {a | IsONFrame (U₁₁₀ a) ∧ IsONFrame (U₁₀₁ a) ∧ IsONFrame (U₀₁₁ a) ∧
    ∃ W : Fin r → Triple → ℂ, IsONFrame W ∧
      ∀ i, W i ∈ (tens110 (frameSpan (U₁₁₀ a)) ⊓ tens101 (frameSpan (U₁₀₁ a)) ⊓ tens011 (frameSpan (U₀₁₁ a)) :
        Submodule ℂ (Triple → ℂ))}
  have hgood : good ∈ l := h110.and (h101.and (h011.and hex))
  rcases Filter.nonempty_of_mem hgood with ⟨a₀, ha₀⟩
  let W : α → Fin r → Triple → ℂ := fun a =>
    if h : a ∈ good then Classical.choose h.2.2.2 else Classical.choose ha₀.2.2.2
  have hW_mem_K : ∀ a, W a ∈ {W : Fin r → Triple → ℂ | IsONFrame W} := fun a => by
    dsimp only [W]; split_ifs with h
    · exact (Classical.choose_spec h.2.2.2).1
    · exact (Classical.choose_spec ha₀.2.2.2).1
  obtain ⟨W₀, hW₀_on, hcl⟩ := isCompact_isONFrame.exists_clusterPt (f := l.map W)
    (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall hW_mem_K)))
  let l' : Filter α := l ⊓ comap W (𝓝 W₀)
  have hl' : l'.NeBot := neBot_inf_comap_of_clusterPt hcl
  have hle : l' ≤ l := inf_le_left
  have htW : Tendsto W l' (𝓝 W₀) := tendsto_comap.mono_left inf_le_right
  have hgood' : ∀ᶠ a in l', a ∈ good := hle hgood
  refine finrank_ge_of_isONFrame hW₀_on fun i => ⟨⟨?_, ?_⟩, ?_⟩
  · intro s
    refine mem_frameSpan_of_tendsto (hgood'.mono fun a ha => ha.1) h110₀ (ht110.mono_left hle)
      (tendsto_pi_nhds.mpr fun pq => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htW i) (pq.1, pq.2, s))
      (hgood'.mono fun a ha => ?_)
    have hWeq : W a = Classical.choose ha.2.2.2 := dif_pos ha
    rw [hWeq]
    exact ((Classical.choose_spec ha.2.2.2).2 i).1.1 s
  · intro q
    refine mem_frameSpan_of_tendsto (hgood'.mono fun a ha => ha.2.1) h101₀ (ht101.mono_left hle)
      (tendsto_pi_nhds.mpr fun ps => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htW i) (ps.1, q, ps.2))
      (hgood'.mono fun a ha => ?_)
    have hWeq : W a = Classical.choose ha.2.2.2 := dif_pos ha
    rw [hWeq]
    exact ((Classical.choose_spec ha.2.2.2).2 i).1.2 q
  · intro p
    refine mem_frameSpan_of_tendsto (hgood'.mono fun a ha => ha.2.2.1) h011₀ (ht011.mono_left hle)
      (tendsto_pi_nhds.mpr fun qs => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htW i) (p, qs.1, qs.2))
      (hgood'.mono fun a ha => ?_)
    have hWeq : W a = Classical.choose ha.2.2.2 := dif_pos ha
    rw [hWeq]
    exact ((Classical.choose_spec ha.2.2.2).2 i).2 p

/-- Closedness of `IsApolarTriple r` under convergence of orthonormal frames! -/
lemma isApolarTriple_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {r : ℕ}
    {U₁₁₀ U₁₀₁ U₀₁₁ : α → Fin r → Pair → ℂ} {U110₀ U101₀ U011₀ : Fin r → Pair → ℂ}
    (h110 : ∀ᶠ a in l, IsONFrame (U₁₁₀ a)) (h101 : ∀ᶠ a in l, IsONFrame (U₁₀₁ a))
    (h011 : ∀ᶠ a in l, IsONFrame (U₀₁₁ a))
    (h110₀ : IsONFrame U110₀) (h101₀ : IsONFrame U101₀) (h011₀ : IsONFrame U011₀)
    (ht110 : Tendsto U₁₁₀ l (𝓝 U110₀)) (ht101 : Tendsto U₁₀₁ l (𝓝 U101₀)) (ht011 : Tendsto U₀₁₁ l (𝓝 U011₀))
    (hap : ∀ᶠ a in l, IsApolarTriple r (frameSpan (U₁₁₀ a)) (frameSpan (U₁₀₁ a)) (frameSpan (U₀₁₁ a))) :
    IsApolarTriple r (frameSpan U110₀) (frameSpan U101₀) (frameSpan U011₀) where
  dim110 := finrank_frameSpan_eq h110₀
  dim101 := finrank_frameSpan_eq h101₀
  dim011 := finrank_frameSpan_eq h011₀
  sliceC s := mem_frameSpan_of_tendsto h110 h110₀ ht110 tendsto_const_nhds (hap.mono fun _ h => h.sliceC s)
  sliceB q := mem_frameSpan_of_tendsto h101 h101₀ ht101 tendsto_const_nhds (hap.mono fun _ h => h.sliceB q)
  sliceA p := mem_frameSpan_of_tendsto h011 h011₀ ht011 tendsto_const_nhds (hap.mono fun _ h => h.sliceA p)
  pass110 := passes210120_of_tendsto h110 h110₀ ht110 (hap.mono fun _ h => h.pass110)
  pass101 := passes210120_of_tendsto h101 h101₀ ht101 (hap.mono fun _ h => h.pass101)
  pass011 := passes210120_of_tendsto h011 h011₀ ht011 (hap.mono fun _ h => h.pass011)
  pass111 := pass111_of_tendsto h110 h101 h011 h110₀ h101₀ h011₀ ht110 ht101 ht011 (hap.mono fun _ h => h.pass111)

/-- Explicit 16-point generic configuration `(p0, q0, s0) : Fin 16 → Idx` with pairwise-distinct
pairs `(p0 l, q0 l)`, `(p0 l, s0 l)`, `(q0 l, s0 l)` (via `(i, j, (i + j) % 4)` in `Fin 4 ↪ Idx`). -/
def idxOfFin4 (x : Fin 4) : Idx := (⟨x.1 / 2, by omega⟩, ⟨x.1 % 2, by omega⟩)

lemma idxOfFin4_injective : Function.Injective idxOfFin4 := by
  intro x y h
  have h1 : x.1 / 2 = y.1 / 2 := congrArg (fun p : Idx => p.1.1) h
  have h2 : x.1 % 2 = y.1 % 2 := congrArg (fun p : Idx => p.2.1) h
  exact Fin.ext (by omega)

def genP (l : Fin 16) : Idx := idxOfFin4 ⟨l.1 / 4, by omega⟩
def genQ (l : Fin 16) : Idx := idxOfFin4 ⟨l.1 % 4, by omega⟩
def genS (l : Fin 16) : Idx := idxOfFin4 ⟨(l.1 / 4 + l.1 % 4) % 4, by omega⟩

lemma genPQ_injective : Function.Injective (fun l : Fin 16 => (genP l, genQ l)) := by
  intro l₁ l₂ h
  have hp := idxOfFin4_injective (congrArg Prod.fst h)
  have hq := idxOfFin4_injective (congrArg Prod.snd h)
  have hp' : l₁.1 / 4 = l₂.1 / 4 := congrArg Fin.val hp
  have hq' : l₁.1 % 4 = l₂.1 % 4 := congrArg Fin.val hq
  exact Fin.ext (by omega)

lemma genPS_injective : Function.Injective (fun l : Fin 16 => (genP l, genS l)) := by
  intro l₁ l₂ h
  have hp := idxOfFin4_injective (congrArg Prod.fst h)
  have hs := idxOfFin4_injective (congrArg Prod.snd h)
  have hp' : l₁.1 / 4 = l₂.1 / 4 := congrArg Fin.val hp
  have hs' : (l₁.1 / 4 + l₁.1 % 4) % 4 = (l₂.1 / 4 + l₂.1 % 4) % 4 := congrArg Fin.val hs
  exact Fin.ext (by omega)

lemma genQS_injective : Function.Injective (fun l : Fin 16 => (genQ l, genS l)) := by
  intro l₁ l₂ h
  have hq := idxOfFin4_injective (congrArg Prod.fst h)
  have hs := idxOfFin4_injective (congrArg Prod.snd h)
  have hq' : l₁.1 % 4 = l₂.1 % 4 := congrArg Fin.val hq
  have hs' : (l₁.1 / 4 + l₁.1 % 4) % 4 = (l₂.1 / 4 + l₂.1 % 4) % 4 := congrArg Fin.val hs
  exact Fin.ext (by omega)

lemma linearIndependent_single_comp {k : ℕ} {ι : Type*} [DecidableEq ι] {f : Fin k → ι}
    (hf : Function.Injective f) :
    LinearIndependent ℂ (fun l : Fin k => (Pi.single (f l) (1 : ℂ) : ι → ℂ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have h := congrFun hc (f l)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply] at h
  rw [Finset.sum_eq_single l] at h
  · simpa using h
  · intro j _ hjl; simp [hf.ne hjl.symm]
  · intro hmem; exact absurd (Finset.mem_univ l) hmem

/-- **Border Apolarity Existence Theorem for `matMul` at rank `16`:**
If `HasBorderRankLE 16`, then there exist three `16`-dimensional subspaces `E₁₁₀, E₁₀₁, E₀₁₁`
satisfying `IsApolarTriple 16 E₁₁₀ E₁₀₁ E₀₁₁`! -/
theorem exists_apolar_triple_of_borderRankLE
    (hbr : OMA.S_aist_border_rank_3x3_matrix_multiplication.HasBorderRankLE 16) :
    ∃ E₁₁₀ E₁₀₁ E₀₁₁ : Submodule ℂ (Pair → ℂ), IsApolarTriple 16 E₁₁₀ E₁₀₁ E₀₁₁ := by
  -- Helper: given a polynomial family `P : Fin 16 → ι → Polynomial ℂ` linearly independent at `1`,
  -- its bad set `{t : ℂ | ¬ LinearIndependent ℂ (eval t P)}` is finite!
  have hbad_fin : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : Fin 16 → ι → Polynomial ℂ),
      LinearIndependent ℂ (fun l x => (P l x).eval 1) →
      {t : ℂ | ¬ LinearIndependent ℂ (fun l x => (P l x).eval t)}.Finite := by
    intro ι _ _ P hli1
    obtain ⟨σ, hdet1⟩ := exists_det_ne_zero_of_linearIndependent hli1
    let D : Polynomial ℂ := Matrix.det (Matrix.of fun i j : Fin 16 => P i (σ j))
    have hD_ne : D ≠ 0 := by
      intro h0
      have heval : D.eval 1 = Matrix.det (Matrix.of fun i j : Fin 16 => (P i (σ j)).eval 1) := by
        dsimp only [D]; rw [← Polynomial.coe_evalRingHom, RingHom.map_det]; rfl
      rw [h0, Polynomial.eval_zero] at heval
      exact hdet1 heval.symm
    refine Set.Finite.subset (D.roots.toFinset.finite_toSet) fun t ht => ?_
    simp only [Set.mem_ofPred_eq] at ht
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hD_ne, Polynomial.IsRoot.def]
    by_contra hDt
    apply ht
    have hdet_t : Matrix.det (Matrix.of fun i j : Fin 16 => (P i (σ j)).eval t) ≠ 0 := by
      have heval : D.eval t = Matrix.det (Matrix.of fun i j : Fin 16 => (P i (σ j)).eval t) := by
        dsimp only [D]; rw [← Polynomial.coe_evalRingHom, RingHom.map_det]; rfl
      rwa [← heval]
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hli_rows := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of fun i j : Fin 16 => (P i (σ j)).eval t)).mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_t))
    exact Fintype.linearIndependent_iff.mp hli_rows c (by
      ext j
      have := congrFun hc (σ j)
      simpa [Finset.sum_apply, Pi.smul_apply] using this)
  -- For each `m : ℕ`, construct a generic rank-16 decomposition `(a_m, b_m, c_m)` whose tensor is within `1/(m+1)` of `matMul`
  -- AND whose 10 tensor-product families are all linearly independent!
  have hex_seq : ∀ m : ℕ, ∃ (T : OMA.S_aist_border_rank_3x3_matrix_multiplication.Tensor)
      (U₁₁₀ U₁₀₁ U₀₁₁ : Fin 16 → Pair → ℂ),
      (∀ p q s, ‖T p q s - OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul p q s‖ < (m + 1 : ℝ)⁻¹) ∧
      IsONFrame U₁₁₀ ∧ IsONFrame U₁₀₁ ∧ IsONFrame U₀₁₁ ∧
      (∀ s, (fun pq => T pq.1 pq.2 s) ∈ frameSpan U₁₁₀) ∧
      (∀ q, (fun ps => T ps.1 q ps.2) ∈ frameSpan U₁₀₁) ∧
      (∀ p, (fun qs => T p qs.1 qs.2) ∈ frameSpan U₀₁₁) ∧
      Passes210120 16 (frameSpan U₁₁₀) ∧
      Passes210120 16 (frameSpan U₁₀₁) ∧
      Passes210120 16 (frameSpan U₀₁₁) ∧
      16 ≤ Module.finrank ℂ (tens110 (frameSpan U₁₁₀) ⊓ tens101 (frameSpan U₁₀₁) ⊓ tens011 (frameSpan U₀₁₁) :
        Submodule ℂ (Triple → ℂ)) := by
    intro m
    -- Pick `T₀ ∈ RankLE 16` within `(2 * (m + 1))⁻¹` of `matMul`
    let δ : ℝ := (2 * ((m : ℝ) + 1))⁻¹
    have hδ : 0 < δ := by positivity
    have hU_open : IsOpen {T : OMA.S_aist_border_rank_3x3_matrix_multiplication.Tensor |
        ∀ p q s, ‖T p q s - OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul p q s‖ < δ} := by
      have heq : {T : OMA.S_aist_border_rank_3x3_matrix_multiplication.Tensor |
          ∀ p q s, ‖T p q s - OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul p q s‖ < δ} =
          ⋂ p : Idx, ⋂ q : Idx, ⋂ s : Idx,
            {T | ‖T p q s - OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul p q s‖ < δ} := by
        ext T; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun q => isOpen_iInter_of_finite fun s => ?_
      refine isOpen_lt ?_ continuous_const
      fun_prop
    have hmem_m : OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul ∈
        {T | ∀ p q s, ‖T p q s - OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul p q s‖ < δ} := by
      intro p q s; simpa using hδ
    rcases mem_closure_iff.mp hbr _ hU_open hmem_m with ⟨T₀, hT₀_near, a, b, c, hT₀_eq⟩
    -- Perturb along `(1 - t) a + t a0` with `a0 l = Pi.single (genP l) 1`, etc.
    let aP : Fin 16 → Idx → Polynomial ℂ := fun l p =>
      (1 - Polynomial.X) * Polynomial.C (a l p) + Polynomial.X * Polynomial.C (Pi.single (genP l) (1 : ℂ) p)
    let bP : Fin 16 → Idx → Polynomial ℂ := fun l q =>
      (1 - Polynomial.X) * Polynomial.C (b l q) + Polynomial.X * Polynomial.C (Pi.single (genQ l) (1 : ℂ) q)
    let cP : Fin 16 → Idx → Polynomial ℂ := fun l s =>
      (1 - Polynomial.X) * Polynomial.C (c l s) + Polynomial.X * Polynomial.C (Pi.single (genS l) (1 : ℂ) s)
    let P_ab : Fin 16 → Pair → Polynomial ℂ := fun l pq => aP l pq.1 * bP l pq.2
    let P_ac : Fin 16 → Pair → Polynomial ℂ := fun l ps => aP l ps.1 * cP l ps.2
    let P_bc : Fin 16 → Pair → Polynomial ℂ := fun l qs => bP l qs.1 * cP l qs.2
    let P_aba : Fin 16 → Triple → Polynomial ℂ := fun l pqs => aP l pqs.1 * bP l pqs.2.1 * aP l pqs.2.2
    let P_abb : Fin 16 → Triple → Polynomial ℂ := fun l pqs => aP l pqs.1 * bP l pqs.2.1 * bP l pqs.2.2
    let P_aca : Fin 16 → Triple → Polynomial ℂ := fun l pqs => aP l pqs.1 * cP l pqs.2.1 * aP l pqs.2.2
    let P_acc : Fin 16 → Triple → Polynomial ℂ := fun l pqs => aP l pqs.1 * cP l pqs.2.1 * cP l pqs.2.2
    let P_bcb : Fin 16 → Triple → Polynomial ℂ := fun l pqs => bP l pqs.1 * cP l pqs.2.1 * bP l pqs.2.2
    let P_bcc : Fin 16 → Triple → Polynomial ℂ := fun l pqs => bP l pqs.1 * cP l pqs.2.1 * cP l pqs.2.2
    let P_abc : Fin 16 → Triple → Polynomial ℂ := fun l pqs => aP l pqs.1 * bP l pqs.2.1 * cP l pqs.2.2
    have hsingle2 : ∀ (p q : Idx),
        (fun xy : Pair => (Pi.single p (1 : ℂ) : Idx → ℂ) xy.1 * (Pi.single q (1 : ℂ) : Idx → ℂ) xy.2) =
        Pi.single (p, q) (1 : ℂ) := fun p q => by
      ext ⟨x, y⟩; by_cases hx : x = p <;> by_cases hy : y = q <;> simp [hx, hy]
    have hsingle3 : ∀ (p q s : Idx),
        (fun xyz : Triple => (Pi.single p (1 : ℂ) : Idx → ℂ) xyz.1 *
          (Pi.single q (1 : ℂ) : Idx → ℂ) xyz.2.1 * (Pi.single s (1 : ℂ) : Idx → ℂ) xyz.2.2) =
        Pi.single (p, q, s) (1 : ℂ) := fun p q s => by
      ext ⟨x, y, z⟩
      by_cases hx : x = p <;> by_cases hy : y = q <;> by_cases hz : z = s <;> simp [hx, hy, hz]
    have h1_ab : LinearIndependent ℂ (fun l pq => (P_ab l pq).eval 1) := by
      have heq : (fun l pq => (P_ab l pq).eval 1) = fun l => Pi.single (genP l, genQ l) (1 : ℂ) := by
        ext l ⟨x, y⟩; simp [P_ab, aP, bP, ← hsingle2]
      rw [heq]; exact linearIndependent_single_comp genPQ_injective
    have h1_ac : LinearIndependent ℂ (fun l ps => (P_ac l ps).eval 1) := by
      have heq : (fun l ps => (P_ac l ps).eval 1) = fun l => Pi.single (genP l, genS l) (1 : ℂ) := by
        ext l ⟨x, y⟩; simp [P_ac, aP, cP, ← hsingle2]
      rw [heq]; exact linearIndependent_single_comp genPS_injective
    have h1_bc : LinearIndependent ℂ (fun l qs => (P_bc l qs).eval 1) := by
      have heq : (fun l qs => (P_bc l qs).eval 1) = fun l => Pi.single (genQ l, genS l) (1 : ℂ) := by
        ext l ⟨x, y⟩; simp [P_bc, bP, cP, ← hsingle2]
      rw [heq]; exact linearIndependent_single_comp genQS_injective
    have h1_aba : LinearIndependent ℂ (fun l pqs => (P_aba l pqs).eval 1) := by
      have heq : (fun l pqs => (P_aba l pqs).eval 1) = fun l => Pi.single (genP l, genQ l, genP l) (1 : ℂ) := by
        ext l ⟨x, y, z⟩; simp [P_aba, aP, bP, ← hsingle3]
      rw [heq]; exact linearIndependent_single_comp (fun _ _ h => genPQ_injective (Prod.ext (congrArg (fun u : Triple => u.1) h) (congrArg (fun u : Triple => u.2.1) h)))
    have h1_abb : LinearIndependent ℂ (fun l pqs => (P_abb l pqs).eval 1) := by
      have heq : (fun l pqs => (P_abb l pqs).eval 1) = fun l => Pi.single (genP l, genQ l, genQ l) (1 : ℂ) := by
        ext l ⟨x, y, z⟩; simp [P_abb, aP, bP, ← hsingle3]
      rw [heq]; exact linearIndependent_single_comp (fun _ _ h => genPQ_injective (Prod.ext (congrArg (fun u : Triple => u.1) h) (congrArg (fun u : Triple => u.2.1) h)))
    have h1_aca : LinearIndependent ℂ (fun l pqs => (P_aca l pqs).eval 1) := by
      have heq : (fun l pqs => (P_aca l pqs).eval 1) = fun l => Pi.single (genP l, genS l, genP l) (1 : ℂ) := by
        ext l ⟨x, y, z⟩; simp [P_aca, aP, cP, ← hsingle3]
      rw [heq]; exact linearIndependent_single_comp (fun _ _ h => genPS_injective (Prod.ext (congrArg (fun u : Triple => u.1) h) (congrArg (fun u : Triple => u.2.1) h)))
    have h1_acc : LinearIndependent ℂ (fun l pqs => (P_acc l pqs).eval 1) := by
      have heq : (fun l pqs => (P_acc l pqs).eval 1) = fun l => Pi.single (genP l, genS l, genS l) (1 : ℂ) := by
        ext l ⟨x, y, z⟩; simp [P_acc, aP, cP, ← hsingle3]
      rw [heq]; exact linearIndependent_single_comp (fun _ _ h => genPS_injective (Prod.ext (congrArg (fun u : Triple => u.1) h) (congrArg (fun u : Triple => u.2.1) h)))
    have h1_bcb : LinearIndependent ℂ (fun l pqs => (P_bcb l pqs).eval 1) := by
      have heq : (fun l pqs => (P_bcb l pqs).eval 1) = fun l => Pi.single (genQ l, genS l, genQ l) (1 : ℂ) := by
        ext l ⟨x, y, z⟩; simp [P_bcb, bP, cP, ← hsingle3]
      rw [heq]; exact linearIndependent_single_comp (fun _ _ h => genQS_injective (Prod.ext (congrArg (fun u : Triple => u.1) h) (congrArg (fun u : Triple => u.2.1) h)))
    have h1_bcc : LinearIndependent ℂ (fun l pqs => (P_bcc l pqs).eval 1) := by
      have heq : (fun l pqs => (P_bcc l pqs).eval 1) = fun l => Pi.single (genQ l, genS l, genS l) (1 : ℂ) := by
        ext l ⟨x, y, z⟩; simp [P_bcc, bP, cP, ← hsingle3]
      rw [heq]; exact linearIndependent_single_comp (fun _ _ h => genQS_injective (Prod.ext (congrArg (fun u : Triple => u.1) h) (congrArg (fun u : Triple => u.2.1) h)))
    have h1_abc : LinearIndependent ℂ (fun l pqs => (P_abc l pqs).eval 1) := by
      have heq : (fun l pqs => (P_abc l pqs).eval 1) = fun l => Pi.single (genP l, genQ l, genS l) (1 : ℂ) := by
        ext l ⟨x, y, z⟩; simp [P_abc, aP, bP, cP, ← hsingle3]
      rw [heq]; exact linearIndependent_single_comp (fun _ _ h => genPQ_injective (Prod.ext (congrArg (fun u : Triple => u.1) h) (congrArg (fun u : Triple => u.2.1) h)))
    have hf1 := hbad_fin P_ab h1_ab
    have hf2 := hbad_fin P_ac h1_ac
    have hf3 := hbad_fin P_bc h1_bc
    have hf4 := hbad_fin P_aba h1_aba
    have hf5 := hbad_fin P_abb h1_abb
    have hf6 := hbad_fin P_aca h1_aca
    have hf7 := hbad_fin P_acc h1_acc
    have hf8 := hbad_fin P_bcb h1_bcb
    have hf9 := hbad_fin P_bcc h1_bcc
    have hf10 := hbad_fin P_abc h1_abc
    set bad : Set ℂ :=
      {t | ¬ LinearIndependent ℂ (fun l pq => (P_ab l pq).eval t)} ∪
      {t | ¬ LinearIndependent ℂ (fun l ps => (P_ac l ps).eval t)} ∪
      {t | ¬ LinearIndependent ℂ (fun l qs => (P_bc l qs).eval t)} ∪
      {t | ¬ LinearIndependent ℂ (fun l pqs => (P_aba l pqs).eval t)} ∪
      {t | ¬ LinearIndependent ℂ (fun l pqs => (P_abb l pqs).eval t)} ∪
      {t | ¬ LinearIndependent ℂ (fun l pqs => (P_aca l pqs).eval t)} ∪
      {t | ¬ LinearIndependent ℂ (fun l pqs => (P_acc l pqs).eval t)} ∪
      {t | ¬ LinearIndependent ℂ (fun l pqs => (P_bcb l pqs).eval t)} ∪
      {t | ¬ LinearIndependent ℂ (fun l pqs => (P_bcc l pqs).eval t)} ∪
      {t | ¬ LinearIndependent ℂ (fun l pqs => (P_abc l pqs).eval t)}
    have hbad : bad.Finite :=
      (((((((((hf1.union hf2).union hf3).union hf4).union hf5).union hf6).union hf7).union hf8).union hf9).union hf10)
    -- Continuity of `T_pert t` at `t = 0`: `T_pert 0 = T₀`
    let T_pert : ℂ → OMA.S_aist_border_rank_3x3_matrix_multiplication.Tensor :=
      fun t p q s => ∑ l : Fin 16, (aP l p).eval t * (bP l q).eval t * (cP l s).eval t
    have hT_pert0 : T_pert 0 = T₀ := by
      ext p q s; simp [T_pert, aP, bP, cP, hT₀_eq p q s]
    have hT_cont : Continuous T_pert :=
      continuous_pi fun p => continuous_pi fun q => continuous_pi fun s =>
        continuous_finsetSum _ fun l _ =>
          (((aP l p).continuous).mul ((bP l q).continuous)).mul ((cP l s).continuous)
    have hnear_nhds : {t : ℂ | ∀ p q s, ‖T_pert t p q s - T₀ p q s‖ < δ} ∈ 𝓝 (0 : ℂ) := by
      have hopen : IsOpen {t : ℂ | ∀ p q s, ‖T_pert t p q s - T₀ p q s‖ < δ} := by
        have heq : {t : ℂ | ∀ p q s, ‖T_pert t p q s - T₀ p q s‖ < δ} =
            ⋂ p : Idx, ⋂ q : Idx, ⋂ s : Idx, {t | ‖T_pert t p q s - T₀ p q s‖ < δ} := by ext t; simp
        rw [heq]
        refine isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun q => isOpen_iInter_of_finite fun s => ?_
        refine isOpen_lt ?_ continuous_const
        have hcp : Continuous (fun t => T_pert t p q s) :=
          continuous_pi_iff.mp (continuous_pi_iff.mp (continuous_pi_iff.mp hT_cont p) q) s
        exact (hcp.sub continuous_const).norm
      exact hopen.mem_nhds (by intro p q s; rw [hT_pert0]; simpa using hδ)
    -- Since `bad` is finite and `𝓝 (0 : ℂ)` has no finite neighborhoods, pick `t ∉ bad` in `hnear_nhds`!
    rcases Metric.mem_nhds_iff.mp hnear_nhds with ⟨ε, hε, hball⟩
    have hinf : (Metric.ball (0 : ℂ) ε).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((ε / (n + 2 : ℝ) : ℝ) : ℂ)) ?_ ?_
      · intro n₁ n₂ h
        have hR : ε / (n₁ + 2 : ℝ) = ε / (n₂ + 2 : ℝ) := Complex.ofReal_injective h
        have h1 : (n₁ : ℝ) + 2 = (n₂ : ℝ) + 2 := by
          have := (div_eq_div_iff (by positivity) (by positivity)).mp hR
          nlinarith
        exact_mod_cast (by linarith : (n₁ : ℝ) = (n₂ : ℝ))
      · intro n
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact div_lt_self hε (by linarith)
    obtain ⟨t, ht_ball, ht_good⟩ := (hinf.sdiff hbad).nonempty
    have ht_near : ∀ p q s, ‖T_pert t p q s - T₀ p q s‖ < δ := hball ht_ball
    simp only [bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at ht_good
    rcases ht_good with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hli_ab, hli_ac⟩, hli_bc⟩, hli_aba⟩, hli_abb⟩, hli_aca⟩, hli_acc⟩, hli_bcb⟩, hli_bcc⟩, hli_abc⟩
    -- Build orthonormal frames for `E₁₁₀, E₁₀₁, E₀₁₁` via `gramSchmidtAux`!
    let U₁₁₀ := gramSchmidtAux 16 (fun l pq => (P_ab l pq).eval t)
    let U₁₀₁ := gramSchmidtAux 16 (fun l ps => (P_ac l ps).eval t)
    let U₀₁₁ := gramSchmidtAux 16 (fun l qs => (P_bc l qs).eval t)
    obtain ⟨hU110_on, hU110_sp⟩ := gramSchmidtAux_isONFrame_and_span 16 _ hli_ab
    obtain ⟨hU101_on, hU101_sp⟩ := gramSchmidtAux_isONFrame_and_span 16 _ hli_ac
    obtain ⟨hU011_on, hU011_sp⟩ := gramSchmidtAux_isONFrame_and_span 16 _ hli_bc
    refine ⟨T_pert t, U₁₁₀, U₁₀₁, U₀₁₁, ?_, hU110_on, hU101_on, hU011_on, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q s
      calc ‖T_pert t p q s - OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul p q s‖
          = ‖(T_pert t p q s - T₀ p q s) + (T₀ p q s - OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul p q s)‖ := by ring_nf
        _ ≤ ‖T_pert t p q s - T₀ p q s‖ + ‖T₀ p q s - OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul p q s‖ := norm_add_le _ _
        _ < δ + δ := add_lt_add (ht_near p q s) (hT₀_near p q s)
        _ = (m + 1 : ℝ)⁻¹ := by dsimp only [δ]; field_simp; ring
    · intro s
      rw [hU110_sp]
      have heq : (fun pq : Pair => T_pert t pq.1 pq.2 s) =
          ∑ l : Fin 16, (cP l s).eval t • (fun pq : Pair => (P_ab l pq).eval t) := by
        ext ⟨p, q⟩
        simp only [T_pert, P_ab, Polynomial.eval_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [heq]; exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · intro q
      rw [hU101_sp]
      have heq : (fun ps : Pair => T_pert t ps.1 q ps.2) =
          ∑ l : Fin 16, (bP l q).eval t • (fun ps : Pair => (P_ac l ps).eval t) := by
        ext ⟨p, s⟩
        simp only [T_pert, P_ac, Polynomial.eval_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [heq]; exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · intro p
      rw [hU011_sp]
      have heq : (fun qs : Pair => T_pert t p qs.1 qs.2) =
          ∑ l : Fin 16, (aP l p).eval t • (fun qs : Pair => (P_bc l qs).eval t) := by
        ext ⟨q, s⟩
        simp only [T_pert, P_bc, Polynomial.eval_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [heq]; exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · -- `Passes210120 16 (frameSpan U₁₁₀)`
      constructor
      · have hle : Submodule.span ℂ (Set.range fun l pqs => (P_aba l pqs).eval t) ≤
            tens110 (frameSpan U₁₁₀) ⊓ sym210 := by
          rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩; refine ⟨?_, ?_⟩
          · intro s; rw [hU110_sp]
            have heq : (fun pq : Pair => (P_aba l (pq.1, pq.2, s)).eval t) =
                (aP l s).eval t • (fun pq : Pair => (P_ab l pq).eval t) := by ext ⟨p, q⟩; simp [P_aba, P_ab]; ring
            rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
          · intro p₁ q p₂; simp [P_aba]; ring
        calc 16 = Module.finrank ℂ (Submodule.span ℂ (Set.range fun l pqs => (P_aba l pqs).eval t)) := by
              rw [finrank_span_eq_card hli_aba, Fintype.card_fin]
          _ ≤ _ := Submodule.finrank_mono hle
      · have hle : Submodule.span ℂ (Set.range fun l pqs => (P_abb l pqs).eval t) ≤
            tens110 (frameSpan U₁₁₀) ⊓ sym120 := by
          rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩; refine ⟨?_, ?_⟩
          · intro s; rw [hU110_sp]
            have heq : (fun pq : Pair => (P_abb l (pq.1, pq.2, s)).eval t) =
                (bP l s).eval t • (fun pq : Pair => (P_ab l pq).eval t) := by ext ⟨p, q⟩; simp [P_abb, P_ab]; ring
            rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
          · intro p q₁ q₂; simp [P_abb]; ring
        calc 16 = Module.finrank ℂ (Submodule.span ℂ (Set.range fun l pqs => (P_abb l pqs).eval t)) := by
              rw [finrank_span_eq_card hli_abb, Fintype.card_fin]
          _ ≤ _ := Submodule.finrank_mono hle
    · -- `Passes210120 16 (frameSpan U₁₀₁)`
      constructor
      · have hle : Submodule.span ℂ (Set.range fun l pqs => (P_aca l pqs).eval t) ≤
            tens110 (frameSpan U₁₀₁) ⊓ sym210 := by
          rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩; refine ⟨?_, ?_⟩
          · intro s; rw [hU101_sp]
            have heq : (fun ps : Pair => (P_aca l (ps.1, ps.2, s)).eval t) =
                (aP l s).eval t • (fun ps : Pair => (P_ac l ps).eval t) := by ext ⟨p, q⟩; simp [P_aca, P_ac]; ring
            rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
          · intro p₁ q p₂; simp [P_aca]; ring
        calc 16 = Module.finrank ℂ (Submodule.span ℂ (Set.range fun l pqs => (P_aca l pqs).eval t)) := by
              rw [finrank_span_eq_card hli_aca, Fintype.card_fin]
          _ ≤ _ := Submodule.finrank_mono hle
      · have hle : Submodule.span ℂ (Set.range fun l pqs => (P_acc l pqs).eval t) ≤
            tens110 (frameSpan U₁₀₁) ⊓ sym120 := by
          rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩; refine ⟨?_, ?_⟩
          · intro s; rw [hU101_sp]
            have heq : (fun ps : Pair => (P_acc l (ps.1, ps.2, s)).eval t) =
                (cP l s).eval t • (fun ps : Pair => (P_ac l ps).eval t) := by ext ⟨p, q⟩; simp [P_acc, P_ac]; ring
            rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
          · intro p q₁ q₂; simp [P_acc]; ring
        calc 16 = Module.finrank ℂ (Submodule.span ℂ (Set.range fun l pqs => (P_acc l pqs).eval t)) := by
              rw [finrank_span_eq_card hli_acc, Fintype.card_fin]
          _ ≤ _ := Submodule.finrank_mono hle
    · -- `Passes210120 16 (frameSpan U₀₁₁)`
      constructor
      · have hle : Submodule.span ℂ (Set.range fun l pqs => (P_bcb l pqs).eval t) ≤
            tens110 (frameSpan U₀₁₁) ⊓ sym210 := by
          rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩; refine ⟨?_, ?_⟩
          · intro s; rw [hU011_sp]
            have heq : (fun qs : Pair => (P_bcb l (qs.1, qs.2, s)).eval t) =
                (bP l s).eval t • (fun qs : Pair => (P_bc l qs).eval t) := by ext ⟨p, q⟩; simp [P_bcb, P_bc]; ring
            rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
          · intro p₁ q p₂; simp [P_bcb]; ring
        calc 16 = Module.finrank ℂ (Submodule.span ℂ (Set.range fun l pqs => (P_bcb l pqs).eval t)) := by
              rw [finrank_span_eq_card hli_bcb, Fintype.card_fin]
          _ ≤ _ := Submodule.finrank_mono hle
      · have hle : Submodule.span ℂ (Set.range fun l pqs => (P_bcc l pqs).eval t) ≤
            tens110 (frameSpan U₀₁₁) ⊓ sym120 := by
          rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩; refine ⟨?_, ?_⟩
          · intro s; rw [hU011_sp]
            have heq : (fun qs : Pair => (P_bcc l (qs.1, qs.2, s)).eval t) =
                (cP l s).eval t • (fun qs : Pair => (P_bc l qs).eval t) := by ext ⟨p, q⟩; simp [P_bcc, P_bc]; ring
            rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
          · intro p q₁ q₂; simp [P_bcc]; ring
        calc 16 = Module.finrank ℂ (Submodule.span ℂ (Set.range fun l pqs => (P_bcc l pqs).eval t)) := by
              rw [finrank_span_eq_card hli_bcc, Fintype.card_fin]
          _ ≤ _ := Submodule.finrank_mono hle
    · -- `(111)` intersection test
      have hle : Submodule.span ℂ (Set.range fun l pqs => (P_abc l pqs).eval t) ≤
          tens110 (frameSpan U₁₁₀) ⊓ tens101 (frameSpan U₁₀₁) ⊓ tens011 (frameSpan U₀₁₁) := by
        rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩; refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro s; rw [hU110_sp]
          have heq : (fun pq : Pair => (P_abc l (pq.1, pq.2, s)).eval t) =
              (cP l s).eval t • (fun pq : Pair => (P_ab l pq).eval t) := by ext ⟨p, q⟩; simp [P_abc, P_ab]; ring
          rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
        · intro q; rw [hU101_sp]
          have heq : (fun ps : Pair => (P_abc l (ps.1, q, ps.2)).eval t) =
              (bP l q).eval t • (fun ps : Pair => (P_ac l ps).eval t) := by ext ⟨p, s⟩; simp [P_abc, P_ac]; ring
          rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
        · intro p; rw [hU011_sp]
          have heq : (fun qs : Pair => (P_abc l (p, qs.1, qs.2)).eval t) =
              (aP l p).eval t • (fun qs : Pair => (P_bc l qs).eval t) := by ext ⟨q, s⟩; simp [P_abc, P_bc]; ring
          rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      calc 16 = Module.finrank ℂ (Submodule.span ℂ (Set.range fun l pqs => (P_abc l pqs).eval t)) := by
            rw [finrank_span_eq_card hli_abc, Fintype.card_fin]
        _ ≤ _ := Submodule.finrank_mono hle
  -- Pass to a convergent subsequence in compact `St(16, 81)³`!
  choose T U₁₁₀ U₁₀₁ U₀₁₁ hT_near h110 h101 h011 hsc hsb hsa hp110 hp101 hp011 hp111 using hex_seq
  let K : Set ((Fin 16 → Pair → ℂ) × (Fin 16 → Pair → ℂ) × (Fin 16 → Pair → ℂ)) :=
    {U | IsONFrame U} ×ˢ ({U | IsONFrame U} ×ˢ {U | IsONFrame U})
  have hK : IsCompact K := isCompact_isONFrame.prod (isCompact_isONFrame.prod isCompact_isONFrame)
  obtain ⟨⟨U110₀, U101₀, U011₀⟩, ⟨h110₀, h101₀, h011₀⟩, φ, hφ_mono, hφ_tend⟩ :=
    hK.tendsto_subseq (x := fun m => (U₁₁₀ m, U₁₀₁ m, U₀₁₁ m)) (fun m => ⟨h110 m, h101 m, h011 m⟩)
  have ht110 : Tendsto (U₁₁₀ ∘ φ) atTop (𝓝 U110₀) := continuous_fst.continuousAt.tendsto.comp hφ_tend
  have ht101 : Tendsto (U₁₀₁ ∘ φ) atTop (𝓝 U101₀) := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_tend
  have ht011 : Tendsto (U₀₁₁ ∘ φ) atTop (𝓝 U011₀) := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hφ_tend
  have hT_tend : ∀ p q s, Tendsto (fun m => T (φ m) p q s) atTop
      (𝓝 (OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul p q s)) := fun p q s => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_eq_norm]
    have hφm : (N : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast le_trans hm (hφ_mono.id_le m)
    have hinv : ((φ m : ℝ) + 1)⁻¹ < ε := by
      have hpos : (0 : ℝ) < (φ m : ℝ) + 1 := by positivity
      rw [inv_lt_comm₀ hpos hε]; linarith
    exact lt_trans (hT_near (φ m) p q s) hinv
  refine ⟨frameSpan U110₀, frameSpan U101₀, frameSpan U011₀, ?_⟩
  exact {
    dim110 := finrank_frameSpan_eq h110₀
    dim101 := finrank_frameSpan_eq h101₀
    dim011 := finrank_frameSpan_eq h011₀
    sliceC := fun s => mem_frameSpan_of_tendsto (Eventually.of_forall fun m => h110 (φ m)) h110₀ ht110
      (tendsto_pi_nhds.mpr fun pq => hT_tend pq.1 pq.2 s) (Eventually.of_forall fun m => hsc (φ m) s)
    sliceB := fun q => mem_frameSpan_of_tendsto (Eventually.of_forall fun m => h101 (φ m)) h101₀ ht101
      (tendsto_pi_nhds.mpr fun ps => hT_tend ps.1 q ps.2) (Eventually.of_forall fun m => hsb (φ m) q)
    sliceA := fun p => mem_frameSpan_of_tendsto (Eventually.of_forall fun m => h011 (φ m)) h011₀ ht011
      (tendsto_pi_nhds.mpr fun qs => hT_tend p qs.1 qs.2) (Eventually.of_forall fun m => hsa (φ m) p)
    pass110 := passes210120_of_tendsto (Eventually.of_forall fun m => h110 (φ m)) h110₀ ht110
      (Eventually.of_forall fun m => hp110 (φ m))
    pass101 := passes210120_of_tendsto (Eventually.of_forall fun m => h101 (φ m)) h101₀ ht101
      (Eventually.of_forall fun m => hp101 (φ m))
    pass011 := passes210120_of_tendsto (Eventually.of_forall fun m => h011 (φ m)) h011₀ ht011
      (Eventually.of_forall fun m => hp011 (φ m))
    pass111 := pass111_of_tendsto
      (Eventually.of_forall fun m => h110 (φ m)) (Eventually.of_forall fun m => h101 (φ m))
      (Eventually.of_forall fun m => h011 (φ m)) h110₀ h101₀ h011₀ ht110 ht101 ht011
      (Eventually.of_forall fun m => hp111 (φ m))
  }

end

end OMA.BR3Apolarity

/-!
# Section 4: `GL₃ × GL₃ × GL₃` Action & Elementary `B₃ × B₃ × B₃` Borel Fixed Point

Using `exists_poly_limit_frame` (Section 2) and closedness of `IsApolarTriple` (Section 3),
we prove without exterior powers or algebraic geometry that any apolar triple for `matMul`
degenerates to a `B₃ × B₃ × B₃`-invariant apolar triple!
-/

namespace OMA.BR3Apolarity

noncomputable section

abbrev Mat3 : Type := Matrix (Fin 3) (Fin 3) ℂ
abbrev GL3 : Type := (Matrix (Fin 3) (Fin 3) ℂ)ˣ
abbrev GL3Triple : Type := GL3 × GL3 × GL3

/-- Helper: swap two pairs of `Fin 3` sums. -/
private lemma sum_pair_comm (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, F a b c d) =
    (∑ c : Fin 3, ∑ d : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, F a b c d) := by
  calc (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, F a b c d)
      = ∑ a : Fin 3, ∑ c : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, F a b c d := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, F a b c d := Finset.sum_comm
    _ = ∑ c : Fin 3, ∑ a : Fin 3, ∑ d : Fin 3, ∑ b : Fin 3, F a b c d := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c : Fin 3, ∑ d : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, F a b c d := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_comm

private lemma sum_quad_pair_comm (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, ∑ f : Fin 3, F a b c d e f) =
    (∑ e : Fin 3, ∑ f : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, F a b c d e f) := by
  calc (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, ∑ f : Fin 3, F a b c d e f)
      = ∑ a : Fin 3, ∑ b : Fin 3, ∑ e : Fin 3, ∑ f : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, F a b c d e f := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            sum_pair_comm (fun c d e f => F a b c d e f)
    _ = ∑ e : Fin 3, ∑ f : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, F a b c d e f :=
          sum_pair_comm (fun a b e f => ∑ c : Fin 3, ∑ d : Fin 3, F a b c d e f)

private lemma sum_quad_comm (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      ∑ e : Fin 3, ∑ f : Fin 3, ∑ g : Fin 3, ∑ h : Fin 3, F a b c d e f g h) =
    (∑ e : Fin 3, ∑ f : Fin 3, ∑ g : Fin 3, ∑ h : Fin 3,
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, F a b c d e f g h) := by
  calc (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∑ e : Fin 3, ∑ f : Fin 3, ∑ g : Fin 3, ∑ h : Fin 3, F a b c d e f g h)
      = ∑ e : Fin 3, ∑ f : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∑ g : Fin 3, ∑ h : Fin 3, F a b c d e f g h :=
          sum_quad_pair_comm (fun a b c d e f => ∑ g : Fin 3, ∑ h : Fin 3, F a b c d e f g h)
    _ = ∑ e : Fin 3, ∑ f : Fin 3, ∑ g : Fin 3, ∑ h : Fin 3,
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, F a b c d e f g h := by
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ =>
            sum_quad_pair_comm (fun a b c d g h => F a b c d e f g h)

private lemma sum_six_pair_comm (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, ∑ f : Fin 3,
      ∑ g : Fin 3, ∑ h : Fin 3, F a b c d e f g h) =
    (∑ g : Fin 3, ∑ h : Fin 3,
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, ∑ f : Fin 3, F a b c d e f g h) := by
  calc (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, ∑ f : Fin 3,
        ∑ g : Fin 3, ∑ h : Fin 3, F a b c d e f g h)
      = ∑ a : Fin 3, ∑ b : Fin 3, ∑ g : Fin 3, ∑ h : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, ∑ f : Fin 3,
          F a b c d e f g h := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            sum_quad_pair_comm (fun c d e f g h => F a b c d e f g h)
    _ = ∑ g : Fin 3, ∑ h : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, ∑ f : Fin 3,
          F a b c d e f g h :=
          sum_pair_comm (fun a b g h => ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, ∑ f : Fin 3, F a b c d e f g h)

private lemma sum_six_comm (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 →
      Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, ∑ f : Fin 3,
      ∑ g : Fin 3, ∑ h : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        F a b c d e f g h i j k l) =
    (∑ g : Fin 3, ∑ h : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, ∑ f : Fin 3,
        F a b c d e f g h i j k l) := by
  calc _ = ∑ g : Fin 3, ∑ h : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, ∑ f : Fin 3,
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, F a b c d e f g h i j k l :=
        sum_six_pair_comm (fun a b c d e f g h => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, F a b c d e f g h i j k l)
    _ = ∑ g : Fin 3, ∑ h : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, ∑ e : Fin 3, ∑ f : Fin 3,
        ∑ k : Fin 3, ∑ l : Fin 3, F a b c d e f g h i j k l := by
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ =>
          sum_six_pair_comm (fun a b c d e f i j => ∑ k : Fin 3, ∑ l : Fin 3, F a b c d e f g h i j k l)
    _ = _ := by
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            sum_six_pair_comm (fun a b c d e f k l => F a b c d e f g h i j k l)

/-- Matrix action on `Pair → ℂ` induced by `(L₁, R₁)` on slot 1 and `(L₂, R₂)` on slot 2. -/
def actPair (L₁ R₁ L₂ R₂ : Mat3) : (Pair → ℂ) →ₗ[ℂ] (Pair → ℂ) where
  toFun v pq := ∑ i₁' : Fin 3, ∑ j₁' : Fin 3, ∑ i₂' : Fin 3, ∑ j₂' : Fin 3,
    L₁ pq.1.1 i₁' * R₁ j₁' pq.1.2 * L₂ pq.2.1 i₂' * R₂ j₂' pq.2.2 * v ((i₁', j₁'), (i₂', j₂'))
  map_add' u v := by
    ext ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Matrix action on `Triple → ℂ` induced by `(L₁, R₁), (L₂, R₂), (L₃, R₃)`. -/
def actTriple (L₁ R₁ L₂ R₂ L₃ R₃ : Mat3) : (Triple → ℂ) →ₗ[ℂ] (Triple → ℂ) where
  toFun T pqs :=
    ∑ i₁' : Fin 3, ∑ j₁' : Fin 3, ∑ i₂' : Fin 3, ∑ j₂' : Fin 3, ∑ i₃' : Fin 3, ∑ j₃' : Fin 3,
      L₁ pqs.1.1 i₁' * R₁ j₁' pqs.1.2 *
      L₂ pqs.2.1.1 i₂' * R₂ j₂' pqs.2.1.2 *
      L₃ pqs.2.2.1 i₃' * R₃ j₃' pqs.2.2.2 * T ((i₁', j₁'), (i₂', j₂'), (i₃', j₃'))
  map_add' u v := by
    ext ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩, ⟨i₃, j₃⟩⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩, ⟨i₃, j₃⟩⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma actPair_one : actPair 1 1 1 1 = LinearMap.id := by
  apply LinearMap.ext; intro v; ext ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩
  simp only [actPair, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i₁]
  · rw [Finset.sum_eq_single j₁]
    · rw [Finset.sum_eq_single i₂]
      · rw [Finset.sum_eq_single j₂]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ j₂) h
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ i₂) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ j₁) h
  · intro b _ hb; simp [hb.symm]
  · intro h; exact absurd (Finset.mem_univ i₁) h

lemma actPair_comp (L₁ R₁ L₂ R₂ L₁' R₁' L₂' R₂' : Mat3) :
    (actPair L₁ R₁ L₂ R₂).comp (actPair L₁' R₁' L₂' R₂') =
    actPair (L₁ * L₁') (R₁' * R₁) (L₂ * L₂') (R₂' * R₂) := by
  apply LinearMap.ext; intro v; ext ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩
  simp only [LinearMap.comp_apply, actPair, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply]
  have hL : ∀ (a b c d : Fin 3 → ℂ) (x : ℂ),
      (∑ k, a k) * (∑ l, b l) * (∑ m, c m) * (∑ n, d n) * x =
      ∑ k, ∑ l, ∑ m, ∑ n, a k * b l * c m * d n * x := fun a b c d x => by
    calc (∑ k, a k) * (∑ l, b l) * (∑ m, c m) * (∑ n, d n) * x
        = ∑ k, a k * ((∑ l, b l) * (∑ m, c m) * (∑ n, d n) * x) := by
            rw [mul_assoc, mul_assoc, mul_assoc, Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ k, ∑ l, a k * b l * ((∑ m, c m) * (∑ n, d n) * x) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_assoc (∑ l, b l), mul_assoc (∑ l, b l), Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ k, ∑ l, ∑ m, a k * b l * c m * ((∑ n, d n) * x) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            rw [mul_assoc (∑ m, c m), Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
      _ = _ := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by ring
  simp_rw [hL, Finset.mul_sum]
  rw [sum_quad_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Group action of `GL₃ × GL₃ × GL₃` on `A ⊗ B`, `A ⊗ C`, `B ⊗ C`. -/
def act110 (g : GL3Triple) : (Pair → ℂ) →ₗ[ℂ] (Pair → ℂ) :=
  actPair g.1.1 g.2.1⁻¹.1 g.2.1.1 g.2.2⁻¹.1

def act101 (g : GL3Triple) : (Pair → ℂ) →ₗ[ℂ] (Pair → ℂ) :=
  actPair g.1.1 g.2.1⁻¹.1 g.2.2.1 g.1⁻¹.1

def act011 (g : GL3Triple) : (Pair → ℂ) →ₗ[ℂ] (Pair → ℂ) :=
  actPair g.2.1.1 g.2.2⁻¹.1 g.2.2.1 g.1⁻¹.1

lemma act110_one : act110 (1 : GL3Triple) = LinearMap.id := actPair_one
lemma act101_one : act101 (1 : GL3Triple) = LinearMap.id := actPair_one
lemma act011_one : act011 (1 : GL3Triple) = LinearMap.id := actPair_one

lemma act110_mul (g h : GL3Triple) : act110 (g * h) = (act110 g).comp (act110 h) := by
  unfold act110; rw [actPair_comp]; rfl

lemma act101_mul (g h : GL3Triple) : act101 (g * h) = (act101 g).comp (act101 h) := by
  unfold act101; rw [actPair_comp]; rfl

lemma act011_mul (g h : GL3Triple) : act011 (g * h) = (act011 g).comp (act011 h) := by
  unfold act011; rw [actPair_comp]; rfl

/-- `act110 g`, `act101 g`, `act011 g` as linear equivalences. -/
def act110Equiv (g : GL3Triple) : (Pair → ℂ) ≃ₗ[ℂ] (Pair → ℂ) :=
  LinearEquiv.ofLinearMap (act110 g) (act110 g⁻¹)
    (by rw [← act110_mul, mul_inv_cancel, act110_one])
    (by rw [← act110_mul, inv_mul_cancel, act110_one])

def act101Equiv (g : GL3Triple) : (Pair → ℂ) ≃ₗ[ℂ] (Pair → ℂ) :=
  LinearEquiv.ofLinearMap (act101 g) (act101 g⁻¹)
    (by rw [← act101_mul, mul_inv_cancel, act101_one])
    (by rw [← act101_mul, inv_mul_cancel, act101_one])

def act011Equiv (g : GL3Triple) : (Pair → ℂ) ≃ₗ[ℂ] (Pair → ℂ) :=
  LinearEquiv.ofLinearMap (act011 g) (act011 g⁻¹)
    (by rw [← act011_mul, mul_inv_cancel, act011_one])
    (by rw [← act011_mul, inv_mul_cancel, act011_one])

/-- `actTriple` functoriality and equivalence. -/
lemma actTriple_one : actTriple 1 1 1 1 1 1 = LinearMap.id := by
  apply LinearMap.ext; intro T; ext ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩, ⟨i₃, j₃⟩⟩
  change ∑ x₁ : Fin 3, ∑ y₁ : Fin 3, ∑ x₂ : Fin 3, ∑ y₂ : Fin 3, ∑ x₃ : Fin 3, ∑ y₃ : Fin 3,
    (1 : Mat3) i₁ x₁ * (1 : Mat3) y₁ j₁ * (1 : Mat3) i₂ x₂ * (1 : Mat3) y₂ j₂ *
    (1 : Mat3) i₃ x₃ * (1 : Mat3) y₃ j₃ * T ((x₁, y₁), (x₂, y₂), (x₃, y₃)) = T ((i₁, j₁), (i₂, j₂), (i₃, j₃))
  have h1L : ∀ (a : Fin 3) (f : Fin 3 → ℂ), (∑ x : Fin 3, (1 : Mat3) a x * f x) = f a := fun a f => by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ a) h
  have h1R : ∀ (a : Fin 3) (f : Fin 3 → ℂ), (∑ x : Fin 3, (1 : Mat3) x a * f x) = f a := fun a f => by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hstep : ∀ (x₁ y₁ x₂ y₂ x₃ y₃ : Fin 3),
      (1 : Mat3) i₁ x₁ * (1 : Mat3) y₁ j₁ * (1 : Mat3) i₂ x₂ * (1 : Mat3) y₂ j₂ *
        (1 : Mat3) i₃ x₃ * (1 : Mat3) y₃ j₃ * T ((x₁, y₁), (x₂, y₂), (x₃, y₃)) =
      (1 : Mat3) i₁ x₁ * ((1 : Mat3) y₁ j₁ * ((1 : Mat3) i₂ x₂ * ((1 : Mat3) y₂ j₂ *
        ((1 : Mat3) i₃ x₃ * ((1 : Mat3) y₃ j₃ * T ((x₁, y₁), (x₂, y₂), (x₃, y₃))))))) :=
    fun _ _ _ _ _ _ => by ring
  simp_rw [hstep, ← Finset.mul_sum]
  rw [h1L i₁, h1R j₁, h1L i₂, h1R j₂, h1L i₃, h1R j₃]

lemma actTriple_comp (L₁ R₁ L₂ R₂ L₃ R₃ L₁' R₁' L₂' R₂' L₃' R₃' : Mat3) :
    (actTriple L₁ R₁ L₂ R₂ L₃ R₃).comp (actTriple L₁' R₁' L₂' R₂' L₃' R₃') =
    actTriple (L₁ * L₁') (R₁' * R₁) (L₂ * L₂') (R₂' * R₂) (L₃ * L₃') (R₃' * R₃) := by
  apply LinearMap.ext; intro T; ext ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩, ⟨i₃, j₃⟩⟩
  change ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3, ∑ a₃ : Fin 3, ∑ b₃ : Fin 3,
      L₁ i₁ a₁ * R₁ b₁ j₁ * L₂ i₂ a₂ * R₂ b₂ j₂ * L₃ i₃ a₃ * R₃ b₃ j₃ *
      (∑ c₁ : Fin 3, ∑ d₁ : Fin 3, ∑ c₂ : Fin 3, ∑ d₂ : Fin 3, ∑ c₃ : Fin 3, ∑ d₃ : Fin 3,
        L₁' a₁ c₁ * R₁' d₁ b₁ * L₂' a₂ c₂ * R₂' d₂ b₂ * L₃' a₃ c₃ * R₃' d₃ b₃ *
        T ((c₁, d₁), (c₂, d₂), (c₃, d₃))) =
    ∑ c₁ : Fin 3, ∑ d₁ : Fin 3, ∑ c₂ : Fin 3, ∑ d₂ : Fin 3, ∑ c₃ : Fin 3, ∑ d₃ : Fin 3,
      (L₁ * L₁') i₁ c₁ * (R₁' * R₁) d₁ j₁ * (L₂ * L₂') i₂ c₂ * (R₂' * R₂) d₂ j₂ *
      (L₃ * L₃') i₃ c₃ * (R₃' * R₃) d₃ j₃ * T ((c₁, d₁), (c₂, d₂), (c₃, d₃))
  have hL : ∀ (a b c d e f : Fin 3 → ℂ) (x : ℂ),
      (∑ k, a k) * (∑ l, b l) * (∑ m, c m) * (∑ n, d n) * (∑ p, e p) * (∑ q, f q) * x =
      ∑ k, ∑ l, ∑ m, ∑ n, ∑ p, ∑ q, a k * b l * c m * d n * e p * f q * x := fun a b c d e f x => by
    have h1 : ∀ (u : Fin 3 → ℂ) (y : ℂ), (∑ k, u k) * y = ∑ k, u k * y := fun u y => Finset.sum_mul _ _ _
    have h2 : ∀ (c0 : ℂ) (u : Fin 3 → ℂ) (y : ℂ), c0 * ((∑ k, u k) * y) = ∑ k, c0 * u k * y := fun c0 u y => by
      rw [h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    calc (∑ k, a k) * (∑ l, b l) * (∑ m, c m) * (∑ n, d n) * (∑ p, e p) * (∑ q, f q) * x
        = (∑ k, a k) * ((∑ l, b l) * ((∑ m, c m) * ((∑ n, d n) * ((∑ p, e p) * ((∑ q, f q) * x))))) := by ring
      _ = ∑ k, a k * ((∑ l, b l) * ((∑ m, c m) * ((∑ n, d n) * ((∑ p, e p) * ((∑ q, f q) * x))))) := h1 _ _
      _ = ∑ k, ∑ l, a k * b l * ((∑ m, c m) * ((∑ n, d n) * ((∑ p, e p) * ((∑ q, f q) * x)))) :=
            Finset.sum_congr rfl fun k _ => h2 _ _ _
      _ = ∑ k, ∑ l, ∑ m, a k * b l * c m * ((∑ n, d n) * ((∑ p, e p) * ((∑ q, f q) * x))) :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => h2 _ _ _
      _ = ∑ k, ∑ l, ∑ m, ∑ n, a k * b l * c m * d n * ((∑ p, e p) * ((∑ q, f q) * x)) :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun m _ => h2 _ _ _
      _ = ∑ k, ∑ l, ∑ m, ∑ n, ∑ p, a k * b l * c m * d n * e p * ((∑ q, f q) * x) :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => h2 _ _ _
      _ = _ :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
              Finset.sum_congr rfl fun p _ => h2 _ _ _
  have hRHS : ∀ (c₁ d₁ c₂ d₂ c₃ d₃ : Fin 3),
      (L₁ * L₁') i₁ c₁ * (R₁' * R₁) d₁ j₁ * (L₂ * L₂') i₂ c₂ * (R₂' * R₂) d₂ j₂ *
        (L₃ * L₃') i₃ c₃ * (R₃' * R₃) d₃ j₃ * T ((c₁, d₁), (c₂, d₂), (c₃, d₃)) =
      ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3, ∑ a₃ : Fin 3, ∑ b₃ : Fin 3,
        (L₁ i₁ a₁ * L₁' a₁ c₁) * (R₁' d₁ b₁ * R₁ b₁ j₁) * (L₂ i₂ a₂ * L₂' a₂ c₂) *
        (R₂' d₂ b₂ * R₂ b₂ j₂) * (L₃ i₃ a₃ * L₃' a₃ c₃) * (R₃' d₃ b₃ * R₃ b₃ j₃) *
        T ((c₁, d₁), (c₂, d₂), (c₃, d₃)) := fun c₁ d₁ c₂ d₂ c₃ d₃ => by
    simp only [Matrix.mul_apply]
    exact hL _ _ _ _ _ _ _
  have hLHS : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : Fin 3),
      L₁ i₁ a₁ * R₁ b₁ j₁ * L₂ i₂ a₂ * R₂ b₂ j₂ * L₃ i₃ a₃ * R₃ b₃ j₃ *
      (∑ c₁ : Fin 3, ∑ d₁ : Fin 3, ∑ c₂ : Fin 3, ∑ d₂ : Fin 3, ∑ c₃ : Fin 3, ∑ d₃ : Fin 3,
        L₁' a₁ c₁ * R₁' d₁ b₁ * L₂' a₂ c₂ * R₂' d₂ b₂ * L₃' a₃ c₃ * R₃' d₃ b₃ *
        T ((c₁, d₁), (c₂, d₂), (c₃, d₃))) =
      ∑ c₁ : Fin 3, ∑ d₁ : Fin 3, ∑ c₂ : Fin 3, ∑ d₂ : Fin 3, ∑ c₃ : Fin 3, ∑ d₃ : Fin 3,
        (L₁ i₁ a₁ * L₁' a₁ c₁) * (R₁' d₁ b₁ * R₁ b₁ j₁) * (L₂ i₂ a₂ * L₂' a₂ c₂) *
        (R₂' d₂ b₂ * R₂ b₂ j₂) * (L₃ i₃ a₃ * L₃' a₃ c₃) * (R₃' d₃ b₃ * R₃ b₃ j₃) *
        T ((c₁, d₁), (c₂, d₂), (c₃, d₃)) := fun a₁ b₁ a₂ b₂ a₃ b₃ => by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  trans (∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3, ∑ a₃ : Fin 3, ∑ b₃ : Fin 3,
      ∑ c₁ : Fin 3, ∑ d₁ : Fin 3, ∑ c₂ : Fin 3, ∑ d₂ : Fin 3, ∑ c₃ : Fin 3, ∑ d₃ : Fin 3,
        (L₁ i₁ a₁ * L₁' a₁ c₁) * (R₁' d₁ b₁ * R₁ b₁ j₁) * (L₂ i₂ a₂ * L₂' a₂ c₂) *
        (R₂' d₂ b₂ * R₂ b₂ j₂) * (L₃ i₃ a₃ * L₃' a₃ c₃) * (R₃' d₃ b₃ * R₃ b₃ j₃) *
        T ((c₁, d₁), (c₂, d₂), (c₃, d₃)))
  · exact Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
      Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ =>
      Finset.sum_congr rfl fun a₃ _ => Finset.sum_congr rfl fun b₃ _ => hLHS a₁ b₁ a₂ b₂ a₃ b₃
  · rw [sum_six_comm (fun a₁ b₁ a₂ b₂ a₃ b₃ c₁ d₁ c₂ d₂ c₃ d₃ =>
      (L₁ i₁ a₁ * L₁' a₁ c₁) * (R₁' d₁ b₁ * R₁ b₁ j₁) * (L₂ i₂ a₂ * L₂' a₂ c₂) *
      (R₂' d₂ b₂ * R₂ b₂ j₂) * (L₃ i₃ a₃ * L₃' a₃ c₃) * (R₃' d₃ b₃ * R₃ b₃ j₃) *
      T ((c₁, d₁), (c₂, d₂), (c₃, d₃)))]
    exact Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun d₁ _ =>
      Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun d₂ _ =>
      Finset.sum_congr rfl fun c₃ _ => Finset.sum_congr rfl fun d₃ _ => (hRHS c₁ d₁ c₂ d₂ c₃ d₃).symm

/-- `actTriple` preserves `tens110`, `tens101`, `tens011`, `sym210`, `sym120`! -/
lemma actTriple_mem_tens110 {L₁ R₁ L₂ R₂ L₃ R₃ : Mat3} {E : Submodule ℂ (Pair → ℂ)}
    {T : Triple → ℂ} (hT : T ∈ tens110 E) :
    actTriple L₁ R₁ L₂ R₂ L₃ R₃ T ∈ tens110 (E.map (actPair L₁ R₁ L₂ R₂)) := by
  intro ⟨i₃, j₃⟩
  have heq : (fun pq : Pair => actTriple L₁ R₁ L₂ R₂ L₃ R₃ T (pq.1, pq.2, (i₃, j₃))) =
      ∑ i₃' : Fin 3, ∑ j₃' : Fin 3, (L₃ i₃ i₃' * R₃ j₃' j₃) •
        actPair L₁ R₁ L₂ R₂ (fun pq : Pair => T (pq.1, pq.2, (i₃', j₃'))) := by
    ext ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩
    simp only [actTriple, actPair, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [sum_quad_pair_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [heq]
  exact Submodule.sum_mem _ fun i₃' _ => Submodule.sum_mem _ fun j₃' _ =>
    Submodule.smul_mem _ _ ⟨_, hT (i₃', j₃'), rfl⟩

lemma actTriple_mem_tens101 {L₁ R₁ L₂ R₂ L₃ R₃ : Mat3} {E : Submodule ℂ (Pair → ℂ)}
    {T : Triple → ℂ} (hT : T ∈ tens101 E) :
    actTriple L₁ R₁ L₂ R₂ L₃ R₃ T ∈ tens101 (E.map (actPair L₁ R₁ L₃ R₃)) := by
  intro ⟨i₂, j₂⟩
  have heq : (fun ps : Pair => actTriple L₁ R₁ L₂ R₂ L₃ R₃ T (ps.1, (i₂, j₂), ps.2)) =
      ∑ i₂' : Fin 3, ∑ j₂' : Fin 3, (L₂ i₂ i₂' * R₂ j₂' j₂) •
        actPair L₁ R₁ L₃ R₃ (fun ps : Pair => T (ps.1, (i₂', j₂'), ps.2)) := by
    ext ⟨⟨i₁, j₁⟩, ⟨i₃, j₃⟩⟩
    simp only [actTriple, actPair, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [sum_pair_comm (fun i₁' j₁' i₂' j₂' => ∑ i₃' : Fin 3, ∑ j₃' : Fin 3,
      L₁ i₁ i₁' * R₁ j₁' j₁ * L₂ i₂ i₂' * R₂ j₂' j₂ * L₃ i₃ i₃' * R₃ j₃' j₃ *
      T ((i₁', j₁'), (i₂', j₂'), (i₃', j₃')))]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [heq]
  exact Submodule.sum_mem _ fun i₂' _ => Submodule.sum_mem _ fun j₂' _ =>
    Submodule.smul_mem _ _ ⟨_, hT (i₂', j₂'), rfl⟩

lemma actTriple_mem_tens011 {L₁ R₁ L₂ R₂ L₃ R₃ : Mat3} {E : Submodule ℂ (Pair → ℂ)}
    {T : Triple → ℂ} (hT : T ∈ tens011 E) :
    actTriple L₁ R₁ L₂ R₂ L₃ R₃ T ∈ tens011 (E.map (actPair L₂ R₂ L₃ R₃)) := by
  intro ⟨i₁, j₁⟩
  have heq : (fun qs : Pair => actTriple L₁ R₁ L₂ R₂ L₃ R₃ T ((i₁, j₁), qs.1, qs.2)) =
      ∑ i₁' : Fin 3, ∑ j₁' : Fin 3, (L₁ i₁ i₁' * R₁ j₁' j₁) •
        actPair L₂ R₂ L₃ R₃ (fun qs : Pair => T ((i₁', j₁'), qs.1, qs.2)) := by
    ext ⟨⟨i₂, j₂⟩, ⟨i₃, j₃⟩⟩
    simp only [actTriple, actPair, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [heq]
  exact Submodule.sum_mem _ fun i₁' _ => Submodule.sum_mem _ fun j₁' _ =>
    Submodule.smul_mem _ _ ⟨_, hT (i₁', j₁'), rfl⟩

lemma actTriple_mem_sym210 {L₁ R₁ L₂ R₂ : Mat3} {T : Triple → ℂ} (hT : T ∈ sym210) :
    actTriple L₁ R₁ L₂ R₂ L₁ R₁ T ∈ sym210 := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨i₃, j₃⟩
  simp only [actTriple, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_quad_pair_comm]
  have hmid : ∀ i₃' j₃' : Fin 3,
      (∑ i₁' : Fin 3, ∑ j₁' : Fin 3, ∑ i₂' : Fin 3, ∑ j₂' : Fin 3,
        L₁ i₁ i₁' * R₁ j₁' j₁ * L₂ i₂ i₂' * R₂ j₂' j₂ * L₁ i₃ i₃' * R₁ j₃' j₃ *
        T ((i₁', j₁'), (i₂', j₂'), (i₃', j₃'))) =
      (∑ i₂' : Fin 3, ∑ j₂' : Fin 3, ∑ i₁' : Fin 3, ∑ j₁' : Fin 3,
        L₁ i₃ i₃' * R₁ j₃' j₃ * L₂ i₂ i₂' * R₂ j₂' j₂ * L₁ i₁ i₁' * R₁ j₁' j₁ *
        T ((i₃', j₃'), (i₂', j₂'), (i₁', j₁'))) := fun i₃' j₃' => by
    rw [sum_pair_comm]
    refine Finset.sum_congr rfl fun i₂' _ => Finset.sum_congr rfl fun j₂' _ =>
      Finset.sum_congr rfl fun i₁' _ => Finset.sum_congr rfl fun j₁' _ => ?_
    rw [hT (i₁', j₁') (i₂', j₂') (i₃', j₃')]; ring
  simp_rw [hmid]

lemma actTriple_mem_sym120 {L₁ R₁ L₂ R₂ : Mat3} {T : Triple → ℂ} (hT : T ∈ sym120) :
    actTriple L₁ R₁ L₂ R₂ L₂ R₂ T ∈ sym120 := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨i₃, j₃⟩
  simp only [actTriple, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i₁' _ => Finset.sum_congr rfl fun j₁' _ => ?_
  rw [sum_pair_comm]
  refine Finset.sum_congr rfl fun i₃' _ => Finset.sum_congr rfl fun j₃' _ =>
    Finset.sum_congr rfl fun i₂' _ => Finset.sum_congr rfl fun j₂' _ => ?_
  rw [hT (i₁', j₁') (i₂', j₂') (i₃', j₃')]; ring

/-- `matMul` slice equivariance under `GL₃ × GL₃ × GL₃`. -/
lemma act110_matMulSliceC (g : GL3Triple) (s : Idx) :
    act110 g (matMulSliceC s) =
      ∑ k : Fin 3, ∑ i : Fin 3, (g.1.1 i s.2 * g.2.2⁻¹.1 s.1 k) • matMulSliceC (k, i) := by
  ext ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩
  simp only [act110, actPair, matMulSliceC, OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul,
    LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hLHS : ∑ i₁' : Fin 3, ∑ j₁' : Fin 3, ∑ i₂' : Fin 3, ∑ j₂' : Fin 3,
      g.1.1 i₁ i₁' * g.2.1⁻¹.1 j₁' j₁ * g.2.1.1 i₂ i₂' * g.2.2⁻¹.1 j₂' j₂ *
        (if j₁' = i₂' ∧ j₂' = s.1 ∧ s.2 = i₁' then (1 : ℂ) else 0) =
      g.1.1 i₁ s.2 * g.2.2⁻¹.1 s.1 j₂ * (if i₂ = j₁ then 1 else 0) := by
    rw [Finset.sum_eq_single s.2]
    · simp_rw [and_true]
      trans (∑ j₁' : Fin 3, ∑ i₂' : Fin 3, g.1.1 i₁ s.2 * g.2.1⁻¹.1 j₁' j₁ * g.2.1.1 i₂ i₂' *
          g.2.2⁻¹.1 s.1 j₂ * (if j₁' = i₂' then (1 : ℂ) else 0))
      · refine Finset.sum_congr rfl fun j₁' _ => Finset.sum_congr rfl fun i₂' _ => ?_
        rw [Finset.sum_eq_single s.1]
        · by_cases h : j₁' = i₂' <;> simp [h]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ s.1) h
      · have hprod : ∑ j₁' : Fin 3, g.2.1.1 i₂ j₁' * g.2.1⁻¹.1 j₁' j₁ = if i₂ = j₁ then 1 else 0 := by
          have := congrFun (congrFun g.2.1.mul_inv i₂) j₁
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        rw [← hprod, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁' _ => ?_
        rw [Finset.sum_eq_single j₁']
        · simp; ring
        · intro b _ hb; simp [hb.symm]
        · intro h; exact absurd (Finset.mem_univ j₁') h
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ s.2) h
  rw [hLHS]
  rw [Finset.sum_eq_single j₂]
  · rw [Finset.sum_eq_single i₁]
    · by_cases h : j₁ = i₂ <;> simp [h, eq_comm]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ i₁) h
  · intro b _ hb; simp [hb.symm]
  · intro h; exact absurd (Finset.mem_univ j₂) h

lemma act101_matMulSliceB (g : GL3Triple) (q : Idx) :
    act101 g (matMulSliceB q) =
      ∑ j : Fin 3, ∑ k : Fin 3, (g.2.2.1 k q.2 * g.2.1⁻¹.1 q.1 j) • matMulSliceB (j, k) := by
  ext ⟨⟨i₁, j₁⟩, ⟨i₃, j₃⟩⟩
  simp only [act101, actPair, matMulSliceB, OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul,
    LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hLHS : ∑ i₁' : Fin 3, ∑ j₁' : Fin 3, ∑ i₃' : Fin 3, ∑ j₃' : Fin 3,
      g.1.1 i₁ i₁' * g.2.1⁻¹.1 j₁' j₁ * g.2.2.1 i₃ i₃' * g.1⁻¹.1 j₃' j₃ *
        (if j₁' = q.1 ∧ q.2 = i₃' ∧ j₃' = i₁' then (1 : ℂ) else 0) =
      g.2.2.1 i₃ q.2 * g.2.1⁻¹.1 q.1 j₁ * (if i₁ = j₃ then 1 else 0) := by
    have hprod : ∑ i₁' : Fin 3, g.1.1 i₁ i₁' * g.1⁻¹.1 i₁' j₃ = if i₁ = j₃ then 1 else 0 := by
      have := congrFun (congrFun g.1.mul_inv i₁) j₃
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    rw [← hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁' _ => ?_
    rw [Finset.sum_eq_single q.1]
    · rw [Finset.sum_eq_single q.2]
      · rw [Finset.sum_eq_single i₁']
        · simp; ring
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ i₁') h
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ q.2) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ q.1) h
  rw [hLHS]
  rw [Finset.sum_eq_single j₁]
  · rw [Finset.sum_eq_single i₃]
    · by_cases h : i₁ = j₃ <;> simp [h, eq_comm]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ i₃) h
  · intro b _ hb; simp [hb.symm]
  · intro h; exact absurd (Finset.mem_univ j₁) h

lemma act011_matMulSliceA (g : GL3Triple) (p : Idx) :
    act011 g (matMulSliceA p) =
      ∑ i : Fin 3, ∑ j : Fin 3, (g.2.1.1 j p.2 * g.1⁻¹.1 p.1 i) • matMulSliceA (i, j) := by
  ext ⟨⟨i₂, j₂⟩, ⟨i₃, j₃⟩⟩
  simp only [act011, actPair, matMulSliceA, OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul,
    LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hLHS : ∑ i₂' : Fin 3, ∑ j₂' : Fin 3, ∑ i₃' : Fin 3, ∑ j₃' : Fin 3,
      g.2.1.1 i₂ i₂' * g.2.2⁻¹.1 j₂' j₂ * g.2.2.1 i₃ i₃' * g.1⁻¹.1 j₃' j₃ *
        (if p.2 = i₂' ∧ j₂' = i₃' ∧ j₃' = p.1 then (1 : ℂ) else 0) =
      g.2.1.1 i₂ p.2 * g.1⁻¹.1 p.1 j₃ * (if i₃ = j₂ then 1 else 0) := by
    rw [Finset.sum_eq_single p.2]
    · have hprod : ∑ j₂' : Fin 3, g.2.2.1 i₃ j₂' * g.2.2⁻¹.1 j₂' j₂ = if i₃ = j₂ then 1 else 0 := by
        have := congrFun (congrFun g.2.2.mul_inv i₃) j₂
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      rw [← hprod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂' _ => ?_
      rw [Finset.sum_eq_single j₂']
      · rw [Finset.sum_eq_single p.1]
        · simp; ring
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ p.1) h
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ j₂') h
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ p.2) h
  rw [hLHS]
  rw [Finset.sum_eq_single j₃]
  · rw [Finset.sum_eq_single i₂]
    · by_cases h : j₂ = i₃ <;> simp [h, eq_comm]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ i₂) h
  · intro b _ hb; simp [hb.symm]
  · intro h; exact absurd (Finset.mem_univ j₃) h

/-- `GL₃ × GL₃ × GL₃` preserves `IsApolarTriple r`! -/
lemma isApolarTriple_map {r : ℕ} {E₁₁₀ E₁₀₁ E₀₁₁ : Submodule ℂ (Pair → ℂ)}
    (hap : IsApolarTriple r E₁₁₀ E₁₀₁ E₀₁₁) (g : GL3Triple) :
    IsApolarTriple r (E₁₁₀.map (act110 g)) (E₁₀₁.map (act101 g)) (E₀₁₁.map (act011 g)) := by
  have hpass_map4 : ∀ {E : Submodule ℂ (Pair → ℂ)} (a₁ b₁ a₂ b₂ : GL3),
      Passes210120 r E → Passes210120 r (E.map (actPair a₁.1 b₁⁻¹.1 a₂.1 b₂⁻¹.1)) := by
    intro E a₁ b₁ a₂ b₂ hp
    let e210 : (Triple → ℂ) ≃ₗ[ℂ] (Triple → ℂ) :=
      LinearEquiv.ofLinearMap (actTriple a₁.1 b₁⁻¹.1 a₂.1 b₂⁻¹.1 a₁.1 b₁⁻¹.1)
        (actTriple a₁⁻¹.1 b₁.1 a₂⁻¹.1 b₂.1 a₁⁻¹.1 b₁.1)
        (by rw [actTriple_comp]; simp [actTriple_one])
        (by rw [actTriple_comp]; simp [actTriple_one])
    let e120 : (Triple → ℂ) ≃ₗ[ℂ] (Triple → ℂ) :=
      LinearEquiv.ofLinearMap (actTriple a₁.1 b₁⁻¹.1 a₂.1 b₂⁻¹.1 a₂.1 b₂⁻¹.1)
        (actTriple a₁⁻¹.1 b₁.1 a₂⁻¹.1 b₂.1 a₂⁻¹.1 b₂.1)
        (by rw [actTriple_comp]; simp [actTriple_one])
        (by rw [actTriple_comp]; simp [actTriple_one])
    constructor
    · have hle : (tens110 E ⊓ sym210 : Submodule ℂ (Triple → ℂ)).map e210.toLinearMap ≤
          tens110 (E.map (actPair a₁.1 b₁⁻¹.1 a₂.1 b₂⁻¹.1)) ⊓ sym210 := by
        rintro _ ⟨T, ⟨hT1, hT2⟩, rfl⟩
        exact ⟨actTriple_mem_tens110 hT1, actTriple_mem_sym210 hT2⟩
      calc r ≤ Module.finrank ℂ (tens110 E ⊓ sym210 : Submodule ℂ (Triple → ℂ)) := hp.1
        _ = Module.finrank ℂ ((tens110 E ⊓ sym210 : Submodule ℂ (Triple → ℂ)).map e210.toLinearMap) :=
            (e210.finrank_map_eq _).symm
        _ ≤ _ := Submodule.finrank_mono hle
    · have hle : (tens110 E ⊓ sym120 : Submodule ℂ (Triple → ℂ)).map e120.toLinearMap ≤
          tens110 (E.map (actPair a₁.1 b₁⁻¹.1 a₂.1 b₂⁻¹.1)) ⊓ sym120 := by
        rintro _ ⟨T, ⟨hT1, hT2⟩, rfl⟩
        exact ⟨actTriple_mem_tens110 hT1, actTriple_mem_sym120 hT2⟩
      calc r ≤ Module.finrank ℂ (tens110 E ⊓ sym120 : Submodule ℂ (Triple → ℂ)) := hp.2
        _ = Module.finrank ℂ ((tens110 E ⊓ sym120 : Submodule ℂ (Triple → ℂ)).map e120.toLinearMap) :=
            (e120.finrank_map_eq _).symm
        _ ≤ _ := Submodule.finrank_mono hle
  let e111 : (Triple → ℂ) ≃ₗ[ℂ] (Triple → ℂ) :=
    LinearEquiv.ofLinearMap (actTriple g.1.1 g.2.1⁻¹.1 g.2.1.1 g.2.2⁻¹.1 g.2.2.1 g.1⁻¹.1)
      (actTriple g.1⁻¹.1 g.2.1.1 g.2.1⁻¹.1 g.2.2.1 g.2.2⁻¹.1 g.1.1)
      (by rw [actTriple_comp]; simp [actTriple_one])
      (by rw [actTriple_comp]; simp [actTriple_one])
  exact {
    dim110 := by rw [← hap.dim110]; exact (act110Equiv g).finrank_map_eq E₁₁₀
    dim101 := by rw [← hap.dim101]; exact (act101Equiv g).finrank_map_eq E₁₀₁
    dim011 := by rw [← hap.dim011]; exact (act011Equiv g).finrank_map_eq E₀₁₁
    sliceC := fun s => by
      refine ⟨act110 g⁻¹ (matMulSliceC s), ?_, by rw [← LinearMap.comp_apply, ← act110_mul, mul_inv_cancel, act110_one]; rfl⟩
      rw [act110_matMulSliceC]
      exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (hap.sliceC _)
    sliceB := fun q => by
      refine ⟨act101 g⁻¹ (matMulSliceB q), ?_, by rw [← LinearMap.comp_apply, ← act101_mul, mul_inv_cancel, act101_one]; rfl⟩
      rw [act101_matMulSliceB]
      exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (hap.sliceB _)
    sliceA := fun p => by
      refine ⟨act011 g⁻¹ (matMulSliceA p), ?_, by rw [← LinearMap.comp_apply, ← act011_mul, mul_inv_cancel, act011_one]; rfl⟩
      rw [act011_matMulSliceA]
      exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (hap.sliceA _)
    pass110 := hpass_map4 g.1 g.2.1 g.2.1 g.2.2 hap.pass110
    pass101 := hpass_map4 g.1 g.2.1 g.2.2 g.1 hap.pass101
    pass011 := hpass_map4 g.2.1 g.2.2 g.2.2 g.1 hap.pass011
    pass111 := by
      have hle : (tens110 E₁₁₀ ⊓ tens101 E₁₀₁ ⊓ tens011 E₀₁₁ : Submodule ℂ (Triple → ℂ)).map e111.toLinearMap ≤
          tens110 (E₁₁₀.map (act110 g)) ⊓ tens101 (E₁₀₁.map (act101 g)) ⊓ tens011 (E₀₁₁.map (act011 g)) := by
        rintro _ ⟨T, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
        exact ⟨⟨actTriple_mem_tens110 h1, actTriple_mem_tens101 h2⟩, actTriple_mem_tens011 h3⟩
      calc r ≤ Module.finrank ℂ (tens110 E₁₁₀ ⊓ tens101 E₁₀₁ ⊓ tens011 E₀₁₁ : Submodule ℂ (Triple → ℂ)) := hap.pass111
        _ = Module.finrank ℂ ((tens110 E₁₁₀ ⊓ tens101 E₁₀₁ ⊓ tens011 E₀₁₁ : Submodule ℂ (Triple → ℂ)).map e111.toLinearMap) :=
            (e111.finrank_map_eq _).symm
        _ ≤ _ := Submodule.finrank_mono hle
  }

/-- Subspace invariance of a triple `(E₁₁₀, E₁₀₁, E₀₁₁)` under an element `h : GL3Triple`. -/
def TripleInv (h : GL3Triple) (E₁₁₀ E₁₀₁ E₀₁₁ : Submodule ℂ (Pair → ℂ)) : Prop :=
  E₁₁₀.map (act110 h) ≤ E₁₁₀ ∧ E₁₀₁.map (act101 h) ≤ E₁₀₁ ∧ E₀₁₁.map (act011 h) ≤ E₀₁₁

lemma tripleInv_mul {g h : GL3Triple} {E₁₁₀ E₁₀₁ E₀₁₁ : Submodule ℂ (Pair → ℂ)}
    (hg : TripleInv g E₁₁₀ E₁₀₁ E₀₁₁) (hh : TripleInv h E₁₁₀ E₁₀₁ E₀₁₁) :
    TripleInv (g * h) E₁₁₀ E₁₀₁ E₀₁₁ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [act110_mul, Submodule.map_comp]; exact (Submodule.map_mono hh.1).trans hg.1
  · rw [act101_mul, Submodule.map_comp]; exact (Submodule.map_mono hh.2.1).trans hg.2.1
  · rw [act011_mul, Submodule.map_comp]; exact (Submodule.map_mono hh.2.2).trans hg.2.2

/-- Closedness of `L`-invariance of `frameSpan U` under convergence `U(t) → U₀`. -/
lemma map_le_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {r : ℕ}
    {U : α → Fin r → Pair → ℂ} {U₀ : Fin r → Pair → ℂ}
    (L : (Pair → ℂ) →ₗ[ℂ] (Pair → ℂ))
    (hU : ∀ᶠ a in l, IsONFrame (U a)) (hU₀ : IsONFrame U₀)
    (htU : Tendsto U l (𝓝 U₀))
    (hinv : ∀ᶠ a in l, (frameSpan (U a)).map L ≤ frameSpan (U a)) :
    (frameSpan U₀).map L ≤ frameSpan U₀ := by
  rintro _ ⟨v, hv, rfl⟩
  have ht_proj : Tendsto (fun a => frameProj (U a) v) l (𝓝 (frameProj U₀ v)) := by
    unfold frameProj
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    have htUi : Tendsto (fun a => U a i) l (𝓝 (U₀ i)) := tendsto_pi_nhds.mp htU i
    have htinn : Tendsto (fun a => innerC (U a i) v) l (𝓝 (innerC (U₀ i) v)) := by
      unfold innerC
      refine tendsto_finsetSum Finset.univ fun x _ => ((tendsto_pi_nhds.mp htUi x).star).mul tendsto_const_nhds
    exact htinn.smul htUi
  rw [(mem_frameSpan_iff_proj_eq hU₀ v).mp hv] at ht_proj
  have ht_L : Tendsto (fun a => L (frameProj (U a) v)) l (𝓝 (L v)) :=
    L.continuous_of_finiteDimensional.continuousAt.tendsto.comp ht_proj
  refine mem_frameSpan_of_tendsto hU hU₀ htU ht_L (hinv.mono fun a ha => ?_)
  refine ha ⟨frameProj (U a) v, ?_, rfl⟩
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Master 1-Parameter Limit Step for Borel Fixed Point.** -/
theorem exists_oneParam_limit_apolar {r : ℕ} {β : Type*}
    {E₁₁₀ E₁₀₁ E₀₁₁ : Submodule ℂ (Pair → ℂ)}
    (hap : IsApolarTriple r E₁₁₀ E₁₀₁ E₀₁₁)
    (H : Set GL3Triple) (hH_inv : ∀ k ∈ H, TripleInv k E₁₁₀ E₁₀₁ E₀₁₁)
    (γ : ℂ → GL3Triple) (d : ℕ)
    (hpoly110 : ∀ v : Pair → ℂ, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 →
      (fun x => (P x).eval t) = (t ^ d) • act110 (γ t) v)
    (hpoly101 : ∀ v : Pair → ℂ, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 →
      (fun x => (P x).eval t) = (t ^ d) • act101 (γ t) v)
    (hpoly011 : ∀ v : Pair → ℂ, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 →
      (fun x => (P x).eval t) = (t ^ d) • act011 (γ t) v)
    (hnorm : ∀ t : ℂ, t ≠ 0 → ∀ k ∈ H, (γ t)⁻¹ * k * (γ t) ∈ H)
    (h : β → GL3Triple) (op : β → ℂ → ℂ)
    (hop_tend : ∀ b : β, Tendsto (op b) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)))
    (hop_law : ∀ b : β, ∀ᶠ t in 𝓝[≠] (0 : ℂ), γ (op b t) = h b * γ t) :
    ∃ E₁₁₀' E₁₀₁' E₀₁₁' : Submodule ℂ (Pair → ℂ),
      IsApolarTriple r E₁₁₀' E₁₀₁' E₀₁₁' ∧
      (∀ k ∈ H, TripleInv k E₁₁₀' E₁₀₁' E₀₁₁') ∧
      (∀ b : β, TripleInv (h b) E₁₁₀' E₁₀₁' E₀₁₁') := by
  obtain ⟨B110, hB110_on, hB110_sp⟩ := exists_isONFrame_of_finrank_eq E₁₁₀ hap.dim110
  obtain ⟨B101, hB101_on, hB101_sp⟩ := exists_isONFrame_of_finrank_eq E₁₀₁ hap.dim101
  obtain ⟨B011, hB011_on, hB011_sp⟩ := exists_isONFrame_of_finrank_eq E₀₁₁ hap.dim011
  choose P110 hP110 using fun i : Fin r => hpoly110 (B110 i)
  choose P101 hP101 using fun i : Fin r => hpoly101 (B101 i)
  choose P011 hP011 using fun i : Fin r => hpoly011 (B011 i)
  have hspan_eq : ∀ {E : Submodule ℂ (Pair → ℂ)} {B : Fin r → Pair → ℂ} {P : Fin r → Pair → Polynomial ℂ}
      (L : ℂ → (Pair → ℂ) ≃ₗ[ℂ] (Pair → ℂ)),
      frameSpan B = E →
      (∀ i t, t ≠ 0 → (fun x => (P i x).eval t) = (t ^ d) • (L t) (B i)) →
      ∀ t : ℂ, t ≠ 0 →
        Submodule.span ℂ (Set.range fun i x => (P i x).eval t) = E.map (L t).toLinearMap := by
    intro E B P L hBsp hP t ht
    have htd : t ^ d ≠ 0 := pow_ne_zero d ht
    rw [← hBsp, frameSpan, Submodule.map_span]
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      dsimp only; rw [hP i t ht]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨B i, ⟨i, rfl⟩, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have heq : (L t) (B i) = (t ^ d)⁻¹ • (fun x => (P i x).eval t) := by
        rw [hP i t ht, inv_smul_smul₀ htd]
      change (L t) (B i) ∈ _
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli_of : ∀ {B : Fin r → Pair → ℂ} {P : Fin r → Pair → Polynomial ℂ}
      (L : ℂ → (Pair → ℂ) ≃ₗ[ℂ] (Pair → ℂ)),
      IsONFrame B →
      (∀ i t, t ≠ 0 → (fun x => (P i x).eval t) = (t ^ d) • (L t) (B i)) →
      ∀ t : ℂ, t ≠ 0 → LinearIndependent ℂ (fun i x => (P i x).eval t) := by
    intro B P L hBon hP t ht
    have htd : t ^ d ≠ 0 := pow_ne_zero d ht
    have hli1 : LinearIndependent ℂ (fun i => (L t) (B i)) :=
      (isONFrame_linearIndependent hBon).map' (L t).toLinearMap (L t).ker
    rw [Fintype.linearIndependent_iff] at hli1 ⊢
    intro c hc i
    have hsum : ∑ j : Fin r, (c j * t ^ d) • (L t) (B j) = 0 := by
      have : (∑ j : Fin r, (c j * t ^ d) • (L t) (B j)) = ∑ j : Fin r, c j • (fun x => (P j x).eval t) := by
        refine Finset.sum_congr rfl fun j _ => by rw [hP j t ht, mul_smul]
      rw [this, hc]
    exact mul_right_cancel₀ htd (by simpa using hli1 (fun j => c j * t ^ d) hsum i)
  obtain ⟨U110₀, U110, h110₀, hU110, ht110⟩ :=
    exists_poly_limit_frame P110 (hli_of (fun t => act110Equiv (γ t)) hB110_on hP110)
  obtain ⟨U101₀, U101, h101₀, hU101, ht101⟩ :=
    exists_poly_limit_frame P101 (hli_of (fun t => act101Equiv (γ t)) hB101_on hP101)
  obtain ⟨U011₀, U011, h011₀, hU011, ht011⟩ :=
    exists_poly_limit_frame P011 (hli_of (fun t => act011Equiv (γ t)) hB011_on hP011)
  have hsp110 : ∀ t : ℂ, t ≠ 0 → frameSpan (U110 t) = E₁₁₀.map (act110 (γ t)) := fun t ht =>
    (hU110 t ht).2.trans (hspan_eq (fun t => act110Equiv (γ t)) hB110_sp hP110 t ht)
  have hsp101 : ∀ t : ℂ, t ≠ 0 → frameSpan (U101 t) = E₁₀₁.map (act101 (γ t)) := fun t ht =>
    (hU101 t ht).2.trans (hspan_eq (fun t => act101Equiv (γ t)) hB101_sp hP101 t ht)
  have hsp011 : ∀ t : ℂ, t ≠ 0 → frameSpan (U011 t) = E₀₁₁.map (act011 (γ t)) := fun t ht =>
    (hU011 t ht).2.trans (hspan_eq (fun t => act011Equiv (γ t)) hB011_sp hP011 t ht)
  have hne0 : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
  have ht110' : Tendsto U110 (𝓝[≠] (0 : ℂ)) (𝓝 U110₀) := ht110.mono_left nhdsWithin_le_nhds
  have ht101' : Tendsto U101 (𝓝[≠] (0 : ℂ)) (𝓝 U101₀) := ht101.mono_left nhdsWithin_le_nhds
  have ht011' : Tendsto U011 (𝓝[≠] (0 : ℂ)) (𝓝 U011₀) := ht011.mono_left nhdsWithin_le_nhds
  refine ⟨frameSpan U110₀, frameSpan U101₀, frameSpan U011₀, ?_, ?_, ?_⟩
  · exact isApolarTriple_of_tendsto (hne0.mono fun t ht => (hU110 t ht).1) (hne0.mono fun t ht => (hU101 t ht).1)
      (hne0.mono fun t ht => (hU011 t ht).1) h110₀ h101₀ h011₀ ht110' ht101' ht011'
      (hne0.mono fun t ht => by
        rw [hsp110 t ht, hsp101 t ht, hsp011 t ht]
        exact isApolarTriple_map hap (γ t))
  · intro k hk
    have hinv_t : ∀ t : ℂ, t ≠ 0 → TripleInv k (frameSpan (U110 t)) (frameSpan (U101 t)) (frameSpan (U011 t)) := by
      intro t ht
      rw [hsp110 t ht, hsp101 t ht, hsp011 t ht]
      have hconj := hH_inv _ (hnorm t ht k hk)
      refine ⟨?_, ?_, ?_⟩
      · rw [← Submodule.map_comp, ← act110_mul]
        have heq : k * γ t = γ t * ((γ t)⁻¹ * k * γ t) := by group
        rw [heq, act110_mul, Submodule.map_comp]
        exact Submodule.map_mono hconj.1
      · rw [← Submodule.map_comp, ← act101_mul]
        have heq : k * γ t = γ t * ((γ t)⁻¹ * k * γ t) := by group
        rw [heq, act101_mul, Submodule.map_comp]
        exact Submodule.map_mono hconj.2.1
      · rw [← Submodule.map_comp, ← act011_mul]
        have heq : k * γ t = γ t * ((γ t)⁻¹ * k * γ t) := by group
        rw [heq, act011_mul, Submodule.map_comp]
        exact Submodule.map_mono hconj.2.2
    exact ⟨
      map_le_of_tendsto (act110 k) (hne0.mono fun t ht => (hU110 t ht).1) h110₀ ht110'
        (hne0.mono fun t ht => (hinv_t t ht).1),
      map_le_of_tendsto (act101 k) (hne0.mono fun t ht => (hU101 t ht).1) h101₀ ht101'
        (hne0.mono fun t ht => (hinv_t t ht).2.1),
      map_le_of_tendsto (act011 k) (hne0.mono fun t ht => (hU011 t ht).1) h011₀ ht011'
        (hne0.mono fun t ht => (hinv_t t ht).2.2)⟩
  · intro b
    have hop_ne0 : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), op b t ≠ 0 := (hop_tend b).eventually self_mem_nhdsWithin
    have hstep_inv : ∀ (U : ℂ → Fin r → Pair → ℂ) (U₀ : Fin r → Pair → ℂ) (E : Submodule ℂ (Pair → ℂ))
        (act : GL3Triple → (Pair → ℂ) →ₗ[ℂ] (Pair → ℂ)),
        (∀ g₁ g₂, act (g₁ * g₂) = (act g₁).comp (act g₂)) →
        IsONFrame U₀ → (∀ t, t ≠ 0 → IsONFrame (U t)) →
        (∀ t, t ≠ 0 → frameSpan (U t) = E.map (act (γ t))) →
        Tendsto U (𝓝[≠] (0 : ℂ)) (𝓝 U₀) →
        (frameSpan U₀).map (act (h b)) ≤ frameSpan U₀ := by
      intro U U₀ E act hmul hU₀ hU_on hsp htU
      rintro _ ⟨v, hv, rfl⟩
      have ht_proj : Tendsto (fun t => frameProj (U t) v) (𝓝[≠] (0 : ℂ)) (𝓝 v) := by
        have h1 : Tendsto (fun t => frameProj (U t) v) (𝓝[≠] (0 : ℂ)) (𝓝 (frameProj U₀ v)) := by
          unfold frameProj
          refine tendsto_finsetSum Finset.univ fun i _ => ?_
          have htUi := tendsto_pi_nhds.mp htU i
          have htinn : Tendsto (fun t => innerC (U t i) v) (𝓝[≠] (0 : ℂ)) (𝓝 (innerC (U₀ i) v)) := by
            unfold innerC
            refine tendsto_finsetSum Finset.univ fun x _ => ((tendsto_pi_nhds.mp htUi x).star).mul tendsto_const_nhds
          exact htinn.smul htUi
        rwa [(mem_frameSpan_iff_proj_eq hU₀ v).mp hv] at h1
      have ht_act : Tendsto (fun t => act (h b) (frameProj (U t) v)) (𝓝[≠] (0 : ℂ)) (𝓝 (act (h b) v)) :=
        (act (h b)).continuous_of_finiteDimensional.continuousAt.tendsto.comp ht_proj
      have htU_op : Tendsto (fun t => U (op b t)) (𝓝[≠] (0 : ℂ)) (𝓝 U₀) := htU.comp (hop_tend b)
      refine mem_frameSpan_of_tendsto (hop_ne0.mono fun t ht => hU_on (op b t) ht) hU₀ htU_op ht_act
        ((hne0.and (hop_ne0.and (hop_law b))).mono fun t ⟨ht, hopt, hlaw⟩ => ?_)
      rw [hsp (op b t) hopt, hlaw, hmul, Submodule.map_comp, ← hsp t ht]
      refine ⟨frameProj (U t) v, ?_, rfl⟩
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact ⟨
      hstep_inv U110 U110₀ E₁₁₀ act110 act110_mul h110₀ (fun t ht => (hU110 t ht).1) hsp110 ht110',
      hstep_inv U101 U101₀ E₁₀₁ act101 act101_mul h101₀ (fun t ht => (hU101 t ht).1) hsp101 ht101',
      hstep_inv U011 U011₀ E₀₁₁ act011 act011_mul h011₀ (fun t ht => (hU011 t ht).1) hsp011 ht011'⟩

/-- Elementary upper-triangular unipotent matrix `I + c E_{ab}` (`a ≠ b`) as an element of `GL3`. -/
def unipMat (a b : Fin 3) (c : ℂ) : Mat3 :=
  1 + Matrix.of fun i j => if i = a ∧ j = b then c else 0

lemma unipMat_mul (a b : Fin 3) (hab : a ≠ b) (c₁ c₂ : ℂ) :
    unipMat a b c₁ * unipMat a b c₂ = unipMat a b (c₁ + c₂) := by
  refine Matrix.ext fun i j => ?_
  simp only [unipMat, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | (fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> ring)

def unipGL (a b : Fin 3) (hab : a ≠ b) (c : ℂ) : GL3 where
  val := unipMat a b c
  inv := unipMat a b (-c)
  val_inv := by rw [unipMat_mul a b hab, add_neg_cancel]; refine Matrix.ext fun i j => by simp [unipMat]
  inv_val := by rw [unipMat_mul a b hab, neg_add_cancel]; refine Matrix.ext fun i j => by simp [unipMat]

/-- Elementary diagonal matrix `diag_k(c)` (`c ≠ 0`) as an element of `GL3`. -/
def diagMat (k : Fin 3) (c : ℂ) : Mat3 :=
  Matrix.diagonal fun i => if i = k then c else 1

lemma diagMat_mul (k : Fin 3) (c₁ c₂ : ℂ) :
    diagMat k c₁ * diagMat k c₂ = diagMat k (c₁ * c₂) := by
  refine Matrix.ext fun i j => ?_
  simp only [diagMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp

def diagGL (k : Fin 3) (c : ℂ) (hc : c ≠ 0) : GL3 where
  val := diagMat k c
  inv := diagMat k c⁻¹
  val_inv := by
    rw [diagMat_mul, mul_inv_cancel₀ hc]
    refine Matrix.ext fun i j => by simp [diagMat, Matrix.diagonal_apply, Matrix.one_apply]
  inv_val := by
    rw [diagMat_mul, inv_mul_cancel₀ hc]
    refine Matrix.ext fun i j => by simp [diagMat, Matrix.diagonal_apply, Matrix.one_apply]

/-- A matrix `M : Mat3` is upper triangular if `M i j = 0` whenever `j < i`. -/
def IsUpperTri (M : Mat3) : Prop := ∀ i j : Fin 3, j < i → M i j = 0

/-- Every upper-triangular invertible `3 × 3` matrix factors as a product of the 3 diagonal
and 3 upper-triangular unipotent elementary matrices! -/
lemma upperTri_eq_prod_elem (g : GL3) (hU : IsUpperTri g.1) :
    ∃ (d₀ d₁ d₂ : ℂ) (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (c₁₂ c₀₁ c₀₂ : ℂ),
      g = diagGL 0 d₀ hd₀ * diagGL 1 d₁ hd₁ * diagGL 2 d₂ hd₂ *
          unipGL 1 2 (by decide) c₁₂ * unipGL 0 1 (by decide) c₀₁ * unipGL 0 2 (by decide) c₀₂ := by
  have h10 : g.1 1 0 = 0 := hU 1 0 (by decide)
  have h20 : g.1 2 0 = 0 := hU 2 0 (by decide)
  have h21 : g.1 2 1 = 0 := hU 2 1 (by decide)
  have hdet_ne : g.1.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
  have hdet_eq : g.1.det = g.1 0 0 * g.1 1 1 * g.1 2 2 := by
    rw [Matrix.det_fin_three, h10, h20, h21]; ring
  have hd₀ : g.1 0 0 ≠ 0 := fun h => hdet_ne (by rw [hdet_eq, h]; ring)
  have hd₁ : g.1 1 1 ≠ 0 := fun h => hdet_ne (by rw [hdet_eq, h]; ring)
  have hd₂ : g.1 2 2 ≠ 0 := fun h => hdet_ne (by rw [hdet_eq, h]; ring)
  refine ⟨g.1 0 0, g.1 1 1, g.1 2 2, hd₀, hd₁, hd₂,
    (g.1 1 1)⁻¹ * g.1 1 2, (g.1 0 0)⁻¹ * g.1 0 1, (g.1 0 0)⁻¹ * g.1 0 2, ?_⟩
  ext i j
  change g.1 i j = (diagMat 0 (g.1 0 0) * diagMat 1 (g.1 1 1) * diagMat 2 (g.1 2 2) *
    unipMat 1 2 ((g.1 1 1)⁻¹ * g.1 1 2) * unipMat 0 1 ((g.1 0 0)⁻¹ * g.1 0 1) *
    unipMat 0 2 ((g.1 0 0)⁻¹ * g.1 0 2)) i j
  fin_cases i <;> fin_cases j <;>
    simp [diagMat, unipMat, Matrix.mul_apply, Fin.sum_univ_three, h10, h20, h21, mul_inv_cancel_left₀ hd₀,
      mul_inv_cancel_left₀ hd₁]

/-- General polynomial scaling helper for `actPair` with 4 matrices each of form `P(t) / t`. -/
lemma poly_actPair_div1 (L₁ R₁ L₂ R₂ : Fin 3 → Fin 3 → Polynomial ℂ) (v : Pair → ℂ) :
    ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 →
      (fun x => (P x).eval t) =
        (t ^ 4) • actPair
          (Matrix.of fun i j => (L₁ i j).eval t / t)
          (Matrix.of fun i j => (R₁ i j).eval t / t)
          (Matrix.of fun i j => (L₂ i j).eval t / t)
          (Matrix.of fun i j => (R₂ i j).eval t / t) v := by
  refine ⟨fun pq => ∑ i₁' : Fin 3, ∑ j₁' : Fin 3, ∑ i₂' : Fin 3, ∑ j₂' : Fin 3,
      L₁ pq.1.1 i₁' * R₁ j₁' pq.1.2 * L₂ pq.2.1 i₂' * R₂ j₂' pq.2.2 * Polynomial.C (v ((i₁', j₁'), (i₂', j₂'))),
    fun t ht => ?_⟩
  ext ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Pi.smul_apply, smul_eq_mul, actPair, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁' _ => Finset.sum_congr rfl fun j₁' _ =>
    Finset.sum_congr rfl fun i₂' _ => Finset.sum_congr rfl fun j₂' _ => ?_
  field_simp [ht]

/-- Helper: `unipMat a b (sgn * t⁻¹)` has entries `P(t) / t` for polynomial `P`. -/
def unipPoly (a b : Fin 3) (sgn : ℂ) : Fin 3 → Fin 3 → Polynomial ℂ :=
  fun i j => (if i = j then Polynomial.X else 0) + (if i = a ∧ j = b then Polynomial.C sgn else 0)

lemma unipMat_inv_eq_poly (a b : Fin 3) (sgn : ℂ) (t : ℂ) (ht : t ≠ 0) :
    unipMat a b (sgn * t⁻¹) = Matrix.of fun i j => (unipPoly a b sgn i j).eval t / t := by
  refine Matrix.ext fun i j => ?_
  simp only [unipMat, unipPoly, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
    Polynomial.eval_add]
  by_cases hij : i = j <;> by_cases hab : i = a ∧ j = b
  · simp only [if_pos hij, if_pos hab, Polynomial.eval_X, Polynomial.eval_C]
    field_simp [ht]
  · simp only [if_pos hij, if_neg hab, Polynomial.eval_X, Polynomial.eval_zero, add_zero, div_self ht]
  · simp only [if_neg hij, if_pos hab, Polynomial.eval_zero, Polynomial.eval_C, zero_add, div_eq_mul_inv]
  · simp only [if_neg hij, if_neg hab, Polynomial.eval_zero, add_zero, zero_div]

def diagPolyPos (k : Fin 3) : Fin 3 → Fin 3 → Polynomial ℂ :=
  fun i j => if i = j then (if i = k then Polynomial.X ^ 2 else Polynomial.X) else 0

def diagPolyNeg (k : Fin 3) : Fin 3 → Fin 3 → Polynomial ℂ :=
  fun i j => if i = j then (if i = k then 1 else Polynomial.X) else 0

def onePoly : Fin 3 → Fin 3 → Polynomial ℂ :=
  fun i j => if i = j then Polynomial.X else 0

lemma diagMat_eq_polyPos (k : Fin 3) (t : ℂ) (ht : t ≠ 0) :
    diagMat k t = Matrix.of fun i j => (diagPolyPos k i j).eval t / t := by
  refine Matrix.ext fun i j => ?_
  simp only [diagMat, diagPolyPos, Matrix.diagonal_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; by_cases hik : i = k
    · simp [hik, sq, mul_div_cancel_right₀ _ ht]
    · simp [hik, div_self ht]
  · simp [hij]

lemma diagMat_inv_eq_polyNeg (k : Fin 3) (t : ℂ) (ht : t ≠ 0) :
    diagMat k t⁻¹ = Matrix.of fun i j => (diagPolyNeg k i j).eval t / t := by
  refine Matrix.ext fun i j => ?_
  simp only [diagMat, diagPolyNeg, Matrix.diagonal_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; by_cases hik : i = k
    · simp [hik, one_div]
    · simp [hik, div_self ht]
  · simp [hij]

lemma one_eq_onePoly (t : ℂ) (ht : t ≠ 0) :
    (1 : Mat3) = Matrix.of fun i j => (onePoly i j).eval t / t := by
  refine Matrix.ext fun i j => ?_
  simp only [onePoly, Matrix.one_apply, Matrix.of_apply]
  by_cases hij : i = j <;> simp [hij, div_self ht]

/-- Helper: `t ↦ t / (1 + c * t)` tends to `𝓝[≠] 0` along `𝓝[≠] 0`. -/
lemma tendsto_unipOp (c : ℂ) :
    Tendsto (fun t : ℂ => t / (1 + c * t)) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hcont : ContinuousAt (fun t : ℂ => t / (1 + c * t)) 0 :=
      continuousAt_id.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by simp)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · have hopen : IsOpen {t : ℂ | 1 + c * t ≠ 0} :=
      isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
    have hmem : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), 1 + c * t ≠ 0 := nhdsWithin_le_nhds (hopen.mem_nhds (by simp))
    have hne0 : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
    exact (hne0.and hmem).mono fun t ⟨ht, hden⟩ => div_ne_zero ht hden

/-- Helper: `t ↦ c * t` (`c ≠ 0`) tends to `𝓝[≠] 0` along `𝓝[≠] 0`. -/
lemma tendsto_diagOp (c : ℂ) (hc : c ≠ 0) :
    Tendsto (fun t : ℂ => c * t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hcont : ContinuousAt (fun t : ℂ => c * t) 0 := continuousAt_const.mul continuousAt_id
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · have hne0 : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
    exact hne0.mono fun t ht => mul_ne_zero hc ht

/-- Embed a single `GL3` element into slot 1 (`U`), slot 2 (`V`), or slot 3 (`W`) of `GL3Triple`. -/
def inU (g : GL3) : GL3Triple := (g, 1, 1)
def inV (g : GL3) : GL3Triple := (1, g, 1)
def inW (g : GL3) : GL3Triple := (1, 1, g)

/-- Normal series of `B₃` as subsets of `GL3`. -/
abbrev isBorelStep : ℕ → GL3 → Prop
  | 0, g => g = 1
  | 1, g => ∃ c : ℂ, g = unipGL 0 2 (by decide) c
  | 2, g => ∃ c₁ c₂ : ℂ, g = unipGL 0 1 (by decide) c₁ * unipGL 0 2 (by decide) c₂
  | 3, g => ∃ c₃ c₁ c₂ : ℂ, g = unipGL 1 2 (by decide) c₃ * unipGL 0 1 (by decide) c₁ * unipGL 0 2 (by decide) c₂
  | 4, g => ∃ (d₀ : ℂ) (hd₀ : d₀ ≠ 0) (u : GL3), isBorelStep 3 u ∧ g = diagGL 0 d₀ hd₀ * u
  | 5, g => ∃ (d₁ : ℂ) (hd₁ : d₁ ≠ 0) (u : GL3), isBorelStep 4 u ∧ g = diagGL 1 d₁ hd₁ * u
  | _ + 6, g => IsUpperTri g.1

/-- Commutator / normality identities for the `B₃` normal series. -/
lemma unip_conj_02_by_01 (s c : ℂ) :
    (unipGL 0 1 (by decide) s)⁻¹ * unipGL 0 2 (by decide) c * unipGL 0 1 (by decide) s =
    unipGL 0 2 (by decide) c := by
  ext i j
  change (unipMat 0 1 (-s) * unipMat 0 2 c * unipMat 0 1 s) i j = unipMat 0 2 c i j
  fin_cases i <;> fin_cases j <;> simp [unipMat, Matrix.mul_apply, Fin.sum_univ_three]

lemma unip_conj_01_02_by_12 (s c₁ c₂ : ℂ) :
    (unipGL 1 2 (by decide) s)⁻¹ * (unipGL 0 1 (by decide) c₁ * unipGL 0 2 (by decide) c₂) *
      unipGL 1 2 (by decide) s =
    unipGL 0 1 (by decide) c₁ * unipGL 0 2 (by decide) (c₂ + c₁ * s) := by
  ext i j
  change (unipMat 1 2 (-s) * (unipMat 0 1 c₁ * unipMat 0 2 c₂) * unipMat 1 2 s) i j =
    (unipMat 0 1 c₁ * unipMat 0 2 (c₂ + c₁ * s)) i j
  fin_cases i <;> fin_cases j <;> (simp [unipMat, Matrix.mul_apply, Fin.sum_univ_three]; try ring)

lemma diag_conj_unip3 (k : Fin 3) (t : ℂ) (ht : t ≠ 0) (u : GL3) (hu : isBorelStep 3 u) :
    isBorelStep 3 ((diagGL k t ht)⁻¹ * u * diagGL k t ht) := by
  rcases hu with ⟨c₃, c₁, c₂, rfl⟩
  fin_cases k
  · refine ⟨c₃, t⁻¹ * c₁, t⁻¹ * c₂, ?_⟩
    ext i j
    change (diagMat 0 t⁻¹ * (unipMat 1 2 c₃ * unipMat 0 1 c₁ * unipMat 0 2 c₂) * diagMat 0 t) i j =
      (unipMat 1 2 c₃ * unipMat 0 1 (t⁻¹ * c₁) * unipMat 0 2 (t⁻¹ * c₂)) i j
    fin_cases i <;> fin_cases j <;>
      simp [diagMat, unipMat, Matrix.mul_apply, Fin.sum_univ_three, inv_mul_cancel₀ ht]
  · refine ⟨t⁻¹ * c₃, c₁ * t, c₂, ?_⟩
    ext i j
    change (diagMat 1 t⁻¹ * (unipMat 1 2 c₃ * unipMat 0 1 c₁ * unipMat 0 2 c₂) * diagMat 1 t) i j =
      (unipMat 1 2 (t⁻¹ * c₃) * unipMat 0 1 (c₁ * t) * unipMat 0 2 c₂) i j
    fin_cases i <;> fin_cases j <;>
      simp [diagMat, unipMat, Matrix.mul_apply, Fin.sum_univ_three, inv_mul_cancel₀ ht]
  · refine ⟨c₃ * t, c₁, c₂ * t, ?_⟩
    ext i j
    change (diagMat 2 t⁻¹ * (unipMat 1 2 c₃ * unipMat 0 1 c₁ * unipMat 0 2 c₂) * diagMat 2 t) i j =
      (unipMat 1 2 (c₃ * t) * unipMat 0 1 c₁ * unipMat 0 2 (c₂ * t)) i j
    fin_cases i <;> fin_cases j <;>
      simp [diagMat, unipMat, Matrix.mul_apply, Fin.sum_univ_three, inv_mul_cancel₀ ht]

lemma diag_comm (k₁ k₂ : Fin 3) (c₁ c₂ : ℂ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    diagGL k₁ c₁ hc₁ * diagGL k₂ c₂ hc₂ = diagGL k₂ c₂ hc₂ * diagGL k₁ c₁ hc₁ := by
  ext i j
  change (diagMat k₁ c₁ * diagMat k₂ c₂) i j = (diagMat k₂ c₂ * diagMat k₁ c₁) i j
  simp only [diagMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> ring

/-- Promote any `H`-invariant apolar triple to be invariant under `B₃` on a single factor `embed`. -/
lemma promote_slot_borel {r : ℕ}
    (embed : GL3 → GL3Triple)
    (hembed_one : embed 1 = 1)
    (hembed_mul : ∀ g₁ g₂, embed (g₁ * g₂) = embed g₁ * embed g₂)
    (hpoly_unip : ∀ (a b : Fin 3) (hab : a ≠ b),
      (∀ v : Pair → ℂ, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 →
        (fun x => (P x).eval t) = (t ^ 4) • act110 (embed (unipGL a b hab t⁻¹)) v) ∧
      (∀ v : Pair → ℂ, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 →
        (fun x => (P x).eval t) = (t ^ 4) • act101 (embed (unipGL a b hab t⁻¹)) v) ∧
      (∀ v : Pair → ℂ, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 →
        (fun x => (P x).eval t) = (t ^ 4) • act011 (embed (unipGL a b hab t⁻¹)) v))
    (hpoly_diag : ∀ (k : Fin 3),
      (∀ v : Pair → ℂ, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 →
        (fun x => (P x).eval t) = (t ^ 4) • act110 (embed (if ht : t ≠ 0 then diagGL k t ht else 1)) v) ∧
      (∀ v : Pair → ℂ, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 →
        (fun x => (P x).eval t) = (t ^ 4) • act101 (embed (if ht : t ≠ 0 then diagGL k t ht else 1)) v) ∧
      (∀ v : Pair → ℂ, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 →
        (fun x => (P x).eval t) = (t ^ 4) • act011 (embed (if ht : t ≠ 0 then diagGL k t ht else 1)) v))
    (H_comm : Set GL3Triple)
    (hcomm : ∀ (x : GL3) (k : GL3Triple), k ∈ H_comm → embed x * k = k * embed x)
    {E₁₁₀ E₁₀₁ E₀₁₁ : Submodule ℂ (Pair → ℂ)}
    (hap : IsApolarTriple r E₁₁₀ E₁₀₁ E₀₁₁)
    (hH : ∀ k ∈ H_comm, TripleInv k E₁₁₀ E₁₀₁ E₀₁₁) :
    ∃ E₁₁₀' E₁₀₁' E₀₁₁' : Submodule ℂ (Pair → ℂ),
      IsApolarTriple r E₁₁₀' E₁₀₁' E₀₁₁' ∧
      (∀ k ∈ H_comm, TripleInv k E₁₁₀' E₁₀₁' E₀₁₁') ∧
      (∀ g : GL3, IsUpperTri g.1 → TripleInv (embed g) E₁₁₀' E₁₀₁' E₀₁₁') := by
  have hembed_inv : ∀ g : GL3, (embed g)⁻¹ = embed g⁻¹ := fun g => by
    apply inv_eq_of_mul_eq_one_right
    rw [← hembed_mul, mul_inv_cancel, hembed_one]
  have hconj_comm : ∀ (x : GL3) (k : GL3Triple), k ∈ H_comm → (embed x)⁻¹ * k * embed x = k := fun x k hk => by
    rw [mul_assoc, ← hcomm x k hk, ← mul_assoc, inv_mul_cancel, one_mul]
  have step_unip : ∀ (a b : Fin 3) (hab : a ≠ b) (H : Set GL3Triple)
      {F₁₁₀ F₁₀₁ F₀₁₁ : Submodule ℂ (Pair → ℂ)},
      IsApolarTriple r F₁₁₀ F₁₀₁ F₀₁₁ →
      (∀ k ∈ H, TripleInv k F₁₁₀ F₁₀₁ F₀₁₁) →
      (∀ t : ℂ, t ≠ 0 → ∀ k ∈ H, (embed (unipGL a b hab t⁻¹))⁻¹ * k * embed (unipGL a b hab t⁻¹) ∈ H) →
      ∃ F₁₁₀' F₁₀₁' F₀₁₁' : Submodule ℂ (Pair → ℂ),
        IsApolarTriple r F₁₁₀' F₁₀₁' F₀₁₁' ∧
        (∀ k ∈ H, TripleInv k F₁₁₀' F₁₀₁' F₀₁₁') ∧
        (∀ c : ℂ, TripleInv (embed (unipGL a b hab c)) F₁₁₀' F₁₀₁' F₀₁₁') := by
    intro a b hab H F₁₁₀ F₁₀₁ F₀₁₁ hF hFH hnorm
    obtain ⟨hp110, hp101, hp011⟩ := hpoly_unip a b hab
    refine exists_oneParam_limit_apolar hF H hFH (fun t => embed (unipGL a b hab t⁻¹)) 4
      hp110 hp101 hp011 hnorm (fun c : ℂ => embed (unipGL a b hab c)) (fun c t => t / (1 + c * t))
      tendsto_unipOp fun c => ?_
    have hopen : IsOpen {t : ℂ | 1 + c * t ≠ 0} :=
      isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
    have hmem : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), 1 + c * t ≠ 0 := nhdsWithin_le_nhds (hopen.mem_nhds (by simp))
    have hne0 : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
    exact (hne0.and hmem).mono fun t ⟨ht, hden⟩ => by
      rw [← hembed_mul]
      congr 1; ext i j
      change unipMat a b (t / (1 + c * t))⁻¹ i j = (unipMat a b c * unipMat a b t⁻¹) i j
      rw [unipMat_mul a b hab]
      have hinv : (t / (1 + c * t))⁻¹ = c + t⁻¹ := by field_simp [ht, hden]; ring
      rw [hinv]
  have step_diag : ∀ (idx : Fin 3) (H : Set GL3Triple)
      {F₁₁₀ F₁₀₁ F₀₁₁ : Submodule ℂ (Pair → ℂ)},
      IsApolarTriple r F₁₁₀ F₁₀₁ F₀₁₁ →
      (∀ k ∈ H, TripleInv k F₁₁₀ F₁₀₁ F₀₁₁) →
      (∀ t : ℂ, (ht : t ≠ 0) → ∀ k ∈ H, (embed (diagGL idx t ht))⁻¹ * k * embed (diagGL idx t ht) ∈ H) →
      ∃ F₁₁₀' F₁₀₁' F₀₁₁' : Submodule ℂ (Pair → ℂ),
        IsApolarTriple r F₁₁₀' F₁₀₁' F₀₁₁' ∧
        (∀ k ∈ H, TripleInv k F₁₁₀' F₁₀₁' F₀₁₁') ∧
        (∀ (c : ℂ) (hc : c ≠ 0), TripleInv (embed (diagGL idx c hc)) F₁₁₀' F₁₀₁' F₀₁₁') := by
    intro idx H F₁₁₀ F₁₀₁ F₀₁₁ hF hFH hnorm
    obtain ⟨hp110, hp101, hp011⟩ := hpoly_diag idx
    have hne0 : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
    obtain ⟨F₁₁₀', F₁₀₁', F₀₁₁', hF', hFH', hFd⟩ :=
      exists_oneParam_limit_apolar hF H hFH (fun t => embed (if ht : t ≠ 0 then diagGL idx t ht else 1)) 4
        hp110 hp101 hp011 (fun t ht k hk => by rw [dif_pos ht]; exact hnorm t ht k hk)
        (fun c : {x : ℂ // x ≠ 0} => embed (diagGL idx c.1 c.2)) (fun c t => c.1 * t)
        (fun c => tendsto_diagOp c.1 c.2) fun c => hne0.mono fun t ht => by
          have hct : c.1 * t ≠ 0 := mul_ne_zero c.2 ht
          rw [dif_pos hct, dif_pos ht, ← hembed_mul]
          congr 1; ext i j
          change diagMat idx (c.1 * t) i j = (diagMat idx c.1 * diagMat idx t) i j
          rw [diagMat_mul]
    exact ⟨F₁₁₀', F₁₀₁', F₀₁₁', hF', hFH', fun c hc => hFd ⟨c, hc⟩⟩
  -- Step 1: `unipGL 0 2`
  obtain ⟨E1_110, E1_101, E1_011, hap1, hH1, h02⟩ :=
    step_unip 0 2 (by decide) H_comm hap hH fun t _ k hk => by rw [hconj_comm _ k hk]; exact hk
  -- Step 2: `unipGL 0 1`
  let H1 : Set GL3Triple := H_comm ∪ {x | ∃ u, isBorelStep 1 u ∧ x = embed u}
  have hH1' : ∀ k ∈ H1, TripleInv k E1_110 E1_101 E1_011 := by
    rintro k (hk | ⟨u, ⟨c, rfl⟩, rfl⟩)
    · exact hH1 k hk
    · exact h02 c
  obtain ⟨E2_110, E2_101, E2_011, hap2, hH2, h01⟩ :=
    step_unip 0 1 (by decide) H1 hap1 hH1' fun t _ k hk => by
      rcases hk with hk | ⟨u, ⟨c, rfl⟩, rfl⟩
      · left; rw [hconj_comm _ k hk]; exact hk
      · right; refine ⟨_, ⟨c, rfl⟩, ?_⟩
        rw [hembed_inv, ← hembed_mul, ← hembed_mul, unip_conj_02_by_01]
  -- Step 3: `unipGL 1 2`
  let H2 : Set GL3Triple := H_comm ∪ {x | ∃ u, isBorelStep 2 u ∧ x = embed u}
  have hH2' : ∀ k ∈ H2, TripleInv k E2_110 E2_101 E2_011 := by
    rintro k (hk | ⟨u, ⟨c₁, c₂, rfl⟩, rfl⟩)
    · exact hH2 k (Or.inl hk)
    · rw [hembed_mul]
      exact tripleInv_mul (h01 c₁) (hH2 _ (Or.inr ⟨_, ⟨c₂, rfl⟩, rfl⟩))
  obtain ⟨E3_110, E3_101, E3_011, hap3, hH3, h12⟩ :=
    step_unip 1 2 (by decide) H2 hap2 hH2' fun t _ k hk => by
      rcases hk with hk | ⟨u, ⟨c₁, c₂, rfl⟩, rfl⟩
      · left; rw [hconj_comm _ k hk]; exact hk
      · right; refine ⟨_, ⟨c₁, c₂ + c₁ * t⁻¹, rfl⟩, ?_⟩
        rw [hembed_inv, ← hembed_mul, ← hembed_mul, unip_conj_01_02_by_12]
  -- Step 4: `diagGL 0`
  let H3 : Set GL3Triple := H_comm ∪ {x | ∃ u, isBorelStep 3 u ∧ x = embed u}
  have hH3' : ∀ k ∈ H3, TripleInv k E3_110 E3_101 E3_011 := by
    rintro k (hk | ⟨u, ⟨c₃, c₁, c₂, rfl⟩, rfl⟩)
    · exact hH3 k (Or.inl hk)
    · rw [mul_assoc, hembed_mul]
      exact tripleInv_mul (h12 c₃) (hH3 _ (Or.inr ⟨_, ⟨c₁, c₂, rfl⟩, rfl⟩))
  obtain ⟨E4_110, E4_101, E4_011, hap4, hH4, hd0⟩ :=
    step_diag 0 H3 hap3 hH3' fun t ht k hk => by
      rcases hk with hk | ⟨u, hu, rfl⟩
      · left; rw [hconj_comm _ k hk]; exact hk
      · right; refine ⟨_, diag_conj_unip3 0 t ht u hu, ?_⟩
        rw [hembed_inv, ← hembed_mul, ← hembed_mul]
  -- Step 5: `diagGL 1`
  let H4 : Set GL3Triple := H_comm ∪ {x | ∃ u, isBorelStep 4 u ∧ x = embed u}
  have hH4' : ∀ k ∈ H4, TripleInv k E4_110 E4_101 E4_011 := by
    rintro k (hk | ⟨u, ⟨d₀, hd₀, v, hv, rfl⟩, rfl⟩)
    · exact hH4 k (Or.inl hk)
    · rw [hembed_mul]
      exact tripleInv_mul (hd0 d₀ hd₀) (hH4 _ (Or.inr ⟨v, hv, rfl⟩))
  obtain ⟨E5_110, E5_101, E5_011, hap5, hH5, hd1⟩ :=
    step_diag 1 H4 hap4 hH4' fun t ht k hk => by
      rcases hk with hk | ⟨u, ⟨d₀, hd₀, v, hv, rfl⟩, rfl⟩
      · left; rw [hconj_comm _ k hk]; exact hk
      · right
        have hconj_v := diag_conj_unip3 1 t ht v hv
        refine ⟨_, ⟨d₀, hd₀, _, hconj_v, rfl⟩, ?_⟩
        rw [hembed_inv, ← hembed_mul, ← hembed_mul]
        congr 1
        calc (diagGL 1 t ht)⁻¹ * (diagGL 0 d₀ hd₀ * v) * diagGL 1 t ht
            = ((diagGL 1 t ht)⁻¹ * diagGL 0 d₀ hd₀ * diagGL 1 t ht) * ((diagGL 1 t ht)⁻¹ * v * diagGL 1 t ht) := by group
          _ = diagGL 0 d₀ hd₀ * ((diagGL 1 t ht)⁻¹ * v * diagGL 1 t ht) := by
              congr 1; rw [mul_assoc, diag_comm 0 1 d₀ t hd₀ ht, ← mul_assoc, inv_mul_cancel, one_mul]
  -- Step 6: `diagGL 2`
  let H5 : Set GL3Triple := H_comm ∪ {x | ∃ u, isBorelStep 5 u ∧ x = embed u}
  have hH5' : ∀ k ∈ H5, TripleInv k E5_110 E5_101 E5_011 := by
    rintro k (hk | ⟨u, ⟨d₁, hd₁, v, hv, rfl⟩, rfl⟩)
    · exact hH5 k (Or.inl hk)
    · rw [hembed_mul]
      exact tripleInv_mul (hd1 d₁ hd₁) (hH5 _ (Or.inr ⟨v, hv, rfl⟩))
  obtain ⟨E6_110, E6_101, E6_011, hap6, hH6, hd2⟩ :=
    step_diag 2 H5 hap5 hH5' fun t ht k hk => by
      rcases hk with hk | ⟨u, ⟨d₁, hd₁, v, ⟨d₀, hd₀, w, hw, rfl⟩, rfl⟩, rfl⟩
      · left; rw [hconj_comm _ k hk]; exact hk
      · right
        have hconj_w := diag_conj_unip3 2 t ht w hw
        refine ⟨_, ⟨d₁, hd₁, _, ⟨d₀, hd₀, _, hconj_w, rfl⟩, rfl⟩, ?_⟩
        rw [hembed_inv, ← hembed_mul, ← hembed_mul]
        congr 1
        calc (diagGL 2 t ht)⁻¹ * (diagGL 1 d₁ hd₁ * (diagGL 0 d₀ hd₀ * w)) * diagGL 2 t ht
            = ((diagGL 2 t ht)⁻¹ * diagGL 1 d₁ hd₁ * diagGL 2 t ht) *
              (((diagGL 2 t ht)⁻¹ * diagGL 0 d₀ hd₀ * diagGL 2 t ht) * ((diagGL 2 t ht)⁻¹ * w * diagGL 2 t ht)) := by group
          _ = diagGL 1 d₁ hd₁ * (diagGL 0 d₀ hd₀ * ((diagGL 2 t ht)⁻¹ * w * diagGL 2 t ht)) := by
              congr 1
              · rw [mul_assoc, diag_comm 1 2 d₁ t hd₁ ht, ← mul_assoc, inv_mul_cancel, one_mul]
              · congr 1; rw [mul_assoc, diag_comm 0 2 d₀ t hd₀ ht, ← mul_assoc, inv_mul_cancel, one_mul]
  refine ⟨E6_110, E6_101, E6_011, hap6, fun k hk => hH6 k (Or.inl hk), fun g hg => ?_⟩
  rcases upperTri_eq_prod_elem g hg with ⟨d₀, d₁, d₂, hd₀, hd₁, hd₂, c₁₂, c₀₁, c₀₂, rfl⟩
  have h1 : diagGL 0 d₀ hd₀ * diagGL 1 d₁ hd₁ * diagGL 2 d₂ hd₂ *
      unipGL 1 2 (by decide) c₁₂ * unipGL 0 1 (by decide) c₀₁ * unipGL 0 2 (by decide) c₀₂ =
      diagGL 2 d₂ hd₂ * (diagGL 1 d₁ hd₁ * (diagGL 0 d₀ hd₀ *
        (unipGL 1 2 (by decide) c₁₂ * unipGL 0 1 (by decide) c₀₁ * unipGL 0 2 (by decide) c₀₂))) := by
    calc diagGL 0 d₀ hd₀ * diagGL 1 d₁ hd₁ * diagGL 2 d₂ hd₂ *
          unipGL 1 2 (by decide) c₁₂ * unipGL 0 1 (by decide) c₀₁ * unipGL 0 2 (by decide) c₀₂
        = (diagGL 0 d₀ hd₀ * diagGL 1 d₁ hd₁ * diagGL 2 d₂ hd₂) *
          (unipGL 1 2 (by decide) c₁₂ * unipGL 0 1 (by decide) c₀₁ * unipGL 0 2 (by decide) c₀₂) := by group
      _ = (diagGL 2 d₂ hd₂ * (diagGL 1 d₁ hd₁ * diagGL 0 d₀ hd₀)) *
          (unipGL 1 2 (by decide) c₁₂ * unipGL 0 1 (by decide) c₀₁ * unipGL 0 2 (by decide) c₀₂) := by
          congr 1
          rw [diag_comm 0 1 d₀ d₁ hd₀ hd₁, mul_assoc, diag_comm 0 2 d₀ d₂ hd₀ hd₂,
            ← mul_assoc, diag_comm 1 2 d₁ d₂ hd₁ hd₂, mul_assoc]
      _ = _ := by group
  rw [h1, hembed_mul]
  refine tripleInv_mul (hd2 d₂ hd₂) (hH6 _ (Or.inr ⟨_, ⟨d₁, hd₁, _, ⟨d₀, hd₀, _, ⟨c₁₂, c₀₁, c₀₂, rfl⟩, rfl⟩, rfl⟩, rfl⟩))

/-- **MAIN THEOREM OF BORDER APOLARITY (`br3_apolarity.lean`):**
If `HasBorderRankLE 16`, then there exists a `B₃ × B₃ × B₃`-invariant border-apolarity triple
`(E₁₁₀, E₁₀₁, E₀₁₁)` of `16`-dimensional subspaces of `ℂ⁹ ⊗ ℂ⁹`! -/
theorem exists_borel_apolar_triple_of_borderRankLE
    (hbr : OMA.S_aist_border_rank_3x3_matrix_multiplication.HasBorderRankLE 16) :
    ∃ E₁₁₀ E₁₀₁ E₀₁₁ : Submodule ℂ (Pair → ℂ),
      IsApolarTriple 16 E₁₁₀ E₁₀₁ E₀₁₁ ∧
      ∀ gU gV gW : GL3, IsUpperTri gU.1 → IsUpperTri gV.1 → IsUpperTri gW.1 →
        TripleInv (gU, gV, gW) E₁₁₀ E₁₀₁ E₀₁₁ := by
  obtain ⟨E0_110, E0_101, E0_011, hap0⟩ := exists_apolar_triple_of_borderRankLE hbr
  have hu1 : ∀ (a b : Fin 3) (t : ℂ), t ≠ 0 →
      unipMat a b t⁻¹ = Matrix.of fun i j => (unipPoly a b 1 i j).eval t / t := fun a b t ht => by
    simpa using unipMat_inv_eq_poly a b 1 t ht
  have hum1 : ∀ (a b : Fin 3) (t : ℂ), t ≠ 0 →
      unipMat a b (-t⁻¹) = Matrix.of fun i j => (unipPoly a b (-1) i j).eval t / t := fun a b t ht => by
    simpa using unipMat_inv_eq_poly a b (-1) t ht
  have hU_unip : ∀ (a b : Fin 3) (hab : a ≠ b),
      (∀ v, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 → (fun x => (P x).eval t) = (t ^ 4) • act110 (inU (unipGL a b hab t⁻¹)) v) ∧
      (∀ v, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 → (fun x => (P x).eval t) = (t ^ 4) • act101 (inU (unipGL a b hab t⁻¹)) v) ∧
      (∀ v, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 → (fun x => (P x).eval t) = (t ^ 4) • act011 (inU (unipGL a b hab t⁻¹)) v) := by
    intro a b hab; refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
    · obtain ⟨P, hP⟩ := poly_actPair_div1 (unipPoly a b 1) onePoly onePoly onePoly v
      refine ⟨P, fun t ht => ?_⟩
      rw [hP t ht]; unfold act110 inU; dsimp only [unipGL]
      rw [← hu1 a b t ht, ← one_eq_onePoly t ht]; rfl
    · obtain ⟨P, hP⟩ := poly_actPair_div1 (unipPoly a b 1) onePoly onePoly (unipPoly a b (-1)) v
      refine ⟨P, fun t ht => ?_⟩
      rw [hP t ht]; unfold act101 inU; dsimp only [unipGL]
      rw [← hu1 a b t ht, ← hum1 a b t ht, ← one_eq_onePoly t ht]; rfl
    · obtain ⟨P, hP⟩ := poly_actPair_div1 onePoly onePoly onePoly (unipPoly a b (-1)) v
      refine ⟨P, fun t ht => ?_⟩
      rw [hP t ht]; unfold act011 inU; dsimp only [unipGL]
      rw [← hum1 a b t ht, ← one_eq_onePoly t ht]; rfl
  have hU_diag : ∀ (k : Fin 3),
      (∀ v, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 → (fun x => (P x).eval t) = (t ^ 4) • act110 (inU (if ht : t ≠ 0 then diagGL k t ht else 1)) v) ∧
      (∀ v, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 → (fun x => (P x).eval t) = (t ^ 4) • act101 (inU (if ht : t ≠ 0 then diagGL k t ht else 1)) v) ∧
      (∀ v, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 → (fun x => (P x).eval t) = (t ^ 4) • act011 (inU (if ht : t ≠ 0 then diagGL k t ht else 1)) v) := by
    intro k; refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
    · obtain ⟨P, hP⟩ := poly_actPair_div1 (diagPolyPos k) onePoly onePoly onePoly v
      refine ⟨P, fun t ht => ?_⟩
      rw [dif_pos ht, hP t ht]; unfold act110 inU; dsimp only [diagGL]
      rw [← diagMat_eq_polyPos k t ht, ← one_eq_onePoly t ht]; rfl
    · obtain ⟨P, hP⟩ := poly_actPair_div1 (diagPolyPos k) onePoly onePoly (diagPolyNeg k) v
      refine ⟨P, fun t ht => ?_⟩
      rw [dif_pos ht, hP t ht]; unfold act101 inU; dsimp only [diagGL]
      rw [← diagMat_eq_polyPos k t ht, ← diagMat_inv_eq_polyNeg k t ht, ← one_eq_onePoly t ht]; rfl
    · obtain ⟨P, hP⟩ := poly_actPair_div1 onePoly onePoly onePoly (diagPolyNeg k) v
      refine ⟨P, fun t ht => ?_⟩
      rw [dif_pos ht, hP t ht]; unfold act011 inU; dsimp only [diagGL]
      rw [← diagMat_inv_eq_polyNeg k t ht, ← one_eq_onePoly t ht]; rfl
  have hV_unip : ∀ (a b : Fin 3) (hab : a ≠ b),
      (∀ v, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 → (fun x => (P x).eval t) = (t ^ 4) • act110 (inV (unipGL a b hab t⁻¹)) v) ∧
      (∀ v, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 → (fun x => (P x).eval t) = (t ^ 4) • act101 (inV (unipGL a b hab t⁻¹)) v) ∧
      (∀ v, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 → (fun x => (P x).eval t) = (t ^ 4) • act011 (inV (unipGL a b hab t⁻¹)) v) := by
    intro a b hab; refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
    · obtain ⟨P, hP⟩ := poly_actPair_div1 onePoly (unipPoly a b (-1)) (unipPoly a b 1) onePoly v
      refine ⟨P, fun t ht => ?_⟩
      rw [hP t ht]; unfold act110 inV; dsimp only [unipGL]
      rw [← hu1 a b t ht, ← hum1 a b t ht, ← one_eq_onePoly t ht]; rfl
    · obtain ⟨P, hP⟩ := poly_actPair_div1 onePoly (unipPoly a b (-1)) onePoly onePoly v
      refine ⟨P, fun t ht => ?_⟩
      rw [hP t ht]; unfold act101 inV; dsimp only [unipGL]
      rw [← hum1 a b t ht, ← one_eq_onePoly t ht]; rfl
    · obtain ⟨P, hP⟩ := poly_actPair_div1 (unipPoly a b 1) onePoly onePoly onePoly v
      refine ⟨P, fun t ht => ?_⟩
      rw [hP t ht]; unfold act011 inV; dsimp only [unipGL]
      rw [← hu1 a b t ht, ← one_eq_onePoly t ht]; rfl
  have hV_diag : ∀ (k : Fin 3),
      (∀ v, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 → (fun x => (P x).eval t) = (t ^ 4) • act110 (inV (if ht : t ≠ 0 then diagGL k t ht else 1)) v) ∧
      (∀ v, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 → (fun x => (P x).eval t) = (t ^ 4) • act101 (inV (if ht : t ≠ 0 then diagGL k t ht else 1)) v) ∧
      (∀ v, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 → (fun x => (P x).eval t) = (t ^ 4) • act011 (inV (if ht : t ≠ 0 then diagGL k t ht else 1)) v) := by
    intro k; refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
    · obtain ⟨P, hP⟩ := poly_actPair_div1 onePoly (diagPolyNeg k) (diagPolyPos k) onePoly v
      refine ⟨P, fun t ht => ?_⟩
      rw [dif_pos ht, hP t ht]; unfold act110 inV; dsimp only [diagGL]
      rw [← diagMat_eq_polyPos k t ht, ← diagMat_inv_eq_polyNeg k t ht, ← one_eq_onePoly t ht]; rfl
    · obtain ⟨P, hP⟩ := poly_actPair_div1 onePoly (diagPolyNeg k) onePoly onePoly v
      refine ⟨P, fun t ht => ?_⟩
      rw [dif_pos ht, hP t ht]; unfold act101 inV; dsimp only [diagGL]
      rw [← diagMat_inv_eq_polyNeg k t ht, ← one_eq_onePoly t ht]; rfl
    · obtain ⟨P, hP⟩ := poly_actPair_div1 (diagPolyPos k) onePoly onePoly onePoly v
      refine ⟨P, fun t ht => ?_⟩
      rw [dif_pos ht, hP t ht]; unfold act011 inV; dsimp only [diagGL]
      rw [← diagMat_eq_polyPos k t ht, ← one_eq_onePoly t ht]; rfl
  have hW_unip : ∀ (a b : Fin 3) (hab : a ≠ b),
      (∀ v, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 → (fun x => (P x).eval t) = (t ^ 4) • act110 (inW (unipGL a b hab t⁻¹)) v) ∧
      (∀ v, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 → (fun x => (P x).eval t) = (t ^ 4) • act101 (inW (unipGL a b hab t⁻¹)) v) ∧
      (∀ v, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 → (fun x => (P x).eval t) = (t ^ 4) • act011 (inW (unipGL a b hab t⁻¹)) v) := by
    intro a b hab; refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
    · obtain ⟨P, hP⟩ := poly_actPair_div1 onePoly onePoly onePoly (unipPoly a b (-1)) v
      refine ⟨P, fun t ht => ?_⟩
      rw [hP t ht]; unfold act110 inW; dsimp only [unipGL]
      rw [← hum1 a b t ht, ← one_eq_onePoly t ht]; rfl
    · obtain ⟨P, hP⟩ := poly_actPair_div1 onePoly onePoly (unipPoly a b 1) onePoly v
      refine ⟨P, fun t ht => ?_⟩
      rw [hP t ht]; unfold act101 inW; dsimp only [unipGL]
      rw [← hu1 a b t ht, ← one_eq_onePoly t ht]; rfl
    · obtain ⟨P, hP⟩ := poly_actPair_div1 onePoly (unipPoly a b (-1)) (unipPoly a b 1) onePoly v
      refine ⟨P, fun t ht => ?_⟩
      rw [hP t ht]; unfold act011 inW; dsimp only [unipGL]
      rw [← hu1 a b t ht, ← hum1 a b t ht, ← one_eq_onePoly t ht]; rfl
  have hW_diag : ∀ (k : Fin 3),
      (∀ v, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 → (fun x => (P x).eval t) = (t ^ 4) • act110 (inW (if ht : t ≠ 0 then diagGL k t ht else 1)) v) ∧
      (∀ v, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 → (fun x => (P x).eval t) = (t ^ 4) • act101 (inW (if ht : t ≠ 0 then diagGL k t ht else 1)) v) ∧
      (∀ v, ∃ P : Pair → Polynomial ℂ, ∀ t : ℂ, t ≠ 0 → (fun x => (P x).eval t) = (t ^ 4) • act011 (inW (if ht : t ≠ 0 then diagGL k t ht else 1)) v) := by
    intro k; refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
    · obtain ⟨P, hP⟩ := poly_actPair_div1 onePoly onePoly onePoly (diagPolyNeg k) v
      refine ⟨P, fun t ht => ?_⟩
      rw [dif_pos ht, hP t ht]; unfold act110 inW; dsimp only [diagGL]
      rw [← diagMat_inv_eq_polyNeg k t ht, ← one_eq_onePoly t ht]; rfl
    · obtain ⟨P, hP⟩ := poly_actPair_div1 onePoly onePoly (diagPolyPos k) onePoly v
      refine ⟨P, fun t ht => ?_⟩
      rw [dif_pos ht, hP t ht]; unfold act101 inW; dsimp only [diagGL]
      rw [← diagMat_eq_polyPos k t ht, ← one_eq_onePoly t ht]; rfl
    · obtain ⟨P, hP⟩ := poly_actPair_div1 onePoly (diagPolyNeg k) (diagPolyPos k) onePoly v
      refine ⟨P, fun t ht => ?_⟩
      rw [dif_pos ht, hP t ht]; unfold act011 inW; dsimp only [diagGL]
      rw [← diagMat_eq_polyPos k t ht, ← diagMat_inv_eq_polyNeg k t ht, ← one_eq_onePoly t ht]; rfl
  -- Stage 1: Promote `U` to `B₃(U)`
  obtain ⟨E1_110, E1_101, E1_011, hap1, _, hBU⟩ :=
    promote_slot_borel inU rfl (fun _ _ => by simp [inU]) hU_unip hU_diag ∅ (fun _ _ hk => False.elim hk)
      hap0 (fun _ hk => False.elim hk)
  -- Stage 2: Promote `V` to `B₃(V)` preserving `B₃(U)`
  let HU : Set GL3Triple := {x | ∃ gU : GL3, IsUpperTri gU.1 ∧ x = inU gU}
  obtain ⟨E2_110, E2_101, E2_011, hap2, hHU2, hBV⟩ :=
    promote_slot_borel inV rfl (fun _ _ => by simp [inV]) hV_unip hV_diag HU
      (by rintro x _ ⟨gU, _, rfl⟩; simp [inU, inV])
      hap1 (by rintro _ ⟨gU, hgU, rfl⟩; exact hBU gU hgU)
  -- Stage 3: Promote `W` to `B₃(W)` preserving `B₃(U) × B₃(V)`
  let HUV : Set GL3Triple := {x | ∃ gU gV : GL3, IsUpperTri gU.1 ∧ IsUpperTri gV.1 ∧ x = (gU, gV, 1)}
  have hHUV2 : ∀ k ∈ HUV, TripleInv k E2_110 E2_101 E2_011 := by
    rintro _ ⟨gU, gV, hgU, hgV, rfl⟩
    have heq : (gU, gV, (1 : GL3)) = inU gU * inV gV := by simp [inU, inV]
    rw [heq]
    exact tripleInv_mul (hHU2 _ ⟨gU, hgU, rfl⟩) (hBV gV hgV)
  obtain ⟨E3_110, E3_101, E3_011, hap3, hHUV3, hBW⟩ :=
    promote_slot_borel inW rfl (fun _ _ => by simp [inW]) hW_unip hW_diag HUV
      (by rintro x _ ⟨gU, gV, _, _, rfl⟩; simp [inW])
      hap2 hHUV2
  refine ⟨E3_110, E3_101, E3_011, hap3, fun gU gV gW hgU hgV hgW => ?_⟩
  have heq : (gU, gV, gW) = (gU, gV, (1 : GL3)) * inW gW := by simp [inW]
  rw [heq]
  exact tripleInv_mul (hHUV3 _ ⟨gU, gV, hgU, hgV, rfl⟩) (hBW gW hgW)

end

end OMA.BR3Apolarity
end

section
/-!
# Soundness of Exact `ZMod 1009` Gaussian Elimination for Complex Matrix Rank

Proves:
1. For any prime `p` and integer matrix `M : Matrix (Fin m) (Fin n) ℤ`,
   `Matrix.rank (M.map (Int.cast : ℤ → ZMod p)) ≤ Matrix.rank (M.map (Int.cast : ℤ → ℂ))`.
2. Pure-kernel `ZMod 1009` Gaussian elimination `gaussRank1009` and its soundness theorem:
   `gaussRank1009 rows ≤ Matrix.rank (M.map (Int.cast : ℤ → ℂ))`.
-/

open Matrix

namespace OMA.BR3RankModP

/-- If an `r × r` integer matrix has nonzero determinant mod `p`, then its cast to `ℂ` has nonzero determinant. -/
lemma det_complex_ne_zero_of_det_zmod_ne_zero {r p : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (h : (A.map (Int.cast : ℤ → ZMod p)).det ≠ 0) :
    (A.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
  have hZ : A.det ≠ 0 := by
    intro h0
    apply h
    have hhom : A.map (Int.cast : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix A := rfl
    rw [hhom, ← RingHom.map_det, h0, map_zero]
  have hhomC : A.map (Int.cast : ℤ → ℂ) = (Int.castRingHom ℂ).mapMatrix A := rfl
  rw [hhomC, ← RingHom.map_det]
  exact Int.cast_ne_zero.mpr hZ

/-- If an `r × r` submatrix of an integer matrix `M` has nonzero det mod `p`, then `r ≤ rank_ℂ M`. -/
lemma rank_complex_ge_of_submatrix_det_zmod_ne_zero {m n r p : ℕ}
    (M : Matrix (Fin m) (Fin n) ℤ)
    (rowIdx : Fin r → Fin m) (colIdx : Fin r → Fin n)
    (hdet : ((M.submatrix rowIdx colIdx).map (Int.cast : ℤ → ZMod p)).det ≠ 0) :
    r ≤ (M.map (Int.cast : ℤ → ℂ)).rank := by
  have hdetC : ((M.submatrix rowIdx colIdx).map (Int.cast : ℤ → ℂ)).det ≠ 0 :=
    det_complex_ne_zero_of_det_zmod_ne_zero (M.submatrix rowIdx colIdx) hdet
  have hsub : (M.submatrix rowIdx colIdx).map (Int.cast : ℤ → ℂ) =
      (M.map (Int.cast : ℤ → ℂ)).submatrix rowIdx colIdx := rfl
  rw [hsub] at hdetC
  have hunit : IsUnit ((M.map (Int.cast : ℤ → ℂ)).submatrix rowIdx colIdx).det :=
    isUnit_iff_ne_zero.mpr hdetC
  have hrk_sub : ((M.map (Int.cast : ℤ → ℂ)).submatrix rowIdx colIdx).rank = r := by
    let S := (M.map (Int.cast : ℤ → ℂ)).submatrix rowIdx colIdx
    let _ : Invertible S := Matrix.invertibleOfIsUnitDet S hunit
    have hsurj : Function.Surjective S.mulVecLin := fun y =>
      ⟨⅟S *ᵥ y, by simp [Matrix.mulVec_mulVec]⟩
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  have hle : ((M.map (Int.cast : ℤ → ℂ)).submatrix rowIdx colIdx).rank ≤
      (M.map (Int.cast : ℤ → ℂ)).rank := by
    let MC := M.map (Int.cast : ℤ → ℂ)
    have hfactor : MC.submatrix rowIdx colIdx =
        (Matrix.of fun i j => if j = rowIdx i then (1 : ℂ) else 0) * MC *
        (Matrix.of fun i j => if i = colIdx j then (1 : ℂ) else 0) := by
      ext i j
      simp [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [hfactor]
    exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  omega

/-- Any matrix `A` over a field `K` has `A.rank` linearly independent columns. -/
private lemma exists_linearIndependent_cols {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    ∃ colIdx : Fin A.rank → Fin n, LinearIndependent K (fun j : Fin A.rank => A.col (colIdx j)) := by
  classical
  obtain ⟨s, hs_sub, hs_span, hs_indep⟩ := exists_linearIndependent K (Set.range A.col)
  have hfin_s : s.Finite := (Set.finite_range A.col).subset hs_sub
  let t : Finset (Fin m → K) := hfin_s.toFinset
  have ht_coe : (t : Set (Fin m → K)) = s := hfin_s.coe_toFinset
  have hspan_t : Submodule.span K (t : Set (Fin m → K)) = LinearMap.range A.mulVecLin := by
    rw [ht_coe, hs_span, Matrix.range_mulVecLin]
  have hind_t : LinearIndependent K (fun x : t => (x : Fin m → K)) := by
    have heq : (fun x : t => (x : Fin m → K)) = (fun x : s => (x : Fin m → K)) ∘
        (Equiv.setCongr ht_coe) := rfl
    rw [heq]
    exact hs_indep.comp _ (Equiv.setCongr ht_coe).injective
  have hcard : t.card = A.rank := by
    have h1 := finrank_span_eq_card hind_t
    rw [Fintype.card_coe] at h1
    rw [← h1, Subtype.range_coe_subtype, Finset.setOfPred_mem, hspan_t]
    rfl
  let e : Fin A.rank ≃ t := (t.equivFinOfCardEq hcard).symm
  have hmem : ∀ i : Fin A.rank, (e i : Fin m → K) ∈ Set.range A.col := fun i =>
    hs_sub (ht_coe ▸ (e i).2)
  choose colIdx hcol using hmem
  refine ⟨colIdx, ?_⟩
  have hfun : (fun j : Fin A.rank => A.col (colIdx j)) = (fun x : t => (x : Fin m → K)) ∘ e := by
    ext j i; exact congr_fun (hcol j) i
  rw [hfun]
  exact hind_t.comp e e.injective

/-- **Core Theorem (`ZMod p` rank ≤ `ℂ` rank):**
For any prime `p` and integer matrix `M : Matrix (Fin m) (Fin n) ℤ`,
`Matrix.rank (M.map (Int.cast : ℤ → ZMod p)) ≤ Matrix.rank (M.map (Int.cast : ℤ → ℂ))`. -/
theorem rank_zmod_le_rank_complex {m n p : ℕ} [Fact p.Prime]
    (M : Matrix (Fin m) (Fin n) ℤ) :
    (M.map (Int.cast : ℤ → ZMod p)).rank ≤ (M.map (Int.cast : ℤ → ℂ)).rank := by
  let Mp := M.map (Int.cast : ℤ → ZMod p)
  obtain ⟨colIdx, hcol_indep⟩ := exists_linearIndependent_cols Mp
  let B : Matrix (Fin m) (Fin Mp.rank) (ZMod p) := Mp.submatrix id colIdx
  have hB_rank : B.rank = Mp.rank := by
    rw [Matrix.rank, Matrix.range_mulVecLin]
    have hfun : B.col = fun j : Fin Mp.rank => Mp.col (colIdx j) := rfl
    rw [hfun, finrank_span_eq_card hcol_indep, Fintype.card_fin]
  have hBT_rank : Bᵀ.rank = Mp.rank := by rw [Matrix.rank_transpose, hB_rank]
  obtain ⟨rowIdx0, hrow_indep0⟩ := exists_linearIndependent_cols Bᵀ
  let rowIdx : Fin Mp.rank → Fin m := fun i => rowIdx0 (Fin.cast hBT_rank.symm i)
  have hrow_indep : LinearIndependent (ZMod p) (fun i : Fin Mp.rank => Bᵀ.col (rowIdx i)) :=
    hrow_indep0.comp (finCongr hBT_rank.symm) (finCongr hBT_rank.symm).injective
  have hdet : ((M.submatrix rowIdx colIdx).map (Int.cast : ℤ → ZMod p)).det ≠ 0 := by
    have hS : (M.submatrix rowIdx colIdx).map (Int.cast : ℤ → ZMod p) = B.submatrix rowIdx id := rfl
    rw [hS, ← Matrix.det_transpose]
    let S := (B.submatrix rowIdx id)ᵀ
    have hind : LinearIndependent (ZMod p) S.col := hrow_indep
    have hinj : Function.Injective S.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
      have hx' : ∑ i, x i • S.col i = 0 := by
        ext j
        have h := congr_fun hx j
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.col_apply] at h ⊢
        simpa [mul_comm] using h
      exact funext ((Fintype.linearIndependent_iff.mp hind) x hx')
    have hbij : Function.Bijective S.mulVecLin :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective _ hbij
    let Sinv : Matrix (Fin Mp.rank) (Fin Mp.rank) (ZMod p) := LinearMap.toMatrix' e.symm.toLinearMap
    have hmul : S * Sinv = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      ext v i
      have h1 : Matrix.toLin' S = S.mulVecLin := rfl
      have h2 : Matrix.toLin' Sinv = e.symm.toLinearMap := Matrix.toLin'_toMatrix' _
      simp [h1, h2, e]
    have hdet_mul := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet_mul
    exact left_ne_zero_of_mul_eq_one hdet_mul
  exact rank_complex_ge_of_submatrix_det_zmod_ne_zero M rowIdx colIdx hdet

/-- Find and remove the first element satisfying `p` from a list. -/
def extractFirst {α : Type*} (p : α → Bool) : List α → Option (α × List α)
  | [] => none
  | x :: xs =>
    if p x then some (x, xs)
    else match extractFirst p xs with
      | none => none
      | some (y, rest) => some (y, x :: rest)

lemma extractFirst_mem {α : Type*} {p : α → Bool} {l rest : List α} {x : α}
    (h : extractFirst p l = some (x, rest)) :
    x ∈ l ∧ p x = true ∧ ∀ y ∈ rest, y ∈ l := by
  induction l generalizing rest with
  | nil => simp [extractFirst] at h
  | cons a as ih =>
    simp only [extractFirst] at h
    split at h
    · rename_i hpa
      injection h with h1
      have hx : a = x := congr_arg Prod.fst h1
      have hr : as = rest := congr_arg Prod.snd h1
      subst hx hr
      exact ⟨List.mem_cons_self, hpa, fun y hy => List.mem_cons_of_mem _ hy⟩
    · split at h
      · contradiction
      · rename_i y r heq
        injection h with h1
        have hx : y = x := congr_arg Prod.fst h1
        have hr : a :: r = rest := congr_arg Prod.snd h1
        subst hx hr
        rcases ih heq with ⟨hy, hpy, hrest⟩
        refine ⟨List.mem_cons_of_mem _ hy, hpy, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hrest z hz')

/-- Computable Gaussian elimination rank lower bound over any field `K` (e.g. `ZMod 1009`)
using a list of column indices `cols`. -/
def gaussRankCols {K : Type*} [Field K] [DecidableEq K] {n : ℕ} :
    List (Fin n) → List (Fin n → K) → ℕ
  | [], _ => 0
  | c :: cs, rows =>
    match extractFirst (fun r => decide (r c ≠ 0)) rows with
    | none => gaussRankCols cs rows
    | some (piv, rest) =>
      let invP := (piv c)⁻¹
      let rest' := rest.map fun r => fun j => r j - (r c * invP) * piv j
      1 + gaussRankCols cs rest'

/-- **15-line Soundness Theorem for Computable Gaussian Elimination:**
`gaussRankCols cols rows ≤ finrank K (Submodule.span K {r | r ∈ rows})`. -/
theorem gaussRankCols_le_finrank_span {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (cols : List (Fin n)) (rows : List (Fin n → K)) :
    gaussRankCols cols rows ≤ Module.finrank K (Submodule.span K {r | r ∈ rows}) := by
  induction cols generalizing rows with
  | nil => simp [gaussRankCols]
  | cons c cs ih =>
    simp only [gaussRankCols]
    cases h : extractFirst (fun r => decide (r c ≠ 0)) rows with
    | none => exact ih rows
    | some pr =>
      rcases pr with ⟨piv, rest⟩
      dsimp only
      rcases extractFirst_mem h with ⟨hpiv_mem, hpiv_ne_b, hrest_sub⟩
      have hpiv_ne : piv c ≠ 0 := of_decide_eq_true hpiv_ne_b
      let invP := (piv c)⁻¹
      let rest' := rest.map fun r => fun j => r j - (r c * invP) * piv j
      have hsub : Submodule.span K {r | r ∈ rest'} ≤ Submodule.span K {r | r ∈ rows} := by
        rw [Submodule.span_le]
        intro w hw
        simp only [Set.mem_ofPred_eq, rest', List.mem_map] at hw
        rcases hw with ⟨r, hr, rfl⟩
        have hr_mem : r ∈ Submodule.span K {x | x ∈ rows} :=
          Submodule.subset_span (hrest_sub r hr)
        have hp_mem : piv ∈ Submodule.span K {x | x ∈ rows} :=
          Submodule.subset_span hpiv_mem
        have hvec : (fun j => r j - (r c * invP) * piv j) = r - (r c * invP) • piv := by
          ext j; simp
        rw [hvec]
        exact Submodule.sub_mem _ hr_mem (Submodule.smul_mem _ _ hp_mem)
      have hzero_c : ∀ x ∈ Submodule.span K {r | r ∈ rest'}, x c = 0 := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · intro w hw
          simp only [Set.mem_ofPred_eq, rest', List.mem_map] at hw
          rcases hw with ⟨r, _, rfl⟩
          simp [invP, mul_assoc, inv_mul_cancel₀ hpiv_ne]
        · simp
        · intro x y _ _ hx hy; simp [hx, hy]
        · intro a x _ hx; simp [hx]
      have hlt : Submodule.span K {r | r ∈ rest'} < Submodule.span K {r | r ∈ rows} := by
        refine lt_of_le_of_ne hsub ?_
        intro heq
        have hp_in : piv ∈ Submodule.span K {r | r ∈ rest'} :=
          heq ▸ Submodule.subset_span hpiv_mem
        exact hpiv_ne (hzero_c piv hp_in)
      have hfin_lt : Module.finrank K (Submodule.span K {r | r ∈ rest'}) <
          Module.finrank K (Submodule.span K {r | r ∈ rows}) :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have hih := ih rest'
      change 1 + gaussRankCols cs rest' ≤ _
      omega

/-- Direct bridge: `gaussRankCols` on the rows of an integer matrix `M` mod `p` (prime)
is a lower bound on `Matrix.rank (M.map (Int.cast : ℤ → ℂ))`! -/
theorem gaussRankCols_le_rank_complex {m n p : ℕ} [Fact p.Prime]
    (M : Matrix (Fin m) (Fin n) ℤ) (cols : List (Fin n)) :
    gaussRankCols cols ((List.finRange m).map fun i => fun j => (M i j : ZMod p)) ≤
      (M.map (Int.cast : ℤ → ℂ)).rank := by
  have h1 := gaussRankCols_le_finrank_span (K := ZMod p) cols
    ((List.finRange m).map fun i => fun j => (M i j : ZMod p))
  have h2 := rank_zmod_le_rank_complex (p := p) M
  have hset : {r | r ∈ (List.finRange m).map fun i => fun j => (M i j : ZMod p)} =
      Set.range (M.map (Int.cast : ℤ → ZMod p))ᵀ.col := by
    ext r
    simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_finRange, true_and, Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
  rw [hset, ← Matrix.range_mulVecLin] at h1
  have htr : (M.map (Int.cast : ℤ → ZMod p))ᵀ.rank = (M.map (Int.cast : ℤ → ZMod p)).rank :=
    Matrix.rank_transpose _
  rw [← htr] at h2
  exact le_trans h1 h2

/-- `1009` is prime (used for fast pure-kernel `ZMod 1009` rank lower bounds). -/
lemma prime_1009 : Nat.Prime 1009 := by norm_num

instance : Fact (Nat.Prime 1009) := ⟨prime_1009⟩

/-- Multiplicative inverse mod `1009` via Fermat's little theorem (`a^1007 % 1009`, unrolled, zero recursion!).
    `1007 = 512 + 256 + 128 + 64 + 32 + 8 + 4 + 2 + 1`. -/
def inv1009 (a : Nat) : Nat :=
  let a1 := a % 1009
  let a2 := (a1 * a1) % 1009
  let a4 := (a2 * a2) % 1009
  let a8 := (a4 * a4) % 1009
  let a16 := (a8 * a8) % 1009
  let a32 := (a16 * a16) % 1009
  let a64 := (a32 * a32) % 1009
  let a128 := (a64 * a64) % 1009
  let a256 := (a128 * a128) % 1009
  let a512 := (a256 * a256) % 1009
  ((((((((a512 * a256) % 1009 * a128) % 1009 * a64) % 1009 * a32) % 1009 * a8) % 1009 * a4) % 1009 * a2) % 1009 * a1) % 1009

/-- Fast `Nat`-array row-echelon rank over `ZMod 1009` for a list of `List Nat` rows of width `w`. -/
def gaussRankNat1009Aux : Nat → List (List Nat) → Nat
  | 0, _ => 0
  | w + 1, rows =>
    match extractFirst (fun r => decide (r.headD 0 % 1009 ≠ 0)) rows with
    | none => gaussRankNat1009Aux w (rows.map List.tail)
    | some (piv, rest) =>
      let p0 := piv.headD 0 % 1009
      let invP := inv1009 p0
      let pTail := piv.tail
      let rest' := rest.map fun r =>
        let r0 := r.headD 0 % 1009
        if r0 = 0 then r.tail
        else
          let mul := (r0 * invP) % 1009
          List.zipWith (fun a b => (a + 1009 - (mul * b) % 1009) % 1009) r.tail pTail
      1 + gaussRankNat1009Aux w rest'

lemma inv1009_cast_mul (a : Nat) (ha : a % 1009 ≠ 0) :
    ((inv1009 a : Nat) : ZMod 1009) * ((a : Nat) : ZMod 1009) = 1 := by
  have ha_ne : ((a : Nat) : ZMod 1009) ≠ 0 := by
    intro h0; apply ha
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a 1009).mp h0)
  have hcast : ((inv1009 a : Nat) : ZMod 1009) = ((a : Nat) : ZMod 1009) ^ 1007 := by
    unfold inv1009
    simp only [ZMod.natCast_mod, Nat.cast_mul]
    ring
  rw [hcast, ← pow_succ]
  exact ZMod.pow_card_sub_one_eq_one ha_ne

/-- Interpret a `List Nat` of length `≥ w` as a vector `Fin w → ZMod 1009`. -/
def listToVec (w : Nat) (r : List Nat) : Fin w → ZMod 1009 :=
  fun j => ((r.getD j.1 0 : Nat) : ZMod 1009)

/-- **Soundness of Fast `gaussRankNat1009Aux`:**
For any list of rows of length `≥ w`, `gaussRankNat1009Aux w rows ≤ finrank (ZMod 1009) (span {listToVec w r | r ∈ rows})`. -/
theorem gaussRankNat1009Aux_le_finrank_span (w : Nat) (rows : List (List Nat))
    (hlen : ∀ r ∈ rows, w ≤ r.length) :
    gaussRankNat1009Aux w rows ≤
      Module.finrank (ZMod 1009) (Submodule.span (ZMod 1009) {v | ∃ r ∈ rows, v = listToVec w r}) := by
  induction w generalizing rows with
  | zero => simp [gaussRankNat1009Aux]
  | succ w ih =>
    simp only [gaussRankNat1009Aux]
    let tailProj : (Fin (w + 1) → ZMod 1009) →ₗ[ZMod 1009] (Fin w → ZMod 1009) :=
      { toFun := fun v j => v j.succ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have htail_vec : ∀ r : List Nat, tailProj (listToVec (w + 1) r) = listToVec w r.tail := by
      intro r; ext j; cases r <;> simp [tailProj, listToVec]
    cases h : extractFirst (fun r => decide (r.headD 0 % 1009 ≠ 0)) rows with
    | none =>
      have hlen' : ∀ rt ∈ rows.map List.tail, w ≤ rt.length := by
        intro rt hrt
        rw [List.mem_map] at hrt
        rcases hrt with ⟨r, hr, rfl⟩
        have := hlen r hr; simp; omega
      have hih := ih (rows.map List.tail) hlen'
      refine le_trans hih ?_
      have hsub : Submodule.span (ZMod 1009) {v | ∃ r ∈ rows.map List.tail, v = listToVec w r} ≤
          Submodule.map tailProj (Submodule.span (ZMod 1009) {v | ∃ r ∈ rows, v = listToVec (w + 1) r}) := by
        rw [Submodule.span_le]
        rintro v ⟨rt, hrt, rfl⟩
        rw [List.mem_map] at hrt
        rcases hrt with ⟨r, hr, rfl⟩
        exact ⟨listToVec (w + 1) r, Submodule.subset_span ⟨r, hr, rfl⟩, htail_vec r⟩
      exact le_trans (Submodule.finrank_mono hsub) (Submodule.finrank_map_le _ _)
    | some pr =>
      rcases pr with ⟨piv, rest⟩
      dsimp only
      rcases extractFirst_mem h with ⟨hpiv_mem, hpiv_ne_b, hrest_sub⟩
      have hpiv_ne : piv.headD 0 % 1009 ≠ 0 := of_decide_eq_true hpiv_ne_b
      have hpiv_len : w + 1 ≤ piv.length := hlen piv hpiv_mem
      have hpiv_z_ne : listToVec (w + 1) piv 0 ≠ 0 := by
        intro h0
        apply hpiv_ne
        have h1 : (piv.headD 0 : ZMod 1009) = 0 := by
          cases piv <;> simp [listToVec] at h0 ⊢; exact h0
        have := (ZMod.natCast_eq_zero_iff (piv.headD 0) 1009).mp h1
        exact Nat.mod_eq_zero_of_dvd this
      let p0 := piv.headD 0 % 1009
      let invP := inv1009 p0
      let pTail := piv.tail
      let rest' := rest.map fun r =>
        let r0 := r.headD 0 % 1009
        if r0 = 0 then r.tail
        else
          let mul := (r0 * invP) % 1009
          List.zipWith (fun a b => (a + 1009 - (mul * b) % 1009) % 1009) r.tail pTail
      have hlen' : ∀ rt ∈ rest', w ≤ rt.length := by
        intro rt hrt
        simp only [rest', List.mem_map] at hrt
        rcases hrt with ⟨r, hr, rfl⟩
        have hr_len : w + 1 ≤ r.length := hlen r (hrest_sub r hr)
        split_ifs
        · simp; omega
        · simp [pTail]; omega
      let S := Submodule.span (ZMod 1009) {v | ∃ r ∈ rows, v = listToVec (w + 1) r}
      let K0 : Submodule (ZMod 1009) (Fin (w + 1) → ZMod 1009) :=
        { carrier := {v | v 0 = 0}
          add_mem' := fun {x y} hx hy => by
            change x 0 + y 0 = 0; rw [show x 0 = 0 from hx, show y 0 = 0 from hy, add_zero]
          zero_mem' := rfl
          smul_mem' := fun c {x} hx => by
            change c * x 0 = 0; rw [show x 0 = 0 from hx, mul_zero] }
      have hlt : S ⊓ K0 < S := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro heq
        have hp_in : listToVec (w + 1) piv ∈ S ⊓ K0 := by
          rw [heq]; exact Submodule.subset_span ⟨piv, hpiv_mem, rfl⟩
        exact hpiv_z_ne hp_in.2
      have hfin_lt : Module.finrank (ZMod 1009) ↥(S ⊓ K0) < Module.finrank (ZMod 1009) ↥S :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have hsub : Submodule.span (ZMod 1009) {v | ∃ rt ∈ rest', v = listToVec w rt} ≤
          Submodule.map tailProj (S ⊓ K0) := by
        rw [Submodule.span_le]
        rintro v ⟨rt, hrt, rfl⟩
        simp only [rest', List.mem_map] at hrt
        rcases hrt with ⟨r, hr, rfl⟩
        have hr_in : listToVec (w + 1) r ∈ S := Submodule.subset_span ⟨r, hrest_sub r hr, rfl⟩
        have hp_in : listToVec (w + 1) piv ∈ S := Submodule.subset_span ⟨piv, hpiv_mem, rfl⟩
        have hr_len : w + 1 ≤ r.length := hlen r (hrest_sub r hr)
        by_cases hr0 : r.headD 0 % 1009 = 0
        · rw [if_pos hr0]
          refine ⟨listToVec (w + 1) r, ⟨hr_in, ?_⟩, htail_vec r⟩
          change listToVec (w + 1) r 0 = 0
          have h1 : (r.headD 0 : ZMod 1009) = 0 := by
            rw [← ZMod.natCast_mod, hr0]; rfl
          cases r <;> simp [listToVec] at h1 ⊢; exact h1
        · rw [if_neg hr0]
          let mul : Nat := ((r.headD 0 % 1009) * invP) % 1009
          let u : Fin (w + 1) → ZMod 1009 := listToVec (w + 1) r - (mul : ZMod 1009) • listToVec (w + 1) piv
          have hu_S : u ∈ S := Submodule.sub_mem S hr_in (Submodule.smul_mem S _ hp_in)
          have hu_K0 : u ∈ K0 := by
            change u 0 = 0
            have hr_hd : listToVec (w + 1) r 0 = (r.headD 0 : ZMod 1009) := by cases r <;> rfl
            have hp_hd : listToVec (w + 1) piv 0 = (piv.headD 0 : ZMod 1009) := by cases piv <;> rfl
            simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hr_hd, hp_hd, mul, p0, invP]
            rw [ZMod.natCast_mod]
            push_cast
            rw [mul_assoc]
            have hinv := inv1009_cast_mul (piv.headD 0) hpiv_ne
            rw [show inv1009 (piv.headD 0 % 1009) = inv1009 (piv.headD 0) by simp [inv1009]]
            rw [hinv, mul_one, ZMod.natCast_mod, sub_self]
          refine ⟨u, ⟨hu_S, hu_K0⟩, ?_⟩
          ext j
          simp only [tailProj, LinearMap.coe_mk, AddHom.coe_mk, u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : listToVec (w + 1) r j.succ = listToVec w r.tail j := by cases r <;> rfl
          have h2 : listToVec (w + 1) piv j.succ = listToVec w piv.tail j := by cases piv <;> rfl
          rw [h1, h2]
          simp only [listToVec, mul, p0, invP, pTail]
          have hjr : j.1 < r.tail.length := by simp; omega
          have hjp : j.1 < piv.tail.length := by simp; omega
          have hjz : j.1 < (List.zipWith (fun a b => (a + 1009 - (((r.headD 0 % 1009) * inv1009 (piv.headD 0 % 1009)) % 1009 * b) % 1009) % 1009) r.tail piv.tail).length := by
            simp; omega
          rw [List.getD_eq_getElem _ _ hjr, List.getD_eq_getElem _ _ hjp, List.getD_eq_getElem _ _ hjz,
            List.getElem_zipWith]
          set a := r.tail[j.1]
          set b := piv.tail[j.1]
          set m := ((r.headD 0 % 1009) * inv1009 (piv.headD 0 % 1009)) % 1009
          have hle_mod : (m * b) % 1009 ≤ a + 1009 := by
            have := Nat.mod_lt (m * b) (by decide : 0 < 1009); omega
          conv_rhs => rw [ZMod.natCast_mod, Nat.cast_sub hle_mod, Nat.cast_add, ZMod.natCast_self, add_zero,
            ZMod.natCast_mod, Nat.cast_mul]
      have hih := ih rest' hlen'
      have hle := le_trans (Submodule.finrank_mono hsub) (Submodule.finrank_map_le _ _)
      change 1 + gaussRankNat1009Aux w rest' ≤ Module.finrank (ZMod 1009) ↥S
      omega

end OMA.BR3RankModP
end

section
/-!
# Machine-Checked Completeness of the 132 Borel-Fixed 7-Dimensional Dimension Profiles

Proves that every valid Borel-fixed 7-dimensional weight-dimension profile `d : Nat → Nat`
on the 63 weight spaces of `U ⊗ sl₃(V) ⊗ W^*` satisfies:
1. `d id = 0` for all 40 unreachable nodes `id ∉ usedNodes` (each forces total dimension `≥ 8`).
2. `∃ p ∈ allProfiles, ∀ id < 63, getVal p id = d id`, where `allProfiles` is computed
   by the tail-recursive enumerator `btEnumAcc` and has exact length `132`.
-/

namespace OMA.BR3BorelEnum

abbrev nodeId (u s w : Nat) : Nat := (u * 7 + s) * 3 + w
abbrev nodeU (id : Nat) : Nat := id / 21
abbrev nodeS (id : Nat) : Nat := (id % 21) / 3
abbrev nodeW (id : Nat) : Nat := id % 3

lemma nodeId_decompose (id : Nat) :
    nodeId (nodeU id) (nodeS id) (nodeW id) = id := by
  dsimp only [nodeId, nodeU, nodeS, nodeW]; omega

lemma nodeU_lt {id : Nat} (hid : id < 63) : nodeU id < 3 := by dsimp only [nodeU]; omega
lemma nodeS_lt (id : Nat) : nodeS id < 7 := by dsimp only [nodeS]; omega
lemma nodeW_lt (id : Nat) : nodeW id < 3 := by dsimp only [nodeW]; omega

lemma nodeId_lt {u s w : Nat} (hu : u < 3) (hs : s < 7) (hw : w < 3) :
    nodeId u s w < 63 := by dsimp only [nodeId]; omega

/-- The 23 nodes reachable with total dimension `≤ 7`, in top-down topological order. -/
def usedNodes : List Nat :=
  [2, 5, 8, 1, 23, 11, 4, 7, 0, 26, 29, 22, 44, 14, 17, 10, 3, 6, 32, 21, 47, 50, 43]

/-- Valid Borel-fixed dimension assignment `d : Nat → Nat` on `0..62` with `∑ d = 7`. -/
def IsValidProfile (d : Nat → Nat) : Prop :=
  (((List.range 63).map d).sum = 7) ∧
  (∀ id < 63, d id ≤ if nodeS id = 3 then 2 else 1) ∧
  (∀ u < 3, ∀ s < 7, ∀ w < 3, 0 < u → d (nodeId u s w) ≤ d (nodeId (u - 1) s w)) ∧
  (∀ u < 3, ∀ s < 7, ∀ w < 3, w < 2 → d (nodeId u s w) ≤ d (nodeId u s (w + 1))) ∧
  (∀ u < 3, ∀ w < 3,
    (d (nodeId u 1 w) > 0 → d (nodeId u 0 w) > 0) ∧
    (d (nodeId u 2 w) > 0 → d (nodeId u 0 w) > 0) ∧
    (d (nodeId u 3 w) ≥ 1 → d (nodeId u 1 w) > 0 ∨ d (nodeId u 2 w) > 0) ∧
    (d (nodeId u 3 w) ≥ 2 → d (nodeId u 1 w) > 0 ∧ d (nodeId u 2 w) > 0) ∧
    (d (nodeId u 4 w) > 0 → d (nodeId u 3 w) ≥ 1 ∧ d (nodeId u 1 w) > 0 ∧ d (nodeId u 2 w) > 0) ∧
    (d (nodeId u 5 w) > 0 → d (nodeId u 3 w) ≥ 1 ∧ d (nodeId u 1 w) > 0 ∧ d (nodeId u 2 w) > 0) ∧
    (d (nodeId u 4 w) > 0 → d (nodeId u 5 w) > 0 → d (nodeId u 3 w) ≥ 2) ∧
    (d (nodeId u 6 w) > 0 → d (nodeId u 4 w) > 0 ∧ d (nodeId u 5 w) > 0))

/-- Minimum dimension contributed by a single `(u, w)` `sl₃(V)`-column when `d(u, s, w) ≥ 1`. -/
def slMin : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 3
  | 4 => 5
  | 5 => 5
  | _ => 8

/-- Sum of `d` over the 7 `sl₃(V)` weights at fixed `(u, w)`. -/
def colSum (d : Nat → Nat) (u w : Nat) : Nat :=
  d (nodeId u 0 w) + d (nodeId u 1 w) + d (nodeId u 2 w) +
  d (nodeId u 3 w) + d (nodeId u 4 w) + d (nodeId u 5 w) + d (nodeId u 6 w)

lemma colSum_ge_slMin {d : Nat → Nat} (hd : IsValidProfile d)
    {u s w : Nat} (hu : u < 3) (hs : s < 7) (hw : w < 3)
    (hpos : d (nodeId u s w) ≥ 1) : slMin s ≤ colSum d u w := by
  have hsl := hd.2.2.2.2 u hu w hw
  rcases hsl with ⟨h1, h2, h3a, h3b, h4, h5, h45, h6⟩
  unfold colSum
  match s with
  | 0 => simp [slMin]; omega
  | 1 => simp [slMin]; have := h1 (by omega); omega
  | 2 => simp [slMin]; have := h2 (by omega); omega
  | 3 =>
    simp [slMin]
    rcases h3a hpos with ha | hb
    · have := h1 ha; omega
    · have := h2 hb; omega
  | 4 =>
    simp [slMin]
    rcases h4 (by omega) with ⟨h3, ha, hb⟩
    have := h1 ha; omega
  | 5 =>
    simp [slMin]
    rcases h5 (by omega) with ⟨h3, ha, hb⟩
    have := h1 ha; omega
  | 6 =>
    simp [slMin]
    rcases h6 (by omega) with ⟨h4p, h5p⟩
    rcases h4 h4p with ⟨_, ha, hb⟩
    have h32 := h45 h4p h5p
    have := h1 ha; omega
  | s + 7 => omega

lemma pos_of_le_u_ge_w {d : Nat → Nat} (hd : IsValidProfile d)
    {u u' s w w' : Nat} (hu : u < 3) (hs : s < 7) (hw' : w' < 3)
    (hu' : u' ≤ u) (hw : w ≤ w') (hpos : d (nodeId u s w) ≥ 1) :
    d (nodeId u' s w') ≥ 1 := by
  have hstepU : ∀ a b, a ≤ b → b < 3 → d (nodeId b s w) ≥ 1 → d (nodeId a s w) ≥ 1 := by
    intro a b hab hb hbp
    have : ∀ k, a + k = b → d (nodeId a s w) ≥ 1 := by
      intro k
      induction k generalizing b with
      | zero => intro heq; simp only [Nat.add_zero] at heq; subst heq; exact hbp
      | succ k ih =>
        intro heq
        have hb' : b - 1 < 3 := by omega
        have hle := hd.2.2.1 b hb s hs w (by omega) (by omega)
        exact ih (b - 1) (by omega) hb' (by omega) (by omega)
    exact this (b - a) (by omega)
  have h1 : d (nodeId u' s w) ≥ 1 := hstepU u' u hu' hu hpos
  have hstepW : ∀ a b, a ≤ b → b < 3 → d (nodeId u' s a) ≥ 1 → d (nodeId u' s b) ≥ 1 := by
    intro a b hab hb hap
    have : ∀ k, a + k = b → d (nodeId u' s b) ≥ 1 := by
      intro k
      induction k generalizing a with
      | zero => intro heq; simp only [Nat.add_zero] at heq; subst heq; exact hap
      | succ k ih =>
        intro heq
        have hle := hd.2.2.2.1 u' (by omega) s hs a (by omega) (by omega)
        exact ih (a + 1) (by omega) (by omega) (by omega)
    exact this (b - a) (by omega)
  exact hstepW w w' hw hw' h1

/-- Rewrite `∑_{id < 63} d id` as the sum of the 9 `(u, w)` `sl₃(V)`-column sums. -/
lemma sum_range_63_eq (d : Nat → Nat) :
    ((List.range 63).map d).sum =
      colSum d 0 0 + colSum d 0 1 + colSum d 0 2 +
      colSum d 1 0 + colSum d 1 1 + colSum d 1 2 +
      colSum d 2 0 + colSum d 2 1 + colSum d 2 2 := by
  have hr : List.range 63 =
      [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,
       21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,
       41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62] := by decide
  rw [hr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, colSum, nodeId]
  ring

lemma minTotal_le_seven {d : Nat → Nat} (hd : IsValidProfile d)
    {u s w : Nat} (hu : u < 3) (hs : s < 7) (hw : w < 3)
    (hpos : d (nodeId u s w) ≥ 1) :
    (u + 1) * (3 - w) * slMin s ≤ 7 := by
  have hsum := hd.1
  rw [sum_range_63_eq] at hsum
  have hc : ∀ u' w', u' ≤ u → w ≤ w' → w' < 3 → slMin s ≤ colSum d u' w' := fun u' w' hu' hw' hw'3 =>
    colSum_ge_slMin hd (by omega) hs hw'3 (pos_of_le_u_ge_w hd hu hs hw'3 hu' hw' hpos)
  match u, w with
  | 0, 2 => have := hc 0 2 (by omega) (by omega) (by omega); omega
  | 0, 1 =>
    have := hc 0 1 (by omega) (by omega) (by omega)
    have := hc 0 2 (by omega) (by omega) (by omega); omega
  | 0, 0 =>
    have := hc 0 0 (by omega) (by omega) (by omega)
    have := hc 0 1 (by omega) (by omega) (by omega)
    have := hc 0 2 (by omega) (by omega) (by omega); omega
  | 1, 2 =>
    have := hc 0 2 (by omega) (by omega) (by omega)
    have := hc 1 2 (by omega) (by omega) (by omega); omega
  | 1, 1 =>
    have := hc 0 1 (by omega) (by omega) (by omega)
    have := hc 0 2 (by omega) (by omega) (by omega)
    have := hc 1 1 (by omega) (by omega) (by omega)
    have := hc 1 2 (by omega) (by omega) (by omega); omega
  | 1, 0 =>
    have := hc 0 0 (by omega) (by omega) (by omega)
    have := hc 0 1 (by omega) (by omega) (by omega)
    have := hc 0 2 (by omega) (by omega) (by omega)
    have := hc 1 0 (by omega) (by omega) (by omega)
    have := hc 1 1 (by omega) (by omega) (by omega)
    have := hc 1 2 (by omega) (by omega) (by omega); omega
  | 2, 2 =>
    have := hc 0 2 (by omega) (by omega) (by omega)
    have := hc 1 2 (by omega) (by omega) (by omega)
    have := hc 2 2 (by omega) (by omega) (by omega); omega
  | 2, 1 =>
    have := hc 0 1 (by omega) (by omega) (by omega)
    have := hc 0 2 (by omega) (by omega) (by omega)
    have := hc 1 1 (by omega) (by omega) (by omega)
    have := hc 1 2 (by omega) (by omega) (by omega)
    have := hc 2 1 (by omega) (by omega) (by omega)
    have := hc 2 2 (by omega) (by omega) (by omega); omega
  | 2, 0 =>
    have := hc 0 0 (by omega) (by omega) (by omega)
    have := hc 0 1 (by omega) (by omega) (by omega)
    have := hc 0 2 (by omega) (by omega) (by omega)
    have := hc 1 0 (by omega) (by omega) (by omega)
    have := hc 1 1 (by omega) (by omega) (by omega)
    have := hc 1 2 (by omega) (by omega) (by omega)
    have := hc 2 0 (by omega) (by omega) (by omega)
    have := hc 2 1 (by omega) (by omega) (by omega)
    have := hc 2 2 (by omega) (by omega) (by omega); omega
  | u + 3, _ => omega
  | _, w + 3 => omega

lemma not_used_minTotal_gt_seven :
    ∀ id : Fin 63, (id.1 ∈ usedNodes) ∨ (nodeU id.1 + 1) * (3 - nodeW id.1) * slMin (nodeS id.1) > 7 := by
  decide

/-- All 40 nodes outside `usedNodes` must have dimension `0` in any valid 7-dim profile. -/
theorem isValidProfile_eq_zero_of_not_used {d : Nat → Nat} (hd : IsValidProfile d)
    {id : Nat} (hid : id < 63) (hnot : id ∉ usedNodes) : d id = 0 := by
  by_contra hne
  have hpos : d (nodeId (nodeU id) (nodeS id) (nodeW id)) ≥ 1 := by
    rw [nodeId_decompose]; omega
  have hle := minTotal_le_seven hd (nodeU_lt hid) (nodeS_lt id) (nodeW_lt id) hpos
  have hdisj := not_used_minTotal_gt_seven ⟨id, hid⟩
  dsimp only at hdisj
  rcases hdisj with hmem | hgt
  · exact hnot hmem
  · omega

/-- Lookup value of `id` in a sparse `(nodeId, val)` association list (default 0). -/
def getVal (acc : List (Nat × Nat)) (id : Nat) : Nat :=
  match acc.find? (fun p => p.1 == id) with
  | some p => p.2
  | none => 0

lemma getVal_cons_eq (acc : List (Nat × Nat)) (id v : Nat) :
    getVal ((id, v) :: acc) id = v := by
  simp [getVal]

lemma getVal_cons_ne (acc : List (Nat × Nat)) {id id' : Nat} (v : Nat) (hne : id ≠ id') :
    getVal ((id, v) :: acc) id' = getVal acc id' := by
  simp [getVal, beq_iff_eq, hne]

/-- Strict predecessors of `id` consulted by `maxAllowed`. -/
def preds (id : Nat) : List Nat :=
  let u := nodeU id
  let s := nodeS id
  let w := nodeW id
  let pU := if u > 0 then [nodeId (u - 1) s w] else []
  let pW := if w < 2 then [nodeId u s (w + 1)] else []
  let pS :=
    if s == 0 then []
    else if s == 1 || s == 2 then [nodeId u 0 w]
    else if s == 3 then [nodeId u 1 w, nodeId u 2 w]
    else if s == 4 then [nodeId u 3 w, nodeId u 1 w, nodeId u 2 w]
    else if s == 5 then [nodeId u 4 w, nodeId u 3 w, nodeId u 1 w, nodeId u 2 w]
    else [nodeId u 4 w, nodeId u 5 w]
  pU ++ pW ++ pS

/-- Maximum allowed value `∈ {0, 1, 2}` for node `id` given already-assigned higher nodes `acc`. -/
def maxAllowed (acc : List (Nat × Nat)) (id rem : Nat) : Nat :=
  let u := nodeU id
  let s := nodeS id
  let w := nodeW id
  let capU := if u > 0 then getVal acc (nodeId (u - 1) s w) else 2
  let capW := if w < 2 then getVal acc (nodeId u s (w + 1)) else 2
  let capS :=
    if s == 0 then 1
    else if s == 1 || s == 2 then
      if getVal acc (nodeId u 0 w) > 0 then 1 else 0
    else if s == 3 then
      let a1 := getVal acc (nodeId u 1 w) > 0
      let a2 := getVal acc (nodeId u 2 w) > 0
      if a1 && a2 then 2 else if a1 || a2 then 1 else 0
    else if s == 4 then
      if getVal acc (nodeId u 3 w) ≥ 1 && getVal acc (nodeId u 1 w) > 0 && getVal acc (nodeId u 2 w) > 0
      then 1 else 0
    else if s == 5 then
      if getVal acc (nodeId u 3 w) ≥ 1 && getVal acc (nodeId u 1 w) > 0 && getVal acc (nodeId u 2 w) > 0 &&
         (getVal acc (nodeId u 4 w) == 0 || getVal acc (nodeId u 3 w) ≥ 2)
      then 1 else 0
    else
      if getVal acc (nodeId u 4 w) > 0 && getVal acc (nodeId u 5 w) > 0 then 1 else 0
  min rem (min capS (min capU capW))

lemma d_le_maxAllowed {d : Nat → Nat} (hd : IsValidProfile d)
    {acc : List (Nat × Nat)} {id rem : Nat}
    (hid : id < 63) (hrem : d id ≤ rem)
    (hacc : ∀ pr ∈ preds id, getVal acc pr = d pr) :
    d id ≤ maxAllowed acc id rem := by
  have hu := nodeU_lt hid
  have hs := nodeS_lt id
  have hw := nodeW_lt id
  have hdec := nodeId_decompose id
  have hbound := hd.2.1 id hid
  have hU : d id ≤ if nodeU id > 0 then getVal acc (nodeId (nodeU id - 1) (nodeS id) (nodeW id)) else 2 := by
    by_cases hup : nodeU id > 0
    · simp only [hup, ↓reduceIte]
      have hpr : nodeId (nodeU id - 1) (nodeS id) (nodeW id) ∈ preds id := by
        simp [preds, hup]
      rw [hacc _ hpr]
      have hle := hd.2.2.1 (nodeU id) hu (nodeS id) hs (nodeW id) hw hup
      rwa [hdec] at hle
    · simp only [hup, ↓reduceIte]
      by_cases h3 : nodeS id = 3 <;> simp [h3] at hbound <;> omega
  have hW : d id ≤ if nodeW id < 2 then getVal acc (nodeId (nodeU id) (nodeS id) (nodeW id + 1)) else 2 := by
    by_cases hwp : nodeW id < 2
    · simp only [hwp, ↓reduceIte]
      have hpr : nodeId (nodeU id) (nodeS id) (nodeW id + 1) ∈ preds id := by
        simp [preds, hwp]
      rw [hacc _ hpr]
      have hle := hd.2.2.2.1 (nodeU id) hu (nodeS id) hs (nodeW id) hw hwp
      rwa [hdec] at hle
    · simp only [hwp, ↓reduceIte]
      by_cases h3 : nodeS id = 3 <;> simp [h3] at hbound <;> omega
  have hsl := hd.2.2.2.2 (nodeU id) hu (nodeW id) hw
  rcases hsl with ⟨h1, h2, h3a, h3b, h4, h5, h45, h6⟩
  have hS : d id ≤
      (let u := nodeU id; let s := nodeS id; let w := nodeW id
       if s == 0 then 1
       else if s == 1 || s == 2 then
         if getVal acc (nodeId u 0 w) > 0 then 1 else 0
       else if s == 3 then
         let a1 := getVal acc (nodeId u 1 w) > 0
         let a2 := getVal acc (nodeId u 2 w) > 0
         if a1 && a2 then 2 else if a1 || a2 then 1 else 0
       else if s == 4 then
         if getVal acc (nodeId u 3 w) ≥ 1 && getVal acc (nodeId u 1 w) > 0 && getVal acc (nodeId u 2 w) > 0
         then 1 else 0
       else if s == 5 then
         if getVal acc (nodeId u 3 w) ≥ 1 && getVal acc (nodeId u 1 w) > 0 && getVal acc (nodeId u 2 w) > 0 &&
            (getVal acc (nodeId u 4 w) == 0 || getVal acc (nodeId u 3 w) ≥ 2)
         then 1 else 0
       else
         if getVal acc (nodeId u 4 w) > 0 && getVal acc (nodeId u 5 w) > 0 then 1 else 0) := by
    dsimp only
    have hns : nodeS id = 0 ∨ nodeS id = 1 ∨ nodeS id = 2 ∨ nodeS id = 3 ∨
        nodeS id = 4 ∨ nodeS id = 5 ∨ nodeS id = 6 := by omega
    rcases hns with h | h | h | h | h | h | h
    · simp [h] at hbound ⊢; exact hbound
    · have hp0 : getVal acc (nodeId (nodeU id) 0 (nodeW id)) = d (nodeId (nodeU id) 0 (nodeW id)) :=
        hacc _ (by simp [preds, h])
      simp [h, hp0] at hbound ⊢
      by_cases hd0 : d id = 0
      · omega
      · have hpos : d (nodeId (nodeU id) 1 (nodeW id)) > 0 := by rw [← h, hdec]; omega
        have := h1 hpos
        simp [this]; exact hbound
    · have hp0 : getVal acc (nodeId (nodeU id) 0 (nodeW id)) = d (nodeId (nodeU id) 0 (nodeW id)) :=
        hacc _ (by simp [preds, h])
      simp [h, hp0] at hbound ⊢
      by_cases hd0 : d id = 0
      · omega
      · have hpos : d (nodeId (nodeU id) 2 (nodeW id)) > 0 := by rw [← h, hdec]; omega
        have := h2 hpos
        simp [this]; exact hbound
    · have hp1 : getVal acc (nodeId (nodeU id) 1 (nodeW id)) = d (nodeId (nodeU id) 1 (nodeW id)) :=
        hacc _ (by simp [preds, h])
      have hp2 : getVal acc (nodeId (nodeU id) 2 (nodeW id)) = d (nodeId (nodeU id) 2 (nodeW id)) :=
        hacc _ (by simp [preds, h])
      simp [h, hp1, hp2] at hbound ⊢
      by_cases hd0 : d id = 0
      · omega
      · by_cases hd1 : d id = 1
        · have hge1 : d (nodeId (nodeU id) 3 (nodeW id)) ≥ 1 := by rw [← h, hdec]; omega
          rcases h3a hge1 with ha | hb
          · by_cases hb' : d (nodeId (nodeU id) 2 (nodeW id)) > 0 <;> simp [ha, hb', hd1]
          · by_cases ha' : d (nodeId (nodeU id) 1 (nodeW id)) > 0 <;> simp [ha', hb, hd1]
        · have hge2 : d (nodeId (nodeU id) 3 (nodeW id)) ≥ 2 := by rw [← h, hdec]; omega
          rcases h3b hge2 with ⟨ha, hb⟩
          simp [ha, hb]; exact hbound
    · have hp3 : getVal acc (nodeId (nodeU id) 3 (nodeW id)) = d (nodeId (nodeU id) 3 (nodeW id)) :=
        hacc _ (by simp [preds, h])
      have hp1 : getVal acc (nodeId (nodeU id) 1 (nodeW id)) = d (nodeId (nodeU id) 1 (nodeW id)) :=
        hacc _ (by simp [preds, h])
      have hp2 : getVal acc (nodeId (nodeU id) 2 (nodeW id)) = d (nodeId (nodeU id) 2 (nodeW id)) :=
        hacc _ (by simp [preds, h])
      simp [h, hp3, hp1, hp2] at hbound ⊢
      by_cases hd0 : d id = 0
      · omega
      · have hpos : d (nodeId (nodeU id) 4 (nodeW id)) > 0 := by rw [← h, hdec]; omega
        rcases h4 hpos with ⟨h3g, ha, hb⟩
        simp [h3g, ha, hb]; exact hbound
    · have hp4 : getVal acc (nodeId (nodeU id) 4 (nodeW id)) = d (nodeId (nodeU id) 4 (nodeW id)) :=
        hacc _ (by simp [preds, h])
      have hp3 : getVal acc (nodeId (nodeU id) 3 (nodeW id)) = d (nodeId (nodeU id) 3 (nodeW id)) :=
        hacc _ (by simp [preds, h])
      have hp1 : getVal acc (nodeId (nodeU id) 1 (nodeW id)) = d (nodeId (nodeU id) 1 (nodeW id)) :=
        hacc _ (by simp [preds, h])
      have hp2 : getVal acc (nodeId (nodeU id) 2 (nodeW id)) = d (nodeId (nodeU id) 2 (nodeW id)) :=
        hacc _ (by simp [preds, h])
      simp [h, hp4, hp3, hp1, hp2] at hbound ⊢
      by_cases hd0 : d id = 0
      · omega
      · have hpos : d (nodeId (nodeU id) 5 (nodeW id)) > 0 := by rw [← h, hdec]; omega
        rcases h5 hpos with ⟨h3g, ha, hb⟩
        by_cases h4z : d (nodeId (nodeU id) 4 (nodeW id)) = 0
        · simp [h3g, ha, hb, h4z]; exact hbound
        · have h32 := h45 (by omega) hpos
          simp [h3g, ha, hb, h32]; exact hbound
    · have hp4 : getVal acc (nodeId (nodeU id) 4 (nodeW id)) = d (nodeId (nodeU id) 4 (nodeW id)) :=
        hacc _ (by simp [preds, h])
      have hp5 : getVal acc (nodeId (nodeU id) 5 (nodeW id)) = d (nodeId (nodeU id) 5 (nodeW id)) :=
        hacc _ (by simp [preds, h])
      simp [h, hp4, hp5] at hbound ⊢
      by_cases hd0 : d id = 0
      · omega
      · have hpos : d (nodeId (nodeU id) 6 (nodeW id)) > 0 := by rw [← h, hdec]; omega
        rcases h6 hpos with ⟨h4p, h5p⟩
        simp [h4p, h5p]; exact hbound
  unfold maxAllowed
  exact le_min hrem (le_min hS (le_min hU hW))

/-- Tail-recursive backtracking enumerator over `nodes` with accumulator `out` (zero `++`!). -/
def btEnumAcc : List Nat → List (Nat × Nat) → Nat → List (List (Nat × Nat)) → List (List (Nat × Nat))
  | _, acc, 0, out => acc :: out
  | [], _, _ + 1, out => out
  | id :: rest, acc, rem, out =>
    let m := maxAllowed acc id rem
    if m == 0 then btEnumAcc rest acc rem out
    else if m == 1 then
      btEnumAcc rest acc rem (btEnumAcc rest ((id, 1) :: acc) (rem - 1) out)
    else
      btEnumAcc rest acc rem
        (btEnumAcc rest ((id, 1) :: acc) (rem - 1)
          (btEnumAcc rest ((id, 2) :: acc) (rem - 2) out))

lemma mem_btEnumAcc_out :
    ∀ (nodes : List Nat) (acc : List (Nat × Nat)) (rem : Nat) (out : List (List (Nat × Nat)))
      {p : List (Nat × Nat)}, p ∈ out → p ∈ btEnumAcc nodes acc rem out
  | [], _, 0, _, _, hp => List.mem_cons_of_mem _ hp
  | _ :: _, _, 0, _, _, hp => List.mem_cons_of_mem _ hp
  | [], _, _ + 1, _, _, hp => hp
  | id :: rest, acc, rem + 1, out, p, hp => by
    dsimp only [btEnumAcc]
    split_ifs
    · exact mem_btEnumAcc_out rest acc (rem + 1) out hp
    · exact mem_btEnumAcc_out rest acc (rem + 1) _ (mem_btEnumAcc_out rest _ _ out hp)
    · exact mem_btEnumAcc_out rest acc (rem + 1) _
        (mem_btEnumAcc_out rest _ _ _ (mem_btEnumAcc_out rest _ _ out hp))

/-- Topological-order validity check for `usedNodes` and its suffixes. -/
def isTopoList : List Nat → Bool
  | [] => true
  | id :: rest =>
    (id < 63) && !(rest.contains id) &&
    ((preds id).all (fun pr => pr < 63 && !(id :: rest).contains pr)) &&
    isTopoList rest

lemma usedNodes_isTopo : isTopoList usedNodes = true := by decide

lemma not_mem_of_contains_false {l : List Nat} {x : Nat} (h : l.contains x = false) : x ∉ l := by
  intro hx
  have ht : l.contains x = true := List.elem_eq_true_of_mem hx
  rw [h] at ht; exact Bool.false_ne_true ht

lemma mem_btEnumAcc_of_valid {d : Nat → Nat} (hd : IsValidProfile d) :
    ∀ (nodes : List Nat) (acc : List (Nat × Nat)) (rem : Nat) (out : List (List (Nat × Nat))),
      isTopoList nodes = true →
      rem = (nodes.map d).sum →
      (∀ x < 63, x ∉ nodes → getVal acc x = d x) →
      (∀ x ∈ nodes, getVal acc x = 0) →
      ∃ p ∈ btEnumAcc nodes acc rem out, ∀ x < 63, getVal p x = d x
  | [], acc, rem, out, _, hrem, hagree, _ => by
    have hr0 : rem = 0 := by simpa using hrem
    subst hr0
    exact ⟨acc, by dsimp only [btEnumAcc]; exact List.mem_cons_self .., fun x hx => hagree x hx (by simp)⟩
  | id :: rest, acc, rem, out, htopo, hrem, hagree, hzero => by
    have htopo' : id < 63 ∧ id ∉ rest ∧
        (∀ pr ∈ preds id, pr < 63 ∧ pr ∉ (id :: rest)) ∧ isTopoList rest = true := by
      simp only [isTopoList, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        List.all_eq_true] at htopo
      rcases htopo with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, not_mem_of_contains_false h2, fun pr hpr =>
        ⟨(h3 pr hpr).1, not_mem_of_contains_false (h3 pr hpr).2⟩, h4⟩
    rcases htopo' with ⟨hid63, hidNotRest, hpreds, htopoRest⟩
    cases rem with
    | zero =>
      refine ⟨acc, by dsimp only [btEnumAcc]; exact List.mem_cons_self .., fun x hx => ?_⟩
      by_cases hxm : x ∈ (id :: rest)
      · have hdx0 : d x = 0 := by
          have hsum0 : ((id :: rest).map d).sum = 0 := hrem.symm
          have hmem : d x ∈ (id :: rest).map d := List.mem_map_of_mem hxm
          have hle := List.le_sum_of_mem hmem
          omega
        rw [hzero x hxm, hdx0]
      · exact hagree x hx hxm
    | succ rem' =>
      have hsum : d id + (rest.map d).sum = rem' + 1 := by simpa using hrem.symm
      have hm : d id ≤ maxAllowed acc id (rem' + 1) :=
        d_le_maxAllowed hd hid63 (by omega) fun pr hpr =>
          let ⟨hpr63, hprNot⟩ := hpreds pr hpr
          hagree pr hpr63 hprNot
      have hd_le2 : d id ≤ 2 := by
        have hb := hd.2.1 id hid63
        by_cases h3 : nodeS id = 3 <;> simp [h3] at hb <;> omega
      have hdi_cases : d id = 0 ∨ d id = 1 ∨ d id = 2 := by omega
      dsimp only [btEnumAcc]
      set m := maxAllowed acc id (rem' + 1)
      rcases hdi_cases with h0 | h1 | h2
      · -- Case d id = 0: always in the first recursive call!
        have hIH := mem_btEnumAcc_of_valid hd rest acc (rem' + 1)
          (if (m == 0) = true then out
           else if (m == 1) = true then btEnumAcc rest ((id, 1) :: acc) (rem' + 1 - 1) out
           else btEnumAcc rest ((id, 1) :: acc) (rem' + 1 - 1)
                  (btEnumAcc rest ((id, 2) :: acc) (rem' + 1 - 2) out))
          htopoRest (by omega)
          (fun x hx hxnot => by
            by_cases hxi : x = id
            · subst hxi; rw [hzero x (List.mem_cons_self ..), h0]
            · exact hagree x hx (by simp [hxi, hxnot]))
          (fun x hx => hzero x (List.mem_cons_of_mem _ hx))
        rcases hIH with ⟨p, hp, hpeq⟩
        refine ⟨p, ?_, hpeq⟩
        split_ifs at hp ⊢ <;> exact hp
      · -- Case d id = 1: m ≥ 1!
        have hm0 : (m == 0) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        have hagree1 : ∀ x < 63, x ∉ rest → getVal ((id, 1) :: acc) x = d x := fun x hx hxnot => by
          by_cases hxi : x = id
          · subst hxi; rw [getVal_cons_eq, h1]
          · rw [getVal_cons_ne _ _ (Ne.symm hxi)]
            exact hagree x hx (by simp [hxi, hxnot])
        have hzero1 : ∀ x ∈ rest, getVal ((id, 1) :: acc) x = 0 := fun x hx => by
          have hne : id ≠ x := fun heq => hidNotRest (heq ▸ hx)
          rw [getVal_cons_ne _ _ hne]
          exact hzero x (List.mem_cons_of_mem _ hx)
        simp only [hm0, Bool.false_eq_true, ↓reduceIte]
        by_cases hm1 : m = 1
        · simp only [hm1, BEq.rfl, ↓reduceIte]
          have hIH := mem_btEnumAcc_of_valid hd rest ((id, 1) :: acc) (rem' + 1 - 1) out
            htopoRest (by omega) hagree1 hzero1
          rcases hIH with ⟨p, hp, hpeq⟩
          exact ⟨p, mem_btEnumAcc_out _ _ _ _ hp, hpeq⟩
        · have hm1b : (m == 1) = false := by simp [hm1]
          simp only [hm1b, Bool.false_eq_true, ↓reduceIte]
          have hIH := mem_btEnumAcc_of_valid hd rest ((id, 1) :: acc) (rem' + 1 - 1)
            (btEnumAcc rest ((id, 2) :: acc) (rem' + 1 - 2) out)
            htopoRest (by omega) hagree1 hzero1
          rcases hIH with ⟨p, hp, hpeq⟩
          exact ⟨p, mem_btEnumAcc_out _ _ _ _ hp, hpeq⟩
      · -- Case d id = 2: m ≥ 2!
        have hm0 : (m == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
        have hm1 : (m == 1) = false := by simp only [beq_eq_false_iff_ne]; omega
        simp only [hm0, hm1, Bool.false_eq_true, ↓reduceIte]
        have hagree2 : ∀ x < 63, x ∉ rest → getVal ((id, 2) :: acc) x = d x := fun x hx hxnot => by
          by_cases hxi : x = id
          · subst hxi; rw [getVal_cons_eq, h2]
          · rw [getVal_cons_ne _ _ (Ne.symm hxi)]
            exact hagree x hx (by simp [hxi, hxnot])
        have hzero2 : ∀ x ∈ rest, getVal ((id, 2) :: acc) x = 0 := fun x hx => by
          have hne : id ≠ x := fun heq => hidNotRest (heq ▸ hx)
          rw [getVal_cons_ne _ _ hne]
          exact hzero x (List.mem_cons_of_mem _ hx)
        have hIH := mem_btEnumAcc_of_valid hd rest ((id, 2) :: acc) (rem' + 1 - 2) out
          htopoRest (by omega) hagree2 hzero2
        rcases hIH with ⟨p, hp, hpeq⟩
        exact ⟨p, mem_btEnumAcc_out _ _ _ _ (mem_btEnumAcc_out _ _ _ _ hp), hpeq⟩

/-- The complete list of all 132 valid Borel-fixed 7-dim profiles. -/
def allProfiles : List (List (Nat × Nat)) := btEnumAcc usedNodes [] 7 []

lemma sum_usedNodes_eq_seven {d : Nat → Nat} (hd : IsValidProfile d) :
    (usedNodes.map d).sum = 7 := by
  have h63 := hd.1
  have hr : List.range 63 =
      [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,
       21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,
       41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62] := by decide
  rw [hr] at h63
  have hz : ∀ x : Fin 63, x.1 ∉ usedNodes → d x.1 = 0 := fun x hx =>
    isValidProfile_eq_zero_of_not_used hd x.2 hx
  have h9 := hz ⟨9, by decide⟩ (by decide)
  have h12 := hz ⟨12, by decide⟩ (by decide)
  have h13 := hz ⟨13, by decide⟩ (by decide)
  have h15 := hz ⟨15, by decide⟩ (by decide)
  have h16 := hz ⟨16, by decide⟩ (by decide)
  have h18 := hz ⟨18, by decide⟩ (by decide)
  have h19 := hz ⟨19, by decide⟩ (by decide)
  have h20 := hz ⟨20, by decide⟩ (by decide)
  have h24 := hz ⟨24, by decide⟩ (by decide)
  have h25 := hz ⟨25, by decide⟩ (by decide)
  have h27 := hz ⟨27, by decide⟩ (by decide)
  have h28 := hz ⟨28, by decide⟩ (by decide)
  have h30 := hz ⟨30, by decide⟩ (by decide)
  have h31 := hz ⟨31, by decide⟩ (by decide)
  have h33 := hz ⟨33, by decide⟩ (by decide)
  have h34 := hz ⟨34, by decide⟩ (by decide)
  have h35 := hz ⟨35, by decide⟩ (by decide)
  have h36 := hz ⟨36, by decide⟩ (by decide)
  have h37 := hz ⟨37, by decide⟩ (by decide)
  have h38 := hz ⟨38, by decide⟩ (by decide)
  have h39 := hz ⟨39, by decide⟩ (by decide)
  have h40 := hz ⟨40, by decide⟩ (by decide)
  have h41 := hz ⟨41, by decide⟩ (by decide)
  have h42 := hz ⟨42, by decide⟩ (by decide)
  have h45 := hz ⟨45, by decide⟩ (by decide)
  have h46 := hz ⟨46, by decide⟩ (by decide)
  have h48 := hz ⟨48, by decide⟩ (by decide)
  have h49 := hz ⟨49, by decide⟩ (by decide)
  have h51 := hz ⟨51, by decide⟩ (by decide)
  have h52 := hz ⟨52, by decide⟩ (by decide)
  have h53 := hz ⟨53, by decide⟩ (by decide)
  have h54 := hz ⟨54, by decide⟩ (by decide)
  have h55 := hz ⟨55, by decide⟩ (by decide)
  have h56 := hz ⟨56, by decide⟩ (by decide)
  have h57 := hz ⟨57, by decide⟩ (by decide)
  have h58 := hz ⟨58, by decide⟩ (by decide)
  have h59 := hz ⟨59, by decide⟩ (by decide)
  have h60 := hz ⟨60, by decide⟩ (by decide)
  have h61 := hz ⟨61, by decide⟩ (by decide)
  have h62 := hz ⟨62, by decide⟩ (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, usedNodes,
    h9, h12, h13, h15, h16, h18, h19, h20, h24, h25, h27, h28, h30, h31,
    h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h45, h46, h48, h49,
    h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62,
    Nat.add_zero, Nat.zero_add] at h63 ⊢
  linarith

/-- Main completeness theorem: every valid Borel-fixed 7-dim profile appears in `allProfiles`. -/
theorem isValidProfile_mem_allProfiles {d : Nat → Nat} (hd : IsValidProfile d) :
    ∃ p ∈ allProfiles, ∀ id < 63, getVal p id = d id :=
  mem_btEnumAcc_of_valid hd usedNodes [] 7 [] usedNodes_isTopo
    (sum_usedNodes_eq_seven hd).symm
    (fun x hx hxnot => by simp [getVal, isValidProfile_eq_zero_of_not_used hd hx hxnot])
    (fun _ _ => rfl)

/-- A profile is 1-parameter iff `(u=0, s=3, w=2)` (`id=11`) has dim 1 with both `a1, a2` present
    and neither `ma1, ma2` present. -/
def isParamProfile (p : List (Nat × Nat)) : Bool :=
  (getVal p 11 == 1) && (getVal p 5 > 0) && (getVal p 8 > 0) &&
  (getVal p 14 == 0) && (getVal p 17 == 0)

def pf115 : List (List (Nat × Nat)) := allProfiles.filter (fun p => !isParamProfile p)
def param17 : List (List (Nat × Nat)) := allProfiles.filter isParamProfile

set_option maxRecDepth 2000 in
theorem allProfiles_length : allProfiles.length = 132 := by decide

set_option maxRecDepth 2000 in
theorem pf115_length : pf115.length = 115 := by decide

set_option maxRecDepth 2000 in
theorem param17_length : param17.length = 17 := by decide

end OMA.BR3BorelEnum
end

section
/-!
# Canonical Integer Bases for the 132 Borel-Fixed 7-Dimensional Spaces

Defines `pfBasisZ`, `spanPF`, `spanParam`, `swapPair`, and `surv8` in `Pair → ℂ`,
matching `OMA.BR3Apolarity` and `OMA.BR3BorelEnum` 1-to-1.
-/

namespace OMA.BR3Basis

open OMA.BR3Apolarity OMA.BR3BorelEnum

/-- Encode `Pair = ((u, v), (v', w))` as a natural number in `0..80`. -/
def pairCode (pq : Pair) : Nat :=
  ((pq.1.1.1 * 3 + pq.1.2.1) * 3 + pq.2.1.1) * 3 + pq.2.2.1

/-- Encode raw `(u, v, v', w)` as a natural number in `0..80`. -/
abbrev rawPairCode (u v vp w : Nat) : Nat := ((u * 3 + v) * 3 + vp) * 3 + w

/-- Evaluate a sparse integer vector `List (Nat × Int)` on `Pair → ℂ`. -/
def evalPairZ (entries : List (Nat × Int)) : Pair → ℂ :=
  fun pq => (((entries.filter (fun e => e.1 == pairCode pq)).foldl (fun acc e => acc + e.2) 0 : ℤ) : ℂ)

/-- Sparse integer vector for `M₃` slice `matMulSliceC (u, w)`. -/
def m3VecZ (u w : Nat) : List (Nat × Int) :=
  [(rawPairCode u 0 0 w, 1), (rawPairCode u 1 1 w, 1), (rawPairCode u 2 2 w, 1)]

/-- All 9 `M₃` basis vectors. -/
def m3BasisZ : List (List (Nat × Int)) :=
  (List.range 3).flatMap fun u => (List.range 3).map fun w => m3VecZ u w

/-- Cartan vectors `h₁(u, w)`, `h₂(u, w)`, `h₁ + 2h₂`, `2h₁ + h₂`. -/
def h1Z (u w : Nat) : List (Nat × Int) :=
  [(rawPairCode u 0 0 w, 1), (rawPairCode u 1 1 w, -1)]

def h2Z (u w : Nat) : List (Nat × Int) :=
  [(rawPairCode u 1 1 w, 1), (rawPairCode u 2 2 w, -1)]

def h1_2h2Z (u w : Nat) : List (Nat × Int) :=
  [(rawPairCode u 0 0 w, 1), (rawPairCode u 1 1 w, 1), (rawPairCode u 2 2 w, -2)]

def twoh1_h2Z (u w : Nat) : List (Nat × Int) :=
  [(rawPairCode u 0 0 w, 2), (rawPairCode u 1 1 w, -1), (rawPairCode u 2 2 w, -1)]

/-- Weight-space basis vectors in `U ⊗ sl₃(V) ⊗ W^*` for profile `p` (excluding any free Cartan line). -/
def slBasisZ (p : List (Nat × Nat)) : List (List (Nat × Int)) :=
  (List.range 3).flatMap fun u =>
    (List.range 3).flatMap fun w =>
      let v0 := if getVal p (nodeId u 0 w) > 0 then [[(rawPairCode u 2 0 w, 1)]] else []
      let v1 := if getVal p (nodeId u 1 w) > 0 then [[(rawPairCode u 1 0 w, 1)]] else []
      let v2 := if getVal p (nodeId u 2 w) > 0 then [[(rawPairCode u 2 1 w, 1)]] else []
      let z := getVal p (nodeId u 3 w)
      let v3 :=
        if z == 2 then [h1Z u w, h2Z u w]
        else if z == 1 then
          if getVal p (nodeId u 1 w) == 0 then [h1_2h2Z u w]
          else if getVal p (nodeId u 2 w) == 0 then [twoh1_h2Z u w]
          else if getVal p (nodeId u 4 w) > 0 then [h1Z u w]
          else if getVal p (nodeId u 5 w) > 0 then [h2Z u w]
          else []
        else []
      let v4 := if getVal p (nodeId u 4 w) > 0 then [[(rawPairCode u 0 1 w, 1)]] else []
      let v5 := if getVal p (nodeId u 5 w) > 0 then [[(rawPairCode u 1 2 w, 1)]] else []
      let v6 := if getVal p (nodeId u 6 w) > 0 then [[(rawPairCode u 0 2 w, 1)]] else []
      v0 ++ v1 ++ v2 ++ v3 ++ v4 ++ v5 ++ v6

/-- Complete integer spanning list for a profile `p` (`16` vectors for `p ∈ pf115`, `15` for `p ∈ param17`). -/
def pfBasisZ (p : List (Nat × Nat)) : List (List (Nat × Int)) :=
  m3BasisZ ++ slBasisZ p

/-- Subspace `E_pf(p) ⊆ Pair → ℂ` for a parameter-free profile `p ∈ pf115`. -/
noncomputable def spanPF (p : List (Nat × Nat)) : Submodule ℂ (Pair → ℂ) :=
  Submodule.span ℂ ((pfBasisZ p).map evalPairZ).toFinset

/-- Subspace `E_param(p, a, b) ⊆ Pair → ℂ` for a 1-parameter profile `p ∈ param17`. -/
noncomputable def spanParam (p : List (Nat × Nat)) (a b : ℂ) : Submodule ℂ (Pair → ℂ) :=
  spanPF p ⊔ Submodule.span ℂ {a • evalPairZ (h1Z 0 2) + b • evalPairZ (h2Z 0 2)}

/-- Slot swap `(p, s) ↦ (s, p)` on `Pair → ℂ`, conjugating `act101` to cyclic `act110`. -/
noncomputable def swapPair : (Pair → ℂ) ≃ₗ[ℂ] (Pair → ℂ) where
  toFun v pq := v (pq.2, pq.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v pq := v (pq.2, pq.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The 8 surviving parameter-free profiles after `(210)` and `(120)` elimination. -/
def surv8 : List (List (Nat × Nat)) :=
  [ [(32, 1), (29, 1), (11, 1), (23, 1), (1, 1), (8, 1), (2, 1)],
    [(10, 1), (4, 1), (11, 1), (23, 1), (1, 1), (5, 1), (2, 1)],
    [(17, 1), (14, 1), (11, 2), (8, 1), (5, 1), (2, 1)],
    [(17, 1), (11, 2), (23, 1), (8, 1), (5, 1), (2, 1)],
    [(14, 1), (11, 2), (23, 1), (8, 1), (5, 1), (2, 1)],
    [(17, 1), (11, 2), (1, 1), (8, 1), (5, 1), (2, 1)],
    [(14, 1), (11, 2), (1, 1), (8, 1), (5, 1), (2, 1)],
    [(11, 2), (23, 1), (1, 1), (8, 1), (5, 1), (2, 1)] ]

set_option maxRecDepth 2000 in
lemma pf115_basis_len : ∀ p ∈ pf115, (pfBasisZ p).length = 16 := by decide

set_option maxRecDepth 2000 in
lemma param17_basis_len : ∀ p ∈ param17, (pfBasisZ p).length = 15 := by decide

set_option maxRecDepth 2000 in
lemma surv8_sub_pf115 : ∀ p ∈ surv8, p ∈ pf115 := by decide

end OMA.BR3Basis
end

section
open scoped BigOperators

namespace OMA.BR3BorelBridge

open OMA.BR3Apolarity OMA.BR3BorelEnum

noncomputable section

/-!
# Bridge from `B₃ × B₃ × B₃`-Invariant Border-Apolarity Triples to Weight-Dimension Profiles

Proves:
1. **Cyclic symmetry**: all three factors `E₁₁₀`, `swap(E₁₀₁)`, `E₀₁₁` of a `B₃ × B₃ × B₃`-invariant
   apolar triple satisfy the exact same predicate `IsBorelApolar110`.
2. **Explicit weight-space decomposition**: using `diagGL k 2` and `diagGL k 4`, any `T₃ × T₃ × T₃`-
   invariant `16`-dim subspace `E` containing `matMulSliceC` splits as `E = M₃ ⊕ E'` where
   `E' = E ⊓ slSubspace` has `finrank E' = 7` and is the direct sum of its `63` `(u, s, w)` weight spaces.
3. **Borel-fixed profile inequalities**: using `unipGL` raising operators `X_U`, `X_W`, `X_V`,
   `d id := finrank (E' ⊓ wtSpace id)` satisfies ALL inequalities of `IsValidProfile`, AND every
   1-dim Cartan weight space `E' ⊓ wtSpace (u, 3, w)` is either forced to `span{h₁ + 2 h₂}`
   (when `d(u, 1, w) = 0`), forced to `span{2 h₁ + h₂}` (when `d(u, 2, w) = 0`), or
   `span{a • h₁ + b • h₂}` with `(a, b) ≠ (0, 0)`.
-/

/-- Unified `B₃ × B₃ × B₃`-invariant border-apolarity predicate on `A ⊗ B = Pair → ℂ`. -/
structure IsBorelApolar110 (E : Submodule ℂ (Pair → ℂ)) : Prop where
  dim : Module.finrank ℂ E = 16
  slices : ∀ s : Idx, matMulSliceC s ∈ E
  pass : Passes210120 16 E
  borel : ∀ gU gV gW : GL3, IsUpperTri gU.1 → IsUpperTri gV.1 → IsUpperTri gW.1 →
    E.map (act110 (gU, gV, gW)) ≤ E

/-- Slot-swapping linear equivalence on `Pair → ℂ`: `(swapPair v)(p, q) = v(q, p)`. -/
def swapPair : (Pair → ℂ) ≃ₗ[ℂ] (Pair → ℂ) where
  toFun v pq := v (pq.2, pq.1)
  invFun v pq := v (pq.2, pq.1)
  left_inv v := by ext ⟨p, q⟩; rfl
  right_inv v := by ext ⟨p, q⟩; rfl
  map_add' u v := by ext ⟨p, q⟩; rfl
  map_smul' c v := by ext ⟨p, q⟩; rfl

/-- Slot-swapping on first two coordinates of `Triple → ℂ`: `(swap12 T)(p, q, s) = T(q, p, s)`. -/
def swap12 : (Triple → ℂ) ≃ₗ[ℂ] (Triple → ℂ) where
  toFun T pqs := T (pqs.2.1, pqs.1, pqs.2.2)
  invFun T pqs := T (pqs.2.1, pqs.1, pqs.2.2)
  left_inv T := by ext ⟨p, q, s⟩; rfl
  right_inv T := by ext ⟨p, q, s⟩; rfl
  map_add' u v := by ext ⟨p, q, s⟩; rfl
  map_smul' c v := by ext ⟨p, q, s⟩; rfl

lemma borelApolar110_of_triple {E₁₁₀ E₁₀₁ E₀₁₁ : Submodule ℂ (Pair → ℂ)}
    (hap : IsApolarTriple 16 E₁₁₀ E₁₀₁ E₀₁₁)
    (hb : ∀ gU gV gW : GL3, IsUpperTri gU.1 → IsUpperTri gV.1 → IsUpperTri gW.1 →
      TripleInv (gU, gV, gW) E₁₁₀ E₁₀₁ E₀₁₁) :
    IsBorelApolar110 E₁₁₀ ∧
    IsBorelApolar110 (E₁₀₁.map swapPair.toLinearMap) ∧
    IsBorelApolar110 E₀₁₁ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨hap.dim110, hap.sliceC, hap.pass110, fun gU gV gW hU hV hW => (hb gU gV gW hU hV hW).1⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [swapPair.finrank_map_eq]; exact hap.dim101
    · intro q
      refine ⟨matMulSliceB q, hap.sliceB q, ?_⟩
      ext ⟨p, s⟩
      simp only [swapPair, LinearMap.coe_mk, AddHom.coe_mk,
        matMulSliceB, matMulSliceC, OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul]
      by_cases h1 : p.2 = s.1 <;> by_cases h2 : s.2 = q.1 <;> by_cases h3 : q.2 = p.1 <;> simp [h1, h2, h3]
    · constructor
      · have hle : (tens110 E₁₀₁ ⊓ sym120 : Submodule ℂ (Triple → ℂ)).map swap12.toLinearMap ≤
            tens110 (E₁₀₁.map swapPair.toLinearMap) ⊓ sym210 := by
          rintro _ ⟨T, ⟨hT1, hT2⟩, rfl⟩
          refine ⟨fun s => ⟨fun ps => T (ps.1, ps.2, s), hT1 s, ?_⟩, fun p₁ q p₂ => hT2 q p₁ p₂⟩
          ext ⟨p, q⟩; rfl
        calc 16 ≤ Module.finrank ℂ (tens110 E₁₀₁ ⊓ sym120 : Submodule ℂ (Triple → ℂ)) := hap.pass101.2
          _ = Module.finrank ℂ ((tens110 E₁₀₁ ⊓ sym120 : Submodule ℂ (Triple → ℂ)).map swap12.toLinearMap) :=
              (swap12.finrank_map_eq _).symm
          _ ≤ _ := Submodule.finrank_mono hle
      · have hle : (tens110 E₁₀₁ ⊓ sym210 : Submodule ℂ (Triple → ℂ)).map swap12.toLinearMap ≤
            tens110 (E₁₀₁.map swapPair.toLinearMap) ⊓ sym120 := by
          rintro _ ⟨T, ⟨hT1, hT2⟩, rfl⟩
          refine ⟨fun s => ⟨fun ps => T (ps.1, ps.2, s), hT1 s, ?_⟩, fun p q₁ q₂ => hT2 q₁ p q₂⟩
          ext ⟨p, q⟩; rfl
        calc 16 ≤ Module.finrank ℂ (tens110 E₁₀₁ ⊓ sym210 : Submodule ℂ (Triple → ℂ)) := hap.pass101.1
          _ = Module.finrank ℂ ((tens110 E₁₀₁ ⊓ sym210 : Submodule ℂ (Triple → ℂ)).map swap12.toLinearMap) :=
              (swap12.finrank_map_eq _).symm
          _ ≤ _ := Submodule.finrank_mono hle
    · intro gW gU gV hW hU hV
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hcomm : act110 (gW, gU, gV) (swapPair v) = swapPair (act101 (gU, gV, gW) v) := by
        ext ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩
        simp only [act110, act101, actPair, swapPair, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        -- Swap `(i₁', j₁')` and `(i₂', j₂')` in the 4-fold sum
        have hsw : ∀ (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ),
            (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, F a b c d) =
            (∑ c : Fin 3, ∑ d : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, F a b c d) := fun F => by
          calc (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, F a b c d)
              = ∑ a : Fin 3, ∑ c : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, F a b c d :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ c : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, F a b c d := Finset.sum_comm
            _ = ∑ c : Fin 3, ∑ a : Fin 3, ∑ d : Fin 3, ∑ b : Fin 3, F a b c d :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hsw]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      change act110 (gW, gU, gV) (swapPair v) ∈ _
      rw [hcomm]
      exact ⟨act101 (gU, gV, gW) v, (hb gU gV gW hU hV hW).2.1 ⟨v, hv, rfl⟩, rfl⟩
  · refine ⟨hap.dim011, ?_, hap.pass011, fun gV gW gU hV hW hU => (hb gU gV gW hU hV hW).2.2⟩
    intro p
    have heq : matMulSliceC p = matMulSliceA p := by
      ext ⟨q, s⟩
      simp only [matMulSliceC, matMulSliceA, OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul]
      by_cases h1 : q.2 = s.1 <;> by_cases h2 : s.2 = p.1 <;> by_cases h3 : p.2 = q.1 <;> simp [h1, h2, h3]
    rw [heq]; exact hap.sliceA p

/-!
## Part 2: Weight Spaces, `M₃ ⊕ sl₃` Decomposition, and Explicit Weight Projections
-/

/-- Standard basis vector `e_{(u, v₁), (v₂, w)} : Pair → ℂ`. -/
def stdE (u v₁ v₂ w : Fin 3) : Pair → ℂ := Pi.single ((u, v₁), (v₂, w)) (1 : ℂ)

/-- Cartan basis vectors of `sl₃(V)` at `(u, w)`. -/
def vecH1 (u w : Fin 3) : Pair → ℂ := stdE u 0 0 w - stdE u 1 1 w
def vecH2 (u w : Fin 3) : Pair → ℂ := stdE u 1 1 w - stdE u 2 2 w

/-- `M₃(C^*) = span{matMulSliceC s}` (the `9`-dimensional trace subspace). -/
def m3Subspace : Submodule ℂ (Pair → ℂ) := Submodule.span ℂ (Set.range matMulSliceC)

/-- Traceless subspace `U ⊗ sl₃(V) ⊗ W^*` (the `72`-dimensional complement to `M₃`). -/
def slSubspace : Submodule ℂ (Pair → ℂ) where
  carrier := {v | ∀ u w : Fin 3, v ((u, 0), (0, w)) + v ((u, 1), (1, w)) + v ((u, 2), (2, w)) = 0}
  add_mem' ha hb u w := by simp only [Pi.add_apply]; linear_combination ha u w + hb u w
  zero_mem' _ _ := by simp
  smul_mem' c _ ha u w := by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * ha u w

/-- The `63` weight spaces `W_{u, s, w} ⊆ slSubspace` (`s : Fin 7` matching `SL_WTS`):
- `s = 0`: `top = (1, 0, -1)` → `e_{(u, 2), (0, w)}`
- `s = 1`: `a1  = (1, -1, 0)` → `e_{(u, 1), (0, w)}`
- `s = 2`: `a2  = (0, 1, -1)` → `e_{(u, 2), (1, w)}`
- `s = 3`: `z   = (0, 0, 0)`  → `span{vecH1 u w, vecH2 u w}` (2-dim)
- `s = 4`: `ma1 = (-1, 1, 0)` → `e_{(u, 0), (1, w)}`
- `s = 5`: `ma2 = (0, -1, 1)` → `e_{(u, 1), (2, w)}`
- `s = 6`: `bot = (-1, 0, 1)` → `e_{(u, 0), (2, w)}` -/
def wtSpace (u : Fin 3) (s : Fin 7) (w : Fin 3) : Submodule ℂ (Pair → ℂ) :=
  match s.1 with
  | 0 => Submodule.span ℂ {stdE u 2 0 w}
  | 1 => Submodule.span ℂ {stdE u 1 0 w}
  | 2 => Submodule.span ℂ {stdE u 2 1 w}
  | 3 => Submodule.span ℂ {vecH1 u w, vecH2 u w}
  | 4 => Submodule.span ℂ {stdE u 0 1 w}
  | 5 => Submodule.span ℂ {stdE u 1 2 w}
  | _ => Submodule.span ℂ {stdE u 0 2 w}

/-- Weight projection onto `wtSpace u s w` (`0` on `M₃` and on all other weight spaces). -/
def wtProj (u : Fin 3) (s : Fin 7) (w : Fin 3) : (Pair → ℂ) →ₗ[ℂ] (Pair → ℂ) where
  toFun v :=
    match s.1 with
    | 0 => v ((u, 2), (0, w)) • stdE u 2 0 w
    | 1 => v ((u, 1), (0, w)) • stdE u 1 0 w
    | 2 => v ((u, 2), (1, w)) • stdE u 2 1 w
    | 3 =>
      let tr := (v ((u, 0), (0, w)) + v ((u, 1), (1, w)) + v ((u, 2), (2, w))) / 3
      (v ((u, 0), (0, w)) - tr) • vecH1 u w + (tr - v ((u, 2), (2, w))) • vecH2 u w
    | 4 => v ((u, 0), (1, w)) • stdE u 0 1 w
    | 5 => v ((u, 1), (2, w)) • stdE u 1 2 w
    | _ => v ((u, 0), (2, w)) • stdE u 0 2 w
  map_add' x y := by
    fin_cases s <;> (simp [Pi.add_apply, add_smul, sub_smul, add_div]; try module)
  map_smul' c x := by
    fin_cases s <;> (simp [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add]; try module)

/-- Trace projection onto `M₃`. -/
def m3Proj : (Pair → ℂ) →ₗ[ℂ] (Pair → ℂ) where
  toFun v := ∑ u : Fin 3, ∑ w : Fin 3,
    ((v ((u, 0), (0, w)) + v ((u, 1), (1, w)) + v ((u, 2), (2, w))) / 3) • matMulSliceC (w, u)
  map_add' x y := by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    rw [← add_smul]; congr 1; ring
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    rw [smul_smul]; congr 1; ring

lemma wtProj_mem_wtSpace (u : Fin 3) (s : Fin 7) (w : Fin 3) (v : Pair → ℂ) :
    wtProj u s w v ∈ wtSpace u s w := by
  fin_cases s
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

lemma wtSpace_le_slSubspace (u : Fin 3) (s : Fin 7) (w : Fin 3) :
    wtSpace u s w ≤ slSubspace := by
  fin_cases s <;> simp only [wtSpace, Submodule.span_le]
  · rintro _ rfl u' w'; simp [stdE]
  · rintro _ rfl u' w'; simp [stdE]
  · rintro _ rfl u' w'; simp [stdE]
  · rintro _ (rfl | rfl) u' w'
    · by_cases hu : u' = u <;> by_cases hw : w' = w <;> simp [vecH1, stdE, hu, hw]
    · by_cases hu : u' = u <;> by_cases hw : w' = w <;> simp [vecH2, stdE, hu, hw]
  · rintro _ rfl u' w'; simp [stdE]
  · rintro _ rfl u' w'; simp [stdE]
  · rintro _ rfl u' w'; simp [stdE]

lemma m3Proj_mem_m3Subspace (v : Pair → ℂ) : m3Proj v ∈ m3Subspace := by
  change (∑ u : Fin 3, ∑ w : Fin 3,
      ((v ((u, 0), (0, w)) + v ((u, 1), (1, w)) + v ((u, 2), (2, w))) / 3) •
        matMulSliceC (w, u)) ∈ m3Subspace
  exact Submodule.sum_mem m3Subspace fun u _ => Submodule.sum_mem m3Subspace fun w _ =>
    Submodule.smul_mem m3Subspace _ (Submodule.subset_span (Set.mem_range.mpr ⟨(w, u), rfl⟩))

/-- Complete resolution of the identity: `v = m3Proj v + ∑_{u, s, w} wtProj u s w v`. -/
lemma sum_wtProj_add_m3Proj (v : Pair → ℂ) :
    m3Proj v + ∑ u : Fin 3, ∑ s : Fin 7, ∑ w : Fin 3, wtProj u s w v = v := by
  ext ⟨⟨u₀, v₁⟩, ⟨v₂, w₀⟩⟩
  simp only [Pi.add_apply, Finset.sum_apply]
  have hm3 : m3Proj v ((u₀, v₁), (v₂, w₀)) =
      if v₁ = v₂ then (v ((u₀, 0), 0, w₀) + v ((u₀, 1), 1, w₀) + v ((u₀, 2), 2, w₀)) / 3 else 0 := by
    simp only [m3Proj, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      matMulSliceC, OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul]
    rw [Finset.sum_eq_single u₀]
    · rw [Finset.sum_eq_single w₀]
      · by_cases h : v₁ = v₂ <;> simp [h]
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ w₀) h
    · intro b _ hb; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hb]
    · intro h; exact absurd (Finset.mem_univ u₀) h
  have hwt : (∑ u : Fin 3, ∑ s : Fin 7, ∑ w : Fin 3, wtProj u s w v ((u₀, v₁), (v₂, w₀))) =
      ∑ s : Fin 7, wtProj u₀ s w₀ v ((u₀, v₁), (v₂, w₀)) := by
    rw [Finset.sum_eq_single u₀]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single w₀]
      · intro w _ hw; fin_cases s <;> simp [wtProj, vecH1, vecH2, stdE, hw.symm]
      · intro h; exact absurd (Finset.mem_univ w₀) h
    · intro u _ hu; refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun w _ => ?_
      fin_cases s <;> simp [wtProj, vecH1, vecH2, stdE, hu.symm]
    · intro h; exact absurd (Finset.mem_univ u₀) h
  rw [hm3, hwt]
  fin_cases v₁ <;> fin_cases v₂ <;>
    (simp [Fin.sum_univ_seven, wtProj, vecH1, vecH2, stdE]; try ring)

lemma wtProj_eq_self_of_mem {u : Fin 3} {s : Fin 7} {w : Fin 3} {v : Pair → ℂ} (hv : v ∈ wtSpace u s w) :
    wtProj u s w v = v := by
  fin_cases s
  · simp only [wtSpace, Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    ext ⟨⟨u', v₁⟩, ⟨v₂, w'⟩⟩; simp [wtProj, stdE]
  · simp only [wtSpace, Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    ext ⟨⟨u', v₁⟩, ⟨v₂, w'⟩⟩; simp [wtProj, stdE]
  · simp only [wtSpace, Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    ext ⟨⟨u', v₁⟩, ⟨v₂, w'⟩⟩; simp [wtProj, stdE]
  · simp only [wtSpace, Submodule.mem_span_pair] at hv; rcases hv with ⟨a, b, rfl⟩
    ext ⟨⟨u', v₁⟩, ⟨v₂, w'⟩⟩
    by_cases hu : u' = u <;> by_cases hw : w' = w
    · subst hu; subst hw
      fin_cases v₁ <;> fin_cases v₂ <;> (simp [wtProj, vecH1, vecH2, stdE]; try ring)
    · simp [wtProj, vecH1, vecH2, stdE, hu, hw]
    · simp [wtProj, vecH1, vecH2, stdE, hu, hw]
    · simp [wtProj, vecH1, vecH2, stdE, hu, hw]
  · simp only [wtSpace, Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    ext ⟨⟨u', v₁⟩, ⟨v₂, w'⟩⟩; simp [wtProj, stdE]
  · simp only [wtSpace, Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    ext ⟨⟨u', v₁⟩, ⟨v₂, w'⟩⟩; simp [wtProj, stdE]
  · simp only [wtSpace, Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    ext ⟨⟨u', v₁⟩, ⟨v₂, w'⟩⟩; simp [wtProj, stdE]

lemma wtProj_eq_zero_of_ne {u u' : Fin 3} {s s' : Fin 7} {w w' : Fin 3}
    (hne : (u, s, w) ≠ (u', s', w')) {v : Pair → ℂ} (hv : v ∈ wtSpace u' s' w') :
    wtProj u s w v = 0 := by
  have hneq : s = s' → ¬ (u = u' ∧ w = w') := fun hs ⟨hu, hw⟩ => hne (by simp [hu, hs, hw])
  fin_cases s'
  · simp only [wtSpace, Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    fin_cases s <;> ext ⟨⟨x, y⟩, ⟨z, t⟩⟩ <;> simp [wtProj, vecH1, vecH2, stdE]
    · by_cases hu : u = u' <;> by_cases hw : w = w'
      · exact absurd ⟨hu, hw⟩ (hneq rfl)
      · simp [hu, hw]
      · simp [hu, hw]
      · simp [hu, hw]
  · simp only [wtSpace, Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    fin_cases s <;> ext ⟨⟨x, y⟩, ⟨z, t⟩⟩ <;> simp [wtProj, vecH1, vecH2, stdE]
    · by_cases hu : u = u' <;> by_cases hw : w = w'
      · exact absurd ⟨hu, hw⟩ (hneq rfl)
      · simp [hu, hw]
      · simp [hu, hw]
      · simp [hu, hw]
  · simp only [wtSpace, Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    fin_cases s <;> ext ⟨⟨x, y⟩, ⟨z, t⟩⟩ <;> simp [wtProj, vecH1, vecH2, stdE]
    · by_cases hu : u = u' <;> by_cases hw : w = w'
      · exact absurd ⟨hu, hw⟩ (hneq rfl)
      · simp [hu, hw]
      · simp [hu, hw]
      · simp [hu, hw]
  · simp only [wtSpace, Submodule.mem_span_pair] at hv; rcases hv with ⟨a, b, rfl⟩
    fin_cases s <;> ext ⟨⟨x, y⟩, ⟨z, t⟩⟩ <;> simp [wtProj, vecH1, vecH2, stdE]
    · by_cases hu : u = u' <;> by_cases hw : w = w'
      · exact absurd ⟨hu, hw⟩ (hneq rfl)
      · simp [hu, hw]
      · simp [hu, hw]
      · simp [hu, hw]
  · simp only [wtSpace, Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    fin_cases s <;> ext ⟨⟨x, y⟩, ⟨z, t⟩⟩ <;> simp [wtProj, vecH1, vecH2, stdE]
    · by_cases hu : u = u' <;> by_cases hw : w = w'
      · exact absurd ⟨hu, hw⟩ (hneq rfl)
      · simp [hu, hw]
      · simp [hu, hw]
      · simp [hu, hw]
  · simp only [wtSpace, Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    fin_cases s <;> ext ⟨⟨x, y⟩, ⟨z, t⟩⟩ <;> simp [wtProj, vecH1, vecH2, stdE]
    · by_cases hu : u = u' <;> by_cases hw : w = w'
      · exact absurd ⟨hu, hw⟩ (hneq rfl)
      · simp [hu, hw]
      · simp [hu, hw]
      · simp [hu, hw]
  · simp only [wtSpace, Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    fin_cases s <;> ext ⟨⟨x, y⟩, ⟨z, t⟩⟩ <;> simp [wtProj, vecH1, vecH2, stdE]
    · by_cases hu : u = u' <;> by_cases hw : w = w'
      · exact absurd ⟨hu, hw⟩ (hneq rfl)
      · simp [hu, hw]
      · simp [hu, hw]
      · simp [hu, hw]

/-- Diagonal action on `Pair → ℂ`: explicit eigenvalue formula! -/
lemma act110_diagU (k : Fin 3) (c : ℂ) (hc : c ≠ 0) (v : Pair → ℂ) (u v₁ v₂ w : Fin 3) :
    act110 (diagGL k c hc, 1, 1) v ((u, v₁), (v₂, w)) = (if u = k then c else 1) * v ((u, v₁), (v₂, w)) := by
  simp only [act110, actPair, diagGL, diagMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v₁]
    · rw [Finset.sum_eq_single v₂]
      · rw [Finset.sum_eq_single w]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ w) h
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ v₂) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ v₁) h
  · intro b _ hb; simp [hb.symm]
  · intro h; exact absurd (Finset.mem_univ u) h

lemma act110_diagW (k : Fin 3) (c : ℂ) (hc : c ≠ 0) (v : Pair → ℂ) (u v₁ v₂ w : Fin 3) :
    act110 (1, 1, diagGL k c hc) v ((u, v₁), (v₂, w)) = (if w = k then c⁻¹ else 1) * v ((u, v₁), (v₂, w)) := by
  simp only [act110, actPair, diagGL, diagMat, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v₁]
    · rw [Finset.sum_eq_single v₂]
      · rw [Finset.sum_eq_single w]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ w) h
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ v₂) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ v₁) h
  · intro b _ hb; simp [hb.symm]
  · intro h; exact absurd (Finset.mem_univ u) h

lemma act110_diagV (k : Fin 3) (c : ℂ) (hc : c ≠ 0) (v : Pair → ℂ) (u v₁ v₂ w : Fin 3) :
    act110 (1, diagGL k c hc, 1) v ((u, v₁), (v₂, w)) =
    ((if v₁ = k then c⁻¹ else 1) * (if v₂ = k then c else 1)) * v ((u, v₁), (v₂, w)) := by
  simp only [act110, actPair, diagGL, diagMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v₁]
    · rw [Finset.sum_eq_single v₂]
      · rw [Finset.sum_eq_single w]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ w) h
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ v₂) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ v₁) h
  · intro b _ hb; simp [hb.symm]
  · intro h; exact absurd (Finset.mem_univ u) h

/-- Every `B₃ × B₃ × B₃`-invariant subspace `E` containing `matMulSliceC` is closed under every `wtProj u s w`! -/
lemma wtProj_mem_of_borel {E : Submodule ℂ (Pair → ℂ)} (hE : IsBorelApolar110 E)
    (u : Fin 3) (s : Fin 7) (w : Fin 3) {v : Pair → ℂ} (hv : v ∈ E) :
    wtProj u s w v ∈ E := by
  have hDU : ∀ (k : Fin 3) (c : ℂ) (hc : c ≠ 0) {x : Pair → ℂ}, x ∈ E → act110 (diagGL k c hc, 1, 1) x ∈ E :=
    fun k c hc x hx => hE.borel (diagGL k c hc) 1 1 (fun i j hij => by simp [diagGL, diagMat, hij.ne'])
      (fun i j hij => by simp [hij.ne']) (fun i j hij => by simp [hij.ne']) ⟨x, hx, rfl⟩
  have hDW : ∀ (k : Fin 3) (c : ℂ) (hc : c ≠ 0) {x : Pair → ℂ}, x ∈ E → act110 (1, 1, diagGL k c hc) x ∈ E :=
    fun k c hc x hx => hE.borel 1 1 (diagGL k c hc) (fun i j hij => by simp [hij.ne'])
      (fun i j hij => by simp [hij.ne']) (fun i j hij => by simp [diagGL, diagMat, hij.ne']) ⟨x, hx, rfl⟩
  have hDV : ∀ (k : Fin 3) (c : ℂ) (hc : c ≠ 0) {x : Pair → ℂ}, x ∈ E → act110 (1, diagGL k c hc, 1) x ∈ E :=
    fun k c hc x hx => hE.borel 1 (diagGL k c hc) 1 (fun i j hij => by simp [hij.ne'])
      (fun i j hij => by simp [diagGL, diagMat, hij.ne']) (fun i j hij => by simp [hij.ne']) ⟨x, hx, rfl⟩
  -- Project onto fixed `u`: `v1 := D_U(u, 2) v - v ∈ E`
  let v1 : Pair → ℂ := act110 (diagGL u 2 (by norm_num), 1, 1) v - v
  have hv1 : v1 ∈ E := E.sub_mem (hDU u 2 (by norm_num) hv) hv
  have hv1_eq : ∀ u' v₁ v₂ w', v1 ((u', v₁), (v₂, w')) = if u' = u then v ((u, v₁), (v₂, w')) else 0 := by
    intro u' v₁ v₂ w'; dsimp only [v1]; rw [Pi.sub_apply, act110_diagU]
    by_cases hu : u' = u
    · subst hu; simp; ring
    · simp [hu]
  -- Project onto fixed `w`: `v2 := D_W(w, 2⁻¹) v1 - v1 ∈ E`
  let v2 : Pair → ℂ := act110 (1, 1, diagGL w (2⁻¹) (by norm_num)) v1 - v1
  have hv2 : v2 ∈ E := E.sub_mem (hDW w (2⁻¹) (by norm_num) hv1) hv1
  have hv2_eq : ∀ u' v₁ v₂ w', v2 ((u', v₁), (v₂, w')) =
      if u' = u ∧ w' = w then v ((u, v₁), (v₂, w)) else 0 := by
    intro u' v₁ v₂ w'; dsimp only [v2]; rw [Pi.sub_apply, act110_diagW, hv1_eq]
    by_cases hu : u' = u <;> by_cases hw : w' = w
    · subst hu; subst hw; simp; ring
    · simp [hu, hw]
    · simp [hu, hw]
    · simp [hu, hw]
  -- 3-eigenvalue projectors on `V` for coordinate `k`:
  -- `P_pos k x`: keeps `v₂ = k ∧ v₁ ≠ k` (eigenvalue 2 under `D_V(k, 2)`)
  -- `P_neg k x`: keeps `v₁ = k ∧ v₂ ≠ k` (eigenvalue 1/2 under `D_V(k, 2)`)
  -- `P_zer k x`: keeps `(v₁ = k ↔ v₂ = k)` (eigenvalue 1 under `D_V(k, 2)`)
  let Ppos (k : Fin 3) (x : Pair → ℂ) : Pair → ℂ :=
    (2 / 3 : ℂ) • act110 (1, diagGL k 4 (by norm_num), 1) x -
    (1 : ℂ) • act110 (1, diagGL k 2 (by norm_num), 1) x +
    (1 / 3 : ℂ) • x
  let Pneg (k : Fin 3) (x : Pair → ℂ) : Pair → ℂ :=
    (4 / 3 : ℂ) • act110 (1, diagGL k 4 (by norm_num), 1) x -
    (4 : ℂ) • act110 (1, diagGL k 2 (by norm_num), 1) x +
    (8 / 3 : ℂ) • x
  let Pzer (k : Fin 3) (x : Pair → ℂ) : Pair → ℂ := x - Ppos k x - Pneg k x
  have hPpos_mem : ∀ k {x}, x ∈ E → Ppos k x ∈ E := fun k x hx =>
    E.add_mem (E.sub_mem (E.smul_mem _ (hDV k 4 (by norm_num) hx)) (E.smul_mem _ (hDV k 2 (by norm_num) hx))) (E.smul_mem _ hx)
  have hPneg_mem : ∀ k {x}, x ∈ E → Pneg k x ∈ E := fun k x hx =>
    E.add_mem (E.sub_mem (E.smul_mem _ (hDV k 4 (by norm_num) hx)) (E.smul_mem _ (hDV k 2 (by norm_num) hx))) (E.smul_mem _ hx)
  have hPzer_mem : ∀ k {x}, x ∈ E → Pzer k x ∈ E := fun k x hx =>
    E.sub_mem (E.sub_mem hx (hPpos_mem k hx)) (hPneg_mem k hx)
  have hPpos_eq : ∀ k x u' v₁ v₂ w', Ppos k x ((u', v₁), (v₂, w')) =
      if v₁ ≠ k ∧ v₂ = k then x ((u', v₁), (v₂, w')) else 0 := fun k x u' v₁ v₂ w' => by
    simp only [Ppos, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, act110_diagV]
    by_cases h1 : v₁ = k <;> by_cases h2 : v₂ = k <;> simp [h1, h2] <;> ring
  have hPneg_eq : ∀ k x u' v₁ v₂ w', Pneg k x ((u', v₁), (v₂, w')) =
      if v₁ = k ∧ v₂ ≠ k then x ((u', v₁), (v₂, w')) else 0 := fun k x u' v₁ v₂ w' => by
    simp only [Pneg, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, act110_diagV]
    by_cases h1 : v₁ = k <;> by_cases h2 : v₂ = k <;> simp [h1, h2] <;> ring
  have hPzer_eq : ∀ k x u' v₁ v₂ w', Pzer k x ((u', v₁), (v₂, w')) =
      if (v₁ = k ↔ v₂ = k) then x ((u', v₁), (v₂, w')) else 0 := fun k x u' v₁ v₂ w' => by
    simp only [Pzer, Pi.sub_apply, hPpos_eq, hPneg_eq]
    by_cases h1 : v₁ = k <;> by_cases h2 : v₂ = k <;> simp [h1, h2]
  -- Now extract each of the 7 weight spaces `s = 0..6` directly!
  fin_cases s
  · -- s = 0: `(v₁, v₂) = (2, 0)` = `Ppos 0 (Pneg 2 v2)`
    have hmem : Ppos 0 (Pneg 2 v2) ∈ E := hPpos_mem 0 (hPneg_mem 2 hv2)
    have heq : Ppos 0 (Pneg 2 v2) = wtProj u 0 w v := by
      ext ⟨⟨u', v₁⟩, ⟨v₂, w'⟩⟩
      rw [hPpos_eq, hPneg_eq, hv2_eq]
      by_cases hu : u' = u <;> by_cases hw : w' = w
      · subst hu; subst hw; fin_cases v₁ <;> fin_cases v₂ <;> simp [wtProj, stdE]
      · simp [wtProj, stdE, hu, hw]
      · simp [wtProj, stdE, hu, hw]
      · simp [wtProj, stdE, hu, hw]
    exact heq ▸ hmem
  · -- s = 1: `(v₁, v₂) = (1, 0)` = `Ppos 0 (Pneg 1 v2)`
    have hmem : Ppos 0 (Pneg 1 v2) ∈ E := hPpos_mem 0 (hPneg_mem 1 hv2)
    have heq : Ppos 0 (Pneg 1 v2) = wtProj u 1 w v := by
      ext ⟨⟨u', v₁⟩, ⟨v₂, w'⟩⟩
      rw [hPpos_eq, hPneg_eq, hv2_eq]
      by_cases hu : u' = u <;> by_cases hw : w' = w
      · subst hu; subst hw; fin_cases v₁ <;> fin_cases v₂ <;> simp [wtProj, stdE]
      · simp [wtProj, stdE, hu, hw]
      · simp [wtProj, stdE, hu, hw]
      · simp [wtProj, stdE, hu, hw]
    exact heq ▸ hmem
  · -- s = 2: `(v₁, v₂) = (2, 1)` = `Ppos 1 (Pneg 2 v2)`
    have hmem : Ppos 1 (Pneg 2 v2) ∈ E := hPpos_mem 1 (hPneg_mem 2 hv2)
    have heq : Ppos 1 (Pneg 2 v2) = wtProj u 2 w v := by
      ext ⟨⟨u', v₁⟩, ⟨v₂, w'⟩⟩
      rw [hPpos_eq, hPneg_eq, hv2_eq]
      by_cases hu : u' = u <;> by_cases hw : w' = w
      · subst hu; subst hw; fin_cases v₁ <;> fin_cases v₂ <;> simp [wtProj, stdE]
      · simp [wtProj, stdE, hu, hw]
      · simp [wtProj, stdE, hu, hw]
      · simp [wtProj, stdE, hu, hw]
    exact heq ▸ hmem
  · -- s = 3: `v₁ = v₂` = `Pzer 0 (Pzer 1 v2)` minus `tr • matMulSliceC (w, u)`!
    let tr : ℂ := (v ((u, 0), (0, w)) + v ((u, 1), (1, w)) + v ((u, 2), (2, w))) / 3
    have hmem : Pzer 0 (Pzer 1 v2) - tr • matMulSliceC (w, u) ∈ E :=
      E.sub_mem (hPzer_mem 0 (hPzer_mem 1 hv2)) (E.smul_mem tr (hE.slices (w, u)))
    have heq : Pzer 0 (Pzer 1 v2) - tr • matMulSliceC (w, u) = wtProj u 3 w v := by
      ext ⟨⟨u', v₁⟩, ⟨v₂, w'⟩⟩
      rw [Pi.sub_apply, hPzer_eq, hPzer_eq, hv2_eq]
      by_cases hu : u' = u <;> by_cases hw : w' = w
      · subst hu; subst hw
        fin_cases v₁ <;> fin_cases v₂ <;>
          (simp [wtProj, vecH1, vecH2, stdE, matMulSliceC,
            OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul, tr]; try ring)
      · simp [wtProj, vecH1, vecH2, stdE, matMulSliceC,
          OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul, hu, hw]
      · simp [wtProj, vecH1, vecH2, stdE, matMulSliceC,
          OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul, hu, hw, Ne.symm hu]
      · simp [wtProj, vecH1, vecH2, stdE, matMulSliceC,
          OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul, hu, hw, Ne.symm hu]
    exact heq ▸ hmem
  · -- s = 4: `(v₁, v₂) = (0, 1)` = `Ppos 1 (Pneg 0 v2)`
    have hmem : Ppos 1 (Pneg 0 v2) ∈ E := hPpos_mem 1 (hPneg_mem 0 hv2)
    have heq : Ppos 1 (Pneg 0 v2) = wtProj u 4 w v := by
      ext ⟨⟨u', v₁⟩, ⟨v₂, w'⟩⟩
      rw [hPpos_eq, hPneg_eq, hv2_eq]
      by_cases hu : u' = u <;> by_cases hw : w' = w
      · subst hu; subst hw; fin_cases v₁ <;> fin_cases v₂ <;> simp [wtProj, stdE]
      · simp [wtProj, stdE, hu, hw]
      · simp [wtProj, stdE, hu, hw]
      · simp [wtProj, stdE, hu, hw]
    exact heq ▸ hmem
  · -- s = 5: `(v₁, v₂) = (1, 2)` = `Ppos 2 (Pneg 1 v2)`
    have hmem : Ppos 2 (Pneg 1 v2) ∈ E := hPpos_mem 2 (hPneg_mem 1 hv2)
    have heq : Ppos 2 (Pneg 1 v2) = wtProj u 5 w v := by
      ext ⟨⟨u', v₁⟩, ⟨v₂, w'⟩⟩
      rw [hPpos_eq, hPneg_eq, hv2_eq]
      by_cases hu : u' = u <;> by_cases hw : w' = w
      · subst hu; subst hw; fin_cases v₁ <;> fin_cases v₂ <;> simp [wtProj, stdE]
      · simp [wtProj, stdE, hu, hw]
      · simp [wtProj, stdE, hu, hw]
      · simp [wtProj, stdE, hu, hw]
    exact heq ▸ hmem
  · -- s = 6: `(v₁, v₂) = (0, 2)` = `Ppos 2 (Pneg 0 v2)`
    have hmem : Ppos 2 (Pneg 0 v2) ∈ E := hPpos_mem 2 (hPneg_mem 0 hv2)
    have heq : Ppos 2 (Pneg 0 v2) = wtProj u 6 w v := by
      ext ⟨⟨u', v₁⟩, ⟨v₂, w'⟩⟩
      rw [hPpos_eq, hPneg_eq, hv2_eq]
      by_cases hu : u' = u <;> by_cases hw : w' = w
      · subst hu; subst hw; fin_cases v₁ <;> fin_cases v₂ <;> simp [wtProj, stdE]
      · simp [wtProj, stdE, hu, hw]
      · simp [wtProj, stdE, hu, hw]
      · simp [wtProj, stdE, hu, hw]
    exact heq ▸ hmem

/-- Weight-dimension function `wtDim E id = finrank (E ⊓ wtSpace u s w)` for `id = (u * 7 + s) * 3 + w`. -/
def wtDim (E : Submodule ℂ (Pair → ℂ)) (id : Nat) : Nat :=
  if h : id < 63 then
    Module.finrank ℂ (E ⊓ wtSpace ⟨id / 21, by omega⟩ ⟨(id % 21) / 3, by omega⟩ ⟨id % 3, by omega⟩ : Submodule ℂ (Pair → ℂ))
  else 0

lemma finrank_m3Subspace : Module.finrank ℂ m3Subspace = 9 := by
  have hli : LinearIndependent ℂ matMulSliceC := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ⟨w, u⟩
    have h := congrFun hc ((u, 0), (0, w))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matMulSliceC,
      OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul, Pi.zero_apply] at h
    rw [Finset.sum_eq_single (w, u)] at h
    · simpa using h
    · rintro ⟨w', u'⟩ _ hne
      simp only [true_and, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
      intro ⟨hw, hu⟩; exact absurd (Prod.ext hw.symm hu) hne
    · intro hm; exact absurd (Finset.mem_univ (w, u)) hm
  unfold m3Subspace
  rw [finrank_span_eq_card hli]
  decide

lemma m3Subspace_inf_slSubspace : (m3Subspace ⊓ slSubspace : Submodule ℂ (Pair → ℂ)) = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨hm3, hsl⟩
  change v ∈ Submodule.span ℂ (Set.range matMulSliceC) at hm3
  rw [Submodule.mem_span_range_iff_exists_fun] at hm3
  rcases hm3 with ⟨c, rfl⟩
  ext ⟨⟨u, v₁⟩, ⟨v₂, w⟩⟩
  have htr := hsl u w
  have heval : ∀ v' : Fin 3, (∑ s : Idx, c s • matMulSliceC s) ((u, v'), (v', w)) = c (w, u) := fun v' => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matMulSliceC,
      OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul]
    rw [Finset.sum_eq_single (w, u)]
    · simp
    · rintro ⟨w', u'⟩ _ hne
      by_cases hc : w = w' ∧ u' = u
      · exact absurd (Prod.ext hc.1.symm hc.2) hne
      · simp [hc]
    · intro hm; exact absurd (Finset.mem_univ (w, u)) hm
  rw [heval 0, heval 1, heval 2] at htr
  have hc0 : c (w, u) = 0 := by
    have : (3 : ℂ) * c (w, u) = 0 := by linear_combination htr
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  by_cases hv : v₁ = v₂
  · subst hv; rw [heval v₁, hc0]; rfl
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matMulSliceC,
      OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul, Pi.zero_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [hv]

/-- For `IsBorelApolar110 E`, the sum of the `63` weight dimensions `wtDim E` equals `7`! -/
lemma sum_wtDim_eq_seven {E : Submodule ℂ (Pair → ℂ)} (hE : IsBorelApolar110 E) :
    ((List.range 63).map (wtDim E)).sum = 7 := by
  -- Step 1: `E = m3Subspace ⊔ ⨆ (u, s, w), (E ⊓ wtSpace u s w)` as an internal direct sum!
  let F : Fin 3 × Fin 7 × Fin 3 → Submodule ℂ (Pair → ℂ) := fun p => E ⊓ wtSpace p.1 p.2.1 p.2.2
  have hF_indep : iSupIndep F := by
    rw [iSupIndep_def]
    intro p
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    have hproj1 : wtProj p.1 p.2.1 p.2.2 v = v := wtProj_eq_self_of_mem hv1.2
    have hproj2 : wtProj p.1 p.2.1 p.2.2 v = 0 := by
      have hker : (⨆ q ≠ p, F q) ≤ LinearMap.ker (wtProj p.1 p.2.1 p.2.2) := by
        rw [iSup_le_iff]; intro q; rw [iSup_le_iff]; intro hqp x hx
        exact wtProj_eq_zero_of_ne (Ne.symm hqp) hx.2
      exact hker hv2
    rw [← hproj1, hproj2]
  have hsup_eq : (m3Subspace ⊔ ⨆ p : Fin 3 × Fin 7 × Fin 3, F p) = E := by
    apply le_antisymm
    · refine sup_le ?_ (iSup_le fun _ => inf_le_left)
      rw [m3Subspace, Submodule.span_le]; rintro _ ⟨s, rfl⟩; exact hE.slices s
    · intro v hv
      rw [← sum_wtProj_add_m3Proj v]
      refine Submodule.add_mem _ (Submodule.mem_sup_left (m3Proj_mem_m3Subspace v))
        (Submodule.mem_sup_right ?_)
      refine Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun s _ => Submodule.sum_mem _ fun w _ => ?_
      exact Submodule.mem_iSup_of_mem (u, s, w) ⟨wtProj_mem_of_borel hE u s w hv, wtProj_mem_wtSpace u s w v⟩
  have hdisj : Disjoint m3Subspace (⨆ p : Fin 3 × Fin 7 × Fin 3, F p) := by
    have hle : (⨆ p : Fin 3 × Fin 7 × Fin 3, F p) ≤ slSubspace :=
      iSup_le fun p => inf_le_right.trans (wtSpace_le_slSubspace p.1 p.2.1 p.2.2)
    rw [disjoint_iff]
    exact eq_bot_iff.mpr ((inf_le_inf_left _ hle).trans (le_of_eq m3Subspace_inf_slSubspace))
  have hfin_sup : ∀ s : Finset (Fin 3 × Fin 7 × Fin 3),
      Module.finrank ℂ (s.sup F : Submodule ℂ (Pair → ℂ)) = ∑ p ∈ s, Module.finrank ℂ (F p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      have hdisj_a : Disjoint (F a) (s.sup F) := by
        refine (iSupIndep_def.mp hF_indep a).mono_right ?_
        refine Finset.sup_le fun p hp => le_iSup₂_of_le p (fun h => ha (h ▸ hp)) le_rfl
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (F a) (s.sup F)
      rw [disjoint_iff.mp hdisj_a, finrank_bot, add_zero, ih] at hadd
      exact hadd
  have hdim_sum : Module.finrank ℂ m3Subspace + ∑ p : Fin 3 × Fin 7 × Fin 3, Module.finrank ℂ (F p) = 16 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq m3Subspace (⨆ p : Fin 3 × Fin 7 × Fin 3, F p)
    rw [hsup_eq, hE.dim, disjoint_iff.mp hdisj, finrank_bot, add_zero] at h1
    have hsup_eq' : (Finset.univ : Finset (Fin 3 × Fin 7 × Fin 3)).sup F = ⨆ p, F p :=
      le_antisymm (Finset.sup_le fun p _ => le_iSup F p) (iSup_le fun p => Finset.le_sup (Finset.mem_univ p))
    have h2 : Module.finrank ℂ (⨆ p : Fin 3 × Fin 7 × Fin 3, F p : Submodule ℂ (Pair → ℂ)) =
        ∑ p : Fin 3 × Fin 7 × Fin 3, Module.finrank ℂ (F p) := by
      rw [← hsup_eq']; exact hfin_sup Finset.univ
    rw [← h2]; exact h1.symm
  rw [finrank_m3Subspace] at hdim_sum
  have hsum7 : ∑ p : Fin 3 × Fin 7 × Fin 3, Module.finrank ℂ (F p) = 7 := by omega
  have hlist : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ id : Fin n, f id.1 := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Fin.sum_univ_castSucc, ih]; simp
  rw [hlist 63 (wtDim E)]
  let e : Fin 63 ≃ Fin 3 × Fin 7 × Fin 3 :=
    { toFun := fun id => (⟨id.1 / 21, by omega⟩, ⟨(id.1 % 21) / 3, by omega⟩, ⟨id.1 % 3, by omega⟩)
      invFun := fun p => ⟨(p.1.1 * 7 + p.2.1.1) * 3 + p.2.2.1, by omega⟩
      left_inv := fun id => Fin.ext (by dsimp; omega)
      right_inv := fun ⟨u, s, w⟩ => by
        refine Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))) }
  rw [← hsum7, ← Equiv.sum_comp e (fun p => Module.finrank ℂ (F p))]
  refine Finset.sum_congr rfl fun id _ => ?_
  simp [wtDim, id.2, e, F]

/-! ### Part 3: Unipotent Raising Operators, `IsValidProfile`, and Exact Basis Classification -/

lemma isUpperTri_one : IsUpperTri (1 : GL3).1 := fun i j hij => by
  simp [ne_of_gt hij]

lemma unipGL_isUpperTri {a b : Fin 3} (hab : a < b) (c : ℂ) :
    IsUpperTri (unipGL a b (ne_of_lt hab) c).1 := by
  intro i j hij
  have hne : i ≠ j := ne_of_gt hij
  have hnot : ¬ (i = a ∧ j = b) := fun ⟨hi, hj⟩ => by omega
  simp [unipGL, unipMat, hne, hnot]

/-- `U`-raising operator `X_U(a, b) = act110(unip(a,b,1), 1, 1) - id` for `a < b`. -/
def raiseU (a b : Fin 3) (hab : a < b) : (Pair → ℂ) →ₗ[ℂ] (Pair → ℂ) :=
  act110 (unipGL a b (ne_of_lt hab) 1, 1, 1) - LinearMap.id

lemma raiseU_apply {a b : Fin 3} (hab : a < b) (v : Pair → ℂ) (u v₁ v₂ w : Fin 3) :
    raiseU a b hab v ((u, v₁), (v₂, w)) = if u = a then v ((b, v₁), (v₂, w)) else 0 := by
  have hact : act110 (unipGL a b (ne_of_lt hab) 1, 1, 1) v ((u, v₁), (v₂, w)) =
      v ((u, v₁), (v₂, w)) + if u = a then v ((b, v₁), (v₂, w)) else 0 := by
    simp only [act110, actPair, unipGL, unipMat, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, inv_one, Units.val_one]
    have hinner : ∀ u' : Fin 3,
        (∑ v₁' : Fin 3, ∑ v₂' : Fin 3, ∑ w' : Fin 3,
          ((if u = u' then (1 : ℂ) else 0) + (if u = a ∧ u' = b then 1 else 0)) *
          (if v₁' = v₁ then 1 else 0) * (if v₂ = v₂' then 1 else 0) * (if w' = w then 1 else 0) *
          v ((u', v₁'), (v₂', w'))) =
        ((if u = u' then (1 : ℂ) else 0) + (if u = a ∧ u' = b then 1 else 0)) *
          v ((u', v₁), (v₂, w)) := fun u' => by
      rw [Finset.sum_eq_single v₁]
      · rw [Finset.sum_eq_single v₂]
        · rw [Finset.sum_eq_single w]
          · simp
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ w) h
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ v₂) h
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ v₁) h
    simp_rw [hinner]
    fin_cases a <;> fin_cases b <;> first
      | (exfalso; exact absurd hab (by decide))
      | (fin_cases u <;> simp [Fin.sum_univ_three])
  simp only [raiseU, LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, hact]
  ring

lemma raiseU_mem {E : Submodule ℂ (Pair → ℂ)} (hE : IsBorelApolar110 E)
    {a b : Fin 3} (hab : a < b) {v : Pair → ℂ} (hv : v ∈ E) :
    raiseU a b hab v ∈ E :=
  E.sub_mem (hE.borel _ _ _ (unipGL_isUpperTri hab 1) isUpperTri_one isUpperTri_one
    (Submodule.mem_map_of_mem hv)) hv

/-- `W`-raising operator `X_W(a, b) = act110(1, 1, unip(a,b,-1)) - id` for `a < b`. -/
def raiseW (a b : Fin 3) (hab : a < b) : (Pair → ℂ) →ₗ[ℂ] (Pair → ℂ) :=
  act110 (1, 1, unipGL a b (ne_of_lt hab) (-1)) - LinearMap.id

lemma raiseW_apply {a b : Fin 3} (hab : a < b) (v : Pair → ℂ) (u v₁ v₂ w : Fin 3) :
    raiseW a b hab v ((u, v₁), (v₂, w)) = if w = b then v ((u, v₁), (v₂, a)) else 0 := by
  have hW : ∀ w' : Fin 3, (unipGL a b (ne_of_lt hab) (-1))⁻¹.1 w' w =
      (if w' = w then (1 : ℂ) else 0) + (if w' = a ∧ w = b then 1 else 0) := fun w' => by
    change (unipMat a b (-(-1))) w' w = _
    simp [unipMat, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  have hact : act110 (1, 1, unipGL a b (ne_of_lt hab) (-1)) v ((u, v₁), (v₂, w)) =
      v ((u, v₁), (v₂, w)) + if w = b then v ((u, v₁), (v₂, a)) else 0 := by
    simp only [act110, actPair, LinearMap.coe_mk, AddHom.coe_mk, inv_one, Units.val_one,
      Matrix.one_apply]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v₁]
      · rw [Finset.sum_eq_single v₂]
        · simp only [↓reduceIte, one_mul, hW, add_mul, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single w]
            · simp
            · intro x _ hx; simp [hx]
            · intro h; exact absurd (Finset.mem_univ w) h
          · by_cases hwb : w = b
            · subst hwb
              rw [Finset.sum_eq_single a]
              · simp
              · intro x _ hx; simp [hx]
              · intro h; exact absurd (Finset.mem_univ a) h
            · simp [hwb]
        · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ v₂) h
      · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_; simp [hx]
      · intro h; exact absurd (Finset.mem_univ v₁) h
    · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => ?_; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ u) h
  simp only [raiseW, LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, hact]
  ring

lemma raiseW_mem {E : Submodule ℂ (Pair → ℂ)} (hE : IsBorelApolar110 E)
    {a b : Fin 3} (hab : a < b) {v : Pair → ℂ} (hv : v ∈ E) :
    raiseW a b hab v ∈ E :=
  E.sub_mem (hE.borel _ _ _ isUpperTri_one isUpperTri_one (unipGL_isUpperTri hab (-1))
    (Submodule.mem_map_of_mem hv)) hv

/-- `V`-raising operator `X_V(a, b) = (1/2) • (act110(1, unip(a,b,1), 1) - act110(1, unip(a,b,-1), 1))`. -/
def raiseV (a b : Fin 3) (hab : a < b) : (Pair → ℂ) →ₗ[ℂ] (Pair → ℂ) :=
  ((1 / 2 : ℂ)) • (act110 (1, unipGL a b (ne_of_lt hab) 1, 1) -
    act110 (1, unipGL a b (ne_of_lt hab) (-1), 1))

lemma act110_unipV_apply {a b : Fin 3} (hab : a < b) (c : ℂ) (v : Pair → ℂ) (u v₁ v₂ w : Fin 3) :
    act110 (1, unipGL a b (ne_of_lt hab) c, 1) v ((u, v₁), (v₂, w)) =
      ∑ v₁' : Fin 3, ∑ v₂' : Fin 3,
        ((if v₁' = v₁ then (1 : ℂ) else 0) + (if v₁' = a ∧ v₁ = b then -c else 0)) *
        ((if v₂ = v₂' then (1 : ℂ) else 0) + (if v₂ = a ∧ v₂' = b then c else 0)) *
        v ((u, v₁'), (v₂', w)) := by
  have hV1 : ∀ v₁' : Fin 3, (unipGL a b (ne_of_lt hab) c)⁻¹.1 v₁' v₁ =
      (if v₁' = v₁ then (1 : ℂ) else 0) + (if v₁' = a ∧ v₁ = b then -c else 0) := fun v₁' => by
    change (unipMat a b (-c)) v₁' v₁ = _
    simp [unipMat, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  have hV2 : ∀ v₂' : Fin 3, (unipGL a b (ne_of_lt hab) c).1 v₂ v₂' =
      (if v₂ = v₂' then (1 : ℂ) else 0) + (if v₂ = a ∧ v₂' = b then c else 0) := fun v₂' => by
    change (unipMat a b c) v₂ v₂' = _
    simp [unipMat, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  simp only [act110, actPair, LinearMap.coe_mk, AddHom.coe_mk, inv_one, Units.val_one,
    Matrix.one_apply, hV1, hV2]
  rw [Finset.sum_eq_single u]
  · refine Finset.sum_congr rfl fun v₁' _ => Finset.sum_congr rfl fun v₂' _ => ?_
    rw [Finset.sum_eq_single w]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ w) h
  · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => ?_; simp [hx.symm]
  · intro h; exact absurd (Finset.mem_univ u) h

lemma raiseV_apply {a b : Fin 3} (hab : a < b) (v : Pair → ℂ) (u v₁ v₂ w : Fin 3) :
    raiseV a b hab v ((u, v₁), (v₂, w)) =
      (if v₂ = a then v ((u, v₁), (b, w)) else 0) -
      (if v₁ = b then v ((u, a), (v₂, w)) else 0) := by
  simp only [raiseV, LinearMap.smul_apply, LinearMap.sub_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  rw [act110_unipV_apply hab 1, act110_unipV_apply hab (-1)]
  fin_cases a <;> fin_cases b <;> first
    | (exfalso; exact absurd hab (by decide))
    | (fin_cases v₁ <;> fin_cases v₂ <;> (simp [Fin.sum_univ_three]; try ring))

lemma raiseV_mem {E : Submodule ℂ (Pair → ℂ)} (hE : IsBorelApolar110 E)
    {a b : Fin 3} (hab : a < b) {v : Pair → ℂ} (hv : v ∈ E) :
    raiseV a b hab v ∈ E :=
  E.smul_mem _ (E.sub_mem
    (hE.borel _ _ _ isUpperTri_one (unipGL_isUpperTri hab 1) isUpperTri_one
      (Submodule.mem_map_of_mem hv))
    (hE.borel _ _ _ isUpperTri_one (unipGL_isUpperTri hab (-1)) isUpperTri_one
      (Submodule.mem_map_of_mem hv)))

/-- Weight-space dimensions of `wtSpace u s w`. -/
lemma stdE_ne_zero (u v₁ v₂ w : Fin 3) : stdE u v₁ v₂ w ≠ 0 := by
  intro h
  have := congr_fun h ((u, v₁), (v₂, w))
  simp [stdE] at this

lemma vecH1_vecH2_linIndep (u w : Fin 3) :
    LinearIndependent ℂ ![vecH1 u w, vecH2 u w] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congr_fun hc ((u, 0), (0, w))
  have h2 := congr_fun hc ((u, 2), (2, w))
  simp [Fin.sum_univ_two, vecH1, vecH2, stdE] at h0 h2
  intro i; fin_cases i
  · exact h0
  · exact h2

lemma finrank_wtSpace_three (u w : Fin 3) :
    Module.finrank ℂ (wtSpace u 3 w) = 2 := by
  have hspan : wtSpace u 3 w = Submodule.span ℂ (Set.range ![vecH1 u w, vecH2 u w]) := by
    simp [wtSpace, Matrix.range_cons, Set.pair_comm]
  rw [hspan, finrank_span_eq_card (vecH1_vecH2_linIndep u w)]
  simp

lemma finrank_wtSpace_le (u : Fin 3) (s : Fin 7) (w : Fin 3) :
    Module.finrank ℂ (wtSpace u s w) ≤ if s.1 = 3 then 2 else 1 := by
  fin_cases s
  · exact (finrank_span_le_card _).trans (by simp)
  · exact (finrank_span_le_card _).trans (by simp)
  · exact (finrank_span_le_card _).trans (by simp)
  · rw [show (⟨3, by decide⟩ : Fin 7) = 3 from rfl, finrank_wtSpace_three]; simp
  · exact (finrank_span_le_card _).trans (by simp)
  · exact (finrank_span_le_card _).trans (by simp)
  · exact (finrank_span_le_card _).trans (by simp)

/-- Canonical basis vector for each non-Cartan `s ≠ 3`. -/
def stdForS (u : Fin 3) (s : Fin 7) (w : Fin 3) : Pair → ℂ :=
  match s with
  | ⟨0, _⟩ => stdE u 2 0 w
  | ⟨1, _⟩ => stdE u 1 0 w
  | ⟨2, _⟩ => stdE u 2 1 w
  | ⟨3, _⟩ => vecH1 u w
  | ⟨4, _⟩ => stdE u 0 1 w
  | ⟨5, _⟩ => stdE u 1 2 w
  | ⟨6, _⟩ => stdE u 0 2 w

lemma wtSpace_eq_span_stdForS {u : Fin 3} {s : Fin 7} {w : Fin 3} (hs : s ≠ 3) :
    wtSpace u s w = Submodule.span ℂ {stdForS u s w} := by
  fin_cases s
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hs
  · rfl
  · rfl
  · rfl

lemma stdForS_ne_zero {u : Fin 3} {s : Fin 7} {w : Fin 3} (hs : s ≠ 3) :
    stdForS u s w ≠ 0 := by
  fin_cases s
  · exact stdE_ne_zero u 2 0 w
  · exact stdE_ne_zero u 1 0 w
  · exact stdE_ne_zero u 2 1 w
  · exact absurd rfl hs
  · exact stdE_ne_zero u 0 1 w
  · exact stdE_ne_zero u 1 2 w
  · exact stdE_ne_zero u 0 2 w

lemma wtDim_pos_iff_mem_stdForS (E : Submodule ℂ (Pair → ℂ)) {u : Fin 3} {s : Fin 7} {w : Fin 3}
    (hs : s ≠ 3) :
    wtDim E (nodeId u.1 s.1 w.1) > 0 ↔ stdForS u s w ∈ E := by
  have hid : nodeId u.1 s.1 w.1 < 63 := nodeId_lt u.2 s.2 w.2
  have hdecU : nodeId u.1 s.1 w.1 / 21 = u.1 := by dsimp [nodeId]; omega
  have hdecS : (nodeId u.1 s.1 w.1 % 21) / 3 = s.1 := by dsimp [nodeId]; omega
  have hdecW : nodeId u.1 s.1 w.1 % 3 = w.1 := by dsimp [nodeId]; omega
  have hwt : wtDim E (nodeId u.1 s.1 w.1) = Module.finrank ℂ (E ⊓ wtSpace u s w : Submodule ℂ (Pair → ℂ)) := by
    simp only [wtDim, hid, ↓reduceDIte]
    have hu : (⟨nodeId u.1 s.1 w.1 / 21, by omega⟩ : Fin 3) = u := Fin.ext hdecU
    have hs' : (⟨(nodeId u.1 s.1 w.1 % 21) / 3, by omega⟩ : Fin 7) = s := Fin.ext hdecS
    have hw : (⟨nodeId u.1 s.1 w.1 % 3, by omega⟩ : Fin 3) = w := Fin.ext hdecW
    rw [hu, hs', hw]
  rw [hwt, wtSpace_eq_span_stdForS hs]
  constructor
  · intro hpos
    have hne : (E ⊓ Submodule.span ℂ {stdForS u s w}) ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hpos; omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨v, ⟨hvE, hvS⟩, hv0⟩
    rcases Submodule.mem_span_singleton.mp hvS with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := fun hc => hv0 (by simp [hc])
    have h1 := E.smul_mem c⁻¹ hvE
    rwa [inv_smul_smul₀ hc0] at h1
  · intro hmem
    have hle : Submodule.span ℂ {stdForS u s w} ≤ E ⊓ Submodule.span ℂ {stdForS u s w} := by
      rw [Submodule.span_le]; rintro _ rfl; exact ⟨hmem, Submodule.subset_span rfl⟩
    have h1 : Module.finrank ℂ (Submodule.span ℂ {stdForS u s w}) = 1 :=
      finrank_span_singleton (stdForS_ne_zero hs)
    have h2 := Submodule.finrank_mono hle
    omega

lemma wtDim_eq_finrank (E : Submodule ℂ (Pair → ℂ)) (u : Fin 3) (s : Fin 7) (w : Fin 3) :
    wtDim E (nodeId u.1 s.1 w.1) = Module.finrank ℂ (E ⊓ wtSpace u s w : Submodule ℂ (Pair → ℂ)) := by
  have hid : nodeId u.1 s.1 w.1 < 63 := nodeId_lt u.2 s.2 w.2
  simp only [wtDim, hid, ↓reduceDIte]
  have hu : (⟨nodeId u.1 s.1 w.1 / 21, by omega⟩ : Fin 3) = u := Fin.ext (by dsimp [nodeId]; omega)
  have hs : (⟨(nodeId u.1 s.1 w.1 % 21) / 3, by omega⟩ : Fin 7) = s := Fin.ext (by dsimp [nodeId]; omega)
  have hw : (⟨nodeId u.1 s.1 w.1 % 3, by omega⟩ : Fin 3) = w := Fin.ext (by dsimp [nodeId]; omega)
  rw [hu, hs, hw]

/-- `U`-monotonicity: `wtDim E (nodeId u s w) ≤ wtDim E (nodeId (u - 1) s w)` for `0 < u`. -/
lemma wtDim_U_mono {E : Submodule ℂ (Pair → ℂ)} (hE : IsBorelApolar110 E)
    (u : Fin 3) (s : Fin 7) (w : Fin 3) (hu : 0 < u.1) :
    wtDim E (nodeId u.1 s.1 w.1) ≤ wtDim E (nodeId (u.1 - 1) s.1 w.1) := by
  let u' : Fin 3 := ⟨u.1 - 1, by omega⟩
  have hlt : u' < u := by change u.1 - 1 < u.1; omega
  rw [wtDim_eq_finrank E u s w, show nodeId (u.1 - 1) s.1 w.1 = nodeId u'.1 s.1 w.1 from rfl,
    wtDim_eq_finrank E u' s w]
  have hmaps : ∀ v ∈ E ⊓ wtSpace u s w, raiseU u' u hlt v ∈ E ⊓ wtSpace u' s w := by
    intro v ⟨hvE, hvW⟩
    refine ⟨raiseU_mem hE hlt hvE, ?_⟩
    have hstd : ∀ r c : Fin 3, raiseU u' u hlt (stdE u r c w) = stdE u' r c w := fun r c => by
      ext ⟨⟨x, y⟩, ⟨z, t⟩⟩; rw [raiseU_apply]
      by_cases hx : x = u' <;> simp [stdE, hx, Pi.single_apply]
    fin_cases s
    · rcases Submodule.mem_span_singleton.mp hvW with ⟨c, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by rw [map_smul, hstd]⟩
    · rcases Submodule.mem_span_singleton.mp hvW with ⟨c, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by rw [map_smul, hstd]⟩
    · rcases Submodule.mem_span_singleton.mp hvW with ⟨c, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by rw [map_smul, hstd]⟩
    · rcases Submodule.mem_span_pair.mp hvW with ⟨a, b, rfl⟩
      exact Submodule.mem_span_pair.mpr ⟨a, b, by simp only [map_add, map_smul, vecH1, vecH2, map_sub, hstd]⟩
    · rcases Submodule.mem_span_singleton.mp hvW with ⟨c, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by rw [map_smul, hstd]⟩
    · rcases Submodule.mem_span_singleton.mp hvW with ⟨c, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by rw [map_smul, hstd]⟩
    · rcases Submodule.mem_span_singleton.mp hvW with ⟨c, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by rw [map_smul, hstd]⟩
  let f : (E ⊓ wtSpace u s w : Submodule ℂ (Pair → ℂ)) →ₗ[ℂ]
      (E ⊓ wtSpace u' s w : Submodule ℂ (Pair → ℂ)) :=
    LinearMap.codRestrict _ ((raiseU u' u hlt).comp (Submodule.subtype _)) fun x => hmaps x.1 x.2
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro ⟨v, hv⟩ hf0
    have h0 : raiseU u' u hlt v = 0 := congr_arg Subtype.val hf0
    have hv_zero_ne : ∀ x y z t : Fin 3, x ≠ u → v ((x, y), (z, t)) = 0 := by
      intro x y z t hx
      have hproj := wtProj_eq_self_of_mem hv.2
      rw [← hproj]
      fin_cases s <;> simp [wtProj, vecH1, vecH2, stdE, hx]
    ext ⟨⟨x, y⟩, ⟨z, t⟩⟩
    by_cases hx : x = u
    · subst hx
      have := congr_fun h0 ((u', y), (z, t))
      rw [raiseU_apply] at this; simp at this; exact this
    · exact hv_zero_ne x y z t hx
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- `W`-monotonicity: `wtDim E (nodeId u s w) ≤ wtDim E (nodeId u s (w + 1))` for `w < 2`. -/
lemma wtDim_W_mono {E : Submodule ℂ (Pair → ℂ)} (hE : IsBorelApolar110 E)
    (u : Fin 3) (s : Fin 7) (w : Fin 3) (hw : w.1 < 2) :
    wtDim E (nodeId u.1 s.1 w.1) ≤ wtDim E (nodeId u.1 s.1 (w.1 + 1)) := by
  let w' : Fin 3 := ⟨w.1 + 1, by omega⟩
  have hlt : w < w' := by change w.1 < w.1 + 1; omega
  rw [wtDim_eq_finrank E u s w, show nodeId u.1 s.1 (w.1 + 1) = nodeId u.1 s.1 w'.1 from rfl,
    wtDim_eq_finrank E u s w']
  have hmaps : ∀ v ∈ E ⊓ wtSpace u s w, raiseW w w' hlt v ∈ E ⊓ wtSpace u s w' := by
    intro v ⟨hvE, hvW⟩
    refine ⟨raiseW_mem hE hlt hvE, ?_⟩
    have hstd : ∀ r c : Fin 3, raiseW w w' hlt (stdE u r c w) = stdE u r c w' := fun r c => by
      ext ⟨⟨x, y⟩, ⟨z, t⟩⟩; rw [raiseW_apply]
      by_cases ht : t = w' <;> simp [stdE, ht, Pi.single_apply]
    fin_cases s
    · rcases Submodule.mem_span_singleton.mp hvW with ⟨c, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by rw [map_smul, hstd]⟩
    · rcases Submodule.mem_span_singleton.mp hvW with ⟨c, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by rw [map_smul, hstd]⟩
    · rcases Submodule.mem_span_singleton.mp hvW with ⟨c, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by rw [map_smul, hstd]⟩
    · rcases Submodule.mem_span_pair.mp hvW with ⟨a, b, rfl⟩
      exact Submodule.mem_span_pair.mpr ⟨a, b, by simp only [map_add, map_smul, vecH1, vecH2, map_sub, hstd]⟩
    · rcases Submodule.mem_span_singleton.mp hvW with ⟨c, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by rw [map_smul, hstd]⟩
    · rcases Submodule.mem_span_singleton.mp hvW with ⟨c, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by rw [map_smul, hstd]⟩
    · rcases Submodule.mem_span_singleton.mp hvW with ⟨c, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by rw [map_smul, hstd]⟩
  let f : (E ⊓ wtSpace u s w : Submodule ℂ (Pair → ℂ)) →ₗ[ℂ]
      (E ⊓ wtSpace u s w' : Submodule ℂ (Pair → ℂ)) :=
    LinearMap.codRestrict _ ((raiseW w w' hlt).comp (Submodule.subtype _)) fun x => hmaps x.1 x.2
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro ⟨v, hv⟩ hf0
    have h0 : raiseW w w' hlt v = 0 := congr_arg Subtype.val hf0
    have hv_zero_ne : ∀ x y z t : Fin 3, t ≠ w → v ((x, y), (z, t)) = 0 := by
      intro x y z t ht
      have hproj := wtProj_eq_self_of_mem hv.2
      rw [← hproj]
      fin_cases s <;> simp [wtProj, vecH1, vecH2, stdE, ht]
    ext ⟨⟨x, y⟩, ⟨z, t⟩⟩
    by_cases ht : t = w
    · subst ht
      have := congr_fun h0 ((x, y), (z, w'))
      rw [raiseW_apply] at this; simp at this; exact this
    · exact hv_zero_ne x y z t ht
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- Explicit `raiseV` action on all `sl₃(V)` weight vectors. -/
lemma raiseV01_stdE (u r c w : Fin 3) :
    raiseV 0 1 (by decide) (stdE u r c w) =
      (if c = 1 then stdE u r 0 w else 0) - (if r = 0 then stdE u 1 c w else 0) := by
  ext ⟨⟨x, y⟩, ⟨z, t⟩⟩
  rw [raiseV_apply, Pi.sub_apply]
  fin_cases r <;> fin_cases c <;> fin_cases y <;> fin_cases z <;>
    (by_cases hx : x = u <;> by_cases ht : t = w <;> simp [stdE, hx, ht])

lemma raiseV12_stdE (u r c w : Fin 3) :
    raiseV 1 2 (by decide) (stdE u r c w) =
      (if c = 2 then stdE u r 1 w else 0) - (if r = 1 then stdE u 2 c w else 0) := by
  ext ⟨⟨x, y⟩, ⟨z, t⟩⟩
  rw [raiseV_apply, Pi.sub_apply]
  fin_cases r <;> fin_cases c <;> fin_cases y <;> fin_cases z <;>
    (by_cases hx : x = u <;> by_cases ht : t = w <;> simp [stdE, hx, ht])

lemma raiseV01_cartan (u w : Fin 3) (a b : ℂ) :
    raiseV 0 1 (by decide) (a • vecH1 u w + b • vecH2 u w) =
      (-2 * a + b) • stdE u 1 0 w := by
  simp only [map_add, map_smul, vecH1, vecH2, map_sub, raiseV01_stdE]
  ext ⟨⟨x, y⟩, ⟨z, t⟩⟩; simp; ring

lemma raiseV12_cartan (u w : Fin 3) (a b : ℂ) :
    raiseV 1 2 (by decide) (a • vecH1 u w + b • vecH2 u w) =
      (a - 2 * b) • stdE u 2 1 w := by
  simp only [map_add, map_smul, vecH1, vecH2, map_sub, raiseV12_stdE]
  ext ⟨⟨x, y⟩, ⟨z, t⟩⟩; simp; ring

/-- Every `IsBorelApolar110 E` yields a valid 7-dimensional Borel-fixed profile `wtDim E`. -/
theorem wtDim_isValidProfile {E : Submodule ℂ (Pair → ℂ)} (hE : IsBorelApolar110 E) :
    IsValidProfile (wtDim E) := by
  refine ⟨sum_wtDim_eq_seven hE, ?_, ?_, ?_, ?_⟩
  · -- Cap: `wtDim E id ≤ if nodeS id = 3 then 2 else 1`
    intro id hid
    simp only [wtDim, hid, ↓reduceDIte]
    exact (Submodule.finrank_mono inf_le_right).trans (finrank_wtSpace_le _ _ _)
  · -- U-monotonicity
    intro u hu s hs w hw hup
    exact wtDim_U_mono hE ⟨u, hu⟩ ⟨s, hs⟩ ⟨w, hw⟩ hup
  · -- W-monotonicity
    intro u hu s hs w hw hwp
    exact wtDim_W_mono hE ⟨u, hu⟩ ⟨s, hs⟩ ⟨w, hw⟩ hwp
  · -- All 8 `sl₃(V)` implications
    intro u hu w hw
    let uF : Fin 3 := ⟨u, hu⟩
    let wF : Fin 3 := ⟨w, hw⟩
    have h0 : wtDim E (nodeId u 0 w) > 0 ↔ stdE uF 2 0 wF ∈ E :=
      wtDim_pos_iff_mem_stdForS E (u := uF) (s := 0) (w := wF) (by decide)
    have h1 : wtDim E (nodeId u 1 w) > 0 ↔ stdE uF 1 0 wF ∈ E :=
      wtDim_pos_iff_mem_stdForS E (u := uF) (s := 1) (w := wF) (by decide)
    have h2 : wtDim E (nodeId u 2 w) > 0 ↔ stdE uF 2 1 wF ∈ E :=
      wtDim_pos_iff_mem_stdForS E (u := uF) (s := 2) (w := wF) (by decide)
    have h4 : wtDim E (nodeId u 4 w) > 0 ↔ stdE uF 0 1 wF ∈ E :=
      wtDim_pos_iff_mem_stdForS E (u := uF) (s := 4) (w := wF) (by decide)
    have h5 : wtDim E (nodeId u 5 w) > 0 ↔ stdE uF 1 2 wF ∈ E :=
      wtDim_pos_iff_mem_stdForS E (u := uF) (s := 5) (w := wF) (by decide)
    have h6 : wtDim E (nodeId u 6 w) > 0 ↔ stdE uF 0 2 wF ∈ E :=
      wtDim_pos_iff_mem_stdForS E (u := uF) (s := 6) (w := wF) (by decide)
    have h3eq : wtDim E (nodeId u 3 w) = Module.finrank ℂ (E ⊓ wtSpace uF 3 wF : Submodule ℂ (Pair → ℂ)) :=
      wtDim_eq_finrank E uF 3 wF
    have hH1_imp : vecH1 uF wF ∈ E →
        wtDim E (nodeId u 3 w) ≥ 1 ∧ wtDim E (nodeId u 1 w) > 0 ∧ wtDim E (nodeId u 2 w) > 0 := by
      intro hH1
      have hH1_ne : vecH1 uF wF ≠ 0 := by
        intro h; have := congr_fun h ((uF, 0), (0, wF)); simp [vecH1, stdE] at this
      have hH1_wt : vecH1 uF wF ∈ wtSpace uF 3 wF := Submodule.subset_span (Set.mem_insert _ _)
      have hd3 : wtDim E (nodeId u 3 w) ≥ 1 := by
        rw [h3eq]
        have hle : Submodule.span ℂ {vecH1 uF wF} ≤ E ⊓ wtSpace uF 3 wF := by
          rw [Submodule.span_le]; rintro _ rfl; exact ⟨hH1, hH1_wt⟩
        have := Submodule.finrank_mono hle
        rw [finrank_span_singleton hH1_ne] at this; omega
      have hV01 : raiseV 0 1 (by decide) (vecH1 uF wF) = (-2 : ℂ) • stdE uF 1 0 wF := by
        have := raiseV01_cartan uF wF 1 0
        rw [one_smul, zero_smul, add_zero, mul_one, add_zero] at this; exact this
      have hV12 : raiseV 1 2 (by decide) (vecH1 uF wF) = stdE uF 2 1 wF := by
        have := raiseV12_cartan uF wF 1 0; simp at this; exact this
      have hm1 : stdE uF 1 0 wF ∈ E := by
        have hmem := raiseV_mem hE (a := 0) (b := 1) (by decide) hH1
        rw [hV01] at hmem
        have := E.smul_mem (-2 : ℂ)⁻¹ hmem
        rwa [inv_smul_smul₀ (by norm_num)] at this
      have hm2 : stdE uF 2 1 wF ∈ E := by
        have hmem := raiseV_mem hE (a := 1) (b := 2) (by decide) hH1
        rwa [hV12] at hmem
      exact ⟨hd3, h1.mpr hm1, h2.mpr hm2⟩
    have hH2_imp : vecH2 uF wF ∈ E →
        wtDim E (nodeId u 3 w) ≥ 1 ∧ wtDim E (nodeId u 1 w) > 0 ∧ wtDim E (nodeId u 2 w) > 0 := by
      intro hH2
      have hH2_ne : vecH2 uF wF ≠ 0 := by
        intro h; have := congr_fun h ((uF, 2), (2, wF)); simp [vecH2, stdE] at this
      have hH2_wt : vecH2 uF wF ∈ wtSpace uF 3 wF :=
        Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
      have hd3 : wtDim E (nodeId u 3 w) ≥ 1 := by
        rw [h3eq]
        have hle : Submodule.span ℂ {vecH2 uF wF} ≤ E ⊓ wtSpace uF 3 wF := by
          rw [Submodule.span_le]; rintro _ rfl; exact ⟨hH2, hH2_wt⟩
        have := Submodule.finrank_mono hle
        rw [finrank_span_singleton hH2_ne] at this; omega
      have hV01 : raiseV 0 1 (by decide) (vecH2 uF wF) = stdE uF 1 0 wF := by
        have := raiseV01_cartan uF wF 0 1; simp at this; exact this
      have hV12 : raiseV 1 2 (by decide) (vecH2 uF wF) = (-2 : ℂ) • stdE uF 2 1 wF := by
        have := raiseV12_cartan uF wF 0 1
        rw [zero_smul, one_smul, zero_add, mul_one, zero_sub] at this; exact this
      have hm1 : stdE uF 1 0 wF ∈ E := by
        have hmem := raiseV_mem hE (a := 0) (b := 1) (by decide) hH2
        rwa [hV01] at hmem
      have hm2 : stdE uF 2 1 wF ∈ E := by
        have hmem := raiseV_mem hE (a := 1) (b := 2) (by decide) hH2
        rw [hV12] at hmem
        have := E.smul_mem (-2 : ℂ)⁻¹ hmem
        rwa [inv_smul_smul₀ (by norm_num)] at this
      exact ⟨hd3, h1.mpr hm1, h2.mpr hm2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- d(1) > 0 → d(0) > 0
      intro hp; rw [h1] at hp; rw [h0]
      have hmem := raiseV_mem hE (a := 1) (b := 2) (by decide) hp
      rw [raiseV12_stdE] at hmem
      simp only [Fin.reduceEq, ↓reduceIte, zero_sub] at hmem
      exact E.neg_mem_iff.mp hmem
    · -- d(2) > 0 → d(0) > 0
      intro hp; rw [h2] at hp; rw [h0]
      have hmem := raiseV_mem hE (a := 0) (b := 1) (by decide) hp
      rw [raiseV01_stdE] at hmem
      simp only [Fin.reduceEq, ↓reduceIte, sub_zero] at hmem
      exact hmem
    · -- d(3) ≥ 1 → d(1) > 0 ∨ d(2) > 0
      intro h3
      rw [h3eq] at h3
      have hne : (E ⊓ wtSpace uF 3 wF) ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at h3; omega
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨v, ⟨hvE, hvW⟩, hv0⟩
      rcases Submodule.mem_span_pair.mp hvW with ⟨a, b, rfl⟩
      by_cases h1c : -2 * a + b = 0
      · right; rw [h2]
        have h2c : a - 2 * b ≠ 0 := by
          intro h20
          have ha : a = 0 := by linear_combination -(2 / 3 : ℂ) * h1c - (1 / 3 : ℂ) * h20
          have hb : b = 0 := by linear_combination -(1 / 3 : ℂ) * h1c - (2 / 3 : ℂ) * h20
          exact hv0 (by simp [ha, hb])
        have hmem := raiseV_mem hE (a := 1) (b := 2) (by decide) hvE
        rw [raiseV12_cartan] at hmem
        have := E.smul_mem (a - 2 * b)⁻¹ hmem
        rwa [inv_smul_smul₀ h2c] at this
      · left; rw [h1]
        have hmem := raiseV_mem hE (a := 0) (b := 1) (by decide) hvE
        rw [raiseV01_cartan] at hmem
        have := E.smul_mem (-2 * a + b)⁻¹ hmem
        rwa [inv_smul_smul₀ h1c] at this
    · -- d(3) ≥ 2 → d(1) > 0 ∧ d(2) > 0
      intro h3
      rw [h3eq] at h3
      have heq : E ⊓ wtSpace uF 3 wF = wtSpace uF 3 wF :=
        Submodule.eq_of_le_of_finrank_le inf_le_right (by rw [finrank_wtSpace_three]; exact h3)
      have hH1 : vecH1 uF wF ∈ E := by
        have : vecH1 uF wF ∈ E ⊓ wtSpace uF 3 wF := by
          rw [heq]; exact Submodule.subset_span (Set.mem_insert _ _)
        exact this.1
      exact ⟨(hH1_imp hH1).2.1, (hH1_imp hH1).2.2⟩
    · -- d(4) > 0 → d(3) ≥ 1 ∧ d(1) > 0 ∧ d(2) > 0
      intro hp; rw [h4] at hp
      have hmem := raiseV_mem hE (a := 0) (b := 1) (by decide) hp
      rw [raiseV01_stdE] at hmem
      simp only [↓reduceIte] at hmem
      exact hH1_imp hmem
    · -- d(5) > 0 → d(3) ≥ 1 ∧ d(1) > 0 ∧ d(2) > 0
      intro hp; rw [h5] at hp
      have hmem := raiseV_mem hE (a := 1) (b := 2) (by decide) hp
      rw [raiseV12_stdE] at hmem
      simp only [↓reduceIte] at hmem
      exact hH2_imp hmem
    · -- d(4) > 0 → d(5) > 0 → d(3) ≥ 2
      intro hp4 hp5
      rw [h4] at hp4; rw [h5] at hp5
      have hH1 : vecH1 uF wF ∈ E := by
        have hmem := raiseV_mem hE (a := 0) (b := 1) (by decide) hp4
        rw [raiseV01_stdE] at hmem
        simp only [↓reduceIte] at hmem; exact hmem
      have hH2 : vecH2 uF wF ∈ E := by
        have hmem := raiseV_mem hE (a := 1) (b := 2) (by decide) hp5
        rw [raiseV12_stdE] at hmem
        simp only [↓reduceIte] at hmem; exact hmem
      have hle : wtSpace uF 3 wF ≤ E ⊓ wtSpace uF 3 wF := by
        change Submodule.span ℂ {vecH1 uF wF, vecH2 uF wF} ≤ E ⊓ wtSpace uF 3 wF
        rw [Submodule.span_le]
        rintro _ (rfl | rfl)
        · exact ⟨hH1, Submodule.subset_span (Set.mem_insert _ _)⟩
        · exact ⟨hH2, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩
      rw [h3eq, ← finrank_wtSpace_three uF wF]
      exact Submodule.finrank_mono hle
    · -- d(6) > 0 → d(4) > 0 ∧ d(5) > 0
      intro hp; rw [h6] at hp
      constructor
      · rw [h4]
        have hmem := raiseV_mem hE (a := 1) (b := 2) (by decide) hp
        rw [raiseV12_stdE] at hmem
        simp only [Fin.reduceEq, ↓reduceIte, sub_zero] at hmem
        exact hmem
      · rw [h5]
        have hmem := raiseV_mem hE (a := 0) (b := 1) (by decide) hp
        rw [raiseV01_stdE] at hmem
        simp only [Fin.reduceEq, ↓reduceIte, zero_sub] at hmem
        exact E.neg_mem_iff.mp hmem

set_option maxRecDepth 2000 in
/-- In every valid profile `p ∈ allProfiles`, the ONLY `(u, w)` that can have a free 1-dim
    Cartan line (`z = 1, a1 > 0, a2 > 0, ma1 = 0, ma2 = 0`) is `(u, w) = (0, 2)` (`id = 11`). -/
lemma only_02_free_cartan :
    ∀ p ∈ allProfiles, ∀ u : Fin 3, ∀ w : Fin 3,
      getVal p (nodeId u.1 3 w.1) = 1 →
      getVal p (nodeId u.1 1 w.1) > 0 →
      getVal p (nodeId u.1 2 w.1) > 0 →
      getVal p (nodeId u.1 4 w.1) = 0 →
      getVal p (nodeId u.1 5 w.1) = 0 →
      u = 0 ∧ w = 2 := by
  decide

/-- Explicit spanning set of a Borel-fixed 16-dimensional apolar subspace with profile `p`
    and (when `isParamProfile p`) free Cartan parameter `(a, b) ≠ (0, 0)` at `(u, w) = (0, 2)`. -/
def profileBasis (p : List (Nat × Nat)) (a b : ℂ) : Set (Pair → ℂ) :=
  (Set.range matMulSliceC) ∪
  (⋃ u : Fin 3, ⋃ w : Fin 3,
    (if getVal p (nodeId u.1 0 w.1) > 0 then {stdE u 2 0 w} else ∅) ∪
    (if getVal p (nodeId u.1 1 w.1) > 0 then {stdE u 1 0 w} else ∅) ∪
    (if getVal p (nodeId u.1 2 w.1) > 0 then {stdE u 2 1 w} else ∅) ∪
    (if getVal p (nodeId u.1 3 w.1) = 2 then {vecH1 u w, vecH2 u w}
     else if getVal p (nodeId u.1 3 w.1) = 1 then
       if getVal p (nodeId u.1 1 w.1) = 0 then {vecH1 u w + (2 : ℂ) • vecH2 u w}
       else if getVal p (nodeId u.1 2 w.1) = 0 then {(2 : ℂ) • vecH1 u w + vecH2 u w}
       else if getVal p (nodeId u.1 4 w.1) > 0 then {vecH1 u w}
       else if getVal p (nodeId u.1 5 w.1) > 0 then {vecH2 u w}
       else {a • vecH1 u w + b • vecH2 u w}
     else ∅) ∪
    (if getVal p (nodeId u.1 4 w.1) > 0 then {stdE u 0 1 w} else ∅) ∪
    (if getVal p (nodeId u.1 5 w.1) > 0 then {stdE u 1 2 w} else ∅) ∪
    (if getVal p (nodeId u.1 6 w.1) > 0 then {stdE u 0 2 w} else ∅))

/-- Exact Cartan-space determination for `E ⊓ wtSpace u 3 w` under `IsBorelApolar110 E`. -/
lemma cartan_piece_eq {E : Submodule ℂ (Pair → ℂ)} (hE : IsBorelApolar110 E)
    {p : List (Nat × Nat)} (hp_all : p ∈ allProfiles)
    (hp_eq : ∀ id < 63, getVal p id = wtDim E id)
    (u w : Fin 3) {a b : ℂ}
    (hab : isParamProfile p = true →
      E ⊓ wtSpace 0 3 2 = Submodule.span ℂ {a • vecH1 0 2 + b • vecH2 0 2}) :
    E ⊓ wtSpace u 3 w = Submodule.span ℂ
      (if getVal p (nodeId u.1 3 w.1) = 2 then {vecH1 u w, vecH2 u w}
       else if getVal p (nodeId u.1 3 w.1) = 1 then
         if getVal p (nodeId u.1 1 w.1) = 0 then {vecH1 u w + (2 : ℂ) • vecH2 u w}
         else if getVal p (nodeId u.1 2 w.1) = 0 then {(2 : ℂ) • vecH1 u w + vecH2 u w}
         else if getVal p (nodeId u.1 4 w.1) > 0 then {vecH1 u w}
         else if getVal p (nodeId u.1 5 w.1) > 0 then {vecH2 u w}
         else {a • vecH1 u w + b • vecH2 u w}
       else ∅) := by
  have hd : ∀ s : Fin 7, getVal p (nodeId u.1 s.1 w.1) = wtDim E (nodeId u.1 s.1 w.1) := fun s =>
    hp_eq _ (nodeId_lt u.2 s.2 w.2)
  have h3val : getVal p (nodeId u.1 3 w.1) = Module.finrank ℂ (E ⊓ wtSpace u 3 w : Submodule ℂ (Pair → ℂ)) := by
    have h3d : getVal p (nodeId u.1 3 w.1) = wtDim E (nodeId u.1 3 w.1) := hd 3
    have h3f : wtDim E (nodeId u.1 3 w.1) = Module.finrank ℂ (E ⊓ wtSpace u 3 w : Submodule ℂ (Pair → ℂ)) :=
      wtDim_eq_finrank E u 3 w
    omega
  have h3le : getVal p (nodeId u.1 3 w.1) ≤ 2 := by
    rw [h3val, ← finrank_wtSpace_three u w]; exact Submodule.finrank_mono inf_le_right
  by_cases h2 : getVal p (nodeId u.1 3 w.1) = 2
  · simp only [h2, ↓reduceIte]
    refine Submodule.eq_of_le_of_finrank_le inf_le_right ?_
    change Module.finrank ℂ (wtSpace u 3 w) ≤ _
    rw [finrank_wtSpace_three, ← h3val, h2]
  · by_cases h1 : getVal p (nodeId u.1 3 w.1) = 1
    · simp only [h1, Nat.reduceEqDiff, ↓reduceIte]
      have hdim1 : Module.finrank ℂ (E ⊓ wtSpace u 3 w : Submodule ℂ (Pair → ℂ)) = 1 := by omega
      have hne : (E ⊓ wtSpace u 3 w) ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hdim1; omega
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨v0, ⟨hv0E, hv0W⟩, hv0ne⟩
      have hspan_v0 : E ⊓ wtSpace u 3 w = Submodule.span ℂ {v0} := by
        refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
        · rw [Submodule.span_le]; rintro _ rfl; exact ⟨hv0E, hv0W⟩
        · rw [hdim1, finrank_span_singleton hv0ne]
      rcases Submodule.mem_span_pair.mp hv0W with ⟨α, β, rfl⟩
      by_cases ha1 : getVal p (nodeId u.1 1 w.1) = 0
      · simp only [ha1, ↓reduceIte]
        have hnot1 : stdE u 1 0 w ∉ E := by
          intro hmem
          have hpos : wtDim E (nodeId u.1 1 w.1) > 0 :=
            (wtDim_pos_iff_mem_stdForS E (u := u) (s := 1) (w := w) (by decide)).mpr hmem
          have h1d : getVal p (nodeId u.1 1 w.1) = wtDim E (nodeId u.1 1 w.1) := hd 1
          omega
        have hlin : -2 * α + β = 0 := by
          by_contra hne0
          have hmem := raiseV_mem hE (a := 0) (b := 1) (by decide) hv0E
          rw [raiseV01_cartan] at hmem
          have := E.smul_mem (-2 * α + β)⁻¹ hmem
          rw [inv_smul_smul₀ hne0] at this
          exact hnot1 this
        have hβ : β = 2 * α := by linear_combination hlin
        have hα : α ≠ 0 := fun h0 => hv0ne (by simp [hβ, h0])
        rw [hspan_v0, hβ, show α • vecH1 u w + (2 * α) • vecH2 u w = α • (vecH1 u w + (2 : ℂ) • vecH2 u w) by
          rw [smul_add, smul_smul]; ring_nf]
        exact Submodule.span_singleton_smul_eq (IsUnit.mk0 α hα) _
      · simp only [ha1, ↓reduceIte]
        by_cases ha2 : getVal p (nodeId u.1 2 w.1) = 0
        · simp only [ha2, ↓reduceIte]
          have hnot2 : stdE u 2 1 w ∉ E := by
            intro hmem
            have hpos : wtDim E (nodeId u.1 2 w.1) > 0 :=
              (wtDim_pos_iff_mem_stdForS E (u := u) (s := 2) (w := w) (by decide)).mpr hmem
            have h2d : getVal p (nodeId u.1 2 w.1) = wtDim E (nodeId u.1 2 w.1) := hd 2
            omega
          have hlin : α - 2 * β = 0 := by
            by_contra hne0
            have hmem := raiseV_mem hE (a := 1) (b := 2) (by decide) hv0E
            rw [raiseV12_cartan] at hmem
            have := E.smul_mem (α - 2 * β)⁻¹ hmem
            rw [inv_smul_smul₀ hne0] at this
            exact hnot2 this
          have hα : α = 2 * β := by linear_combination hlin
          have hβ : β ≠ 0 := fun h0 => hv0ne (by simp [hα, h0])
          rw [hspan_v0, hα, show (2 * β) • vecH1 u w + β • vecH2 u w = β • ((2 : ℂ) • vecH1 u w + vecH2 u w) by
            rw [smul_add, smul_smul]; ring_nf]
          exact Submodule.span_singleton_smul_eq (IsUnit.mk0 β hβ) _
        · simp only [ha2, ↓reduceIte]
          by_cases hm1 : getVal p (nodeId u.1 4 w.1) > 0
          · simp only [hm1, ↓reduceIte]
            have h4mem : stdE u 0 1 w ∈ E :=
              (wtDim_pos_iff_mem_stdForS E (u := u) (s := 4) (w := w) (by decide)).mp (by rw [← hd 4]; exact hm1)
            have hH1 : vecH1 u w ∈ E := by
              have hmem := raiseV_mem hE (a := 0) (b := 1) (by decide) h4mem
              rw [raiseV01_stdE] at hmem; simp only [↓reduceIte] at hmem; exact hmem
            have hH1_ne : vecH1 u w ≠ 0 := by
              intro h; have := congr_fun h ((u, 0), (0, w)); simp [vecH1, stdE] at this
            refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
            · rw [Submodule.span_le]; rintro _ rfl
              exact ⟨hH1, Submodule.subset_span (Set.mem_insert _ _)⟩
            · rw [finrank_span_singleton hH1_ne]; exact le_of_eq hdim1
          · simp only [hm1, ↓reduceIte]
            by_cases hm2 : getVal p (nodeId u.1 5 w.1) > 0
            · simp only [hm2, ↓reduceIte]
              have h5mem : stdE u 1 2 w ∈ E :=
                (wtDim_pos_iff_mem_stdForS E (u := u) (s := 5) (w := w) (by decide)).mp (by rw [← hd 5]; exact hm2)
              have hH2 : vecH2 u w ∈ E := by
                have hmem := raiseV_mem hE (a := 1) (b := 2) (by decide) h5mem
                rw [raiseV12_stdE] at hmem; simp only [↓reduceIte] at hmem; exact hmem
              have hH2_ne : vecH2 u w ≠ 0 := by
                intro h; have := congr_fun h ((u, 2), (2, w)); simp [vecH2, stdE] at this
              refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
              · rw [Submodule.span_le]; rintro _ rfl
                exact ⟨hH2, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩
              · rw [finrank_span_singleton hH2_ne]; exact le_of_eq hdim1
            · simp only [hm2, ↓reduceIte]
              have h02 := only_02_free_cartan p hp_all u w h1 (by omega) (by omega) (by omega) (by omega)
              rcases h02 with ⟨rfl, rfl⟩
              have h11' : getVal p 11 = 1 := h1
              have h5' : getVal p 5 ≠ 0 := ha1
              have h8' : getVal p 8 ≠ 0 := ha2
              have h14' : ¬ getVal p 14 > 0 := hm1
              have h17' : ¬ getVal p 17 > 0 := hm2
              have hisP : isParamProfile p = true := by
                simp only [isParamProfile, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
                exact ⟨⟨⟨⟨h11', by omega⟩, by omega⟩, by omega⟩, by omega⟩
              exact hab hisP
    · simp only [h2, h1, ↓reduceIte, Submodule.span_empty]
      exact Submodule.finrank_eq_zero.mp (by omega)

/-- **MAIN CLASSIFICATION THEOREM:** Every `B₃ × B₃ × B₃`-invariant 16-dimensional apolar subspace
    `E` is EQUAL to `Submodule.span ℂ (profileBasis p 1 0)` for one of the `115` parameter-free
    profiles `p ∈ pf115`, OR `Submodule.span ℂ (profileBasis p a b)` for one of the `17`
    1-parameter profiles `p ∈ param17` and some `(a, b) ≠ (0, 0)`. -/
theorem borel110_eq_span_profileBasis {E : Submodule ℂ (Pair → ℂ)} (hE : IsBorelApolar110 E) :
    (∃ p ∈ pf115, E = Submodule.span ℂ (profileBasis p 1 0)) ∨
    (∃ p ∈ param17, ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ E = Submodule.span ℂ (profileBasis p a b)) := by
  have hval := wtDim_isValidProfile hE
  rcases isValidProfile_mem_allProfiles hval with ⟨p, hp_all, hp_eq⟩
  have hrecon : ∀ (a b : ℂ),
      (isParamProfile p = true →
        E ⊓ wtSpace 0 3 2 = Submodule.span ℂ {a • vecH1 0 2 + b • vecH2 0 2}) →
      E = Submodule.span ℂ (profileBasis p a b) := by
    intro a b hab
    have hE_eq : E = m3Subspace ⊔ ⨆ q : Fin 3 × Fin 7 × Fin 3, (E ⊓ wtSpace q.1 q.2.1 q.2.2) := by
      apply le_antisymm
      · intro v hv
        rw [← sum_wtProj_add_m3Proj v]
        refine Submodule.add_mem _ (Submodule.mem_sup_left (m3Proj_mem_m3Subspace v))
          (Submodule.mem_sup_right ?_)
        refine Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun s _ => Submodule.sum_mem _ fun w _ => ?_
        exact Submodule.mem_iSup_of_mem (u, s, w) ⟨wtProj_mem_of_borel hE u s w hv, wtProj_mem_wtSpace u s w v⟩
      · refine sup_le ?_ (iSup_le fun _ => inf_le_left)
        rw [m3Subspace, Submodule.span_le]; rintro _ ⟨s, rfl⟩; exact hE.slices s
    have hpiece_ne3 : ∀ (u : Fin 3) (s : Fin 7) (w : Fin 3), s ≠ 3 →
        E ⊓ wtSpace u s w = Submodule.span ℂ
          (if getVal p (nodeId u.1 s.1 w.1) > 0 then {stdForS u s w} else ∅) := by
      intro u s w hs
      have hds := hp_eq _ (nodeId_lt u.2 s.2 w.2)
      by_cases hpos : getVal p (nodeId u.1 s.1 w.1) > 0
      · simp only [hpos, ↓reduceIte]
        have hmem : stdForS u s w ∈ E :=
          (wtDim_pos_iff_mem_stdForS E hs).mp (by rw [← hds]; exact hpos)
        apply le_antisymm
        · rw [← wtSpace_eq_span_stdForS hs]; exact inf_le_right
        · rw [Submodule.span_le]; rintro _ rfl
          exact ⟨hmem, by rw [wtSpace_eq_span_stdForS hs]; exact Submodule.subset_span rfl⟩
      · simp only [hpos, ↓reduceIte, Submodule.span_empty]
        have h0 : wtDim E (nodeId u.1 s.1 w.1) = 0 := by omega
        rw [wtDim_eq_finrank] at h0
        exact Submodule.finrank_eq_zero.mp h0
    rw [hE_eq, profileBasis, Submodule.span_union]
    congr 1
    simp only [Submodule.span_iUnion, Submodule.span_union]
    apply le_antisymm
    · refine iSup_le fun ⟨u, s, w⟩ => ?_
      refine le_iSup_of_le u (le_iSup_of_le w ?_)
      fin_cases s
      · have h : E ⊓ wtSpace u ⟨0, by decide⟩ w = Submodule.span ℂ (if getVal p (nodeId u.1 0 w.1) > 0 then {stdE u 2 0 w} else ∅) := hpiece_ne3 u 0 w (by decide)
        rw [h]; exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_rfl)))))
      · have h : E ⊓ wtSpace u ⟨1, by decide⟩ w = Submodule.span ℂ (if getVal p (nodeId u.1 1 w.1) > 0 then {stdE u 1 0 w} else ∅) := hpiece_ne3 u 1 w (by decide)
        rw [h]; exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_right le_rfl)))))
      · have h : E ⊓ wtSpace u ⟨2, by decide⟩ w = Submodule.span ℂ (if getVal p (nodeId u.1 2 w.1) > 0 then {stdE u 2 1 w} else ∅) := hpiece_ne3 u 2 w (by decide)
        rw [h]; exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_right le_rfl))))
      · have h : E ⊓ wtSpace u ⟨3, by decide⟩ w = _ := cartan_piece_eq hE hp_all hp_eq u w hab
        rw [h]; exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_right le_rfl)))
      · have h : E ⊓ wtSpace u ⟨4, by decide⟩ w = Submodule.span ℂ (if getVal p (nodeId u.1 4 w.1) > 0 then {stdE u 0 1 w} else ∅) := hpiece_ne3 u 4 w (by decide)
        rw [h]; exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_right le_rfl))
      · have h : E ⊓ wtSpace u ⟨5, by decide⟩ w = Submodule.span ℂ (if getVal p (nodeId u.1 5 w.1) > 0 then {stdE u 1 2 w} else ∅) := hpiece_ne3 u 5 w (by decide)
        rw [h]; exact le_sup_of_le_left (le_sup_of_le_right le_rfl)
      · have h : E ⊓ wtSpace u ⟨6, by decide⟩ w = Submodule.span ℂ (if getVal p (nodeId u.1 6 w.1) > 0 then {stdE u 0 2 w} else ∅) := hpiece_ne3 u 6 w (by decide)
        rw [h]; exact le_sup_of_le_right le_rfl
    · refine iSup_le fun u => iSup_le fun w => ?_
      let F : Fin 3 × Fin 7 × Fin 3 → Submodule ℂ (Pair → ℂ) := fun q => E ⊓ wtSpace q.1 q.2.1 q.2.2
      refine sup_le (sup_le (sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
      · have h : F (u, 0, w) = Submodule.span ℂ (if getVal p (nodeId u.1 0 w.1) > 0 then {stdE u 2 0 w} else ∅) := hpiece_ne3 u 0 w (by decide)
        rw [← h]; exact le_iSup F (u, 0, w)
      · have h : F (u, 1, w) = Submodule.span ℂ (if getVal p (nodeId u.1 1 w.1) > 0 then {stdE u 1 0 w} else ∅) := hpiece_ne3 u 1 w (by decide)
        rw [← h]; exact le_iSup F (u, 1, w)
      · have h : F (u, 2, w) = Submodule.span ℂ (if getVal p (nodeId u.1 2 w.1) > 0 then {stdE u 2 1 w} else ∅) := hpiece_ne3 u 2 w (by decide)
        rw [← h]; exact le_iSup F (u, 2, w)
      · have h : F (u, 3, w) = _ := cartan_piece_eq hE hp_all hp_eq u w hab
        rw [← h]; exact le_iSup F (u, 3, w)
      · have h : F (u, 4, w) = Submodule.span ℂ (if getVal p (nodeId u.1 4 w.1) > 0 then {stdE u 0 1 w} else ∅) := hpiece_ne3 u 4 w (by decide)
        rw [← h]; exact le_iSup F (u, 4, w)
      · have h : F (u, 5, w) = Submodule.span ℂ (if getVal p (nodeId u.1 5 w.1) > 0 then {stdE u 1 2 w} else ∅) := hpiece_ne3 u 5 w (by decide)
        rw [← h]; exact le_iSup F (u, 5, w)
      · have h : F (u, 6, w) = Submodule.span ℂ (if getVal p (nodeId u.1 6 w.1) > 0 then {stdE u 0 2 w} else ∅) := hpiece_ne3 u 6 w (by decide)
        rw [← h]; exact le_iSup F (u, 6, w)
  by_cases hisP : isParamProfile p = true
  · right
    have hp17 : p ∈ param17 := List.mem_filter.mpr ⟨hp_all, hisP⟩
    have h11 : getVal p 11 = 1 := by
      simp only [isParamProfile, Bool.and_eq_true, beq_iff_eq] at hisP
      exact hisP.1.1.1.1
    have hdim1 : Module.finrank ℂ (E ⊓ wtSpace 0 3 2 : Submodule ℂ (Pair → ℂ)) = 1 := by
      have := hp_eq 11 (by decide)
      rw [h11] at this
      have heq := wtDim_eq_finrank E 0 3 2
      change wtDim E 11 = _ at heq
      omega
    have hne : (E ⊓ wtSpace 0 3 2) ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hdim1; omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨v0, ⟨hv0E, hv0W⟩, hv0ne⟩
    have hspan_v0 : E ⊓ wtSpace 0 3 2 = Submodule.span ℂ {v0} := by
      refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
      · rw [Submodule.span_le]; rintro _ rfl; exact ⟨hv0E, hv0W⟩
      · rw [hdim1, finrank_span_singleton hv0ne]
    rcases Submodule.mem_span_pair.mp hv0W with ⟨a, b, rfl⟩
    have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h; push Not at h; exact hv0ne (by simp [h.1, h.2])
    exact ⟨p, hp17, a, b, hab_ne, hrecon a b (fun _ => hspan_v0)⟩
  · left
    have hp115 : p ∈ pf115 := List.mem_filter.mpr ⟨hp_all, by simp [hisP]⟩
    exact ⟨p, hp115, hrecon 1 0 (fun h => absurd h hisP)⟩

/-! ### Part 4: Exact Identification with `OMA.BR3Basis.spanPF` and `OMA.BR3Basis.spanParam` -/

lemma evalPairZ_cons (e : Nat × Int) (l : List (Nat × Int)) :
    OMA.BR3Basis.evalPairZ (e :: l) =
      OMA.BR3Basis.evalPairZ [e] + OMA.BR3Basis.evalPairZ l := by
  ext pq
  have hfold : ∀ (xs : List (Nat × Int)) (a : ℤ),
      xs.foldl (fun acc x => acc + x.2) a = a + xs.foldl (fun acc x => acc + x.2) 0 := by
    intro xs
    induction xs with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, zero_add]
      rw [ih (a + x.2), ih x.2]; ring
  simp only [OMA.BR3Basis.evalPairZ, Pi.add_apply, List.filter_cons]
  by_cases h : (e.1 == OMA.BR3Basis.pairCode pq) = true
  · simp only [h, ↓reduceIte, List.filter_nil, List.foldl_cons, List.foldl_nil, zero_add]
    rw [hfold]; push_cast; ring
  · simp only [h, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.foldl_nil]
    simp

lemma evalPairZ_single_int (u r c w : Fin 3) (k : ℤ) :
    OMA.BR3Basis.evalPairZ [(OMA.BR3Basis.rawPairCode u.1 r.1 c.1 w.1, k)] =
      (k : ℂ) • stdE u r c w := by
  ext ⟨⟨x, y⟩, ⟨z, t⟩⟩
  have hcode : OMA.BR3Basis.rawPairCode u.1 r.1 c.1 w.1 = OMA.BR3Basis.pairCode ((x, y), (z, t)) ↔
      ((u, r), (c, w)) = ((x, y), (z, t)) := by
    simp only [OMA.BR3Basis.rawPairCode, OMA.BR3Basis.pairCode, Prod.mk.injEq, Fin.ext_iff]
    omega
  by_cases h : ((u, r), (c, w)) = ((x, y), (z, t))
  · have hc : (OMA.BR3Basis.rawPairCode u.1 r.1 c.1 w.1 == OMA.BR3Basis.pairCode ((x, y), (z, t))) = true :=
      beq_iff_eq.mpr (hcode.mpr h)
    simp [OMA.BR3Basis.evalPairZ, hc, stdE, h]
  · have hc : (OMA.BR3Basis.rawPairCode u.1 r.1 c.1 w.1 == OMA.BR3Basis.pairCode ((x, y), (z, t))) = false :=
      beq_eq_false_iff_ne.mpr (fun heq => h (hcode.mp heq))
    simp [OMA.BR3Basis.evalPairZ, hc, stdE, Ne.symm h]

lemma evalPairZ_single (u r c w : Fin 3) :
    OMA.BR3Basis.evalPairZ [(OMA.BR3Basis.rawPairCode u.1 r.1 c.1 w.1, 1)] = stdE u r c w := by
  simpa using evalPairZ_single_int u r c w 1

lemma evalPairZ_pair (e₁ e₂ : Nat × Int) :
    OMA.BR3Basis.evalPairZ [e₁, e₂] =
      OMA.BR3Basis.evalPairZ [e₁] + OMA.BR3Basis.evalPairZ [e₂] :=
  evalPairZ_cons e₁ [e₂]

lemma evalPairZ_triple (e₁ e₂ e₃ : Nat × Int) :
    OMA.BR3Basis.evalPairZ [e₁, e₂, e₃] =
      OMA.BR3Basis.evalPairZ [e₁] + OMA.BR3Basis.evalPairZ [e₂] + OMA.BR3Basis.evalPairZ [e₃] := by
  rw [evalPairZ_cons e₁ [e₂, e₃], evalPairZ_pair e₂ e₃, add_assoc]

lemma evalPairZ_m3VecZ (u w : Fin 3) :
    OMA.BR3Basis.evalPairZ (OMA.BR3Basis.m3VecZ u.1 w.1) = matMulSliceC (w, u) := by
  have h00 : OMA.BR3Basis.evalPairZ [(OMA.BR3Basis.rawPairCode u.1 0 0 w.1, 1)] = stdE u 0 0 w :=
    evalPairZ_single u 0 0 w
  have h11 : OMA.BR3Basis.evalPairZ [(OMA.BR3Basis.rawPairCode u.1 1 1 w.1, 1)] = stdE u 1 1 w :=
    evalPairZ_single u 1 1 w
  have h22 : OMA.BR3Basis.evalPairZ [(OMA.BR3Basis.rawPairCode u.1 2 2 w.1, 1)] = stdE u 2 2 w :=
    evalPairZ_single u 2 2 w
  have h0 : OMA.BR3Basis.evalPairZ (OMA.BR3Basis.m3VecZ u.1 w.1) =
      stdE u 0 0 w + stdE u 1 1 w + stdE u 2 2 w := by
    unfold OMA.BR3Basis.m3VecZ
    rw [evalPairZ_triple, h00, h11, h22]
  rw [h0]
  ext ⟨⟨x, y⟩, ⟨z, t⟩⟩
  by_cases hx : x = u <;> by_cases ht : t = w
  · subst hx; subst ht
    fin_cases y <;> fin_cases z <;>
      simp [stdE, matMulSliceC, OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul]
  · simp [stdE, matMulSliceC, OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul, hx, ht]
  · simp [stdE, matMulSliceC, OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul, hx, ht, Ne.symm hx]
  · simp [stdE, matMulSliceC, OMA.S_aist_border_rank_3x3_matrix_multiplication.matMul, hx, ht, Ne.symm hx]

lemma evalPairZ_h1Z (u w : Fin 3) :
    OMA.BR3Basis.evalPairZ (OMA.BR3Basis.h1Z u.1 w.1) = vecH1 u w := by
  have h00 : OMA.BR3Basis.evalPairZ [(OMA.BR3Basis.rawPairCode u.1 0 0 w.1, 1)] = stdE u 0 0 w :=
    evalPairZ_single u 0 0 w
  have h11 : OMA.BR3Basis.evalPairZ [(OMA.BR3Basis.rawPairCode u.1 1 1 w.1, -1)] = (-1 : ℂ) • stdE u 1 1 w := by
    simpa using evalPairZ_single_int u 1 1 w (-1)
  unfold OMA.BR3Basis.h1Z vecH1
  rw [evalPairZ_pair, h00, h11]
  simp [sub_eq_add_neg]

lemma evalPairZ_h2Z (u w : Fin 3) :
    OMA.BR3Basis.evalPairZ (OMA.BR3Basis.h2Z u.1 w.1) = vecH2 u w := by
  have h11 : OMA.BR3Basis.evalPairZ [(OMA.BR3Basis.rawPairCode u.1 1 1 w.1, 1)] = stdE u 1 1 w :=
    evalPairZ_single u 1 1 w
  have h22 : OMA.BR3Basis.evalPairZ [(OMA.BR3Basis.rawPairCode u.1 2 2 w.1, -1)] = (-1 : ℂ) • stdE u 2 2 w := by
    simpa using evalPairZ_single_int u 2 2 w (-1)
  unfold OMA.BR3Basis.h2Z vecH2
  rw [evalPairZ_pair, h11, h22]
  simp [sub_eq_add_neg]

lemma evalPairZ_h1_2h2Z (u w : Fin 3) :
    OMA.BR3Basis.evalPairZ (OMA.BR3Basis.h1_2h2Z u.1 w.1) = vecH1 u w + (2 : ℂ) • vecH2 u w := by
  have h00 : OMA.BR3Basis.evalPairZ [(OMA.BR3Basis.rawPairCode u.1 0 0 w.1, 1)] = stdE u 0 0 w :=
    evalPairZ_single u 0 0 w
  have h11 : OMA.BR3Basis.evalPairZ [(OMA.BR3Basis.rawPairCode u.1 1 1 w.1, 1)] = stdE u 1 1 w :=
    evalPairZ_single u 1 1 w
  have h22 : OMA.BR3Basis.evalPairZ [(OMA.BR3Basis.rawPairCode u.1 2 2 w.1, -2)] = (-2 : ℂ) • stdE u 2 2 w := by
    simpa using evalPairZ_single_int u 2 2 w (-2)
  unfold OMA.BR3Basis.h1_2h2Z vecH1 vecH2
  rw [evalPairZ_triple, h00, h11, h22]
  ext pq; simp; ring

lemma evalPairZ_twoh1_h2Z (u w : Fin 3) :
    OMA.BR3Basis.evalPairZ (OMA.BR3Basis.twoh1_h2Z u.1 w.1) = (2 : ℂ) • vecH1 u w + vecH2 u w := by
  have h00 : OMA.BR3Basis.evalPairZ [(OMA.BR3Basis.rawPairCode u.1 0 0 w.1, 2)] = (2 : ℂ) • stdE u 0 0 w := by
    simpa using evalPairZ_single_int u 0 0 w 2
  have h11 : OMA.BR3Basis.evalPairZ [(OMA.BR3Basis.rawPairCode u.1 1 1 w.1, -1)] = (-1 : ℂ) • stdE u 1 1 w := by
    simpa using evalPairZ_single_int u 1 1 w (-1)
  have h22 : OMA.BR3Basis.evalPairZ [(OMA.BR3Basis.rawPairCode u.1 2 2 w.1, -1)] = (-1 : ℂ) • stdE u 2 2 w := by
    simpa using evalPairZ_single_int u 2 2 w (-1)
  unfold OMA.BR3Basis.twoh1_h2Z vecH1 vecH2
  rw [evalPairZ_triple, h00, h11, h22]
  ext pq; simp; ring

lemma mem_spanPF_of_mem_pfBasisZ {p : List (Nat × Nat)} {v : List (Nat × Int)}
    (hv : v ∈ OMA.BR3Basis.pfBasisZ p) :
    OMA.BR3Basis.evalPairZ v ∈ OMA.BR3Basis.spanPF p := by
  refine Submodule.subset_span ?_
  rw [Finset.mem_coe, List.mem_toFinset]
  exact List.mem_map_of_mem hv

lemma span_profileBasis_eq_spanPF {p : List (Nat × Nat)} (hp : p ∈ pf115) :
    Submodule.span ℂ (profileBasis p 1 0) = OMA.BR3Basis.spanPF p := by
  have hp_all : p ∈ allProfiles := (List.mem_filter.mp hp).1
  have hnotP : isParamProfile p = false := by
    have := (List.mem_filter.mp hp).2; simpa using this
  apply le_antisymm
  · rw [Submodule.span_le]
    intro v hv
    rcases hv with ⟨⟨w, u⟩, rfl⟩ | hv
    · rw [← evalPairZ_m3VecZ u w]
      refine mem_spanPF_of_mem_pfBasisZ ?_
      rw [OMA.BR3Basis.pfBasisZ, List.mem_append]; left
      rw [OMA.BR3Basis.m3BasisZ, List.mem_flatMap]
      exact ⟨u.1, List.mem_range.mpr u.2, List.mem_map.mpr ⟨w.1, List.mem_range.mpr w.2, rfl⟩⟩
    · simp only [Set.mem_iUnion, Set.mem_union] at hv
      rcases hv with ⟨u, w, hv⟩
      have hmemSL : ∀ vec, vec ∈ (let v0 := if getVal p (nodeId u.1 0 w.1) > 0 then [[(OMA.BR3Basis.rawPairCode u.1 2 0 w.1, 1)]] else []
          let v1 := if getVal p (nodeId u.1 1 w.1) > 0 then [[(OMA.BR3Basis.rawPairCode u.1 1 0 w.1, 1)]] else []
          let v2 := if getVal p (nodeId u.1 2 w.1) > 0 then [[(OMA.BR3Basis.rawPairCode u.1 2 1 w.1, 1)]] else []
          let z := getVal p (nodeId u.1 3 w.1)
          let v3 := if z == 2 then [OMA.BR3Basis.h1Z u.1 w.1, OMA.BR3Basis.h2Z u.1 w.1]
            else if z == 1 then
              if getVal p (nodeId u.1 1 w.1) == 0 then [OMA.BR3Basis.h1_2h2Z u.1 w.1]
              else if getVal p (nodeId u.1 2 w.1) == 0 then [OMA.BR3Basis.twoh1_h2Z u.1 w.1]
              else if getVal p (nodeId u.1 4 w.1) > 0 then [OMA.BR3Basis.h1Z u.1 w.1]
              else if getVal p (nodeId u.1 5 w.1) > 0 then [OMA.BR3Basis.h2Z u.1 w.1]
              else []
            else []
          let v4 := if getVal p (nodeId u.1 4 w.1) > 0 then [[(OMA.BR3Basis.rawPairCode u.1 0 1 w.1, 1)]] else []
          let v5 := if getVal p (nodeId u.1 5 w.1) > 0 then [[(OMA.BR3Basis.rawPairCode u.1 1 2 w.1, 1)]] else []
          let v6 := if getVal p (nodeId u.1 6 w.1) > 0 then [[(OMA.BR3Basis.rawPairCode u.1 0 2 w.1, 1)]] else []
          v0 ++ v1 ++ v2 ++ v3 ++ v4 ++ v5 ++ v6) →
          OMA.BR3Basis.evalPairZ vec ∈ OMA.BR3Basis.spanPF p := fun vec hvec => by
        refine mem_spanPF_of_mem_pfBasisZ ?_
        rw [OMA.BR3Basis.pfBasisZ, List.mem_append]; right
        rw [OMA.BR3Basis.slBasisZ, List.mem_flatMap]
        exact ⟨u.1, List.mem_range.mpr u.2, List.mem_flatMap.mpr ⟨w.1, List.mem_range.mpr w.2, hvec⟩⟩
      rcases hv with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · split_ifs at h0 with hc
        · rcases h0 with rfl; rw [← evalPairZ_single u 2 0 w]; exact hmemSL _ (by simp [hc])
        · exact False.elim h0
      · split_ifs at h1 with hc
        · rcases h1 with rfl; rw [← evalPairZ_single u 1 0 w]; exact hmemSL _ (by simp [hc])
        · exact False.elim h1
      · split_ifs at h2 with hc
        · rcases h2 with rfl; rw [← evalPairZ_single u 2 1 w]; exact hmemSL _ (by simp [hc])
        · exact False.elim h2
      · split_ifs at h3 with hz2 hz1 ha1 ha2 hm1 hm2
        · rcases h3 with rfl | rfl
          · rw [← evalPairZ_h1Z u w]; exact hmemSL _ (by simp [hz2])
          · rw [← evalPairZ_h2Z u w]; exact hmemSL _ (by simp [hz2])
        · rcases h3 with rfl; rw [← evalPairZ_h1_2h2Z u w]; exact hmemSL _ (by simp [hz1, ha1])
        · rcases h3 with rfl; rw [← evalPairZ_twoh1_h2Z u w]; exact hmemSL _ (by simp [hz1, ha1, ha2])
        · rcases h3 with rfl; rw [← evalPairZ_h1Z u w]; exact hmemSL _ (by simp [hz1, ha1, ha2, hm1])
        · rcases h3 with rfl; rw [← evalPairZ_h2Z u w]; exact hmemSL _ (by simp [hz1, ha1, ha2, hm1, hm2])
        · exfalso
          have h02 := only_02_free_cartan p hp_all u w hz1 (by omega) (by omega) (by omega) (by omega)
          rcases h02 with ⟨rfl, rfl⟩
          have h11 : getVal p 11 = 1 := hz1
          have h5 : getVal p 5 ≠ 0 := ha1
          have h8 : getVal p 8 ≠ 0 := ha2
          have h14 : ¬ getVal p 14 > 0 := hm1
          have h17 : ¬ getVal p 17 > 0 := hm2
          have hisP : isParamProfile p = true := by
            simp only [isParamProfile, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
            exact ⟨⟨⟨⟨h11, by omega⟩, by omega⟩, by omega⟩, by omega⟩
          rw [hisP] at hnotP; exact Bool.noConfusion hnotP
        · exact False.elim h3
      · split_ifs at h4 with hc
        · rcases h4 with rfl; rw [← evalPairZ_single u 0 1 w]; exact hmemSL _ (by simp [hc])
        · exact False.elim h4
      · split_ifs at h5 with hc
        · rcases h5 with rfl; rw [← evalPairZ_single u 1 2 w]; exact hmemSL _ (by simp [hc])
        · exact False.elim h5
      · split_ifs at h6 with hc
        · rcases h6 with rfl; rw [← evalPairZ_single u 0 2 w]; exact hmemSL _ (by simp [hc])
        · exact False.elim h6
  · rw [OMA.BR3Basis.spanPF, Submodule.span_le]
    intro v hv
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hv
    rcases hv with ⟨vec, hvec, rfl⟩
    rw [OMA.BR3Basis.pfBasisZ, List.mem_append] at hvec
    rcases hvec with hm3 | hsl
    · rw [OMA.BR3Basis.m3BasisZ, List.mem_flatMap] at hm3
      rcases hm3 with ⟨u, hu, hw⟩
      rw [List.mem_map] at hw
      rcases hw with ⟨w, hw, rfl⟩
      rw [List.mem_range] at hu hw
      rw [evalPairZ_m3VecZ ⟨u, hu⟩ ⟨w, hw⟩]
      exact Submodule.subset_span (Or.inl ⟨(⟨w, hw⟩, ⟨u, hu⟩), rfl⟩)
    · rw [OMA.BR3Basis.slBasisZ, List.mem_flatMap] at hsl
      rcases hsl with ⟨u, hu, hw⟩
      rw [List.mem_flatMap] at hw
      rcases hw with ⟨w, hw, hmem⟩
      rw [List.mem_range] at hu hw
      let uF : Fin 3 := ⟨u, hu⟩
      let wF : Fin 3 := ⟨w, hw⟩
      have hmemU : ∀ x, x ∈ (if getVal p (nodeId u 0 w) > 0 then {stdE uF 2 0 wF} else ∅) ∪
          (if getVal p (nodeId u 1 w) > 0 then {stdE uF 1 0 wF} else ∅) ∪
          (if getVal p (nodeId u 2 w) > 0 then {stdE uF 2 1 wF} else ∅) ∪
          (if getVal p (nodeId u 3 w) = 2 then {vecH1 uF wF, vecH2 uF wF}
           else if getVal p (nodeId u 3 w) = 1 then
             if getVal p (nodeId u 1 w) = 0 then {vecH1 uF wF + (2 : ℂ) • vecH2 uF wF}
             else if getVal p (nodeId u 2 w) = 0 then {(2 : ℂ) • vecH1 uF wF + vecH2 uF wF}
             else if getVal p (nodeId u 4 w) > 0 then {vecH1 uF wF}
             else if getVal p (nodeId u 5 w) > 0 then {vecH2 uF wF}
             else {(1 : ℂ) • vecH1 uF wF + (0 : ℂ) • vecH2 uF wF}
           else ∅) ∪
          (if getVal p (nodeId u 4 w) > 0 then {stdE uF 0 1 wF} else ∅) ∪
          (if getVal p (nodeId u 5 w) > 0 then {stdE uF 1 2 wF} else ∅) ∪
          (if getVal p (nodeId u 6 w) > 0 then {stdE uF 0 2 wF} else ∅) →
          x ∈ Submodule.span ℂ (profileBasis p 1 0) := fun x hx =>
        Submodule.subset_span (Or.inr (Set.mem_iUnion.mpr ⟨uF, Set.mem_iUnion.mpr ⟨wF, hx⟩⟩))
      simp only [List.mem_append] at hmem
      rcases hmem with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · split_ifs at h0 with hc
        · simp only [List.mem_singleton] at h0; subst h0
          exact (evalPairZ_single uF 2 0 wF).symm ▸ hmemU _ (by simp [hc])
        · simp at h0
      · split_ifs at h1 with hc
        · simp only [List.mem_singleton] at h1; subst h1
          exact (evalPairZ_single uF 1 0 wF).symm ▸ hmemU _ (by simp [hc])
        · simp at h1
      · split_ifs at h2 with hc
        · simp only [List.mem_singleton] at h2; subst h2
          exact (evalPairZ_single uF 2 1 wF).symm ▸ hmemU _ (by simp [hc])
        · simp at h2
      · split_ifs at h3 with hz2 hz1 ha1 ha2 hm1 hm2
        · simp only [beq_iff_eq] at hz2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
          rcases h3 with rfl | rfl
          · exact (evalPairZ_h1Z uF wF).symm ▸ hmemU _ (by simp [hz2])
          · exact (evalPairZ_h2Z uF wF).symm ▸ hmemU _ (by simp [hz2])
        · simp only [beq_iff_eq] at hz1 ha1
          simp only [List.mem_singleton] at h3; subst h3
          exact (evalPairZ_h1_2h2Z uF wF).symm ▸ hmemU _ (by simp [hz1, ha1])
        · simp only [beq_iff_eq] at hz1 ha1 ha2
          simp only [List.mem_singleton] at h3; subst h3
          exact (evalPairZ_twoh1_h2Z uF wF).symm ▸ hmemU _ (by simp [hz1, ha1, ha2])
        · simp only [beq_iff_eq] at hz1 ha1 ha2
          simp only [List.mem_singleton] at h3; subst h3
          exact (evalPairZ_h1Z uF wF).symm ▸ hmemU _ (by simp [hz1, ha1, ha2, hm1])
        · simp only [beq_iff_eq] at hz1 ha1 ha2
          simp only [List.mem_singleton] at h3; subst h3
          exact (evalPairZ_h2Z uF wF).symm ▸ hmemU _ (by simp [hz1, ha1, ha2, hm1, hm2])
        · simp at h3
        · simp at h3
      · split_ifs at h4 with hc
        · simp only [List.mem_singleton] at h4; subst h4
          exact (evalPairZ_single uF 0 1 wF).symm ▸ hmemU _ (by simp [hc])
        · simp at h4
      · split_ifs at h5 with hc
        · simp only [List.mem_singleton] at h5; subst h5
          exact (evalPairZ_single uF 1 2 wF).symm ▸ hmemU _ (by simp [hc])
        · simp at h5
      · split_ifs at h6 with hc
        · simp only [List.mem_singleton] at h6; subst h6
          exact (evalPairZ_single uF 0 2 wF).symm ▸ hmemU _ (by simp [hc])
        · simp at h6

lemma span_profileBasis_eq_spanParam {p : List (Nat × Nat)} (hp : p ∈ param17) (a b : ℂ) :
    Submodule.span ℂ (profileBasis p a b) = OMA.BR3Basis.spanParam p a b := by
  have hp_all : p ∈ allProfiles := (List.mem_filter.mp hp).1
  have hisP : isParamProfile p = true := (List.mem_filter.mp hp).2
  apply le_antisymm
  · rw [Submodule.span_le]
    intro v hv
    rcases hv with ⟨⟨w, u⟩, rfl⟩ | hv
    · refine Submodule.mem_sup_left ?_
      rw [← evalPairZ_m3VecZ u w]
      refine mem_spanPF_of_mem_pfBasisZ ?_
      rw [OMA.BR3Basis.pfBasisZ, List.mem_append]; left
      rw [OMA.BR3Basis.m3BasisZ, List.mem_flatMap]
      exact ⟨u.1, List.mem_range.mpr u.2, List.mem_map.mpr ⟨w.1, List.mem_range.mpr w.2, rfl⟩⟩
    · simp only [Set.mem_iUnion, Set.mem_union] at hv
      rcases hv with ⟨u, w, hv⟩
      have hmemSL : ∀ vec, vec ∈ (let v0 := if getVal p (nodeId u.1 0 w.1) > 0 then [[(OMA.BR3Basis.rawPairCode u.1 2 0 w.1, 1)]] else []
          let v1 := if getVal p (nodeId u.1 1 w.1) > 0 then [[(OMA.BR3Basis.rawPairCode u.1 1 0 w.1, 1)]] else []
          let v2 := if getVal p (nodeId u.1 2 w.1) > 0 then [[(OMA.BR3Basis.rawPairCode u.1 2 1 w.1, 1)]] else []
          let z := getVal p (nodeId u.1 3 w.1)
          let v3 := if z == 2 then [OMA.BR3Basis.h1Z u.1 w.1, OMA.BR3Basis.h2Z u.1 w.1]
            else if z == 1 then
              if getVal p (nodeId u.1 1 w.1) == 0 then [OMA.BR3Basis.h1_2h2Z u.1 w.1]
              else if getVal p (nodeId u.1 2 w.1) == 0 then [OMA.BR3Basis.twoh1_h2Z u.1 w.1]
              else if getVal p (nodeId u.1 4 w.1) > 0 then [OMA.BR3Basis.h1Z u.1 w.1]
              else if getVal p (nodeId u.1 5 w.1) > 0 then [OMA.BR3Basis.h2Z u.1 w.1]
              else []
            else []
          let v4 := if getVal p (nodeId u.1 4 w.1) > 0 then [[(OMA.BR3Basis.rawPairCode u.1 0 1 w.1, 1)]] else []
          let v5 := if getVal p (nodeId u.1 5 w.1) > 0 then [[(OMA.BR3Basis.rawPairCode u.1 1 2 w.1, 1)]] else []
          let v6 := if getVal p (nodeId u.1 6 w.1) > 0 then [[(OMA.BR3Basis.rawPairCode u.1 0 2 w.1, 1)]] else []
          v0 ++ v1 ++ v2 ++ v3 ++ v4 ++ v5 ++ v6) →
          OMA.BR3Basis.evalPairZ vec ∈ OMA.BR3Basis.spanParam p a b := fun vec hvec => by
        refine Submodule.mem_sup_left (mem_spanPF_of_mem_pfBasisZ ?_)
        rw [OMA.BR3Basis.pfBasisZ, List.mem_append]; right
        rw [OMA.BR3Basis.slBasisZ, List.mem_flatMap]
        exact ⟨u.1, List.mem_range.mpr u.2, List.mem_flatMap.mpr ⟨w.1, List.mem_range.mpr w.2, hvec⟩⟩
      rcases hv with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · split_ifs at h0 with hc
        · rcases h0 with rfl; rw [← evalPairZ_single u 2 0 w]; exact hmemSL _ (by simp [hc])
        · exact False.elim h0
      · split_ifs at h1 with hc
        · rcases h1 with rfl; rw [← evalPairZ_single u 1 0 w]; exact hmemSL _ (by simp [hc])
        · exact False.elim h1
      · split_ifs at h2 with hc
        · rcases h2 with rfl; rw [← evalPairZ_single u 2 1 w]; exact hmemSL _ (by simp [hc])
        · exact False.elim h2
      · split_ifs at h3 with hz2 hz1 ha1 ha2 hm1 hm2
        · rcases h3 with rfl | rfl
          · rw [← evalPairZ_h1Z u w]; exact hmemSL _ (by simp [hz2])
          · rw [← evalPairZ_h2Z u w]; exact hmemSL _ (by simp [hz2])
        · rcases h3 with rfl; rw [← evalPairZ_h1_2h2Z u w]; exact hmemSL _ (by simp [hz1, ha1])
        · rcases h3 with rfl; rw [← evalPairZ_twoh1_h2Z u w]; exact hmemSL _ (by simp [hz1, ha1, ha2])
        · rcases h3 with rfl; rw [← evalPairZ_h1Z u w]; exact hmemSL _ (by simp [hz1, ha1, ha2, hm1])
        · rcases h3 with rfl; rw [← evalPairZ_h2Z u w]; exact hmemSL _ (by simp [hz1, ha1, ha2, hm1, hm2])
        · have h02 := only_02_free_cartan p hp_all u w hz1 (by omega) (by omega) (by omega) (by omega)
          rcases h02 with ⟨rfl, rfl⟩
          rcases h3 with rfl
          refine Submodule.mem_sup_right ?_
          rw [← evalPairZ_h1Z 0 2, ← evalPairZ_h2Z 0 2]
          exact Submodule.subset_span rfl
        · exact False.elim h3
      · split_ifs at h4 with hc
        · rcases h4 with rfl; rw [← evalPairZ_single u 0 1 w]; exact hmemSL _ (by simp [hc])
        · exact False.elim h4
      · split_ifs at h5 with hc
        · rcases h5 with rfl; rw [← evalPairZ_single u 1 2 w]; exact hmemSL _ (by simp [hc])
        · exact False.elim h5
      · split_ifs at h6 with hc
        · rcases h6 with rfl; rw [← evalPairZ_single u 0 2 w]; exact hmemSL _ (by simp [hc])
        · exact False.elim h6
  · refine sup_le ?_ ?_
    · rw [OMA.BR3Basis.spanPF, Submodule.span_le]
      intro v hv
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hv
      rcases hv with ⟨vec, hvec, rfl⟩
      rw [OMA.BR3Basis.pfBasisZ, List.mem_append] at hvec
      rcases hvec with hm3 | hsl
      · rw [OMA.BR3Basis.m3BasisZ, List.mem_flatMap] at hm3
        rcases hm3 with ⟨u, hu, hw⟩
        rw [List.mem_map] at hw
        rcases hw with ⟨w, hw, rfl⟩
        rw [List.mem_range] at hu hw
        rw [evalPairZ_m3VecZ ⟨u, hu⟩ ⟨w, hw⟩]
        exact Submodule.subset_span (Or.inl ⟨(⟨w, hw⟩, ⟨u, hu⟩), rfl⟩)
      · rw [OMA.BR3Basis.slBasisZ, List.mem_flatMap] at hsl
        rcases hsl with ⟨u, hu, hw⟩
        rw [List.mem_flatMap] at hw
        rcases hw with ⟨w, hw, hmem⟩
        rw [List.mem_range] at hu hw
        let uF : Fin 3 := ⟨u, hu⟩
        let wF : Fin 3 := ⟨w, hw⟩
        have hmemU : ∀ x, x ∈ (if getVal p (nodeId u 0 w) > 0 then {stdE uF 2 0 wF} else ∅) ∪
            (if getVal p (nodeId u 1 w) > 0 then {stdE uF 1 0 wF} else ∅) ∪
            (if getVal p (nodeId u 2 w) > 0 then {stdE uF 2 1 wF} else ∅) ∪
            (if getVal p (nodeId u 3 w) = 2 then {vecH1 uF wF, vecH2 uF wF}
             else if getVal p (nodeId u 3 w) = 1 then
               if getVal p (nodeId u 1 w) = 0 then {vecH1 uF wF + (2 : ℂ) • vecH2 uF wF}
               else if getVal p (nodeId u 2 w) = 0 then {(2 : ℂ) • vecH1 uF wF + vecH2 uF wF}
               else if getVal p (nodeId u 4 w) > 0 then {vecH1 uF wF}
               else if getVal p (nodeId u 5 w) > 0 then {vecH2 uF wF}
               else {a • vecH1 uF wF + b • vecH2 uF wF}
             else ∅) ∪
            (if getVal p (nodeId u 4 w) > 0 then {stdE uF 0 1 wF} else ∅) ∪
            (if getVal p (nodeId u 5 w) > 0 then {stdE uF 1 2 wF} else ∅) ∪
            (if getVal p (nodeId u 6 w) > 0 then {stdE uF 0 2 wF} else ∅) →
            x ∈ Submodule.span ℂ (profileBasis p a b) := fun x hx =>
          Submodule.subset_span (Or.inr (Set.mem_iUnion.mpr ⟨uF, Set.mem_iUnion.mpr ⟨wF, hx⟩⟩))
        simp only [List.mem_append] at hmem
        rcases hmem with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
        · split_ifs at h0 with hc
          · simp only [List.mem_singleton] at h0; subst h0
            exact (evalPairZ_single uF 2 0 wF).symm ▸ hmemU _ (by simp [hc])
          · simp at h0
        · split_ifs at h1 with hc
          · simp only [List.mem_singleton] at h1; subst h1
            exact (evalPairZ_single uF 1 0 wF).symm ▸ hmemU _ (by simp [hc])
          · simp at h1
        · split_ifs at h2 with hc
          · simp only [List.mem_singleton] at h2; subst h2
            exact (evalPairZ_single uF 2 1 wF).symm ▸ hmemU _ (by simp [hc])
          · simp at h2
        · split_ifs at h3 with hz2 hz1 ha1 ha2 hm1 hm2
          · simp only [beq_iff_eq] at hz2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
            rcases h3 with rfl | rfl
            · exact (evalPairZ_h1Z uF wF).symm ▸ hmemU _ (by simp [hz2])
            · exact (evalPairZ_h2Z uF wF).symm ▸ hmemU _ (by simp [hz2])
          · simp only [beq_iff_eq] at hz1 ha1
            simp only [List.mem_singleton] at h3; subst h3
            exact (evalPairZ_h1_2h2Z uF wF).symm ▸ hmemU _ (by simp [hz1, ha1])
          · simp only [beq_iff_eq] at hz1 ha1 ha2
            simp only [List.mem_singleton] at h3; subst h3
            exact (evalPairZ_twoh1_h2Z uF wF).symm ▸ hmemU _ (by simp [hz1, ha1, ha2])
          · simp only [beq_iff_eq] at hz1 ha1 ha2
            simp only [List.mem_singleton] at h3; subst h3
            exact (evalPairZ_h1Z uF wF).symm ▸ hmemU _ (by simp [hz1, ha1, ha2, hm1])
          · simp only [beq_iff_eq] at hz1 ha1 ha2
            simp only [List.mem_singleton] at h3; subst h3
            exact (evalPairZ_h2Z uF wF).symm ▸ hmemU _ (by simp [hz1, ha1, ha2, hm1, hm2])
          · simp at h3
          · simp at h3
        · split_ifs at h4 with hc
          · simp only [List.mem_singleton] at h4; subst h4
            exact (evalPairZ_single uF 0 1 wF).symm ▸ hmemU _ (by simp [hc])
          · simp at h4
        · split_ifs at h5 with hc
          · simp only [List.mem_singleton] at h5; subst h5
            exact (evalPairZ_single uF 1 2 wF).symm ▸ hmemU _ (by simp [hc])
          · simp at h5
        · split_ifs at h6 with hc
          · simp only [List.mem_singleton] at h6; subst h6
            exact (evalPairZ_single uF 0 2 wF).symm ▸ hmemU _ (by simp [hc])
          · simp at h6
    · rw [Submodule.span_le]; rintro _ rfl
      have hh1 : OMA.BR3Basis.evalPairZ (OMA.BR3Basis.h1Z 0 2) = vecH1 0 2 := evalPairZ_h1Z 0 2
      have hh2 : OMA.BR3Basis.evalPairZ (OMA.BR3Basis.h2Z 0 2) = vecH2 0 2 := evalPairZ_h2Z 0 2
      rw [hh1, hh2]
      simp only [isParamProfile, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hisP
      rcases hisP with ⟨⟨⟨⟨h11, h5⟩, h8⟩, h14⟩, h17⟩
      refine Submodule.subset_span (Or.inr (Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨2, ?_⟩⟩))
      simp only [Fin.val_zero, Fin.val_two, nodeId]
      simp [h11, show getVal p 5 ≠ 0 by omega, show getVal p 8 ≠ 0 by omega, h14, h17]

/-- **MAIN BRIDGE THEOREM FOR `br3_elim`:** Every `IsBorelApolar110 E` equals either
    `OMA.BR3Basis.spanPF p` (`p ∈ pf115`) or `OMA.BR3Basis.spanParam p a b` (`p ∈ param17`,
    `a ≠ 0 ∨ b ≠ 0`). -/
theorem borel110_classification_basis {E : Submodule ℂ (Pair → ℂ)} (hE : IsBorelApolar110 E) :
    (∃ p ∈ pf115, E = OMA.BR3Basis.spanPF p) ∨
    (∃ p ∈ param17, ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ E = OMA.BR3Basis.spanParam p a b) := by
  rcases borel110_eq_span_profileBasis hE with ⟨p, hp, rfl⟩ | ⟨p, hp, a, b, hab, rfl⟩
  · exact Or.inl ⟨p, hp, span_profileBasis_eq_spanPF hp⟩
  · exact Or.inr ⟨p, hp, a, b, hab, span_profileBasis_eq_spanParam hp a b⟩

end

end OMA.BR3BorelBridge
end

section
/-!
# `(111)` Border-Apolarity Elimination of All 512 Survivor Triples via Graph Min-Propagation

Every surviving 7-plane `E_i` (`i ∈ Fin 8`) has annihilators of ONLY two forms:
1. Single-coordinate kills `v((u, v), (v', w)) = 0` (`v ≠ v'`), encoded as an 81-bit `Nat` mask `kmasks[i]`,
2. Two-term diagonal equalities `v((u, v₁), (v₁, w)) = v((u, v₂), (v₂, w))`, encoded as an 18-bit `Nat` mask `emasks[i]`.

Four rounds of per-bucket min-propagation bound the number of unkilled representatives by `≤ 13 < 16`
across all `176` cyclic orbits (hence all `512` triples), yielding an injective linear map into
`Fin (reps.length) → ℂ` and `finrank ≤ 15 < 16`.
-/

namespace OMA.BR3Elim111

open OMA.BR3Apolarity OMA.BR3BorelEnum OMA.BR3Basis

/-- 81-bit single-coordinate kill masks for the 8 survivors. -/
def kmasks : List Nat :=
  [ 301714802935718411210744, 301714804061618326438904, 301714804202355806799832,
    301714804061618318444536, 301714804061618318575576, 301714804202355806275576,
    301714804202355806406616, 301714804061618318051320 ]

/-- 18-bit diagonal-edge masks for the 8 survivors: bit `2*(u*3+w)` is edge `(0,1)`, `+1` is edge `(1,2)`. -/
def emasks : List Nat :=
  [ 260063, 262123, 262095, 262095, 262095, 262095, 262095, 262095 ]

/-- O(1) bitmask kill check on `Pair` code `c < 81`. -/
def isKilledMask (km c : Nat) : Bool := (km >>> c) % 2 == 1

/-- O(1) bitmask diagonal-edge check between `v1` and `v2` at `(u, w)`. -/
def hasEdgeMask (em u w v1 v2 : Nat) : Bool :=
  let bit := 2 * (u * 3 + w)
  let e01 := (em >>> bit) % 2 == 1
  let e12 := (em >>> (bit + 1)) % 2 == 1
  if (v1 == 0 && v2 == 1) || (v1 == 1 && v2 == 0) then e01
  else if (v1 == 1 && v2 == 2) || (v1 == 2 && v2 == 1) then e12
  else false

/-- Integer evaluation of a sparse pair vector at raw code `c`. -/
def evalPairRawZ (entries : List (Nat × Int)) (c : Nat) : ℤ :=
  (entries.filter (fun e => e.1 == c)).foldl (fun acc e => acc + e.2) 0

lemma evalPairZ_eq_cast (entries : List (Nat × Int)) (pq : Pair) :
    evalPairZ entries pq = (evalPairRawZ entries (pairCode pq) : ℂ) := rfl

lemma surv8_killedMask_basis :
    ∀ i : Fin 8, ∀ u : Fin 3, ∀ v : Fin 3, ∀ vp : Fin 3, ∀ w : Fin 3,
      isKilledMask (kmasks.getD i.1 0) (rawPairCode u.1 v.1 vp.1 w.1) = true →
      ∀ b ∈ pfBasisZ (surv8.getD i.1 []), evalPairRawZ b (rawPairCode u.1 v.1 vp.1 w.1) = 0 := by
  decide

lemma surv8_edgeMask_basis :
    ∀ i : Fin 8, ∀ u : Fin 3, ∀ w : Fin 3, ∀ v1 : Fin 3, ∀ v2 : Fin 3,
      hasEdgeMask (emasks.getD i.1 0) u.1 w.1 v1.1 v2.1 = true →
      ∀ b ∈ pfBasisZ (surv8.getD i.1 []),
        evalPairRawZ b (rawPairCode u.1 v1.1 v1.1 w.1) =
        evalPairRawZ b (rawPairCode u.1 v2.1 v2.1 w.1) := by
  decide

lemma killedMask_eq_zero {i : Fin 8}
    {u v vp w : Fin 3} (hk : isKilledMask (kmasks.getD i.1 0) (rawPairCode u.1 v.1 vp.1 w.1) = true)
    {x : Pair → ℂ} (hx : x ∈ spanPF (surv8.getD i.1 [])) : x ((u, v), (vp, w)) = 0 := by
  unfold spanPF at hx
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
    (fun c _ _ ha => by simp [ha]) hx
  intro y hy
  simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_map] at hy
  rcases hy with ⟨b, hb, rfl⟩
  rw [evalPairZ_eq_cast]
  have h0 := surv8_killedMask_basis i u v vp w hk b hb
  change ((evalPairRawZ b (rawPairCode u.1 v.1 vp.1 w.1) : ℤ) : ℂ) = 0
  rw [h0]; simp

lemma edgeMask_eq {i : Fin 8}
    {u w v1 v2 : Fin 3} (he : hasEdgeMask (emasks.getD i.1 0) u.1 w.1 v1.1 v2.1 = true)
    {x : Pair → ℂ} (hx : x ∈ spanPF (surv8.getD i.1 [])) :
    x ((u, v1), (v1, w)) = x ((u, v2), (v2, w)) := by
  unfold spanPF at hx
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
    (fun c _ _ ha => by simp [ha]) hx
  intro y hy
  simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_map] at hy
  rcases hy with ⟨b, hb, rfl⟩
  rw [evalPairZ_eq_cast, evalPairZ_eq_cast]
  have h0 := surv8_edgeMask_basis i u w v1 v2 he b hb
  change ((evalPairRawZ b (rawPairCode u.1 v1.1 v1.1 w.1) : ℤ) : ℂ) =
         ((evalPairRawZ b (rawPairCode u.1 v2.1 v2.1 w.1) : ℤ) : ℂ)
  rw [h0]

/-- Encode `Triple = ((u1, v1), (v2, w2), (w3, u3))` as `Nat < 729`. -/
def tripleCode (t : Triple) : Nat :=
  ((((t.1.1.1 * 3 + t.1.2.1) * 3 + t.2.1.1.1) * 3 + t.2.1.2.1) * 3 + t.2.2.1.1) * 3 + t.2.2.2.1

abbrev rawTripleCode (u1 v1 v2 w2 w3 u3 : Nat) : Nat :=
  ((((u1 * 3 + v1) * 3 + v2) * 3 + w2) * 3 + w3) * 3 + u3

def decodeTriple (c : Nat) : Triple :=
  let u3 : Fin 3 := ⟨c % 3, Nat.mod_lt _ (by decide)⟩
  let w3 : Fin 3 := ⟨(c / 3) % 3, Nat.mod_lt _ (by decide)⟩
  let w2 : Fin 3 := ⟨(c / 9) % 3, Nat.mod_lt _ (by decide)⟩
  let v2 : Fin 3 := ⟨(c / 27) % 3, Nat.mod_lt _ (by decide)⟩
  let v1 : Fin 3 := ⟨(c / 81) % 3, Nat.mod_lt _ (by decide)⟩
  let u1 : Fin 3 := ⟨(c / 243) % 3, Nat.mod_lt _ (by decide)⟩
  ((u1, v1), (v2, w2), (w3, u3))

lemma decodeTriple_tripleCode (t : Triple) : decodeTriple (tripleCode t) = t := by
  rcases t with ⟨⟨⟨u1, hu1⟩, ⟨v1, hv1⟩⟩, ⟨⟨v2, hv2⟩, ⟨w2, hw2⟩⟩, ⟨⟨w3, hw3⟩, ⟨u3, hu3⟩⟩⟩
  simp only [decodeTriple, tripleCode, Prod.mk.injEq, Fin.mk.injEq]
  omega

lemma tripleCode_lt (t : Triple) : tripleCode t < 729 := by
  rcases t with ⟨⟨⟨u1, hu1⟩, ⟨v1, hv1⟩⟩, ⟨⟨v2, hv2⟩, ⟨w2, hw2⟩⟩, ⟨⟨w3, hw3⟩, ⟨u3, hu3⟩⟩⟩
  dsimp only [tripleCode]; omega

lemma decodeTriple_rawTripleCode {u1 v1 v2 w2 w3 u3 : Nat}
    (hu1 : u1 < 3) (hv1 : v1 < 3) (hv2 : v2 < 3) (hw2 : w2 < 3) (hw3 : w3 < 3) (hu3 : u3 < 3) :
    decodeTriple (rawTripleCode u1 v1 v2 w2 w3 u3) =
      ((⟨u1, hu1⟩, ⟨v1, hv1⟩), (⟨v2, hv2⟩, ⟨w2, hw2⟩), (⟨w3, hw3⟩, ⟨u3, hu3⟩)) := by
  simp only [decodeTriple, rawTripleCode, Prod.mk.injEq, Fin.mk.injEq]
  omega

/-- Fast O(1) killed check on encoded `Triple` `c < 729`. -/
def isKilledTriple (km1 km2 km3 c : Nat) : Bool :=
  let u3 := c % 3
  let w3 := (c / 3) % 3
  let w2 := (c / 9) % 3
  let v2 := (c / 27) % 3
  let v1 := (c / 81) % 3
  let u1 := (c / 243) % 3
  isKilledMask km1 (rawPairCode u1 v1 v2 w2) ||
  isKilledMask km2 (rawPairCode w3 u3 u1 v1) ||
  isKilledMask km3 (rawPairCode v2 w2 w3 u3)

/-- Fast O(1) diagonal-equality adjacency list on encoded `Triple` `c < 729`. -/
def adjTriple (em1 em2 em3 c : Nat) : List Nat :=
  let u3 := c % 3
  let w3 := (c / 3) % 3
  let w2 := (c / 9) % 3
  let v2 := (c / 27) % 3
  let v1 := (c / 81) % 3
  let u1 := (c / 243) % 3
  let a1 := if v1 == v2 then
      ([0, 1, 2].filter (fun v' => hasEdgeMask em1 u1 w2 v1 v')).map (fun v' => rawTripleCode u1 v' v' w2 w3 u3)
    else []
  let a2 := if u1 == u3 then
      ([0, 1, 2].filter (fun u' => hasEdgeMask em2 w3 v1 u1 u')).map (fun u' => rawTripleCode u' v1 v2 w2 w3 u')
    else []
  let a3 := if w2 == w3 then
      ([0, 1, 2].filter (fun w' => hasEdgeMask em3 v2 u3 w2 w')).map (fun w' => rawTripleCode u1 v1 v2 w' w' u3)
    else []
  a1 ++ a2 ++ a3

lemma killedTriple_eq_zero {i j k : Fin 8}
    {T : Triple → ℂ}
    (hT : T ∈ tens110 (spanPF (surv8.getD i.1 [])) ⊓
              tens101 ((spanPF (surv8.getD j.1 [])).map swapPair.toLinearMap) ⊓
              tens011 (spanPF (surv8.getD k.1 [])))
    {c : Nat} (hk : isKilledTriple (kmasks.getD i.1 0) (kmasks.getD j.1 0) (kmasks.getD k.1 0) c = true) :
    T (decodeTriple c) = 0 := by
  rcases hT with ⟨⟨h110, h101⟩, h011⟩
  unfold isKilledTriple at hk
  simp only [Bool.or_eq_true] at hk
  let u3 : Fin 3 := ⟨c % 3, Nat.mod_lt _ (by decide)⟩
  let w3 : Fin 3 := ⟨(c / 3) % 3, Nat.mod_lt _ (by decide)⟩
  let w2 : Fin 3 := ⟨(c / 9) % 3, Nat.mod_lt _ (by decide)⟩
  let v2 : Fin 3 := ⟨(c / 27) % 3, Nat.mod_lt _ (by decide)⟩
  let v1 : Fin 3 := ⟨(c / 81) % 3, Nat.mod_lt _ (by decide)⟩
  let u1 : Fin 3 := ⟨(c / 243) % 3, Nat.mod_lt _ (by decide)⟩
  change T ((u1, v1), (v2, w2), (w3, u3)) = 0
  rcases hk with (hk1 | hk2) | hk3
  · exact killedMask_eq_zero (i := i) (u := u1) (v := v1) (vp := v2) (w := w2) hk1 (h110 (w3, u3))
  · have hmem : (fun pq : Pair => T (pq.2, (v2, w2), pq.1)) ∈ spanPF (surv8.getD j.1 []) := by
      rcases h101 (v2, w2) with ⟨v, hv, hveq⟩
      have : v = (fun pq : Pair => T (pq.2, (v2, w2), pq.1)) := by
        ext ⟨a, b⟩
        have := congrFun hveq (b, a)
        simpa [swapPair] using this
      rwa [← this]
    exact killedMask_eq_zero (i := j) (u := w3) (v := u3) (vp := u1) (w := v1) hk2 hmem
  · exact killedMask_eq_zero (i := k) (u := v2) (v := w2) (vp := w3) (w := u3) hk3 (h011 (u1, v1))

lemma adjTriple_eq {i j k : Fin 8}
    {T : Triple → ℂ}
    (hT : T ∈ tens110 (spanPF (surv8.getD i.1 [])) ⊓
              tens101 ((spanPF (surv8.getD j.1 [])).map swapPair.toLinearMap) ⊓
              tens011 (spanPF (surv8.getD k.1 [])))
    {c c' : Nat} (hadj : c' ∈ adjTriple (emasks.getD i.1 0) (emasks.getD j.1 0) (emasks.getD k.1 0) c) :
    T (decodeTriple c) = T (decodeTriple c') := by
  rcases hT with ⟨⟨h110, h101⟩, h011⟩
  let u3 : Fin 3 := ⟨c % 3, Nat.mod_lt _ (by decide)⟩
  let w3 : Fin 3 := ⟨(c / 3) % 3, Nat.mod_lt _ (by decide)⟩
  let w2 : Fin 3 := ⟨(c / 9) % 3, Nat.mod_lt _ (by decide)⟩
  let v2 : Fin 3 := ⟨(c / 27) % 3, Nat.mod_lt _ (by decide)⟩
  let v1 : Fin 3 := ⟨(c / 81) % 3, Nat.mod_lt _ (by decide)⟩
  let u1 : Fin 3 := ⟨(c / 243) % 3, Nat.mod_lt _ (by decide)⟩
  dsimp only [adjTriple] at hadj
  simp only [List.mem_append] at hadj
  rcases hadj with (h1 | h2) | h3
  · split_ifs at h1 with hv
    · simp only [List.mem_map, List.mem_filter] at h1
      rcases h1 with ⟨v', ⟨hv'm, hed⟩, rfl⟩
      have hv'3 : v' < 3 := by simp at hv'm; omega
      have hveq : v1 = v2 := Fin.ext (by simpa [v1, v2, beq_iff_eq] using hv)
      rw [decodeTriple_rawTripleCode u1.2 hv'3 hv'3 w2.2 w3.2 u3.2]
      change T ((u1, v1), (v2, w2), (w3, u3)) = T ((u1, ⟨v', hv'3⟩), (⟨v', hv'3⟩, w2), (w3, u3))
      rw [← hveq]
      exact edgeMask_eq (i := i) (u := u1) (w := w2) (v1 := v1) (v2 := ⟨v', hv'3⟩) hed (h110 (w3, u3))
    · simp at h1
  · split_ifs at h2 with hu
    · simp only [List.mem_map, List.mem_filter] at h2
      rcases h2 with ⟨u', ⟨hu'm, hed⟩, rfl⟩
      have hu'3 : u' < 3 := by simp at hu'm; omega
      have hueq : u1 = u3 := Fin.ext (by simpa [u1, u3, beq_iff_eq] using hu)
      rw [decodeTriple_rawTripleCode hu'3 v1.2 v2.2 w2.2 w3.2 hu'3]
      change T ((u1, v1), (v2, w2), (w3, u3)) = T ((⟨u', hu'3⟩, v1), (v2, w2), (w3, ⟨u', hu'3⟩))
      rw [← hueq]
      have hmem : (fun pq : Pair => T (pq.2, (v2, w2), pq.1)) ∈ spanPF (surv8.getD j.1 []) := by
        rcases h101 (v2, w2) with ⟨v, hv, hveq⟩
        have : v = (fun pq : Pair => T (pq.2, (v2, w2), pq.1)) := by
          ext ⟨a, b⟩
          have := congrFun hveq (b, a)
          simpa [swapPair] using this
        rwa [← this]
      exact edgeMask_eq (i := j) (u := w3) (w := v1) (v1 := u1) (v2 := ⟨u', hu'3⟩) hed hmem
    · simp at h2
  · split_ifs at h3 with hw
    · simp only [List.mem_map, List.mem_filter] at h3
      rcases h3 with ⟨w', ⟨hw'm, hed⟩, rfl⟩
      have hw'3 : w' < 3 := by simp at hw'm; omega
      have hweq : w2 = w3 := Fin.ext (by simpa [w2, w3, beq_iff_eq] using hw)
      rw [decodeTriple_rawTripleCode u1.2 v1.2 v2.2 hw'3 hw'3 u3.2]
      change T ((u1, v1), (v2, w2), (w3, u3)) = T ((u1, v1), (v2, ⟨w', hw'3⟩), (⟨w', hw'3⟩, u3))
      rw [← hweq]
      exact edgeMask_eq (i := k) (u := v2) (w := u3) (v1 := w2) (v2 := ⟨w', hw'3⟩) hed (h011 (u1, v1))
    · simp at h3

/-! ### Per-Bucket 4-Round Min-Propagation -/

def tblGet (tbl : List (Nat × Nat)) (k cur : Nat) : Nat :=
  match tbl.find? (fun p => p.1 == k) with
  | some p => p.2
  | none => cur

def propStep (adj : Nat → List Nat) (tbl : List (Nat × Nat)) : List (Nat × Nat) :=
  tbl.map fun (t, cur) =>
    if cur == 0 then (t, 0)
    else (t, (adj t).foldl (fun m t' => min m (tblGet tbl t' cur)) cur)

def propBucket (isK : Nat → Bool) (adj : Nat → List Nat) (nodes : List Nat) : List (Nat × Nat) :=
  match nodes with
  | [t] => [(t, if isK t then 0 else t + 1)]
  | [t1, t2, t3] =>
    let init := [(t1, if isK t1 then 0 else t1 + 1),
                 (t2, if isK t2 then 0 else t2 + 1),
                 (t3, if isK t3 then 0 else t3 + 1)]
    propStep adj (propStep adj init)
  | _ =>
    let init := nodes.map fun t => (t, if isK t then 0 else t + 1)
    propStep adj (propStep adj (propStep adj (propStep adj init)))

def bucketReps (isK : Nat → Bool) (adj : Nat → List Nat) (nodes : List Nat) : List Nat :=
  (((propBucket isK adj nodes).map Prod.snd).filter (· > 0)).eraseDups

def relPairs : List (List (Nat × Nat)) :=
  [ [(0, 0), (1, 1), (2, 2)],
    [(0, 1)], [(0, 2)], [(1, 0)], [(1, 2)], [(2, 0)], [(2, 1)] ]

lemma relPairs_covers (a b : Fin 3) : ∃ ps ∈ relPairs, (a.1, b.1) ∈ ps := by
  fin_cases a <;> fin_cases b <;> decide

def allTripleBuckets : List (List Nat) :=
  relPairs.flatMap fun uPairs =>
    relPairs.flatMap fun vPairs =>
      relPairs.map fun wPairs =>
        uPairs.flatMap fun (u1, u3) =>
          vPairs.flatMap fun (v1, v2) =>
            wPairs.map fun (w2, w3) =>
              rawTripleCode u1 v1 v2 w2 w3 u3

lemma allTripleBuckets_covers (t : Triple) : ∃ b ∈ allTripleBuckets, tripleCode t ∈ b := by
  rcases t with ⟨⟨u1, v1⟩, ⟨v2, w2⟩, ⟨w3, u3⟩⟩
  obtain ⟨up, hup, hu⟩ := relPairs_covers u1 u3
  obtain ⟨vp, hvp, hv⟩ := relPairs_covers v1 v2
  obtain ⟨wp, hwp, hw⟩ := relPairs_covers w2 w3
  refine ⟨_, List.mem_flatMap.mpr ⟨up, hup, List.mem_flatMap.mpr ⟨vp, hvp, List.mem_map.mpr ⟨wp, hwp, rfl⟩⟩⟩, ?_⟩
  exact List.mem_flatMap.mpr ⟨(u1.1, u3.1), hu, List.mem_flatMap.mpr ⟨(v1.1, v2.1), hv, List.mem_map.mpr ⟨(w2.1, w3.1), hw, rfl⟩⟩⟩

def ValidTbl (T : Triple → ℂ) (tbl : List (Nat × Nat)) : Prop :=
  ∀ t v, (t, v) ∈ tbl →
    (v = 0 → T (decodeTriple t) = 0) ∧
    (∀ k, v = k + 1 → T (decodeTriple t) = T (decodeTriple k))

lemma validTbl_init {T : Triple → ℂ} {isK : Nat → Bool}
    (hK : ∀ c, isK c = true → T (decodeTriple c) = 0) (nodes : List Nat) :
    ValidTbl T (nodes.map fun t => (t, if isK t then 0 else t + 1)) := by
  intro t v hmem
  simp only [List.mem_map] at hmem
  rcases hmem with ⟨t', _, hpair⟩
  injection hpair with ht hv
  subst ht; subst hv
  by_cases hk : isK t' = true
  · simp only [hk, ↓reduceIte]
    exact ⟨fun _ => hK t' hk, fun k hk0 => by omega⟩
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h0 => by omega, fun k hk1 => congrArg (fun n => T (decodeTriple n)) (by omega)⟩

lemma validTbl_step {T : Triple → ℂ} {adj : Nat → List Nat}
    (hAdj : ∀ c c', c' ∈ adj c → T (decodeTriple c) = T (decodeTriple c'))
    {tbl : List (Nat × Nat)} (hV : ValidTbl T tbl) :
    ValidTbl T (propStep adj tbl) := by
  intro t v hmem
  simp only [propStep, List.mem_map] at hmem
  rcases hmem with ⟨⟨t', cur⟩, htc, hpair⟩
  have hcur : (cur = 0 → T (decodeTriple t') = 0) ∧
      (∀ k, cur = k + 1 → T (decodeTriple t') = T (decodeTriple k)) := hV t' cur htc
  by_cases hc0 : cur = 0
  · simp only [hc0, BEq.rfl, ↓reduceIte] at hpair
    injection hpair with ht hv
    subst ht; subst hv
    exact ⟨fun _ => hcur.1 hc0, fun k hk0 => by omega⟩
  · have hc0b : (cur == 0) = false := by simp [hc0]
    simp only [hc0b, Bool.false_eq_true, ↓reduceIte] at hpair
    injection hpair with ht hv
    subst ht; subst hv
    have hfold : ∀ (l : List Nat) (acc : Nat),
        ((acc = 0 → T (decodeTriple t') = 0) ∧ (∀ k, acc = k + 1 → T (decodeTriple t') = T (decodeTriple k))) →
        (∀ u ∈ l, T (decodeTriple t') = T (decodeTriple u)) →
        let r := l.foldl (fun m u => min m (tblGet tbl u cur)) acc
        (r = 0 → T (decodeTriple t') = 0) ∧ (∀ k, r = k + 1 → T (decodeTriple t') = T (decodeTriple k)) := by
      intro l
      induction l with
      | nil => intro acc hacc _; exact hacc
      | cons u rest ih =>
        intro acc hacc hl
        simp only [List.foldl_cons]
        refine ih (min acc (tblGet tbl u cur)) ?_ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        have htg : (tblGet tbl u cur = 0 → T (decodeTriple t') = 0) ∧
            (∀ k, tblGet tbl u cur = k + 1 → T (decodeTriple t') = T (decodeTriple k)) := by
          unfold tblGet
          cases hf : tbl.find? (fun p => p.1 == u) with
          | none => exact hcur
          | some p =>
            have hpm := List.mem_of_find?_eq_some hf
            have hpeq : p.1 = u := by simpa [beq_iff_eq] using List.find?_some hf
            have hVp := hV p.1 p.2 hpm
            rw [hpeq] at hVp
            have heq := hl u (List.mem_cons_self ..)
            rw [heq]; exact hVp
        rcases le_total acc (tblGet tbl u cur) with hle | hle
        · rw [min_eq_left hle]; exact hacc
        · rw [min_eq_right hle]; exact htg
    exact hfold (adj t') cur hcur (fun u hu => hAdj t' u hu)

lemma validTbl_propBucket {T : Triple → ℂ} {isK : Nat → Bool} {adj : Nat → List Nat}
    (hK : ∀ c, isK c = true → T (decodeTriple c) = 0)
    (hAdj : ∀ c c', c' ∈ adj c → T (decodeTriple c) = T (decodeTriple c'))
    (nodes : List Nat) :
    ValidTbl T (propBucket isK adj nodes) := by
  unfold propBucket
  split
  · exact validTbl_init hK [_]
  · exact validTbl_step hAdj (validTbl_step hAdj (validTbl_init hK [_, _, _]))
  · exact validTbl_step hAdj (validTbl_step hAdj (validTbl_step hAdj (validTbl_step hAdj (validTbl_init hK nodes))))

lemma mem_propBucket_fst (isK : Nat → Bool) (adj : Nat → List Nat) (nodes : List Nat)
    {c : Nat} (hc : c ∈ nodes) : ∃ v, (c, v) ∈ propBucket isK adj nodes := by
  have hstep : ∀ tbl, (∃ v, (c, v) ∈ tbl) → ∃ v, (c, v) ∈ propStep adj tbl := by
    rintro tbl ⟨v, hv⟩
    by_cases hv0 : v = 0
    · exact ⟨0, List.mem_map.mpr ⟨(c, v), hv, by simp [hv0]⟩⟩
    · have hv0b : (v == 0) = false := by simp [hv0]
      exact ⟨(adj c).foldl (fun m t' => min m (tblGet tbl t' v)) v,
        List.mem_map.mpr ⟨(c, v), hv, by simp [hv0b]⟩⟩
  have hinit : ∃ v, (c, v) ∈ (nodes.map fun t => (t, if isK t then 0 else t + 1)) :=
    ⟨if isK c then 0 else c + 1, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
  unfold propBucket
  split
  · simp only [List.mem_singleton] at hc; subst hc
    exact ⟨_, List.mem_singleton.mpr rfl⟩
  · exact hstep _ (hstep _ hinit)
  · exact hstep _ (hstep _ (hstep _ (hstep _ hinit)))

/-- Common diagonal-edge mask shared by all 8 survivors (`260063 &&& 262123 &&& 262095 = 260043`). -/
def eCommon : Nat := 260043

lemma eCommon_sub_emasks :
    ∀ i : Fin 8, ∀ u : Fin 3, ∀ w : Fin 3, ∀ v1 : Fin 3, ∀ v2 : Fin 3,
      hasEdgeMask eCommon u.1 w.1 v1.1 v2.1 = true →
      hasEdgeMask (emasks.getD i.1 0) u.1 w.1 v1.1 v2.1 = true := by
  decide

def diagBucket27 : List Nat :=
  (List.range 3).flatMap fun u =>
    (List.range 3).flatMap fun v =>
      (List.range 3).map fun w =>
        rawTripleCode u v v w w u

def nonDiagBuckets : List (List Nat) :=
  allTripleBuckets.filter (fun b => b.length != 27)

def propDiag27 : List (Nat × Nat) :=
  let adj := adjTriple eCommon eCommon eCommon
  let init := diagBucket27.map fun t => (t, t + 1)
  propStep adj (propStep adj (propStep adj (propStep adj (propStep adj (propStep adj init)))))

set_option maxRecDepth 2000 in
lemma diag27_all_zero_rep :
    (propDiag27.map Prod.snd).eraseDups = [1] := by
  decide

lemma diagBucket27_unique {b : List Nat} (hb : b ∈ allTripleBuckets) (hlen : b.length = 27) :
    b = diagBucket27 := by
  unfold allTripleBuckets at hb
  simp only [List.mem_flatMap, List.mem_map] at hb
  rcases hb with ⟨up, hup, vp, hvp, wp, hwp, rfl⟩
  have h1 : up = [(0, 0), (1, 1), (2, 2)] ∧ vp = [(0, 0), (1, 1), (2, 2)] ∧ wp = [(0, 0), (1, 1), (2, 2)] := by
    have hlen' : ∀ a ∈ relPairs, ∀ b ∈ relPairs, ∀ c ∈ relPairs,
        (a.flatMap fun (u1, u3) => b.flatMap fun (v1, v2) => c.map fun (w2, w3) =>
          rawTripleCode u1 v1 v2 w2 w3 u3).length = 27 →
        a = [(0, 0), (1, 1), (2, 2)] ∧ b = [(0, 0), (1, 1), (2, 2)] ∧ c = [(0, 0), (1, 1), (2, 2)] := by decide
    exact hlen' up hup vp hvp wp hwp hlen
  rcases h1 with ⟨rfl, rfl, rfl⟩
  decide

/-- Total representatives across the 342 non-diagonal buckets (size 1, 3, 9) for `(i, j, k)`. -/
def nonDiagReps111 (i j k : Nat) : List Nat :=
  let km1 := kmasks.getD i 0
  let km2 := kmasks.getD j 0
  let km3 := kmasks.getD k 0
  let em1 := emasks.getD i 0
  let em2 := emasks.getD j 0
  let em3 := emasks.getD k 0
  nonDiagBuckets.flatMap (bucketReps (isKilledTriple km1 km2 km3) (adjTriple em1 em2 em3))

/-- Abstract soundness theorem (keeps `nonDiagReps111` opaque during elaboration!). -/
lemma finrank_le_nonDiagReps_aux (S : Submodule ℂ (Triple → ℂ))
    (isK : Nat → Bool) (adj : Nat → List Nat)
    (hK : ∀ T ∈ S, ∀ c, isK c = true → T (decodeTriple c) = 0)
    (hAdj : ∀ T ∈ S, ∀ c c', c' ∈ adj c → T (decodeTriple c) = T (decodeTriple c'))
    (hCommon : ∀ T ∈ S, ∀ c c', c' ∈ adjTriple eCommon eCommon eCommon c → T (decodeTriple c) = T (decodeTriple c')) :
    Module.finrank ℂ S ≤ (nonDiagBuckets.flatMap (bucketReps isK adj)).length + 1 := by
  let reps : List Nat := 1 :: nonDiagBuckets.flatMap (bucketReps isK adj)
  let φ : S →ₗ[ℂ] (Fin reps.length → ℂ) :=
    { toFun := fun T idx => T.1 (decodeTriple (reps[idx] - 1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨T, hT⟩ hφ
    ext t
    change T t = 0
    obtain ⟨b, hb, hmem⟩ := allTripleBuckets_covers t
    by_cases hlen27 : b.length = 27
    · -- Diagonal 27-node bucket: connected by `eCommon` to vertex `0` (label `1`)!
      have hbd : b = diagBucket27 := diagBucket27_unique hb hlen27
      subst hbd
      have hstep : ∀ tbl, (∃ v, (tripleCode t, v) ∈ tbl) →
          ∃ v, (tripleCode t, v) ∈ propStep (adjTriple eCommon eCommon eCommon) tbl := by
        rintro tbl ⟨v, hv⟩
        by_cases hv0 : v = 0
        · exact ⟨0, List.mem_map.mpr ⟨(tripleCode t, v), hv, by simp [hv0]⟩⟩
        · have hv0b : (v == 0) = false := by simp [hv0]
          exact ⟨(adjTriple eCommon eCommon eCommon (tripleCode t)).foldl (fun m t' => min m (tblGet tbl t' v)) v,
            List.mem_map.mpr ⟨(tripleCode t, v), hv, by simp [hv0b]⟩⟩
      have hinit_mem : ∃ v, (tripleCode t, v) ∈ diagBucket27.map (fun x => (x, x + 1)) :=
        ⟨tripleCode t + 1, List.mem_map.mpr ⟨tripleCode t, hmem, rfl⟩⟩
      obtain ⟨v, hv⟩ := hstep _ (hstep _ (hstep _ (hstep _ (hstep _ (hstep _ hinit_mem)))))
      have hV_init : ValidTbl T (diagBucket27.map (fun x => (x, x + 1))) := by
        intro x w hxw
        simp only [List.mem_map] at hxw
        rcases hxw with ⟨x', _, hp⟩
        injection hp with hx hw; subst hx; subst hw
        exact ⟨fun h0 => by omega, fun k hk => congrArg (fun n => T (decodeTriple n)) (by omega)⟩
      have hV : ValidTbl T propDiag27 :=
        validTbl_step (hCommon T hT) (validTbl_step (hCommon T hT) (validTbl_step (hCommon T hT)
          (validTbl_step (hCommon T hT) (validTbl_step (hCommon T hT) (validTbl_step (hCommon T hT) hV_init)))))
      have htv := hV (tripleCode t) v hv
      rw [decodeTriple_tripleCode] at htv
      have hv1 : v = 1 := by
        have hmem_snd : v ∈ (propDiag27.map Prod.snd).eraseDups := by
          rw [List.mem_eraseDups]
          exact List.mem_map.mpr ⟨(tripleCode t, v), hv, rfl⟩
        rw [diag27_all_zero_rep] at hmem_snd
        simpa using hmem_snd
      rw [htv.2 0 hv1]
      have h0 := congrFun hφ ⟨0, by simp [reps]⟩
      simpa [φ, reps] using h0
    · -- Non-diagonal bucket (size 1, 3, or 9)
      have hbND : b ∈ nonDiagBuckets := by
        unfold nonDiagBuckets
        exact List.mem_filter.mpr ⟨hb, by simp [hlen27]⟩
      obtain ⟨v, hv⟩ := mem_propBucket_fst isK adj b hmem
      have hV := validTbl_propBucket (hK T hT) (hAdj T hT) b
      have htv := hV (tripleCode t) v hv
      rw [decodeTriple_tripleCode] at htv
      cases v with
      | zero => exact htv.1 rfl
      | succ m =>
        rw [htv.2 m rfl]
        have hrmem : m + 1 ∈ reps := by
          refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b, hbND, ?_⟩)
          unfold bucketReps
          rw [List.mem_eraseDups]
          refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(tripleCode t, m + 1), hv, rfl⟩, by simp⟩
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hrmem
        have h0 := congrFun hφ idx
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
        have hsub : reps[idx] - 1 = m := by
          have : reps[idx] = m + 1 := hidx
          omega
        rwa [hsub] at h0
  calc Module.finrank ℂ S
      ≤ Module.finrank ℂ (Fin reps.length → ℂ) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = reps.length := by simp
    _ = (nonDiagBuckets.flatMap (bucketReps isK adj)).length + 1 := by simp [reps]

lemma adjTriple_eCommon_sub (i j k : Fin 8) (c c' : Nat)
    (h : c' ∈ adjTriple eCommon eCommon eCommon c) :
    c' ∈ adjTriple (emasks.getD i.1 0) (emasks.getD j.1 0) (emasks.getD k.1 0) c := by
  dsimp only [adjTriple] at h ⊢
  simp only [List.mem_append] at h ⊢
  rcases h with (h1 | h2) | h3
  · left; left
    split_ifs at h1 ⊢
    · simp only [List.mem_map, List.mem_filter] at h1 ⊢
      rcases h1 with ⟨v', ⟨hv'm, hed⟩, rfl⟩
      have hv'3 : v' < 3 := by simp at hv'm; omega
      exact ⟨v', ⟨hv'm, eCommon_sub_emasks i ⟨(c / 243) % 3, Nat.mod_lt _ (by decide)⟩
        ⟨(c / 9) % 3, Nat.mod_lt _ (by decide)⟩ ⟨(c / 81) % 3, Nat.mod_lt _ (by decide)⟩
        ⟨v', hv'3⟩ hed⟩, rfl⟩
    · exact h1
  · left; right
    split_ifs at h2 ⊢
    · simp only [List.mem_map, List.mem_filter] at h2 ⊢
      rcases h2 with ⟨u', ⟨hu'm, hed⟩, rfl⟩
      have hu'3 : u' < 3 := by simp at hu'm; omega
      exact ⟨u', ⟨hu'm, eCommon_sub_emasks j ⟨(c / 3) % 3, Nat.mod_lt _ (by decide)⟩
        ⟨(c / 81) % 3, Nat.mod_lt _ (by decide)⟩ ⟨(c / 243) % 3, Nat.mod_lt _ (by decide)⟩
        ⟨u', hu'3⟩ hed⟩, rfl⟩
    · exact h2
  · right
    split_ifs at h3 ⊢
    · simp only [List.mem_map, List.mem_filter] at h3 ⊢
      rcases h3 with ⟨w', ⟨hw'm, hed⟩, rfl⟩
      have hw'3 : w' < 3 := by simp at hw'm; omega
      exact ⟨w', ⟨hw'm, eCommon_sub_emasks k ⟨(c / 27) % 3, Nat.mod_lt _ (by decide)⟩
        ⟨c % 3, Nat.mod_lt _ (by decide)⟩ ⟨(c / 9) % 3, Nat.mod_lt _ (by decide)⟩
        ⟨w', hw'3⟩ hed⟩, rfl⟩
    · exact h3

/-- Master soundness theorem: `finrank (tens110 E_i ⊓ tens101 (swap E_j) ⊓ tens011 E_k) ≤ (nonDiagReps111 i j k).length + 1`. -/
theorem finrank_111_le_allReps (i j k : Fin 8) :
    Module.finrank ℂ
      (tens110 (spanPF (surv8.getD i.1 [])) ⊓
       tens101 ((spanPF (surv8.getD j.1 [])).map swapPair.toLinearMap) ⊓
       tens011 (spanPF (surv8.getD k.1 [])) :
        Submodule ℂ (Triple → ℂ)) ≤ (nonDiagReps111 i.1 j.1 k.1).length + 1 :=
  finrank_le_nonDiagReps_aux _ _ _
    (fun _ hT _ hk => killedTriple_eq_zero (i := i) (j := j) (k := k) hT hk)
    (fun _ hT _ _ ha => adjTriple_eq (i := i) (j := j) (k := k) hT ha)
    (fun _ hT c c' ha => adjTriple_eq (i := i) (j := j) (k := k) hT (adjTriple_eCommon_sub i j k c c' ha))

/-! ### Cyclic Symmetry & Kernel Verification of All 176 Orbits -/

noncomputable def rotTriple : (Triple → ℂ) ≃ₗ[ℂ] (Triple → ℂ) where
  toFun T pqs := T (pqs.2.2, pqs.1, pqs.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun T pqs := T (pqs.2.1, pqs.2.2, pqs.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma finrank_111_rot (E1 E2 E3 : Submodule ℂ (Pair → ℂ)) :
    Module.finrank ℂ (tens110 E1 ⊓ tens101 (E2.map swapPair.toLinearMap) ⊓ tens011 E3 :
        Submodule ℂ (Triple → ℂ)) =
    Module.finrank ℂ (tens110 E3 ⊓ tens101 (E1.map swapPair.toLinearMap) ⊓ tens011 E2 :
        Submodule ℂ (Triple → ℂ)) := by
  have hmap : (tens110 E1 ⊓ tens101 (E2.map swapPair.toLinearMap) ⊓ tens011 E3).map rotTriple.toLinearMap =
      tens110 E3 ⊓ tens101 (E1.map swapPair.toLinearMap) ⊓ tens011 E2 := by
    ext T
    simp only [Submodule.mem_map, Submodule.mem_inf]
    constructor
    · rintro ⟨S, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro s; exact h3 s
      · intro q
        refine ⟨fun pq => S (pq.1, pq.2, q), h1 q, ?_⟩
        ext ⟨p, s⟩; rfl
      · intro p
        rcases h2 p with ⟨v, hv, hveq⟩
        have : (fun qs : Pair => rotTriple.toLinearMap S (p, qs.1, qs.2)) = v := by
          ext ⟨q, s⟩
          have := congrFun hveq (s, q)
          simpa [rotTriple, swapPair] using this.symm
        rwa [this]
    · rintro ⟨⟨h3, h1⟩, h2⟩
      refine ⟨rotTriple.symm T, ⟨⟨?_, ?_⟩, ?_⟩, rotTriple.apply_symm_apply T⟩
      · intro s
        rcases h1 s with ⟨v, hv, hveq⟩
        have : (fun pq : Pair => (rotTriple.symm T) (pq.1, pq.2, s)) = v := by
          ext ⟨p, q⟩
          have := congrFun hveq (q, p)
          simpa [rotTriple, swapPair] using this.symm
        rwa [this]
      · intro q
        refine ⟨fun ps => T (q, ps.1, ps.2), h2 q, ?_⟩
        ext ⟨p, s⟩; rfl
      · intro p; exact h3 p
  rw [← hmap, rotTriple.finrank_map_eq]

def isCanonOrbit (i j k : Nat) : Bool :=
  (i < j || (i == j && j <= k)) && (i < k || (i == k && j <= i))

def checkOrbitPair (i j : Nat) : Bool :=
  (List.range 8).all fun k =>
    if isCanonOrbit i j k then
      (nonDiagReps111 i j k).length ≤ 14
    else true

def checkOrbitRow (i : Nat) : Bool :=
  (List.range 8).all (checkOrbitPair i)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma checkOrbit_0 : checkOrbitRow 0 = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma checkOrbit_1 : checkOrbitRow 1 = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma checkOrbit_2 : checkOrbitRow 2 = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma checkOrbit_3 : checkOrbitRow 3 = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma checkOrbit_4 : checkOrbitRow 4 = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma checkOrbit_5 : checkOrbitRow 5 = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma checkOrbit_6 : checkOrbitRow 6 = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma checkOrbit_7 : checkOrbitRow 7 = true := by decide

/-- All 512 `(111)` triples of the 8 survivors have intersection dimension `≤ 15 < 16`. -/
theorem surv8_111_elim {p1 p2 p3 : List (Nat × Nat)}
    (hp1 : p1 ∈ surv8) (hp2 : p2 ∈ surv8) (hp3 : p3 ∈ surv8) :
    ¬ (16 ≤ Module.finrank ℂ
        (tens110 (spanPF p1) ⊓ tens101 ((spanPF p2).map swapPair.toLinearMap) ⊓ tens011 (spanPF p3) :
          Submodule ℂ (Triple → ℂ))) := by
  have hget : ∀ {i j k : Nat}, i < 8 → j < 8 → k < 8 → isCanonOrbit i j k = true →
      (nonDiagReps111 i j k).length ≤ 14 := by
    intro i j k hi hj hk hcan
    have hrow : checkOrbitRow i = true := by
      interval_cases i
      · exact checkOrbit_0
      · exact checkOrbit_1
      · exact checkOrbit_2
      · exact checkOrbit_3
      · exact checkOrbit_4
      · exact checkOrbit_5
      · exact checkOrbit_6
      · exact checkOrbit_7
    unfold checkOrbitRow checkOrbitPair at hrow
    simp only [List.all_eq_true, List.mem_range] at hrow
    have h := hrow j hj k hk
    simp only [hcan, ↓reduceIte, decide_eq_true_eq] at h
    exact h
  obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_iff_get.mp hp1
  obtain ⟨⟨j, hj⟩, rfl⟩ := List.mem_iff_get.mp hp2
  obtain ⟨⟨k, hk⟩, rfl⟩ := List.mem_iff_get.mp hp3
  have hlen8 : surv8.length = 8 := rfl
  have hi8 : i < 8 := hlen8 ▸ hi
  have hj8 : j < 8 := hlen8 ▸ hj
  have hk8 : k < 8 := hlen8 ▸ hk
  have hgetEq : ∀ (n : Nat) (hn : n < surv8.length), surv8.get ⟨n, hn⟩ = surv8.getD n [] := fun n hn => by
    simp [List.getD_eq_getElem?_getD, hn]
  rw [hgetEq i hi, hgetEq j hj, hgetEq k hk]
  have hbound : ∀ (a b c : Fin 8), isCanonOrbit a.1 b.1 c.1 = true →
      ¬ (16 ≤ Module.finrank ℂ
        (tens110 (spanPF (surv8.getD a.1 [])) ⊓
         tens101 ((spanPF (surv8.getD b.1 [])).map swapPair.toLinearMap) ⊓
         tens011 (spanPF (surv8.getD c.1 [])) :
          Submodule ℂ (Triple → ℂ))) := by
    intro a b c hcan hge
    have hle := finrank_111_le_allReps a b c
    have h15 := hget a.2 b.2 c.2 hcan
    omega
  by_cases h1 : isCanonOrbit i j k = true
  · exact hbound ⟨i, hi8⟩ ⟨j, hj8⟩ ⟨k, hk8⟩ h1
  · by_cases h2 : isCanonOrbit k i j = true
    · rw [finrank_111_rot]
      exact hbound ⟨k, hk8⟩ ⟨i, hi8⟩ ⟨j, hj8⟩ h2
    · have h3 : isCanonOrbit j k i = true := by
        unfold isCanonOrbit at h1 h2 ⊢
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
        omega
      rw [finrank_111_rot, finrank_111_rot]
      exact hbound ⟨j, hj8⟩ ⟨k, hk8⟩ ⟨i, hi8⟩ h3

end OMA.BR3Elim111
end

section
/-!
# `(210)` and `(120)` Border-Apolarity Elimination of `pf115` and `param17`

Uses disjoint torus-weight bucket decomposition + `OMA.BR3RankModP.gaussRankNat1009Aux`
to prove:
1. `pf115_elim`: every `p ∈ pf115 \ surv8` fails `Passes210120 16 (spanPF p)`.
2. `param17_elim`: every `p ∈ param17` fails `Passes210120 16 (spanParam p a b)` for all `(a, b) ≠ (0, 0)`,
   certified by `{-1, 0, 1}` integer dual vectors.
-/

namespace OMA.BR3Elim210

open OMA.BR3Apolarity OMA.BR3RankModP OMA.BR3BorelEnum OMA.BR3Basis OMA.BR3Elim111

/-! ### Section 1: Antisymmetrization Maps & Rank-Nullity -/

def idxCode (p : Idx) : Nat := p.1.1 * 3 + p.2.1

def decodeIdx (s : Nat) : Idx :=
  (⟨(s / 3) % 3, Nat.mod_lt _ (by decide)⟩, ⟨s % 3, Nat.mod_lt _ (by decide)⟩)

lemma idxCode_decodeIdx {s : Nat} (hs : s < 9) : idxCode (decodeIdx s) = s := by
  dsimp only [idxCode, decodeIdx]; omega

lemma decodeIdx_idxCode (p : Idx) : decodeIdx (idxCode p) = p := by
  rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  simp only [decodeIdx, idxCode, Prod.mk.injEq, Fin.mk.injEq]; omega

/-- Upper-triangular antisymmetrization map (`mode = true` for `210`, `false` for `120`). -/
noncomputable def antiMap (mode : Bool) : (Triple → ℂ) →ₗ[ℂ] (Triple → ℂ) where
  toFun T pqs :=
    if mode then
      if idxCode pqs.1 < idxCode pqs.2.2 then T pqs - T (pqs.2.2, pqs.2.1, pqs.1) else 0
    else
      if idxCode pqs.2.1 < idxCode pqs.2.2 then T pqs - T (pqs.1, pqs.2.2, pqs.2.1) else 0
  map_add' T₁ T₂ := by
    ext pqs; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c T := by
    ext pqs; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

lemma tens110_finrank_eq (E : Submodule ℂ (Pair → ℂ)) :
    Module.finrank ℂ (tens110 E) = 9 * Module.finrank ℂ E := by
  let e : tens110 E ≃ₗ[ℂ] (Idx → E) :=
    { toFun := fun T s => ⟨fun pq => T.1 (pq.1, pq.2, s), T.2 s⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun pqs => (f pqs.2.2).1 (pqs.1, pqs.2.1), fun s => (f s).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp [Fintype.card_prod]

lemma not_passes210120_of_antiRank_ge_129 {E : Submodule ℂ (Pair → ℂ)}
    (hdim : Module.finrank ℂ E ≤ 16) (mode : Bool)
    (hrank : 129 ≤ Module.finrank ℂ (LinearMap.range ((antiMap mode).domRestrict (tens110 E)))) :
    ¬ Passes210120 16 E := by
  intro ⟨h210, h120⟩
  have h144 : Module.finrank ℂ (tens110 E) ≤ 144 := by
    rw [tens110_finrank_eq]; omega
  have hrn := LinearMap.finrank_range_add_finrank_ker ((antiMap mode).domRestrict (tens110 E))
  have hker : Module.finrank ℂ (LinearMap.ker ((antiMap mode).domRestrict (tens110 E))) ≤ 15 := by omega
  -- Map `tens110 E ⊓ sym` injectively into `ker ((antiMap mode).domRestrict (tens110 E))`
  cases mode
  · -- mode = false (120)
    let φ : (tens110 E ⊓ sym120 : Submodule ℂ (Triple → ℂ)) →ₗ[ℂ]
        LinearMap.ker ((antiMap false).domRestrict (tens110 E)) :=
      { toFun := fun T => ⟨⟨T.1, T.2.1⟩, by
          rw [LinearMap.mem_ker]; ext ⟨p, q₁, q₂⟩
          change (if idxCode q₁ < idxCode q₂ then T.1 (p, q₁, q₂) - T.1 (p, q₂, q₁) else 0) = 0
          split_ifs
          · rw [T.2.2 p q₁ q₂]; ring
          · rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective φ := fun a b h => Subtype.ext (congrArg (fun x => x.1.1) h)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  · -- mode = true (210)
    let φ : (tens110 E ⊓ sym210 : Submodule ℂ (Triple → ℂ)) →ₗ[ℂ]
        LinearMap.ker ((antiMap true).domRestrict (tens110 E)) :=
      { toFun := fun T => ⟨⟨T.1, T.2.1⟩, by
          rw [LinearMap.mem_ker]; ext ⟨p₁, q, p₂⟩
          change (if idxCode p₁ < idxCode p₂ then T.1 (p₁, q, p₂) - T.1 (p₂, q, p₁) else 0) = 0
          split_ifs
          · rw [T.2.2 p₁ q p₂]; ring
          · rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective φ := fun a b h => Subtype.ext (congrArg (fun x => x.1.1) h)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega

/-! ### Section 2: Sparse `Triple` Vectors & `antiRowZ` Soundness -/

def evalTripleRawZ (entries : List (Nat × Int)) (c : Nat) : ℤ :=
  (entries.filter (fun e => e.1 == c)).foldl (fun acc e => acc + e.2) 0

def evalTripleZ (entries : List (Nat × Int)) : Triple → ℂ :=
  fun t => (evalTripleRawZ entries (tripleCode t) : ℂ)

def vecTens (v : Pair → ℂ) (s : Idx) : Triple → ℂ :=
  fun pqs => if pqs.2.2 = s then v (pqs.1, pqs.2.1) else 0

lemma vecTens_mem_tens110 {v : Pair → ℂ} {E : Submodule ℂ (Pair → ℂ)}
    (hv : v ∈ E) (s : Idx) : vecTens v s ∈ tens110 E := by
  intro s'
  change (fun pq : Pair => if s' = s then v pq else 0) ∈ E
  by_cases h : s' = s
  · simpa [h] using hv
  · simp only [h, ↓reduceIte]; exact E.zero_mem

abbrev rawTriple210 (a b c : Nat) : Nat := (a * 9 + b) * 9 + c

lemma tripleCode_eq_rawTriple210 (t : Triple) :
    tripleCode t = rawTriple210 (idxCode t.1) (idxCode t.2.1) (idxCode t.2.2) := by
  rcases t with ⟨⟨⟨u1, _⟩, ⟨v1, _⟩⟩, ⟨⟨v2, _⟩, ⟨w2, _⟩⟩, ⟨⟨w3, _⟩, ⟨u3, _⟩⟩⟩
  simp only [tripleCode, rawTriple210, idxCode]; ring

lemma pairCode_eq (pq : Pair) : pairCode pq = idxCode pq.1 * 9 + idxCode pq.2 := by
  rcases pq with ⟨⟨⟨u1, _⟩, ⟨v1, _⟩⟩, ⟨⟨v2, _⟩, ⟨w2, _⟩⟩⟩
  simp only [pairCode, idxCode]; ring

/-- Compute the sparse `Triple` vector `antiMap mode (vecTens (evalPairZ v) (decodeIdx s))`. -/
def antiRowZ (mode : Bool) (v : List (Nat × Int)) (s : Nat) : List (Nat × Int) :=
  v.flatMap fun (c, val) =>
    let p1 := c / 9
    let q := c % 9
    if mode then
      if p1 < s then [(rawTriple210 p1 q s, val)]
      else if s < p1 then [(rawTriple210 s q p1, -val)]
      else []
    else
      if q < s then [(rawTriple210 p1 q s, val)]
      else if s < q then [(rawTriple210 p1 s q, -val)]
      else []

lemma foldl_add_shift (l : List (Nat × Int)) (init : ℤ) :
    l.foldl (fun acc e => acc + e.2) init = init + l.foldl (fun acc e => acc + e.2) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + a.2), ih a.2]; ring

lemma evalTripleRawZ_append (l1 l2 : List (Nat × Int)) (c : Nat) :
    evalTripleRawZ (l1 ++ l2) c = evalTripleRawZ l1 c + evalTripleRawZ l2 c := by
  unfold evalTripleRawZ
  rw [List.filter_append, List.foldl_append, foldl_add_shift]

lemma evalTripleRawZ_nil (c : Nat) : evalTripleRawZ [] c = 0 := rfl

lemma evalPairRawZ_cons (a : Nat × Int) (rest : List (Nat × Int)) (c : Nat) :
    evalPairRawZ (a :: rest) c = (if a.1 = c then a.2 else 0) + evalPairRawZ rest c := by
  unfold evalPairRawZ
  by_cases h : a.1 = c
  · simp only [List.filter_cons, h, BEq.rfl, ↓reduceIte, List.foldl_cons, zero_add]
    exact foldl_add_shift _ a.2
  · have hb : (a.1 == c) = false := by simp [h]
    simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte, h, zero_add]

set_option maxHeartbeats 400000 in
lemma evalTripleZ_antiRowZ (mode : Bool) (v : List (Nat × Int)) (hv : ∀ e ∈ v, e.1 < 81)
    {s : Nat} (hs : s < 9) :
    evalTripleZ (antiRowZ mode v s) = antiMap mode (vecTens (evalPairZ v) (decodeIdx s)) := by
  induction v with
  | nil =>
    ext t
    simp [evalTripleZ, evalTripleRawZ, antiRowZ, antiMap, vecTens, evalPairZ]
  | cons a rest ih =>
    have ha81 : a.1 < 81 := hv a (List.mem_cons_self ..)
    have hrest : ∀ e ∈ rest, e.1 < 81 := fun e he => hv e (List.mem_cons_of_mem _ he)
    ext t
    have hsum : evalTripleZ (antiRowZ mode (a :: rest) s) t =
        evalTripleZ (antiRowZ mode [a] s) t + evalTripleZ (antiRowZ mode rest s) t := by
      simp only [antiRowZ, List.flatMap_cons, List.flatMap_nil, List.append_nil, evalTripleZ,
        evalTripleRawZ_append, Int.cast_add]
    rw [hsum, ih hrest]
    have hpair_split : evalPairZ (a :: rest) =
        evalPairZ [a] + evalPairZ rest := by
      ext pq
      simp only [Pi.add_apply, evalPairZ_eq_cast, evalPairRawZ_cons]
      have hnil : evalPairRawZ [] (pairCode pq) = 0 := rfl
      rw [hnil, add_zero, Int.cast_add]
    have hvec_split : vecTens (evalPairZ (a :: rest)) (decodeIdx s) =
        vecTens (evalPairZ [a]) (decodeIdx s) + vecTens (evalPairZ rest) (decodeIdx s) := by
      ext pqs; simp only [vecTens, Pi.add_apply, hpair_split]; split_ifs <;> ring
    rw [hvec_split, map_add, Pi.add_apply]
    congr 1
    -- Single element `[a]`!
    rcases a with ⟨c, val⟩
    dsimp only at ha81
    rcases t with ⟨p1, q, p2⟩
    have hp1 : idxCode p1 < 9 := by rcases p1 with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; dsimp [idxCode]; omega
    have hq : idxCode q < 9 := by rcases q with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; dsimp [idxCode]; omega
    have hp2 : idxCode p2 < 9 := by rcases p2 with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; dsimp [idxCode]; omega
    have heq_p2s : (p2 = decodeIdx s) ↔ (idxCode p2 = s) := by
      constructor
      · intro h; rw [h, idxCode_decodeIdx hs]
      · intro h; rw [← h, decodeIdx_idxCode]
    have heq_p1s : (p1 = decodeIdx s) ↔ (idxCode p1 = s) := by
      constructor
      · intro h; rw [h, idxCode_decodeIdx hs]
      · intro h; rw [← h, decodeIdx_idxCode]
    have heq_qs : (q = decodeIdx s) ↔ (idxCode q = s) := by
      constructor
      · intro h; rw [h, idxCode_decodeIdx hs]
      · intro h; rw [← h, decodeIdx_idxCode]
    have hsingle : ∀ x : Pair, evalPairZ [(c, val)] x = if c = pairCode x then (val : ℂ) else 0 := fun x => by
      rw [evalPairZ_eq_cast, evalPairRawZ_cons]
      have hnil : evalPairRawZ [] (pairCode x) = 0 := rfl
      rw [hnil, add_zero]; split_ifs <;> simp
    simp only [evalTripleZ, antiRowZ, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      antiMap, LinearMap.coe_mk, AddHom.coe_mk, vecTens, hsingle,
      tripleCode_eq_rawTriple210, pairCode_eq, heq_p2s, heq_p1s, heq_qs]
    cases mode
    · -- mode = false (120)
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : idxCode q < idxCode p2
      · simp only [hlt, ↓reduceIte]
        by_cases hcs : c % 9 < s
        · simp only [hcs, ↓reduceIte, evalTripleRawZ, List.filter_cons, List.filter_nil,
            rawTriple210, beq_iff_eq]
          by_cases h1 : (c / 9 * 9 + c % 9) * 9 + s = (idxCode p1 * 9 + idxCode q) * 9 + idxCode p2
          · have hEq : c = idxCode p1 * 9 + idxCode q ∧ idxCode p2 = s := by omega
            have hNe : ¬ (idxCode q = s) := by omega
            rw [if_pos h1]; simp [hEq.1, hEq.2, hNe]
          · rw [if_neg h1]; simp; split_ifs <;> simp_all <;> omega
        · by_cases hsc : s < c % 9
          · simp only [hcs, hsc, ↓reduceIte, evalTripleRawZ, List.filter_cons, List.filter_nil,
              rawTriple210, beq_iff_eq]
            by_cases h1 : (c / 9 * 9 + s) * 9 + c % 9 = (idxCode p1 * 9 + idxCode q) * 9 + idxCode p2
            · have hEq : c = idxCode p1 * 9 + idxCode p2 ∧ idxCode q = s := by omega
              have hNe : ¬ (idxCode p2 = s) := by omega
              rw [if_pos h1]; simp [hEq.1, hEq.2, hNe]
            · rw [if_neg h1]; simp; split_ifs <;> simp_all <;> omega
          · simp only [hcs, hsc, ↓reduceIte, evalTripleRawZ, List.filter_nil, List.foldl_nil, Int.cast_zero]
            split_ifs <;> simp_all <;> omega
      · simp only [hlt, ↓reduceIte]
        by_cases hcs : c % 9 < s
        · simp only [hcs, ↓reduceIte, evalTripleRawZ, List.filter_cons, List.filter_nil, rawTriple210, beq_iff_eq]
          rw [if_neg (by omega)]; simp
        · by_cases hsc : s < c % 9
          · simp only [hcs, hsc, ↓reduceIte, evalTripleRawZ, List.filter_cons, List.filter_nil, rawTriple210, beq_iff_eq]
            rw [if_neg (by omega)]; simp
          · simp [hcs, hsc, evalTripleRawZ]
    · -- mode = true (210)
      simp only [↓reduceIte]
      by_cases hlt : idxCode p1 < idxCode p2
      · simp only [hlt, ↓reduceIte]
        by_cases hcs : c / 9 < s
        · simp only [hcs, ↓reduceIte, evalTripleRawZ, List.filter_cons, List.filter_nil,
            rawTriple210, beq_iff_eq]
          by_cases h1 : (c / 9 * 9 + c % 9) * 9 + s = (idxCode p1 * 9 + idxCode q) * 9 + idxCode p2
          · have hEq : c = idxCode p1 * 9 + idxCode q ∧ idxCode p2 = s := by omega
            have hNe : ¬ (idxCode p1 = s) := by omega
            rw [if_pos h1]; simp [hEq.1, hEq.2, hNe]
          · rw [if_neg h1]; simp; split_ifs <;> simp_all <;> omega
        · by_cases hsc : s < c / 9
          · simp only [hcs, hsc, ↓reduceIte, evalTripleRawZ, List.filter_cons, List.filter_nil,
              rawTriple210, beq_iff_eq]
            by_cases h1 : (s * 9 + c % 9) * 9 + c / 9 = (idxCode p1 * 9 + idxCode q) * 9 + idxCode p2
            · have hEq : c = idxCode p2 * 9 + idxCode q ∧ idxCode p1 = s := by omega
              have hNe : ¬ (idxCode p2 = s) := by omega
              rw [if_pos h1]; simp [hEq.1, hEq.2, hNe]
            · rw [if_neg h1]
              simp only [List.foldl_nil, Int.cast_zero]
              by_cases hp2s : idxCode p2 = s
              · by_cases hc1 : c = idxCode p1 * 9 + idxCode q
                · omega
                · simp [hp2s, hc1]
                  by_cases hp1s : idxCode p1 = s
                  · omega
                  · simp [hp1s]
              · simp only [hp2s, ↓reduceIte, zero_sub]
                by_cases hp1s : idxCode p1 = s
                · by_cases hc2 : c = idxCode p2 * 9 + idxCode q
                  · omega
                  · simp [hp1s, hc2]
                · simp [hp1s]
          · simp only [hcs, hsc, ↓reduceIte, evalTripleRawZ, List.filter_nil, List.foldl_nil, Int.cast_zero]
            split_ifs <;> simp_all <;> omega
      · simp only [hlt, ↓reduceIte]
        by_cases hcs : c / 9 < s
        · simp only [hcs, ↓reduceIte, evalTripleRawZ, List.filter_cons, List.filter_nil, rawTriple210, beq_iff_eq]
          rw [if_neg (by omega)]; simp
        · by_cases hsc : s < c / 9
          · simp only [hcs, hsc, ↓reduceIte, evalTripleRawZ, List.filter_cons, List.filter_nil, rawTriple210, beq_iff_eq]
            have hne : (s * 9 + c % 9) * 9 + c / 9 ≠ (idxCode p1 * 9 + idxCode q) * 9 + idxCode p2 := by
              have hdiv : c / 9 < 9 := by omega
              have hmod : c % 9 < 9 := by omega
              generalize c / 9 = d at hsc hdiv ⊢
              generalize c % 9 = r at hmod ⊢
              omega
            rw [if_neg hne]; simp
          · simp [hcs, hsc, evalTripleRawZ]

/-! ### Section 3: Disjoint-Support Bucket Rank Lower Bound (`ZMod 1009`) -/

def coordBucket (mode : Bool) (c : Nat) : Nat :=
  let u1 := c / 243
  let v1 := (c / 81) % 3
  let v2 := (c / 27) % 3
  let w2 := (c / 9) % 3
  let s1 := (c / 3) % 3
  let s2 := c % 3
  if mode then
    let u_lo := min u1 s1
    let u_hi := max u1 s1
    let v0 := 2 + (if v2 == 0 then 1 else 0) - (if v1 == 0 then 1 else 0) - (if s2 == 0 then 1 else 0)
    let v1c := 2 + (if v2 == 1 then 1 else 0) - (if v1 == 1 then 1 else 0) - (if s2 == 1 then 1 else 0)
    let v2c := 2 + (if v2 == 2 then 1 else 0) - (if v1 == 2 then 1 else 0) - (if s2 == 2 then 1 else 0)
    ((((u_lo * 3 + u_hi) * 4 + v0) * 4 + v1c) * 4 + v2c) * 3 + w2
  else
    let w_lo := min w2 s2
    let w_hi := max w2 s2
    let v0 := 1 + (if v2 == 0 then 1 else 0) + (if s1 == 0 then 1 else 0) - (if v1 == 0 then 1 else 0)
    let v1c := 1 + (if v2 == 1 then 1 else 0) + (if s1 == 1 then 1 else 0) - (if v1 == 1 then 1 else 0)
    let v2c := 1 + (if v2 == 2 then 1 else 0) + (if s1 == 2 then 1 else 0) - (if v1 == 2 then 1 else 0)
    ((((u1 * 4 + v0) * 4 + v1c) * 4 + v2c) * 3 + w_lo) * 3 + w_hi

/-- Reduce an integer to `0..1008`. -/
def mod1009Int (x : ℤ) : Nat := (x % 1009).toNat

lemma mod1009Int_cast (x : ℤ) : ((mod1009Int x : Nat) : ZMod 1009) = (x : ZMod 1009) := by
  unfold mod1009Int
  have hnonneg : 0 ≤ x % 1009 := Int.emod_nonneg x (by decide)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
  exact ZMod.intCast_mod x 1009

noncomputable def supList (S : Nat → Submodule ℂ (Triple → ℂ)) : List Nat → Submodule ℂ (Triple → ℂ)
  | [] => ⊥
  | b :: rest => S b ⊔ supList S rest

/-- Disjoint-support sum bound: if subspaces `S_b ≤ W` are supported on pairwise disjoint
    coordinate buckets `b ∈ bs` (`bs.Nodup`), then `∑ finrank S_b ≤ finrank W`. -/
lemma sum_finrank_disjoint_buckets (bucket : Triple → Nat) (W : Submodule ℂ (Triple → ℂ))
    (bs : List Nat) (S : Nat → Submodule ℂ (Triple → ℂ))
    (hnodup : bs.Nodup)
    (hle : ∀ b ∈ bs, S b ≤ W)
    (hsupp : ∀ b ∈ bs, ∀ v ∈ S b, ∀ t, bucket t ≠ b → v t = 0) :
    (bs.map (fun b => Module.finrank ℂ (S b))).sum ≤ Module.finrank ℂ W := by
  have hsup : ∀ l : List Nat, l.Nodup →
      (∀ b ∈ l, S b ≤ W) →
      (∀ b ∈ l, ∀ v ∈ S b, ∀ t, bucket t ≠ b → v t = 0) →
      (l.map (fun b => Module.finrank ℂ (S b))).sum = Module.finrank ℂ (supList S l) ∧
      supList S l ≤ W ∧
      (∀ v ∈ supList S l, ∀ t, bucket t ∉ l → v t = 0) := by
    intro l
    induction l with
    | nil =>
      intro _ _ _
      refine ⟨?_, bot_le, fun v hv t _ => by simp [supList] at hv; rw [hv]; rfl⟩
      simp only [List.map_nil, List.sum_nil, supList]
      exact (finrank_bot ℂ (Triple → ℂ)).symm
    | cons b rest ih =>
      intro hnd hl hs
      rw [List.nodup_cons] at hnd
      rcases ih hnd.2 (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        (fun x hx => hs x (List.mem_cons_of_mem _ hx)) with ⟨hsum, hleR, hsuppR⟩
      have hdisj : S b ⊓ supList S rest = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v ⟨hvb, hvR⟩
        ext t
        by_cases hbt : bucket t = b
        · exact hsuppR v hvR t (by rw [hbt]; exact hnd.1)
        · exact hs b (List.mem_cons_self ..) v hvb t hbt
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (S b) (supList S rest)
      rw [hdisj, finrank_bot, add_zero] at hadd
      refine ⟨?_, sup_le (hl b (List.mem_cons_self ..)) hleR, ?_⟩
      · simp only [List.map_cons, List.sum_cons, supList, hsum, hadd.symm]
        rfl
      · intro v hv t ht
        simp only [supList, Submodule.mem_sup] at hv
        rcases hv with ⟨v1, hv1, v2, hv2, rfl⟩
        have h1 : v1 t = 0 := hs b (List.mem_cons_self ..) v1 hv1 t (fun heq => ht (heq ▸ List.mem_cons_self ..))
        have h2 : v2 t = 0 := hsuppR v2 hv2 t (fun hm => ht (List.mem_cons_of_mem _ hm))
        simp [h1, h2]
  rcases hsup bs hnodup hle hsupp with ⟨heq, hleW, _⟩
  rw [heq]
  exact Submodule.finrank_mono hleW

/-- Single-bucket `ZMod 1009` rank lower bound on `span_ℂ (rds.map evalTripleZ)`. -/
lemma bucketRank_le_finrank_span (rds : List (List (Nat × Int)))
    (cols : List Nat) (hnodup : cols.Nodup)
    (hcols : ∀ c ∈ cols, c < 729)
    (hsupp : ∀ rd ∈ rds, ∀ e ∈ rd, e.1 ∈ cols) :
    let modRows := rds.map (fun r => cols.map (fun c => mod1009Int (evalTripleRawZ r c)))
    gaussRankNat1009Aux cols.length modRows ≤
      Module.finrank ℂ (Submodule.span ℂ (↑(rds.map evalTripleZ).toFinset : Set (Triple → ℂ))) := by
  intro modRows
  have : Fact (Nat.Prime 1009) := ⟨prime_1009⟩
  -- Build the integer matrix M : Matrix (Fin rds.length) (Fin cols.length) ℤ
  let M : Matrix (Fin rds.length) (Fin cols.length) ℤ :=
    fun i j => evalTripleRawZ rds[i] cols[j]
  -- Step 1: gaussRankNat1009Aux ≤ finrank (ZMod 1009) (span of rows of M mod 1009)
  have hlen : ∀ r ∈ modRows, cols.length ≤ r.length := by
    intro r hr
    simp only [modRows, List.mem_map] at hr
    rcases hr with ⟨rd, _, rfl⟩
    simp
  have h1 := gaussRankNat1009Aux_le_finrank_span cols.length modRows hlen
  -- Relate span of `listToVec` to `(M.map Int.cast)ᵀ.rank`
  have h2 : Module.finrank (ZMod 1009)
      (Submodule.span (ZMod 1009) {v | ∃ r ∈ modRows, v = listToVec cols.length r}) ≤
      (M.map (Int.cast : ℤ → ZMod 1009)).rank := by
    rw [← Matrix.rank_transpose, Matrix.rank, Matrix.range_mulVecLin]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro v ⟨r, hr, rfl⟩
    simp only [modRows, List.mem_map] at hr
    rcases hr with ⟨rd, hrd, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hrd
    have hi' : rds[i] = rd := by simpa using hi
    refine Submodule.subset_span ⟨i, ?_⟩
    ext j
    simp only [Matrix.col_apply, Matrix.transpose_apply, listToVec, M]
    have hget : (cols.map (fun c => mod1009Int (evalTripleRawZ rd c))).getD j.1 0 =
        mod1009Int (evalTripleRawZ rds[i] cols[j]) := by
      simp [List.getD_eq_getElem?_getD, j.2, hi']
    rw [hget, mod1009Int_cast]
    rfl
  -- Step 2: ZMod 1009 rank ≤ ℂ rank
  have h3 : (M.map (Int.cast : ℤ → ZMod 1009)).rank ≤ (M.map (Int.cast : ℤ → ℂ)).rank :=
    rank_zmod_le_rank_complex M
  -- Step 3: ℂ rank = finrank of span of rows of M in ℂ^{cols.length} ≤ finrank of span of evalTripleZ
  have h4 : (M.map (Int.cast : ℤ → ℂ)).rank ≤
      Module.finrank ℂ (Submodule.span ℂ (↑(rds.map evalTripleZ).toFinset : Set (Triple → ℂ))) := by
    rw [← Matrix.rank_transpose, Matrix.rank, Matrix.range_mulVecLin]
    -- Define the injective lifting map `(Fin cols.length → ℂ) →ₗ[ℂ] (Triple → ℂ)`
    let lift : (Fin cols.length → ℂ) →ₗ[ℂ] (Triple → ℂ) :=
      { toFun := fun v t =>
          match cols.finIdxOf? (tripleCode t) with
          | some j => v j
          | none => 0
        map_add' := fun u v => by ext t; dsimp only [Pi.add_apply]; cases cols.finIdxOf? (tripleCode t) <;> simp
        map_smul' := fun c v => by ext t; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; cases cols.finIdxOf? (tripleCode t) <;> simp }
    have hinj : Function.Injective lift := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      ext j
      have h0 := congrFun hv (decodeTriple cols[j])
      dsimp only [lift, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
      have hlt := hcols cols[j] (List.getElem_mem j.2)
      have htc : tripleCode (decodeTriple cols[j]) = cols[j] := by
        -- prove directly for any c < 729
        have : ∀ n < 729, tripleCode (decodeTriple n) = n := by
          intro n hn; simp only [tripleCode, decodeTriple]; omega
        exact this cols[j] hlt
      rw [htc] at h0
      have hidx : cols.finIdxOf? cols[j] = some j := by
        rw [List.finIdxOf?_eq_some_iff]
        exact ⟨rfl, fun k hk => fun heq => absurd ((List.nodup_iff_injective_getElem.mp hnodup) heq) (by omega)⟩
      rw [hidx] at h0
      exact h0
    let MT : Matrix (Fin cols.length) (Fin rds.length) ℂ := Matrix.transpose (M.map (Int.cast : ℤ → ℂ))
    have hmap_le : (Submodule.span ℂ (Set.range MT.col)).map lift ≤
        Submodule.span ℂ (rds.map evalTripleZ).toFinset := by
      rw [Submodule.map_span_le]
      rintro _ ⟨i, rfl⟩
      have heq : lift (MT.col i) = evalTripleZ rds[i] := by
        ext t
        dsimp only [lift, LinearMap.coe_mk, AddHom.coe_mk, MT, Matrix.col_apply, Matrix.transpose_apply,
          Matrix.map_apply, M, evalTripleZ]
        cases hf : cols.finIdxOf? (tripleCode t) with
        | some j =>
          have hcj : cols[j] = tripleCode t := (List.finIdxOf?_eq_some_iff.mp hf).1
          dsimp only
          change ((evalTripleRawZ rds[i] cols[j] : ℤ) : ℂ) = ((evalTripleRawZ rds[i] (tripleCode t) : ℤ) : ℂ)
          rw [hcj]
        | none =>
          have hnot : tripleCode t ∉ cols := List.finIdxOf?_eq_none_iff.mp hf
          have hflt : (rds[i].filter (fun e => e.1 == tripleCode t)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro e he
            simp only [beq_iff_eq]
            intro heq
            exact hnot (heq ▸ hsupp rds[i] (List.getElem_mem i.2) e he)
          dsimp only
          change (0 : ℂ) = ((evalTripleRawZ rds[i] (tripleCode t) : ℤ) : ℂ)
          unfold evalTripleRawZ
          rw [hflt]
          simp
      rw [heq]
      refine Submodule.subset_span ?_
      simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_map]
      exact ⟨rds[i], List.getElem_mem i.2, rfl⟩
    calc Module.finrank ℂ (Submodule.span ℂ (Set.range MT.col))
        = Module.finrank ℂ ((Submodule.span ℂ (Set.range MT.col)).map lift) :=
          (Submodule.equivMapOfInjective lift hinj _).finrank_eq
      _ ≤ Module.finrank ℂ (Submodule.span ℂ (↑(rds.map evalTripleZ).toFinset : Set (Triple → ℂ))) :=
          Submodule.finrank_mono hmap_le
  exact le_trans h1 (le_trans h2 (le_trans h3 h4))

/-! ### Section 4: Grouping Sparse Rows by Bucket & `pf115` Elimination -/

/-- Insert a sparse vector into a `(bucketId, rows)` association list. -/
def insertBucket (b : Nat) (rd : List (Nat × Int)) :
    List (Nat × List (List (Nat × Int))) → List (Nat × List (List (Nat × Int)))
  | [] => [(b, [rd])]
  | (b', rds) :: rest =>
    if b == b' then (b', rd :: rds) :: rest
    else (b', rds) :: insertBucket b rd rest

/-- Group nonzero sparse vectors by `coordBucket mode` of their first entry. -/
def groupByBucket (mode : Bool) (vecs : List (List (Nat × Int))) :
    List (Nat × List (List (Nat × Int))) :=
  vecs.foldl (fun acc rd =>
    match rd with
    | [] => acc
    | e :: _ => insertBucket (coordBucket mode e.1) rd acc) []

/-- Compute `ZMod 1009` rank of a single bucket's sparse rows. -/
def bucketRankSparse (rds : List (List (Nat × Int))) : Nat :=
  let cols := (rds.flatMap (fun r => r.map Prod.fst)).dedup
  let modRows := rds.map (fun r => cols.map (fun c => mod1009Int (evalTripleRawZ r c)))
  gaussRankNat1009Aux cols.length modRows

/-- Check every bucket's rows are homogeneous and `< 729`, and return the sum of bucket ranks. -/
def antiRowsOfBasis (mode : Bool) (basis : List (List (Nat × Int))) : List (List (Nat × Int)) :=
  basis.flatMap fun v => (List.range 9).map fun s => antiRowZ mode v s

def checkBasisHomog (mode : Bool) (basis : List (List (Nat × Int))) : Bool :=
  (basis.all fun v => v.all fun e => e.1 < 81) &&
  ((antiRowsOfBasis mode basis).all fun rd =>
    match rd with
    | [] => true
    | e :: rest =>
      let b := coordBucket mode e.1
      (e.1 < 729) && rest.all (fun e' => e'.1 < 729 && coordBucket mode e'.1 == b))

def antiRankMod1009 (mode : Bool) (basis : List (List (Nat × Int))) : Nat :=
  ((groupByBucket mode (antiRowsOfBasis mode basis)).map fun br => bucketRankSparse br.2).sum

lemma insertBucket_nodup (b : Nat) (rd : List (Nat × Int))
    (acc : List (Nat × List (List (Nat × Int))))
    (hnd : (acc.map Prod.fst).Nodup) :
    ((insertBucket b rd acc).map Prod.fst).Nodup := by
  induction acc with
  | nil => simp [insertBucket]
  | cons x rest ih =>
    rcases x with ⟨b', rds⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold insertBucket
    by_cases h : b = b'
    · simp [h, hnd.1, hnd.2]
    · have hb : (b == b') = false := by simp [h]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      have hsub : ∀ l : List (Nat × List (List (Nat × Int))), ∀ k,
          k ∈ (insertBucket b rd l).map Prod.fst → k = b ∨ k ∈ l.map Prod.fst := by
        intro l
        induction l with
        | nil => intro k hk; simp [insertBucket] at hk; exact Or.inl hk
        | cons y ys ihy =>
          intro k hk
          rcases y with ⟨by', rys⟩
          unfold insertBucket at hk
          by_cases hby : b = by'
          · simp only [hby, BEq.rfl, ↓reduceIte] at hk; exact Or.inr hk
          · have hbyb : (b == by') = false := by simp [hby]
            simp only [hbyb, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons] at hk
            rcases hk with rfl | hk'
            · exact Or.inr (List.mem_cons_self ..)
            · rcases ihy k hk' with rfl | hm
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem _ hm)
      rcases hsub rest b' hmem with rfl | hm
      · exact h rfl
      · exact hnd.1 hm

lemma insertBucket_mem_rows {b : Nat} {rd : List (Nat × Int)}
    {acc : List (Nat × List (List (Nat × Int)))}
    {b0 : Nat} {rds0 : List (List (Nat × Int))}
    (hmem : (b0, rds0) ∈ insertBucket b rd acc) :
    ∀ r ∈ rds0, (r = rd ∧ b0 = b) ∨ ∃ rds1, (b0, rds1) ∈ acc ∧ r ∈ rds1 := by
  induction acc generalizing rds0 with
  | nil =>
    simp only [insertBucket, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    intro r hr; simp at hr; exact Or.inl ⟨hr, rfl⟩
  | cons x rest ih =>
    rcases x with ⟨b', rds'⟩
    unfold insertBucket at hmem
    by_cases h : b = b'
    · simp only [h, BEq.rfl, ↓reduceIte, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | hrest
      · intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr'
        · exact Or.inl ⟨rfl, h.symm⟩
        · exact Or.inr ⟨rds', List.mem_cons_self .., hr'⟩
      · intro r hr
        exact Or.inr ⟨rds0, List.mem_cons_of_mem _ hrest, hr⟩
    · have hb : (b == b') = false := by simp [h]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | hrest
      · intro r hr; exact Or.inr ⟨rds0, List.mem_cons_self .., hr⟩
      · intro r hr
        rcases ih hrest r hr with h1 | ⟨rds1, h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨rds1, List.mem_cons_of_mem _ h1, h2⟩

lemma groupByBucket_props (mode : Bool) (vecs : List (List (Nat × Int)))
    (hhom : ∀ rd ∈ vecs, match rd with
      | [] => True
      | e :: rest => e.1 < 729 ∧ ∀ e' ∈ rest, e'.1 < 729 ∧ coordBucket mode e'.1 = coordBucket mode e.1) :
    ((groupByBucket mode vecs).map Prod.fst).Nodup ∧
    ∀ b rds, (b, rds) ∈ groupByBucket mode vecs →
      ∀ rd ∈ rds, rd ∈ vecs ∧ ∀ e ∈ rd, e.1 < 729 ∧ coordBucket mode e.1 = b := by
  have hfold : ∀ (l : List (List (Nat × Int))) (acc : List (Nat × List (List (Nat × Int)))),
      (∀ rd ∈ l, match rd with
        | [] => True
        | e :: rest => e.1 < 729 ∧ ∀ e' ∈ rest, e'.1 < 729 ∧ coordBucket mode e'.1 = coordBucket mode e.1) →
      (acc.map Prod.fst).Nodup →
      (∀ b rds, (b, rds) ∈ acc → ∀ rd ∈ rds, rd ∈ vecs ∧ ∀ e ∈ rd, e.1 < 729 ∧ coordBucket mode e.1 = b) →
      (∀ rd ∈ l, rd ∈ vecs) →
      ((l.foldl (fun acc rd => match rd with | [] => acc | e :: _ => insertBucket (coordBucket mode e.1) rd acc) acc).map Prod.fst).Nodup ∧
      ∀ b rds, (b, rds) ∈ l.foldl (fun acc rd => match rd with | [] => acc | e :: _ => insertBucket (coordBucket mode e.1) rd acc) acc →
        ∀ rd ∈ rds, rd ∈ vecs ∧ ∀ e ∈ rd, e.1 < 729 ∧ coordBucket mode e.1 = b := by
    intro l
    induction l with
    | nil => intro acc _ hnd hacc _; exact ⟨hnd, hacc⟩
    | cons rd rest ih =>
      intro acc hl hnd hacc hsub
      simp only [List.foldl_cons]
      have hl_rest := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have hsub_rest := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      cases rd with
      | nil => exact ih acc hl_rest hnd hacc hsub_rest
      | cons e erest =>
        refine ih _ hl_rest (insertBucket_nodup _ _ _ hnd) ?_ hsub_rest
        intro b rds hmem r hr
        rcases insertBucket_mem_rows hmem r hr with ⟨rfl, rfl⟩ | ⟨rds1, h1, h2⟩
        · have hrd := hl (e :: erest) (List.mem_cons_self ..)
          refine ⟨hsub (e :: erest) (List.mem_cons_self ..), ?_⟩
          intro e' he'
          simp only [List.mem_cons] at he'
          rcases he' with rfl | he'r
          · exact ⟨hrd.1, rfl⟩
          · exact hrd.2 e' he'r
        · exact hacc b rds1 h1 r h2
  exact hfold vecs [] hhom (by simp) (by simp) (fun _ h => h)

/-- Master soundness theorem for `antiRankMod1009`: bounds `finrank (range (antiMap mode |_ tens110 E))`. -/
theorem antiRankMod1009_le_finrank (mode : Bool) (basis : List (List (Nat × Int)))
    (E : Submodule ℂ (Pair → ℂ))
    (hbasis : ∀ v ∈ basis, evalPairZ v ∈ E)
    (hhom : checkBasisHomog mode basis = true) :
    antiRankMod1009 mode basis ≤
      Module.finrank ℂ (LinearMap.range ((antiMap mode).domRestrict (tens110 E))) := by
  unfold checkBasisHomog at hhom
  simp only [Bool.and_eq_true, List.all_eq_true] at hhom
  rcases hhom with ⟨hv81, hrdHom⟩
  have h81 : ∀ v ∈ basis, ∀ e ∈ v, e.1 < 81 := fun v hv e he => by
    simpa [decide_eq_true_eq] using hv81 v hv e he
  have hmemW : ∀ rd ∈ antiRowsOfBasis mode basis,
      evalTripleZ rd ∈ LinearMap.range ((antiMap mode).domRestrict (tens110 E)) := by
    intro rd hrd
    simp only [antiRowsOfBasis, List.mem_flatMap, List.mem_map, List.mem_range] at hrd
    rcases hrd with ⟨v, hv, s, hs, rfl⟩
    rw [evalTripleZ_antiRowZ mode v (h81 v hv) hs]
    exact ⟨⟨vecTens (evalPairZ v) (decodeIdx s), vecTens_mem_tens110 (hbasis v hv) (decodeIdx s)⟩, rfl⟩
  have hhom' : ∀ rd ∈ antiRowsOfBasis mode basis, match rd with
      | [] => True
      | e :: rest => e.1 < 729 ∧ ∀ e' ∈ rest, e'.1 < 729 ∧ coordBucket mode e'.1 = coordBucket mode e.1 := by
    intro rd hrd
    have h := hrdHom rd hrd
    cases rd with
    | nil => trivial
    | cons e rest =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
      exact h
  rcases groupByBucket_props mode (antiRowsOfBasis mode basis) hhom' with ⟨hnd, hgrp⟩
  set grps := groupByBucket mode (antiRowsOfBasis mode basis)
  set W := LinearMap.range ((antiMap mode).domRestrict (tens110 E))
  let getRows : Nat → List (List (Nat × Int)) := fun b =>
    match grps.find? (fun p => p.1 == b) with
    | some p => p.2
    | none => []
  have hgetRows : ∀ b rds, (b, rds) ∈ grps → getRows b = rds := by
    intro b rds hmem
    unfold getRows
    have huniq : ∀ p ∈ grps, p.1 = b → p = (b, rds) := by
      intro p hp hp1
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
      simp only [List.get_eq_getElem] at hi hj
      have hij : i = j := by
        have h1 : (grps.map Prod.fst)[i.1]'(by simp) = (grps.map Prod.fst)[j.1]'(by simp) := by
          simp [hi, hj, hp1]
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have hval : (⟨i.1, by simp⟩ : Fin (grps.map Prod.fst).length) = ⟨j.1, by simp⟩ := hinj h1
        exact Fin.ext (by simpa using congrArg Fin.val hval)
      rw [← hi, hij, hj]
    cases hf : grps.find? (fun p => p.1 == b) with
    | none =>
      have := List.find?_eq_none.mp hf (b, rds) hmem
      simp at this
    | some p =>
      have hpm := List.mem_of_find?_eq_some hf
      have hp1 : p.1 = b := by simpa [beq_iff_eq] using List.find?_some hf
      rw [huniq p hpm hp1]
  let S : Nat → Submodule ℂ (Triple → ℂ) := fun b =>
    Submodule.span ℂ ((getRows b).map evalTripleZ).toFinset
  have hS_le : ∀ b ∈ grps.map Prod.fst, S b ≤ W := by
    intro b hb
    simp only [List.mem_map] at hb
    rcases hb with ⟨⟨b', rds⟩, hmem, rfl⟩
    dsimp only [S]
    rw [hgetRows b' rds hmem, Submodule.span_le]
    rintro _ hy
    simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_map] at hy
    rcases hy with ⟨rd, hrd, rfl⟩
    exact hmemW rd (hgrp b' rds hmem rd hrd).1
  have hS_supp : ∀ b ∈ grps.map Prod.fst, ∀ v ∈ S b, ∀ t, coordBucket mode (tripleCode t) ≠ b → v t = 0 := by
    intro b hb v hv t hne
    simp only [List.mem_map] at hb
    rcases hb with ⟨⟨b', rds⟩, hmem, rfl⟩
    dsimp only [S] at hv
    rw [hgetRows b' rds hmem] at hv
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
      (fun c _ _ ha => by simp [ha]) hv
    intro y hy
    simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_map] at hy
    rcases hy with ⟨rd, hrd, rfl⟩
    have hflt : rd.filter (fun e => e.1 == tripleCode t) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      simp only [beq_iff_eq]
      intro heq
      have := (hgrp b' rds hmem rd hrd).2 e he
      exact hne (heq ▸ this.2)
    simp [evalTripleZ, evalTripleRawZ, hflt]
  have hsum_le := sum_finrank_disjoint_buckets (fun t => coordBucket mode (tripleCode t)) W
    (grps.map Prod.fst) S hnd hS_le hS_supp
  have hstep : (grps.map (fun br => bucketRankSparse br.2)).sum ≤
      ((grps.map Prod.fst).map (fun b => Module.finrank ℂ (S b))).sum := by
    rw [List.map_map]
    have hle_elem : ∀ br ∈ grps, bucketRankSparse br.2 ≤ Module.finrank ℂ (S br.1) := by
      rintro ⟨b, rds⟩ hmem
      have hSeq : S b = Submodule.span ℂ (rds.map evalTripleZ).toFinset := by
        dsimp only [S]; rw [hgetRows b rds hmem]
      rw [hSeq]
      refine bucketRank_le_finrank_span rds
        ((rds.flatMap (fun r => r.map Prod.fst)).dedup)
        (List.nodup_dedup _) ?_ ?_
      · intro c hc
        rw [List.mem_dedup, List.mem_flatMap] at hc
        rcases hc with ⟨rd, hrd, hcm⟩
        rw [List.mem_map] at hcm
        rcases hcm with ⟨e, he, rfl⟩
        exact (hgrp b rds hmem rd hrd).2 e he |>.1
      · intro rd hrd e he
        rw [List.mem_dedup, List.mem_flatMap]
        exact ⟨rd, hrd, List.mem_map.mpr ⟨e, he, rfl⟩⟩
    have hlist_sum : ∀ l : List (Nat × List (List (Nat × Int))),
        (∀ br ∈ l, bucketRankSparse br.2 ≤ Module.finrank ℂ (S br.1)) →
        (l.map fun br => bucketRankSparse br.2).sum ≤ (l.map fun x => Module.finrank ℂ (S x.1)).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons]
        have h1 := hl x (List.mem_cons_self ..)
        have h2 := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        omega
    exact hlist_sum grps hle_elem
  exact le_trans hstep hsum_le

/-! ### Section 5: Kernel Check of All 107 Killed `pf115` Profiles -/

def pf115Modes : List Bool :=
  [true, true, false, false, true, true, true, false, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
   true, true, false, false, true, true, false, false, false, true, true, false, true, false,
   false, false, true, true, true, true, false, false, false, false, false, true, false, true,
   false, false, false, true, true, false, false, false, false, false, false, false, false,
   false, true, true, false, false, false, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, false, true, false, true, false, true, true, true,
   true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]

def checkPF115Idx (idx : Nat) : Bool :=
  let p := pf115.getD idx []
  if surv8.contains p then true
  else
    let m := pf115Modes.getD idx true
    let b := pfBasisZ p
    checkBasisHomog m b && decide (129 ≤ antiRankMod1009 m b)

def checkPF115Range (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun d => checkPF115Idx (lo + d)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma checkPF115_0 : checkPF115Range 0 20 = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma checkPF115_1 : checkPF115Range 20 40 = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma checkPF115_2 : checkPF115Range 40 60 = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma checkPF115_3 : checkPF115Range 60 80 = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma checkPF115_4 : checkPF115Range 80 100 = true := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma checkPF115_5 : checkPF115Range 100 115 = true := by decide

/-- **Theorem 1 (`pf115` Elimination):** Every parameter-free profile passing `(210)` and `(120)` is in `surv8`. -/
theorem pf115_elim {p : List (Nat × Nat)} (hp : p ∈ pf115)
    (hpass : Passes210120 16 (spanPF p)) : p ∈ surv8 := by
  obtain ⟨⟨idx, hidx⟩, hp_eq⟩ := List.mem_iff_get.mp hp
  have hlen : pf115.length = 115 := pf115_length
  have hidx115 : idx < 115 := hlen ▸ hidx
  have hchk : checkPF115Idx idx = true := by
    have hrange : ∀ lo hi, checkPF115Range lo hi = true → lo ≤ idx → idx < hi → checkPF115Idx idx = true := by
      intro lo hi hr h1 h2
      unfold checkPF115Range at hr
      rw [List.all_eq_true] at hr
      have h := hr (idx - lo) (List.mem_range.mpr (by omega))
      rwa [show lo + (idx - lo) = idx by omega] at h
    by_cases h0 : idx < 20
    · exact hrange 0 20 checkPF115_0 (by omega) h0
    · by_cases h1 : idx < 40
      · exact hrange 20 40 checkPF115_1 (by omega) h1
      · by_cases h2 : idx < 60
        · exact hrange 40 60 checkPF115_2 (by omega) h2
        · by_cases h3 : idx < 80
          · exact hrange 60 80 checkPF115_3 (by omega) h3
          · by_cases h4 : idx < 100
            · exact hrange 80 100 checkPF115_4 (by omega) h4
            · exact hrange 100 115 checkPF115_5 (by omega) hidx115
  have hget : pf115.getD idx [] = p := by
    rw [← hp_eq]; simp [List.getD_eq_getElem?_getD, hidx]
  unfold checkPF115Idx at hchk
  rw [hget] at hchk
  by_cases hs : surv8.contains p = true
  · exact List.mem_of_elem_eq_true hs
  · exfalso
    have hsb : surv8.contains p = false := by cases h : surv8.contains p <;> simp_all
    simp only [hsb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hdim : Module.finrank ℂ (spanPF p) ≤ 16 := by
      unfold spanPF
      calc Module.finrank ℂ (Submodule.span ℂ (↑((pfBasisZ p).map evalPairZ).toFinset : Set (Pair → ℂ)))
          ≤ ((pfBasisZ p).map evalPairZ).toFinset.card := finrank_span_finset_le_card _
        _ ≤ ((pfBasisZ p).map evalPairZ).length := List.toFinset_card_le _
        _ = (pfBasisZ p).length := List.length_map ..
        _ = 16 := pf115_basis_len p hp
    have hrank := antiRankMod1009_le_finrank (pf115Modes.getD idx true) (pfBasisZ p)
      (spanPF p)
      (fun v hv => Submodule.subset_span (by simp [List.mem_map]; exact ⟨v, hv, rfl⟩))
      hchk.1
    exact not_passes210120_of_antiRank_ge_129 hdim (pf115Modes.getD idx true) (le_trans hchk.2 hrank) hpass


/-! ### Section 6: `param17` Elimination via `{-1, 0, 1}` Integer Dual Vectors -/

def sparseDotZ (y rd : List (Nat × Int)) : ℤ :=
  y.foldl (fun acc e => acc + e.2 * evalTripleRawZ rd e.1) 0

noncomputable def dotY (y : List (Nat × Int)) : (Triple → ℂ) →ₗ[ℂ] ℂ where
  toFun T := (y.map fun e => (e.2 : ℂ) * T (decodeTriple e.1)).sum
  map_add' T₁ T₂ := by
    induction y with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]; simp only [Pi.add_apply]; ring
  map_smul' c T := by
    induction y with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma foldl_sparseDotZ_shift (y rd : List (Nat × Int)) (init : ℤ) :
    y.foldl (fun acc e => acc + e.2 * evalTripleRawZ rd e.1) init =
    init + sparseDotZ y rd := by
  induction y generalizing init with
  | nil => simp [sparseDotZ]
  | cons a rest ih =>
    simp only [sparseDotZ, List.foldl_cons, zero_add]
    rw [ih (init + a.2 * evalTripleRawZ rd a.1), ih (a.2 * evalTripleRawZ rd a.1)]; ring

lemma dotY_evalTripleZ (y rd : List (Nat × Int)) (hy : ∀ e ∈ y, e.1 < 729) :
    dotY y (evalTripleZ rd) = (sparseDotZ y rd : ℂ) := by
  induction y with
  | nil => simp [dotY, sparseDotZ]
  | cons a rest ih =>
    have ha : a.1 < 729 := hy a (List.mem_cons_self ..)
    have htc : tripleCode (decodeTriple a.1) = a.1 := by
      simp only [tripleCode, decodeTriple]; omega
    simp only [dotY, LinearMap.coe_mk, AddHom.coe_mk, List.map_cons, List.sum_cons,
      sparseDotZ, List.foldl_cons, zero_add]
    rw [foldl_sparseDotZ_shift, Int.cast_add, Int.cast_mul, ← ih (fun e he => hy e (List.mem_cons_of_mem _ he))]
    simp [evalTripleZ, htc, dotY]

lemma finrank_sup_span_singleton_of_dual (S : Submodule ℂ (Triple → ℂ))
    (w : Triple → ℂ) (y : List (Nat × Int))
    (hS : ∀ v ∈ S, dotY y v = 0) (hw : dotY y w ≠ 0) :
    Module.finrank ℂ (S ⊔ Submodule.span ℂ {w} : Submodule ℂ (Triple → ℂ)) = Module.finrank ℂ S + 1 := by
  have hw_ne : w ≠ 0 := fun h0 => hw (by rw [h0, map_zero])
  have hdisj : S ⊓ Submodule.span ℂ {w} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v ⟨hvS, hvw⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hvw
    rcases hvw with ⟨c, rfl⟩
    have h0 : dotY y (c • w) = 0 := hS _ hvS
    rw [map_smul, smul_eq_mul] at h0
    rcases mul_eq_zero.mp h0 with rfl | h1
    · simp
    · exact absurd h1 hw
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span ℂ {w})
  rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hw_ne] at hadd
  exact hadd

def param17Certs : List (Bool × List (Nat × Nat × List (Nat × Int) × List (Nat × Int)) × (Nat × Nat × List (Nat × Int)) × (Nat × Nat × List (Nat × Int))) :=
  [
    (false, [(227, 3, [(5, -1), (21, 1), (113, 1)], [(21, 1), (197, 1)]), (230, 4, [(14, -1), (22, 1), (122, 1)], [(22, 1), (206, 1)]), (200, 6, [(24, -1), (132, 1)], [(8, -1), (24, 1), (224, 1)]), (203, 7, [(25, -1), (133, 1)], [(17, -1), (25, 1), (233, 1)])], (335, 0, [(86, -1), (170, 1)]), (206, 8, [(26, -1), (134, 1)])),
    (false, [(227, 3, [(5, -1), (21, 1), (113, 1)], [(21, 1), (197, 1)]), (230, 4, [(14, -1), (22, 1), (122, 1)], [(22, 1), (206, 1)]), (200, 6, [(24, -1), (132, 1)], [(8, -1), (24, 1), (224, 1)]), (203, 7, [(25, -1), (133, 1)], [(17, -1), (25, 1), (233, 1)])], (335, 0, [(86, -1), (170, 1)]), (206, 8, [(26, -1), (134, 1)])),
    (false, [(227, 3, [(5, -1), (21, 1), (113, 1)], [(21, 1), (197, 1)]), (230, 4, [(14, -1), (22, 1), (122, 1)], [(22, 1), (206, 1)]), (200, 6, [(24, -1), (132, 1)], [(8, -1), (24, 1), (224, 1)]), (203, 7, [(25, -1), (133, 1)], [(17, -1), (25, 1), (233, 1)])], (335, 0, [(86, -1), (170, 1)]), (206, 8, [(26, -1), (134, 1)])),
    (false, [(227, 3, [(5, -1), (21, 1), (113, 1)], [(21, 1), (197, 1)]), (230, 4, [(14, -1), (22, 1), (122, 1)], [(22, 1), (206, 1)]), (200, 6, [(24, -1), (132, 1)], [(8, -1), (24, 1), (224, 1)]), (203, 7, [(25, -1), (133, 1)], [(17, -1), (25, 1), (233, 1)])], (335, 0, [(86, -1), (170, 1)]), (206, 8, [(26, -1), (134, 1)])),
    (false, [(227, 3, [(5, -1), (21, 1), (113, 1)], [(21, 1), (197, 1)]), (230, 4, [(14, -1), (22, 1), (122, 1)], [(22, 1), (206, 1)]), (200, 6, [(24, -1), (132, 1)], [(8, -1), (24, 1), (224, 1)]), (203, 7, [(25, -1), (133, 1)], [(17, -1), (25, 1), (233, 1)])], (335, 0, [(86, -1), (170, 1)]), (206, 8, [(26, -1), (134, 1)])),
    (true, [(272, 3, [(21, -1), (49, 1), (129, 1)], [(21, -1), (49, 1), (237, 1)]), (308, 4, [(22, 1), (130, -1), (158, 1)], [(22, -1), (238, 1)]), (464, 6, [(24, -1), (52, 1), (132, 1)], [(24, -1), (52, 1), (240, 1)]), (500, 7, [(25, 1), (133, -1), (161, 1)], [(25, -1), (241, 1)])], (80, 0, [(46, -1), (74, 1)]), (317, 5, [(23, -1), (131, 1)])),
    (true, [(272, 3, [(21, -1), (49, 1), (129, 1)], [(21, -1), (49, 1), (237, 1)]), (308, 4, [(22, 1), (130, -1), (158, 1)], [(22, -1), (238, 1)]), (464, 6, [(24, -1), (52, 1), (132, 1)], [(24, -1), (52, 1), (240, 1)]), (500, 7, [(25, 1), (133, -1), (161, 1)], [(25, -1), (241, 1)])], (80, 0, [(46, -1), (74, 1)]), (317, 5, [(23, -1), (131, 1)])),
    (true, [(272, 3, [(21, -1), (49, 1), (129, 1)], [(21, -1), (49, 1), (237, 1)]), (308, 4, [(22, 1), (130, -1), (158, 1)], [(22, -1), (238, 1)]), (464, 6, [(24, -1), (52, 1), (132, 1)], [(24, -1), (52, 1), (240, 1)]), (500, 7, [(25, 1), (133, -1), (161, 1)], [(25, -1), (241, 1)])], (80, 0, [(46, -1), (74, 1)]), (317, 5, [(23, -1), (131, 1)])),
    (true, [(272, 3, [(21, -1), (49, 1), (129, 1)], [(21, -1), (49, 1), (237, 1)]), (308, 4, [(22, 1), (130, -1), (158, 1)], [(22, -1), (238, 1)]), (464, 6, [(24, -1), (52, 1), (132, 1)], [(24, -1), (52, 1), (240, 1)]), (500, 7, [(25, 1), (133, -1), (161, 1)], [(25, -1), (241, 1)])], (80, 0, [(46, -1), (74, 1)]), (317, 5, [(23, -1), (131, 1)])),
    (true, [(272, 3, [(21, -1), (49, 1), (129, 1)], [(21, -1), (49, 1), (237, 1)]), (308, 4, [(22, 1), (130, -1), (158, 1)], [(22, -1), (238, 1)]), (464, 6, [(24, -1), (52, 1), (132, 1)], [(24, -1), (52, 1), (240, 1)]), (500, 7, [(25, 1), (133, -1), (161, 1)], [(25, -1), (241, 1)])], (80, 0, [(46, -1), (74, 1)]), (317, 5, [(23, -1), (131, 1)])),
    (false, [(227, 3, [(5, -1), (21, 1), (113, 1)], [(21, 1), (197, 1)]), (230, 4, [(14, -1), (22, 1), (122, 1)], [(22, 1), (206, 1)]), (200, 6, [(24, -1), (132, 1)], [(8, -1), (24, 1), (224, 1)]), (203, 7, [(25, -1), (133, 1)], [(17, -1), (25, 1), (233, 1)])], (335, 0, [(86, -1), (170, 1)]), (206, 8, [(26, -1), (134, 1)])),
    (true, [(272, 3, [(21, -1), (49, 1), (129, 1)], [(21, -1), (49, 1), (237, 1)]), (308, 4, [(22, 1), (130, -1), (158, 1)], [(22, -1), (238, 1)]), (464, 6, [(24, -1), (52, 1), (132, 1)], [(24, -1), (52, 1), (240, 1)]), (500, 7, [(25, 1), (133, -1), (161, 1)], [(25, -1), (241, 1)])], (80, 0, [(46, -1), (74, 1)]), (509, 8, [(26, -1), (134, 1)])),
    (false, [(227, 3, [(5, -1), (21, 1), (113, 1)], [(21, 1), (197, 1)]), (230, 4, [(14, -1), (22, 1), (122, 1)], [(22, 1), (206, 1)]), (200, 6, [(24, -1), (132, 1)], [(8, -1), (24, 1), (224, 1)]), (203, 7, [(25, -1), (133, 1)], [(17, -1), (25, 1), (233, 1)])], (335, 0, [(86, -1), (170, 1)]), (206, 8, [(26, -1), (134, 1)])),
    (false, [(227, 3, [(5, -1), (21, 1), (113, 1)], [(21, 1), (197, 1)]), (230, 4, [(14, -1), (22, 1), (122, 1)], [(22, 1), (206, 1)]), (200, 6, [(24, -1), (132, 1)], [(8, -1), (24, 1), (224, 1)]), (203, 7, [(25, -1), (133, 1)], [(17, -1), (25, 1), (233, 1)])], (335, 0, [(86, -1), (170, 1)]), (206, 8, [(26, -1), (134, 1)])),
    (true, [(272, 3, [(21, -1), (49, 1), (129, 1)], [(21, -1), (49, 1), (237, 1)]), (308, 4, [(22, 1), (130, -1), (158, 1)], [(22, -1), (238, 1)]), (464, 6, [(24, -1), (52, 1), (132, 1)], [(24, -1), (52, 1), (240, 1)]), (500, 7, [(25, 1), (133, -1), (161, 1)], [(25, -1), (241, 1)])], (80, 0, [(46, -1), (74, 1)]), (509, 8, [(26, -1), (134, 1)])),
    (true, [(272, 3, [(21, -1), (49, 1), (129, 1)], [(21, -1), (49, 1), (237, 1)]), (308, 4, [(22, 1), (130, -1), (158, 1)], [(22, -1), (238, 1)]), (464, 6, [(24, -1), (52, 1), (132, 1)], [(24, -1), (52, 1), (240, 1)]), (500, 7, [(25, 1), (133, -1), (161, 1)], [(25, -1), (241, 1)])], (80, 0, [(46, -1), (74, 1)]), (509, 8, [(26, -1), (134, 1)])),
    (true, [(272, 3, [(21, -1), (49, 1), (129, 1)], [(21, -1), (49, 1), (237, 1)]), (308, 4, [(22, 1), (130, -1), (158, 1)], [(22, -1), (238, 1)]), (464, 6, [(24, -1), (52, 1), (132, 1)], [(24, -1), (52, 1), (240, 1)]), (500, 7, [(25, 1), (133, -1), (161, 1)], [(25, -1), (241, 1)])], (80, 0, [(46, -1), (74, 1)]), (509, 8, [(26, -1), (134, 1)]))
  ]

def isRowInBucket (mode : Bool) (b : Nat) (rd : List (Nat × Int)) : Bool :=
  rd.all fun e => e.1 < 729 && coordBucket mode e.1 == b

def checkAlwaysCert (mode : Bool) (getRows : Nat → List (List (Nat × Int)))
    (c : Nat × Nat × List (Nat × Int) × List (Nat × Int)) : Bool :=
  let (b, s, y1, y2) := c
  let r1 := antiRowZ mode (h1Z 0 2) s
  let r2 := antiRowZ mode (h2Z 0 2) s
  (s < 9) &&
  (y1.all fun e => e.1 < 729) && (y2.all fun e => e.1 < 729) &&
  isRowInBucket mode b r1 && isRowInBucket mode b r2 &&
  ((getRows b).all fun rd => sparseDotZ y1 rd == 0 && sparseDotZ y2 rd == 0) &&
  (sparseDotZ y1 r1 * sparseDotZ y2 r2 - sparseDotZ y1 r2 * sparseDotZ y2 r1 != 0)

def checkCondCert (mode : Bool) (getRows : Nat → List (List (Nat × Int)))
    (isCond1 : Bool) (c : Nat × Nat × List (Nat × Int)) : Bool :=
  let (b, s, y) := c
  let r1 := antiRowZ mode (h1Z 0 2) s
  let r2 := antiRowZ mode (h2Z 0 2) s
  let d1 := sparseDotZ y r1
  let d2 := sparseDotZ y r2
  let ratioOk := if isCond1 then (d1 == 1 && d2 == -2) || (d1 == -1 && d2 == 2)
                 else (d1 == 2 && d2 == -1) || (d1 == -2 && d2 == 1)
  (s < 9) && (y.all fun e => e.1 < 729) &&
  isRowInBucket mode b r1 && isRowInBucket mode b r2 &&
  ((getRows b).all fun rd => sparseDotZ y rd == 0) && ratioOk

def listNodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNodupNat xs

lemma nodup_of_listNodupNat : ∀ l : List Nat, listNodupNat l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hx => ?_, nodup_of_listNodupNat xs h.2⟩
    have ht : xs.contains x = true := List.elem_eq_true_of_mem hx
    rw [h.1] at ht; exact Bool.false_ne_true ht

def checkParam17Aux (p : List (Nat × Nat)) (mode : Bool)
    (acs : List (Nat × Nat × List (Nat × Int) × List (Nat × Int)))
    (c1 c2 : Nat × Nat × List (Nat × Int)) : Bool :=
  let basis := pfBasisZ p
  let grps := groupByBucket mode (antiRowsOfBasis mode basis)
  let getRows := fun b => match grps.find? (fun pr => pr.1 == b) with | some pr => pr.2 | none => []
  let acBs := acs.map fun x => x.1
  checkBasisHomog mode basis &&
  decide (129 ≤ antiRankMod1009 mode basis + acs.length + 1) &&
  listNodupNat acBs && !(acBs.contains c1.1) && !(acBs.contains c2.1) &&
  acs.all (checkAlwaysCert mode getRows) &&
  checkCondCert mode getRows true c1 &&
  checkCondCert mode getRows false c2

def checkParam17Idx (idx : Nat) : Bool :=
  let p := param17.getD idx []
  let (mode, acs, c1, c2) := param17Certs.getD idx (true, [], (0, 0, []), (0, 0, []))
  checkParam17Aux p mode acs c1 c2

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma checkParam17_all : (List.range 17).all checkParam17Idx = true := by decide

/-- Helper: sum of `f b + (if b ∈ extra then 1 else 0)` over `allBs` (`extra ⊆ allBs`, `extra.Nodup`). -/
lemma sum_add_indicator (f : Nat → Nat) (allBs extra : List Nat)
    (hndA : allBs.Nodup) (hndE : extra.Nodup) (hsub : ∀ x ∈ extra, x ∈ allBs) :
    (allBs.map fun b => f b + if b ∈ extra then 1 else 0).sum =
      (allBs.map f).sum + extra.length := by
  induction allBs generalizing extra with
  | nil =>
    cases extra with
    | nil => simp
    | cons x _ => exfalso; exact List.not_mem_nil (hsub x (List.mem_cons_self ..))
  | cons a rest ih =>
    rw [List.nodup_cons] at hndA
    by_cases ha : a ∈ extra
    · have hih := ih (extra.erase a) hndA.2 (hndE.erase a) (fun x hx => by
        have hxm := List.mem_of_mem_erase hx
        have hne : x ≠ a := fun heq => by
          subst heq
          have hle1 := List.nodup_iff_count_le_one.mp hndE x
          have hcer := List.count_erase_self (a := x) (l := extra)
          have hc := List.count_pos_iff.mpr hx
          omega
        rcases List.mem_cons.mp (hsub x hxm) with rfl | hr
        · exact absurd rfl hne
        · exact hr)
      have hmap : (rest.map fun b => f b + if b ∈ extra then 1 else 0) =
          (rest.map fun b => f b + if b ∈ extra.erase a then 1 else 0) := by
        refine List.map_congr_left fun b hb => ?_
        have hne : b ≠ a := fun heq => hndA.1 (heq ▸ hb)
        simp [List.mem_erase_of_ne hne]
      have hlen : (extra.erase a).length + 1 = extra.length := by
        rw [List.length_erase_of_mem ha]
        have : 0 < extra.length := List.length_pos_of_mem ha
        omega
      simp only [List.map_cons, List.sum_cons, ha, ↓reduceIte, hmap, hih]
      omega
    · have hih := ih extra hndA.2 hndE (fun x hx => by
        rcases List.mem_cons.mp (hsub x hx) with rfl | hr
        · exact absurd hx ha
        · exact hr)
      simp only [List.map_cons, List.sum_cons, ha, ↓reduceIte, add_zero, hih]
      omega

set_option maxHeartbeats 800000 in
/-- Abstract soundness of `checkParam17Aux` (zero `param17` / `param17Certs` in scope!). -/
lemma param17_elim_aux {p : List (Nat × Nat)} (hlen15 : (pfBasisZ p).length = 15)
    {mode : Bool} {acs : List (Nat × Nat × List (Nat × Int) × List (Nat × Int))}
    {c1 c2 : Nat × Nat × List (Nat × Int)}
    (hchk : checkParam17Aux p mode acs c1 c2 = true)
    {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) :
    ¬ Passes210120 16 (spanParam p a b) := by
  unfold checkParam17Aux at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hhom, hrank129⟩, hndAc⟩, hc1Not⟩, hc2Not⟩, hacsOk⟩, hc1Ok⟩, hc2Ok⟩
  have hdim : Module.finrank ℂ (spanParam p a b) ≤ 16 := by
    unfold spanParam spanPF
    have h15 : Module.finrank ℂ (Submodule.span ℂ (↑((pfBasisZ p).map evalPairZ).toFinset : Set (Pair → ℂ))) ≤ 15 := by
      calc Module.finrank ℂ (Submodule.span ℂ (↑((pfBasisZ p).map evalPairZ).toFinset : Set (Pair → ℂ)))
          ≤ ((pfBasisZ p).map evalPairZ).toFinset.card := finrank_span_finset_le_card _
        _ ≤ ((pfBasisZ p).map evalPairZ).length := List.toFinset_card_le _
        _ = (pfBasisZ p).length := List.length_map ..
        _ = 15 := hlen15
    have h1 : Module.finrank ℂ (Submodule.span ℂ ({a • evalPairZ (h1Z 0 2) + b • evalPairZ (h2Z 0 2)} : Set (Pair → ℂ))) ≤ 1 := by
      by_cases hv0 : a • evalPairZ (h1Z 0 2) + b • evalPairZ (h2Z 0 2) = 0
      · rw [hv0, Submodule.span_zero_singleton, finrank_bot]; omega
      · rw [finrank_span_singleton hv0]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℂ (↑((pfBasisZ p).map evalPairZ).toFinset : Set (Pair → ℂ)))
      (Submodule.span ℂ ({a • evalPairZ (h1Z 0 2) + b • evalPairZ (h2Z 0 2)} : Set (Pair → ℂ)))
    omega
  have hdisj : a - 2 * b ≠ 0 ∨ 2 * a - b ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have ha0 : a = 0 := by
      have : 3 * a = 0 := by linear_combination -hboth.1 + 2 * hboth.2
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hb0 : b = 0 := by
      have : 3 * b = 0 := by linear_combination -2 * hboth.1 + hboth.2
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    rcases hab with h | h <;> exact h (by assumption)
  set basis := pfBasisZ p
  set E := spanParam p a b
  set W := LinearMap.range ((antiMap mode).domRestrict (tens110 E))
  generalize hgrps_eq_def : groupByBucket mode (antiRowsOfBasis mode basis) = grps
  generalize hgetRows_def : (fun bk => match grps.find? (fun pr => pr.1 == bk) with | some pr => pr.2 | none => []) = getRows
  have hacsOk' : ∀ x ∈ acs, checkAlwaysCert mode getRows x = true := by
    rw [← hgetRows_def, ← hgrps_eq_def]; exact hacsOk
  have hc1Ok' : checkCondCert mode getRows true c1 = true := by
    rw [← hgetRows_def, ← hgrps_eq_def]; exact hc1Ok
  have hc2Ok' : checkCondCert mode getRows false c2 = true := by
    rw [← hgetRows_def, ← hgrps_eq_def]; exact hc2Ok
  have hhom' := hhom
  unfold checkBasisHomog at hhom'
  simp only [Bool.and_eq_true, List.all_eq_true] at hhom'
  rcases hhom' with ⟨hv81, hrdHom⟩
  have h81 : ∀ v ∈ basis, ∀ e ∈ v, e.1 < 81 := fun v hv e he => by
    simpa [decide_eq_true_eq] using hv81 v hv e he
  have hbase_mem : ∀ v ∈ basis, evalPairZ v ∈ E := fun v hv =>
    Submodule.mem_sup_left (Submodule.subset_span (by simp [List.mem_map]; exact ⟨v, hv, rfl⟩))
  have hmemW : ∀ rd ∈ antiRowsOfBasis mode basis, evalTripleZ rd ∈ W := by
    intro rd hrd
    simp only [antiRowsOfBasis, List.mem_flatMap, List.mem_map, List.mem_range] at hrd
    rcases hrd with ⟨v, hv, s, hs, rfl⟩
    rw [evalTripleZ_antiRowZ mode v (h81 v hv) hs]
    exact ⟨⟨vecTens (evalPairZ v) (decodeIdx s), vecTens_mem_tens110 (hbase_mem v hv) (decodeIdx s)⟩, rfl⟩
  have hparam_memW : ∀ s < 9,
      a • evalTripleZ (antiRowZ mode (h1Z 0 2) s) + b • evalTripleZ (antiRowZ mode (h2Z 0 2) s) ∈ W := by
    intro s hs
    have hh1 : ∀ e ∈ h1Z 0 2, e.1 < 81 := by decide
    have hh2 : ∀ e ∈ h2Z 0 2, e.1 < 81 := by decide
    rw [evalTripleZ_antiRowZ mode (h1Z 0 2) hh1 hs, evalTripleZ_antiRowZ mode (h2Z 0 2) hh2 hs]
    have hv_in : a • evalPairZ (h1Z 0 2) + b • evalPairZ (h2Z 0 2) ∈ E :=
      Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    refine ⟨⟨vecTens (a • evalPairZ (h1Z 0 2) + b • evalPairZ (h2Z 0 2)) (decodeIdx s),
      vecTens_mem_tens110 hv_in (decodeIdx s)⟩, ?_⟩
    have hvt : vecTens (a • evalPairZ (h1Z 0 2) + b • evalPairZ (h2Z 0 2)) (decodeIdx s) =
        a • vecTens (evalPairZ (h1Z 0 2)) (decodeIdx s) + b • vecTens (evalPairZ (h2Z 0 2)) (decodeIdx s) := by
      ext pqs; simp only [vecTens, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
    change antiMap mode (vecTens (a • evalPairZ (h1Z 0 2) + b • evalPairZ (h2Z 0 2)) (decodeIdx s)) = _
    rw [hvt, map_add, map_smul, map_smul]
  have hhomProp : ∀ rd ∈ antiRowsOfBasis mode basis, match rd with
      | [] => True
      | e :: rest => e.1 < 729 ∧ ∀ e' ∈ rest, e'.1 < 729 ∧ coordBucket mode e'.1 = coordBucket mode e.1 := by
    intro rd hrd
    have h := hrdHom rd hrd
    cases rd with
    | nil => trivial
    | cons e rest =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
      exact h
  rcases groupByBucket_props mode (antiRowsOfBasis mode basis) hhomProp with ⟨hndGrps, hgrp⟩
  rw [hgrps_eq_def] at hndGrps hgrp
  have hgetRows : ∀ bk rds, (bk, rds) ∈ grps → getRows bk = rds := by
    intro bk rds hmem
    rw [← hgetRows_def]
    dsimp only
    have huniq : ∀ pr ∈ grps, pr.1 = bk → pr = (bk, rds) := by
      intro pr hpr hp1
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hpr
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
      simp only [List.get_eq_getElem] at hi hj
      have hij : i = j := by
        have h1 : (grps.map Prod.fst)[i.1]'(by simp) = (grps.map Prod.fst)[j.1]'(by simp) := by simp [hi, hj, hp1]
        have hinj := List.nodup_iff_injective_getElem.mp hndGrps
        have hval : (⟨i.1, by simp⟩ : Fin (grps.map Prod.fst).length) = ⟨j.1, by simp⟩ := hinj h1
        exact Fin.ext (by simpa using congrArg Fin.val hval)
      rw [← hi, hij, hj]
    cases hf : grps.find? (fun pr => pr.1 == bk) with
    | none => exact absurd (List.find?_eq_none.mp hf (bk, rds) hmem) (by simp)
    | some pr =>
      have hp1 : pr.1 = bk := by simpa [beq_iff_eq] using List.find?_some hf
      rw [huniq pr (List.mem_of_find?_eq_some hf) hp1]
  have hgetRows_mem : ∀ bk, ∀ rd ∈ getRows bk, rd ∈ antiRowsOfBasis mode basis ∧
      ∀ e ∈ rd, e.1 < 729 ∧ coordBucket mode e.1 = bk := by
    intro bk rd hrd
    rw [← hgetRows_def] at hrd
    dsimp only at hrd
    cases hf : grps.find? (fun pr => pr.1 == bk) with
    | none => rw [hf] at hrd; simp at hrd
    | some pr =>
      rw [hf] at hrd
      have hp1 : pr.1 = bk := by simpa [beq_iff_eq] using List.find?_some hf
      have hpm := List.mem_of_find?_eq_some hf
      rcases pr with ⟨bk', rds'⟩
      dsimp only at hp1 hrd
      subst hp1
      exact hgrp bk' rds' hpm rd hrd
  let activeC : Nat × Nat × List (Nat × Int) := if a - 2 * b ≠ 0 then c1 else c2
  let extraBs : List Nat := activeC.1 :: acs.map (fun x => x.1)
  have hndExtra : extraBs.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, nodup_of_listNodupNat _ hndAc⟩
    dsimp only [activeC]
    split_ifs
    · intro hm; have ht : (acs.map fun x => x.1).contains c1.1 = true := List.elem_eq_true_of_mem hm; rw [hc1Not] at ht; exact Bool.false_ne_true ht
    · intro hm; have ht : (acs.map fun x => x.1).contains c2.1 = true := List.elem_eq_true_of_mem hm; rw [hc2Not] at ht; exact Bool.false_ne_true ht
  have hextraWitness : ∀ bk ∈ extraBs, ∃ s < 9, ∃ y : List (Nat × Int),
      (∀ e ∈ y, e.1 < 729) ∧
      (∀ e ∈ antiRowZ mode (h1Z 0 2) s, e.1 < 729 ∧ coordBucket mode e.1 = bk) ∧
      (∀ e ∈ antiRowZ mode (h2Z 0 2) s, e.1 < 729 ∧ coordBucket mode e.1 = bk) ∧
      (∀ rd ∈ getRows bk, sparseDotZ y rd = 0) ∧
      dotY y (a • evalTripleZ (antiRowZ mode (h1Z 0 2) s) + b • evalTripleZ (antiRowZ mode (h2Z 0 2) s)) ≠ 0 := by
    intro bk hbk
    simp only [extraBs, List.mem_cons, List.mem_map] at hbk
    rcases hbk with rfl | ⟨⟨bk', s, y1, y2⟩, hmem, rfl⟩
    · dsimp only [activeC]
      split_ifs with h1
      · rcases c1 with ⟨b1, s1, y⟩
        have hc1 := hc1Ok'
        unfold checkCondCert at hc1
        simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          isRowInBucket, beq_iff_eq, Bool.or_eq_true] at hc1
        rcases hc1 with ⟨⟨⟨⟨⟨hs1, hy729⟩, hr1⟩, hr2⟩, horth⟩, hrat⟩
        refine ⟨s1, hs1, y, hy729, hr1, hr2, horth, ?_⟩
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          dotY_evalTripleZ y _ hy729, dotY_evalTripleZ y _ hy729]
        rcases hrat with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
        · rw [hd1, hd2]; push_cast; intro hz; apply h1; linear_combination hz
        · rw [hd1, hd2]; push_cast; intro hz; apply h1; linear_combination -hz
      · have h2 : 2 * a - b ≠ 0 := hdisj.resolve_left h1
        rcases c2 with ⟨b2, s2, y⟩
        have hc2 := hc2Ok'
        unfold checkCondCert at hc2
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          isRowInBucket, beq_iff_eq, Bool.or_eq_true] at hc2
        rcases hc2 with ⟨⟨⟨⟨⟨hs2, hy729⟩, hr1⟩, hr2⟩, horth⟩, hrat⟩
        refine ⟨s2, hs2, y, hy729, hr1, hr2, horth, ?_⟩
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          dotY_evalTripleZ y _ hy729, dotY_evalTripleZ y _ hy729]
        rcases hrat with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
        · rw [hd1, hd2]; push_cast; intro hz; apply h2; linear_combination hz
        · rw [hd1, hd2]; push_cast; intro hz; apply h2; linear_combination -hz
    · have hok := hacsOk' (bk', s, y1, y2) hmem
      unfold checkAlwaysCert at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        isRowInBucket, beq_iff_eq, bne_iff_ne] at hok
      rcases hok with ⟨⟨⟨⟨⟨⟨hs, hy1⟩, hy2⟩, hr1⟩, hr2⟩, horth⟩, hdet⟩
      set w := a • evalTripleZ (antiRowZ mode (h1Z 0 2) s) + b • evalTripleZ (antiRowZ mode (h2Z 0 2) s)
      by_cases hw1 : dotY y1 w ≠ 0
      · exact ⟨s, hs, y1, hy1, hr1, hr2, fun rd hrd => (horth rd hrd).1, hw1⟩
      · push Not at hw1
        refine ⟨s, hs, y2, hy2, hr1, hr2, fun rd hrd => (horth rd hrd).2, ?_⟩
        intro hw2
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          dotY_evalTripleZ y1 _ hy1, dotY_evalTripleZ y1 _ hy1] at hw1
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          dotY_evalTripleZ y2 _ hy2, dotY_evalTripleZ y2 _ hy2] at hw2
        set d11 : ℤ := sparseDotZ y1 (antiRowZ mode (h1Z 0 2) s)
        set d12 : ℤ := sparseDotZ y1 (antiRowZ mode (h2Z 0 2) s)
        set d21 : ℤ := sparseDotZ y2 (antiRowZ mode (h1Z 0 2) s)
        set d22 : ℤ := sparseDotZ y2 (antiRowZ mode (h2Z 0 2) s)
        have hdetC : ((d11 * d22 - d12 * d21 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hdet
        have ha0 : ((d11 * d22 - d12 * d21 : ℤ) : ℂ) * a = 0 := by
          push_cast; linear_combination (d22 : ℂ) * hw1 - (d12 : ℂ) * hw2
        have hb0 : ((d11 * d22 - d12 * d21 : ℤ) : ℂ) * b = 0 := by
          push_cast; linear_combination -(d21 : ℂ) * hw1 + (d11 : ℂ) * hw2
        rcases hab with ha | hb
        · exact ha ((mul_eq_zero.mp ha0).resolve_left hdetC)
        · exact hb ((mul_eq_zero.mp hb0).resolve_left hdetC)
  classical
  let allBs : List Nat := (grps.map Prod.fst ++ extraBs).dedup
  let Sbase : Nat → Submodule ℂ (Triple → ℂ) := fun bk =>
    Submodule.span ℂ ((getRows bk).map evalTripleZ).toFinset
  let S : Nat → Submodule ℂ (Triple → ℂ) := fun bk =>
    if h : bk ∈ extraBs then
      let s := (hextraWitness bk h).choose
      Sbase bk ⊔ Submodule.span ℂ {a • evalTripleZ (antiRowZ mode (h1Z 0 2) s) + b • evalTripleZ (antiRowZ mode (h2Z 0 2) s)}
    else Sbase bk
  have hS_le : ∀ bk ∈ allBs, S bk ≤ W := by
    intro bk _
    have hbase_le : Sbase bk ≤ W := by
      rw [Submodule.span_le]
      rintro _ hy
      simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_map] at hy
      rcases hy with ⟨rd, hrd, rfl⟩
      exact hmemW rd (hgetRows_mem bk rd hrd).1
    dsimp only [S]
    split_ifs with h
    · exact sup_le hbase_le (Submodule.span_le.mpr (by
        rintro _ rfl
        exact hparam_memW _ (hextraWitness bk h).choose_spec.1))
    · exact hbase_le
  have hS_supp : ∀ bk ∈ allBs, ∀ v ∈ S bk, ∀ t, coordBucket mode (tripleCode t) ≠ bk → v t = 0 := by
    intro bk _ v hv t hne
    have hbase_supp : ∀ u ∈ Sbase bk, u t = 0 := fun u hu => by
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
        (fun c _ _ ha => by simp [ha]) hu
      intro y hy
      simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_map] at hy
      rcases hy with ⟨rd, hrd, rfl⟩
      have hflt : rd.filter (fun e => e.1 == tripleCode t) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he; simp only [beq_iff_eq]; intro heq
        exact hne (heq ▸ (hgetRows_mem bk rd hrd).2 e he |>.2)
      simp [evalTripleZ, evalTripleRawZ, hflt]
    dsimp only [S] at hv
    split_ifs at hv with h
    · rw [Submodule.mem_sup] at hv
      rcases hv with ⟨u1, hu1, u2, hu2, rfl⟩
      rw [Pi.add_apply, hbase_supp u1 hu1, zero_add]
      rw [Submodule.mem_span_singleton] at hu2
      rcases hu2 with ⟨c, rfl⟩
      have hspec := (hextraWitness bk h).choose_spec.2.choose_spec
      have hflt1 : (antiRowZ mode (h1Z 0 2) (hextraWitness bk h).choose).filter (fun e => e.1 == tripleCode t) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he; simp only [beq_iff_eq]; intro heq
        exact hne (heq ▸ (hspec.2.1 e he).2)
      have hflt2 : (antiRowZ mode (h2Z 0 2) (hextraWitness bk h).choose).filter (fun e => e.1 == tripleCode t) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he; simp only [beq_iff_eq]; intro heq
        exact hne (heq ▸ (hspec.2.2.1 e he).2)
      have he_of_nil : ∀ (rd : List (Nat × Int)), rd.filter (fun e => e.1 == tripleCode t) = [] → evalTripleZ rd t = 0 := by
        intro rd hnil; unfold evalTripleZ evalTripleRawZ; rw [hnil]; simp
      have he1 : evalTripleZ (antiRowZ mode (h1Z 0 2) (hextraWitness bk h).choose) t = 0 := he_of_nil _ hflt1
      have he2 : evalTripleZ (antiRowZ mode (h2Z 0 2) (hextraWitness bk h).choose) t = 0 := he_of_nil _ hflt2
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, he1, he2]; ring
    · exact hbase_supp v hv
  have hsumW := sum_finrank_disjoint_buckets (fun t => coordBucket mode (tripleCode t)) W
    allBs S (List.nodup_dedup _) hS_le hS_supp
  have hperBucket : ∀ bk ∈ allBs,
      bucketRankSparse (getRows bk) + (if bk ∈ extraBs then 1 else 0) ≤ Module.finrank ℂ (S bk) := by
    intro bk _
    have hbaseRank : bucketRankSparse (getRows bk) ≤ Module.finrank ℂ (Sbase bk) := by
      refine bucketRank_le_finrank_span (getRows bk)
        (((getRows bk).flatMap (fun r => r.map Prod.fst)).dedup)
        (List.nodup_dedup _) ?_ ?_
      · intro c hc
        rw [List.mem_dedup, List.mem_flatMap] at hc
        rcases hc with ⟨rd, hrd, hcm⟩
        rw [List.mem_map] at hcm
        rcases hcm with ⟨e, he, rfl⟩
        exact (hgetRows_mem bk rd hrd).2 e he |>.1
      · intro rd hrd e he
        rw [List.mem_dedup, List.mem_flatMap]
        exact ⟨rd, hrd, List.mem_map.mpr ⟨e, he, rfl⟩⟩
    by_cases h : bk ∈ extraBs
    · have hSeq : S bk = Sbase bk ⊔ Submodule.span ℂ {a • evalTripleZ (antiRowZ mode (h1Z 0 2) (hextraWitness bk h).choose) + b • evalTripleZ (antiRowZ mode (h2Z 0 2) (hextraWitness bk h).choose)} := dif_pos h
      rw [hSeq, if_pos h]
      have hspec := (hextraWitness bk h).choose_spec.2.choose_spec
      set y := (hextraWitness bk h).choose_spec.2.choose
      have hS0 : ∀ v ∈ Sbase bk, dotY y v = 0 := fun v hv => by
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
          (fun c _ _ ha => by simp [ha]) hv
        intro u hu
        simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_map] at hu
        rcases hu with ⟨rd, hrd, rfl⟩
        rw [dotY_evalTripleZ y rd hspec.1, hspec.2.2.2.1 rd hrd]; simp
      have hadd1 := finrank_sup_span_singleton_of_dual (Sbase bk) _ y hS0 hspec.2.2.2.2
      omega
    · have hSeq : S bk = Sbase bk := dif_neg h
      rw [hSeq, if_neg h]; omega
  have hsumAll : (allBs.map fun bk => bucketRankSparse (getRows bk) + if bk ∈ extraBs then 1 else 0).sum ≤
      (allBs.map fun bk => Module.finrank ℂ (S bk)).sum := by
    have : ∀ l : List Nat, (∀ x ∈ l, bucketRankSparse (getRows x) + (if x ∈ extraBs then 1 else 0) ≤ Module.finrank ℂ (S x)) →
        (l.map fun bk => bucketRankSparse (getRows bk) + if bk ∈ extraBs then 1 else 0).sum ≤
        (l.map fun bk => Module.finrank ℂ (S bk)).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons]
        have h1 := hl x (List.mem_cons_self ..)
        have h2 := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        omega
    exact this allBs hperBucket
  rw [sum_add_indicator (fun bk => bucketRankSparse (getRows bk)) allBs extraBs
    (List.nodup_dedup _) hndExtra (fun x hx => List.mem_dedup.mpr (List.mem_append_right _ hx))] at hsumAll
  have hbaseSum : antiRankMod1009 mode basis ≤ (allBs.map fun bk => bucketRankSparse (getRows bk)).sum := by
    have hgrps_eq : antiRankMod1009 mode basis = ((grps.map Prod.fst).map fun bk => bucketRankSparse (getRows bk)).sum := by
      unfold antiRankMod1009
      rw [hgrps_eq_def, List.map_map]
      congr 1
      refine List.map_congr_left fun br hbr => ?_
      rcases br with ⟨bk, rds⟩
      dsimp only [Function.comp_apply]
      rw [hgetRows bk rds hbr]
    rw [hgrps_eq]
    have hsub_sum : ∀ (l1 l2 : List Nat) (f : Nat → Nat),
        l1.Nodup → (∀ x ∈ l1, x ∈ l2) → (l1.map f).sum ≤ (l2.map f).sum := by
      intro l1
      induction l1 with
      | nil => intro _ _ _ _; simp
      | cons x xs ih =>
        intro l2 f hnd1 hsub
        rw [List.nodup_cons] at hnd1
        have hx2 : x ∈ l2 := hsub x (List.mem_cons_self ..)
        have hsub' : ∀ y ∈ xs, y ∈ l2.erase x := fun y hy =>
          (List.mem_erase_of_ne (fun heq => hnd1.1 (by rwa [← heq]))).mpr (hsub y (List.mem_cons_of_mem _ hy))
        have hih := ih (l2.erase x) f hnd1.2 hsub'
        have herase : f x + ((l2.erase x).map f).sum = (l2.map f).sum := by
          clear ih hih hsub' hsub hnd1
          induction l2 with
          | nil => simp at hx2
          | cons y ys ihy =>
            by_cases hxy : y = x
            · subst hxy; simp
            · simp only [List.mem_cons] at hx2
              have hxy' : x ≠ y := Ne.symm hxy
              have hys : x ∈ ys := hx2.resolve_left hxy'
              have hbeq : ¬ (y == x) = true := by simp [hxy]
              rw [List.erase_cons_tail hbeq, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
              have := ihy hys; omega
        simp only [List.map_cons, List.sum_cons]; omega
    exact hsub_sum (grps.map Prod.fst) allBs (fun bk => bucketRankSparse (getRows bk)) hndGrps
      (fun x hx => List.mem_dedup.mpr (List.mem_append_left _ hx))
  have hfinal : 129 ≤ Module.finrank ℂ W := by
    have hexLen : extraBs.length = acs.length + 1 := by simp [extraBs]
    omega
  exact not_passes210120_of_antiRank_ge_129 hdim mode hfinal

/-- **Theorem 2 (`param17` Elimination):** Every 1-parameter profile fails `Passes210120 16` for ALL `(a, b) ≠ (0, 0)`. -/
theorem param17_elim {p : List (Nat × Nat)} (hp : p ∈ param17)
    {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) :
    ¬ Passes210120 16 (spanParam p a b) := by
  obtain ⟨⟨idx, hidx⟩, hp_eq⟩ := List.mem_iff_get.mp hp
  have hlen17 : param17.length = 17 := param17_length
  have hchk : checkParam17Idx idx = true :=
    List.all_eq_true.mp checkParam17_all idx (List.mem_range.mpr (hlen17 ▸ hidx))
  have hget : param17.getD idx [] = p := by
    rw [← hp_eq]; simp [List.getD_eq_getElem?_getD, hidx]
  rcases hcert : param17Certs.getD idx (true, [], (0, 0, []), (0, 0, [])) with ⟨mode, acs, c1, c2⟩
  unfold checkParam17Idx at hchk
  rw [hget, hcert] at hchk
  exact param17_elim_aux (param17_basis_len p hp) hchk hab

end OMA.BR3Elim210
end

namespace OMA.BR3Final

open OMA.S_aist_border_rank_3x3_matrix_multiplication
open OMA.BR3Apolarity OMA.BR3BorelEnum OMA.BR3Basis OMA.BR3BorelBridge
open OMA.BR3Elim111 OMA.BR3Elim210

/-- **Lower Bound (`¬ HasBorderRankLE 16`):** Conner–Harper–Landsberg (2019) border apolarity. -/
theorem not_hasBorderRankLE_16 : ¬ HasBorderRankLE 16 := by
  intro h16
  obtain ⟨E₁₁₀, E₁₀₁, E₀₁₁, hap, hinv⟩ := exists_borel_apolar_triple_of_borderRankLE h16
  have ⟨hB110, hB101, hB011⟩ := borelApolar110_of_triple hap hinv
  have hsurv : ∀ E, IsBorelApolar110 E → ∃ p ∈ surv8, E = spanPF p := by
    intro E hE
    rcases borel110_classification_basis hE with ⟨p, hp, rfl⟩ | ⟨p, hp, a, b, hab, rfl⟩
    · exact ⟨p, pf115_elim hp hE.pass, rfl⟩
    · exact absurd hE.pass (param17_elim hp hab)
  obtain ⟨p1, hp1, hE1⟩ := hsurv E₁₁₀ hB110
  obtain ⟨p2, hp2, hE2⟩ := hsurv (E₁₀₁.map OMA.BR3BorelBridge.swapPair.toLinearMap) hB101
  obtain ⟨p3, hp3, hE3⟩ := hsurv E₀₁₁ hB011
  have hE2' : E₁₀₁ = (spanPF p2).map OMA.BR3Basis.swapPair.toLinearMap := by
    ext v
    have h1 : OMA.BR3Basis.swapPair v ∈ E₁₀₁.map OMA.BR3BorelBridge.swapPair.toLinearMap ↔ v ∈ E₁₀₁ := by
      simp only [Submodule.mem_map]
      constructor
      · rintro ⟨w, hw, hweq⟩
        have : w = v := by ext ⟨a, b⟩; exact congrFun hweq (b, a)
        rwa [← this]
      · intro hv; exact ⟨v, hv, rfl⟩
    have h2 : v ∈ (spanPF p2).map OMA.BR3Basis.swapPair.toLinearMap ↔ OMA.BR3Basis.swapPair v ∈ spanPF p2 := by
      simp only [Submodule.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hv; exact ⟨OMA.BR3Basis.swapPair v, hv, rfl⟩
    rw [h2, ← hE2, h1]
  have h111 := hap.pass111
  rw [hE1, hE2', hE3] at h111
  exact surv8_111_elim hp1 hp2 hp3 h111

end OMA.BR3Final

theorem OMA.solution :
    type_of% @OMA.S_aist_border_rank_3x3_matrix_multiplication.main :=
  ⟨OMA.BR3Upper20.upper20, OMA.BR3Final.not_hasBorderRankLE_16⟩
