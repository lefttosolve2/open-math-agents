import OMAStatements.S_arxiv_2610_40321
import Mathlib

/-!
Explicit "block" dice. A die is a list of blocks `(value, multiplicity)`, and
`wins D E = Σ_{(v,m) ∈ D} Σ_{(w,m') ∈ E} m m' [w < v]`.

* `n = 2k + 9`: the value order is `A C B C A C B A` on the values `1, …, 8`, with multiplicities
  `k+4, 1, k+5, k+3, 1, k+5, k+4, k+4`.
* `n = 2k + 10`: the value order is `A C B A B C A B C` on the values `1, …, 9`, with multiplicities
  `1, k+5, 3, k+5, 2k+6, 1, k+4, 1, k+4`.

In both cases each of the three winning counts is the polynomial `⌊n²/2⌋ + 1`. The value sets of
the three dice are disjoint, so there are no ties.
-/

namespace OMA.P2610_40321

open OMA.S_arxiv_2610_40321 Finset

/-- The die with the given blocks: face `i` shows the value of the block containing `i`. -/
def die : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | b :: L, i => if i < b.2 then b.1 else die L (i - b.2)

/-- The number of faces. -/
def total (L : List (ℕ × ℕ)) : ℕ := (L.map Prod.snd).sum

lemma total_cons (b : ℕ × ℕ) (L : List (ℕ × ℕ)) : total (b :: L) = b.2 + total L := by
  simp [total]

lemma sum_die (F : ℕ → ℕ) : ∀ L : List (ℕ × ℕ),
    ∑ i ∈ range (total L), F (die L i) = (L.map fun b => b.2 * F b.1).sum
  | [] => by simp [total]
  | b :: L => by
    rw [total_cons, sum_range_add, List.map_cons, List.sum_cons, ← sum_die F L]
    congr 1
    · rw [sum_congr rfl fun i hi => by rw [die, if_pos (mem_range.mp hi)], sum_const, card_range,
        smul_eq_mul]
    · refine sum_congr rfl fun i _ => ?_
      rw [die, if_neg (by omega), Nat.add_sub_cancel_left]

lemma die_prop (P : ℕ → Prop) : ∀ L : List (ℕ × ℕ), (∀ b ∈ L, P b.1) →
    ∀ i, i < total L → P (die L i)
  | [], _, i, hi => by simp [total] at hi
  | b :: L, h, i, hi => by
    rw [die]
    split_ifs with h1
    · exact h b (List.mem_cons_self ..)
    · rw [total_cons] at hi
      exact die_prop P L (fun c hc => h c (List.mem_cons_of_mem _ hc)) _ (by omega)

lemma wins_eq (LD LE : List (ℕ × ℕ)) (n : ℕ) (hD : total LD = n) (hE : total LE = n) :
    wins (n := n) (fun i => die LD i.val) (fun j => die LE j.val) =
      (LD.map fun b => b.2 * (LE.map fun c => c.2 * if c.1 < b.1 then 1 else 0).sum).sum := by
  have inner : ∀ v, ∑ j : Fin n, (if die LE j.val < v then 1 else 0) =
      (LE.map fun c => c.2 * if c.1 < v then 1 else 0).sum := by
    intro v
    rw [Fin.sum_univ_eq_sum_range (fun j => if die LE j < v then 1 else 0) n, ← hE,
      sum_die (fun w => if w < v then 1 else 0)]
  unfold wins
  simp only [card_filter, sum_product]
  simp_rw [inner]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => (LE.map fun c => c.2 * if c.1 < die LD i then 1 else 0).sum) n, ← hD,
    sum_die (fun v => (LE.map fun c => c.2 * if c.1 < v then 1 else 0).sum)]

/-- Turns the three block lists into the required dice. -/
lemma of_blocks (n : ℕ) (LA LB LC : List (ℕ × ℕ)) (hA : total LA = n) (hB : total LB = n)
    (hC : total LC = n) (SA SB SC : Set ℕ) (hSA : ∀ b ∈ LA, b.1 ∈ SA) (hSB : ∀ b ∈ LB, b.1 ∈ SB)
    (hSC : ∀ b ∈ LC, b.1 ∈ SC) (hval : ∀ v ∈ SA ∪ SB ∪ SC, 1 ≤ v ∧ v ≤ n)
    (hAB : ∀ v ∈ SA, ∀ w ∈ SB, v ≠ w) (hBC : ∀ v ∈ SB, ∀ w ∈ SC, v ≠ w)
    (hCA : ∀ v ∈ SC, ∀ w ∈ SA, v ≠ w)
    (wAB : (LA.map fun b => b.2 * (LB.map fun c => c.2 * if c.1 < b.1 then 1 else 0).sum).sum =
      n ^ 2 / 2 + 1)
    (wBC : (LB.map fun b => b.2 * (LC.map fun c => c.2 * if c.1 < b.1 then 1 else 0).sum).sum =
      n ^ 2 / 2 + 1)
    (wCA : (LC.map fun b => b.2 * (LA.map fun c => c.2 * if c.1 < b.1 then 1 else 0).sum).sum =
      n ^ 2 / 2 + 1) :
    ∃ A B C : Fin n → ℕ,
      IsDie n A ∧ IsDie n B ∧ IsDie n C ∧
      wins A B = n ^ 2 / 2 + 1 ∧ wins B C = n ^ 2 / 2 + 1 ∧ wins C A = n ^ 2 / 2 + 1 ∧
      ∀ i j, A i ≠ B j ∧ B i ≠ C j ∧ C i ≠ A j := by
  have mA : ∀ i : Fin n, die LA i ∈ SA := fun i => die_prop (· ∈ SA) LA hSA i (hA ▸ i.isLt)
  have mB : ∀ i : Fin n, die LB i ∈ SB := fun i => die_prop (· ∈ SB) LB hSB i (hB ▸ i.isLt)
  have mC : ∀ i : Fin n, die LC i ∈ SC := fun i => die_prop (· ∈ SC) LC hSC i (hC ▸ i.isLt)
  refine ⟨fun i => die LA i.val, fun i => die LB i.val, fun i => die LC i.val,
    fun i => hval _ (by simp [mA i]), fun i => hval _ (by simp [mB i]),
    fun i => hval _ (by simp [mC i]), ?_, ?_, ?_, fun i j => ⟨hAB _ (mA i) _ (mB j),
      hBC _ (mB i) _ (mC j), hCA _ (mC i) _ (mA j)⟩⟩
  · rw [wins_eq LA LB n hA hB, wAB]
  · rw [wins_eq LB LC n hB hC, wBC]
  · rw [wins_eq LC LA n hC hA, wCA]

theorem odd_case (k : ℕ) : ∃ A B C : Fin (2 * k + 9) → ℕ,
    IsDie (2 * k + 9) A ∧ IsDie (2 * k + 9) B ∧ IsDie (2 * k + 9) C ∧
    wins A B = (2 * k + 9) ^ 2 / 2 + 1 ∧ wins B C = (2 * k + 9) ^ 2 / 2 + 1 ∧
    wins C A = (2 * k + 9) ^ 2 / 2 + 1 ∧ ∀ i j, A i ≠ B j ∧ B i ≠ C j ∧ C i ≠ A j := by
  have hdiv : (2 * k + 9) ^ 2 / 2 = 2 * k ^ 2 + 18 * k + 40 := by
    rw [show (2 * k + 9) ^ 2 = 2 * (2 * k ^ 2 + 18 * k + 40) + 1 by ring,
      Nat.mul_add_div (by norm_num)]
  apply of_blocks (2 * k + 9) [(1, k + 4), (5, 1), (8, k + 4)] [(3, k + 5), (7, k + 4)]
    [(2, 1), (4, k + 3), (6, k + 5)] (by simp [total]; ring) (by simp [total]; ring)
    (by simp [total]; ring) {1, 5, 8} {3, 7} {2, 4, 6}
  · simp
  · simp
  · simp
  · intro v hv
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    omega
  · intro v hv w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hw
    omega
  · intro v hv w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hw
    omega
  · intro v hv w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hw
    omega
  all_goals
    rw [hdiv]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
    ring

theorem even_case (k : ℕ) : ∃ A B C : Fin (2 * k + 10) → ℕ,
    IsDie (2 * k + 10) A ∧ IsDie (2 * k + 10) B ∧ IsDie (2 * k + 10) C ∧
    wins A B = (2 * k + 10) ^ 2 / 2 + 1 ∧ wins B C = (2 * k + 10) ^ 2 / 2 + 1 ∧
    wins C A = (2 * k + 10) ^ 2 / 2 + 1 ∧ ∀ i j, A i ≠ B j ∧ B i ≠ C j ∧ C i ≠ A j := by
  have hdiv : (2 * k + 10) ^ 2 / 2 = 2 * k ^ 2 + 20 * k + 50 := by
    rw [show (2 * k + 10) ^ 2 = 2 * (2 * k ^ 2 + 20 * k + 50) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  apply of_blocks (2 * k + 10) [(1, 1), (4, k + 5), (7, k + 4)] [(3, 3), (5, 2 * k + 6), (8, 1)]
    [(2, k + 5), (6, 1), (9, k + 4)] (by simp [total]; ring) (by simp [total]; ring)
    (by simp [total]; ring) {1, 4, 7} {3, 5, 8} {2, 6, 9}
  · simp
  · simp
  · simp
  · intro v hv
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    omega
  · intro v hv w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hw
    omega
  · intro v hv w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hw
    omega
  · intro v hv w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hw
    omega
  all_goals
    rw [hdiv]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
    ring

end OMA.P2610_40321

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_40321.main := by
  intro n hn
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 9 ∨ n = 2 * k + 10 := ⟨(n - 9) / 2, by omega⟩
  · exact OMA.P2610_40321.odd_case k
  · exact OMA.P2610_40321.even_case k
