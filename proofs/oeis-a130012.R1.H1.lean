import OMAReductions.R_oeis_a130012_R1

/-!
For Yang's conjecture in OEIS A130012, the table gives one cube decomposition
at each cardinality from 5 to 107. The search excludes every smaller base
needed to compare consecutive minima. Its bounds use the least sums of distinct
positive cubes for both the chosen set and its complement.
-/

namespace YangCubes
open Finset OMA.S_oeis_a130012

private def four (n : ℕ) := (n * (n + 1)) ^ 2
private def mass (S : Finset ℕ) := ∑ x ∈ S, x ^ 3

-- The order-embedding estimate is from perturbedmuffin's parent reduction.
private lemma least_distinct_cubes {n : ℕ} (S : Finset ℕ) (hcard : S.card = n)
    (hzero : 0 ∉ S) : (∑ i ∈ Finset.range n, (i + 1) ^ 3) ≤ ∑ x ∈ S, x ^ 3 := by
  let e := S.orderEmbOfFin hcard
  have hindex (j : ℕ) (hj : j < n) : j + 1 ≤ e ⟨j, hj⟩ := by
    induction j with
    | zero =>
      have hm : e ⟨0, hj⟩ ∈ S := S.orderEmbOfFin_mem hcard _
      by_contra! h
      have hzero' : e ⟨0, hj⟩ = 0 := by omega
      exact hzero (hzero' ▸ hm)
    | succ j ih =>
      have hprev : j < n := by omega
      have hi : (⟨j, hprev⟩ : Fin n) < ⟨j + 1, hj⟩ := by simp
      have hlt := e.strictMono hi
      have hbound := ih hprev
      omega
  calc
    (∑ i ∈ Finset.range n, (i + 1) ^ 3) =
        ∑ i : Fin n, (i.val + 1) ^ 3 := (Fin.sum_univ_eq_sum_range (fun i => (i + 1) ^ 3) _).symm
    _ ≤ ∑ i : Fin n, (e i) ^ 3 := by
      exact Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left (hindex i.val i.isLt) 3)
    _ = ∑ x ∈ S, x ^ 3 := by
      have hmap : Finset.univ.map e.toEmbedding = S := S.map_orderEmbOfFin_univ hcard
      rw [← hmap, Finset.sum_map]
      rfl


private theorem four_range (n : ℕ) : 4 * (∑ i ∈ range n, (i+1)^3) = four n := by
  induction n with
  | zero => decide
  | succ n ih => rw [sum_range_succ, Nat.mul_add, ih]; unfold four; ring

private theorem four_box (n : ℕ) : 4 * mass (Icc 1 n) = four n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 4 * (∑ i ∈ Icc 1 (n+1), i^3) = _
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), Nat.mul_add]
    change 4 * mass (Icc 1 n) + _ = _
    rw [ih]; unfold four; ring

private theorem lower (S : Finset ℕ) (h : 0 ∉ S) : four S.card ≤ 4 * mass S := by
  rw [← four_range]
  exact Nat.mul_le_mul_left 4 (least_distinct_cubes S rfl h)

private theorem upper {S : Finset ℕ} {b : ℕ} (h : S ⊆ Icc 1 b) :
    4 * mass S + four (b - S.card) ≤ four b := by
  have hzero : 0 ∉ Icc 1 b \ S := by simp
  have hh := lower (Icc 1 b \ S) hzero
  rw [card_sdiff_of_subset h, Nat.card_Icc, Nat.add_one_sub_one] at hh
  have add : mass (Icc 1 b \ S) + mass S = mass (Icc 1 b) := sum_sdiff h
  have hbox := four_box b
  omega

-- Search [1,b] for c positive bases of total cubic weight t.
private def possible : ℕ → ℕ → ℕ → Bool
  | 0, c, t => decide (c = 0 ∧ t = 0)
  | b+1, c, t =>
    if c = 0 then decide (t = 0)
    else if b+1 < c ∨ 4*t < four c ∨ four (b+1) < 4*t + four (b+1-c) then false
    else if 4*t = four c then true
    else (decide (4*(b+1)^3 + four (c-1) ≤ 4*t) &&
      possible b (c-1) (t-(b+1)^3)) || possible b c t

private theorem complete {S : Finset ℕ} {b : ℕ} (h : S ⊆ Icc 1 b) :
    possible b S.card (mass S) = true := by
  induction b generalizing S with
  | zero =>
    have e : S = ∅ := by simpa using h
    simp [e, mass, possible]
  | succ b ih =>
    have nz : 0 ∉ S := fun hx => by simpa using h hx
    have size : S.card ≤ b+1 := by simpa [Nat.card_Icc] using card_le_card h
    have lo := lower S nz
    have hi := upper h
    rw [possible]
    split
    · rename_i empty
      simp [card_eq_zero.mp empty, mass]
    split
    · omega
    split
    · rfl
    by_cases hb : b+1 ∈ S
    · let T := S.erase (b+1)
      have sub : T ⊆ Icc 1 b := by
        intro x hx
        obtain ⟨hne, hm⟩ := mem_erase.mp hx
        have hh := mem_Icc.mp (h hm)
        exact mem_Icc.mpr ⟨hh.1, by omega⟩
      have hc : T.card = S.card-1 := card_erase_of_mem hb
      have ht : mass T + (b+1)^3 = mass S := sum_erase_add S _ hb
      have ht' : mass T = mass S - (b+1)^3 := by omega
      have tl := lower T (fun hx => nz (mem_of_mem_erase hx))
      have bound : 4*(b+1)^3 + four (S.card-1) ≤ 4*mass S := by rw [← hc]; omega
      have hhit := ih sub
      rw [hc, ht'] at hhit
      simp [bound, hhit]
    · have sub : S ⊆ Icc 1 b := by
        intro x hx
        have hh := mem_Icc.mp (h hx)
        have ne : x ≠ b+1 := fun e => hb (e ▸ hx)
        exact mem_Icc.mpr ⟨hh.1, by omega⟩
      simp [ih sub]

private def entries : Array (ℕ × ℕ × List ℕ) := #[
  (9, 8, [2, 6, 7]),
  (13, 10, [2, 3, 4, 9]),
  (14, 12, [4, 6, 9, 10, 11]),
  (16, 13, [6, 8, 9, 10, 12]),
  (18, 14, [3, 8, 9, 12, 13]),
  (19, 13, [3, 4, 11]),
  (21, 17, [2, 12, 13, 14, 15, 16]),
  (22, 16, [9, 10, 14, 15]),
  (24, 15, [4, 8]),
  (27, 17, [2, 7, 15]),
  (28, 19, [13, 14, 15, 18]),
  (31, 21, [9, 16, 17, 18, 20]),
  (33, 20, [10, 11, 18]),
  (36, 25, [15, 16, 19, 20, 22, 23, 24]),
  (38, 23, [4, 11, 21, 22]),
  (40, 24, [1, 18, 20, 23]),
  (42, 27, [7, 21, 23, 24, 25, 26]),
  (44, 28, [19, 21, 22, 25, 26, 27]),
  (45, 26, [21, 22, 23]),
  (49, 28, [16, 18, 26, 27]),
  (52, 34, [22, 25, 26, 27, 29, 30, 31, 32, 33]),
  (56, 35, [11, 25, 26, 28, 30, 31, 32, 33, 34]),
  (58, 38, [17, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37]),
  (59, 32, [4, 28, 29, 30]),
  (62, 33, [10, 25, 30, 32]),
  (63, 36, [25, 30, 32, 33, 34, 35]),
  (67, 38, [5, 32, 33, 34, 35, 36, 37]),
  (69, 35, [18, 31, 32]),
  (71, 36, [28, 29, 34]),
  (75, 39, [28, 29, 35, 36, 37]),
  (79, 43, [28, 32, 34, 37, 38, 39, 41, 42]),
  (79, 39, [32, 33, 36]),
  (83, 42, [9, 37, 39, 40, 41]),
  (87, 42, [15, 35, 36, 40]),
  (89, 45, [28, 37, 38, 42, 43, 44]),
  (92, 47, [32, 38, 40, 42, 43, 45, 46]),
  (95, 44, [32, 34, 37]),
  (99, 49, [34, 36, 39, 43, 45, 47, 48]),
  (102, 52, [13, 41, 43, 46, 47, 48, 49, 50, 51]),
  (105, 56, [38, 43, 44, 45, 46, 48, 50, 51, 52, 53, 54, 55]),
  (107, 52, [34, 44, 45, 46, 48, 49, 51]),
  (109, 54, [44, 45, 46, 47, 48, 51, 52, 53]),
  (114, 62, [33, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61]),
  (116, 56, [41, 42, 46, 51, 52, 53, 54, 55]),
  (117, 53, [45, 47, 48, 52]),
  (120, 55, [40, 51, 52, 53, 54]),
  (126, 59, [4, 47, 53, 54, 55, 56, 57, 58]),
  (129, 61, [46, 49, 50, 53, 54, 55, 58, 59, 60]),
  (131, 59, [42, 46, 54, 56, 57, 58]),
  (135, 58, [34, 49, 50, 57]),
  (138, 63, [51, 53, 55, 56, 57, 58, 59, 61]),
  (140, 63, [51, 55, 56, 57, 58, 61, 62]),
  (145, 62, [48, 51, 53, 54, 60]),
  (147, 69, [43, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]),
  (150, 66, [49, 56, 58, 62, 63, 64, 65]),
  (153, 70, [51, 60, 61, 63, 64, 65, 66, 67, 68, 69]),
  (158, 69, [47, 49, 61, 64, 65, 66, 67, 68]),
  (161, 70, [51, 58, 60, 61, 66, 67, 68, 69]),
  (165, 75, [55, 62, 63, 64, 65, 67, 68, 69, 70, 71, 73, 74]),
  (168, 70, [46, 59, 61, 65, 67, 69]),
  (170, 75, [61, 63, 64, 66, 68, 70, 71, 72, 73, 74]),
  (172, 78, [65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77]),
  (178, 81, [63, 65, 66, 67, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80]),
  (180, 75, [58, 66, 69, 70, 71, 72, 74]),
  (184, 75, [52, 66, 69, 71, 72, 74]),
  (188, 77, [64, 67, 68, 69, 72, 73, 74]),
  (191, 80, [61, 66, 71, 73, 74, 76, 77, 78, 79]),
  (194, 80, [61, 70, 71, 74, 76, 77, 78, 79]),
  (198, 82, [65, 69, 70, 75, 76, 78, 79, 80, 81]),
  (201, 77, [44, 72, 76]),
  (204, 80, [60, 75, 76, 77, 78]),
  (208, 87, [71, 73, 74, 79, 80, 81, 82, 83, 84, 85, 86]),
  (213, 81, [22, 74, 77, 79]),
  (215, 84, [64, 77, 79, 80, 81, 82]),
  (219, 84, [68, 74, 76, 81, 82]),
  (224, 92, [70, 74, 78, 81, 82, 84, 86, 87, 88, 89, 90, 91]),
  (227, 88, [64, 70, 81, 84, 85, 86, 87]),
  (231, 91, [67, 78, 82, 83, 84, 86, 87, 88, 90]),
  (232, 89, [79, 80, 83, 86, 87, 88]),
  (237, 90, [77, 78, 83, 85, 87, 88]),
  (242, 95, [75, 78, 85, 87, 88, 89, 90, 91, 92, 93]),
  (245, 97, [76, 80, 85, 88, 90, 91, 92, 93, 94, 95, 96]),
  (249, 103, [75, 85, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102]),
  (252, 104, [83, 85, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103]),
  (257, 104, [76, 86, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103]),
  (260, 98, [74, 86, 90, 91, 93, 94, 96, 97]),
  (265, 108, [86, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107]),
  (268, 105, [89, 90, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 104]),
  (272, 98, [81, 86, 88, 90, 94]),
  (275, 101, [79, 90, 94, 95, 96, 98, 100]),
  (278, 101, [86, 91, 93, 97, 98, 100]),
  (283, 105, [82, 89, 96, 97, 98, 101, 102, 103, 104]),
  (288, 111, [83, 88, 90, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110]),
  (291, 105, [77, 94, 97, 98, 100, 102, 104]),
  (295, 109, [78, 95, 96, 100, 103, 104, 105, 106, 107, 108]),
  (299, 111, [81, 97, 98, 99, 103, 105, 106, 107, 108, 109, 110]),
  (303, 119, [82, 98, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118]),
  (306, 116, [92, 98, 100, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115]),
  (310, 111, [89, 97, 101, 105, 106, 107, 109, 110]),
  (314, 108, [91, 93, 99, 105]),
  (319, 118, [91, 97, 99, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117]),
  (323, 120, [94, 95, 103, 107, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119]),
  (326, 115, [94, 98, 106, 109, 110, 111, 112, 114])]

private def row (n : ℕ) := entries[n-5]?.getD (0, 0, [])
private def witness (n : ℕ) := Icc 1 (row n).2.1 \ (row n).2.2.toFinset
private def positive (n : ℕ) : Bool :=
  decide (0 < (row n).1 ∧ (witness n).card = n ∧ mass (witness n) = (row n).1^3)
private def excluded (n : ℕ) : Bool :=
  (List.range (row n).1).all (fun j => !(possible j (n+1) (j^3)))

set_option maxRecDepth 4096 in
private theorem positives : (List.range' 5 103).all positive = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem negatives : (List.range' 5 102).all excluded = true := by decide +kernel

private def feasible (n : ℕ) : Set ℕ :=
  {k | 0 < k ∧ ∃ S : Finset ℕ, S.card = n ∧ 0 ∉ S ∧ mass S = k^3}

private theorem supplied {n : ℕ} (hn : 5 ≤ n) (hn' : n < 108) : (row n).1 ∈ feasible n := by
  have mem : n ∈ List.range' 5 103 := by simpa [List.mem_range'_1] using And.intro hn hn'
  have hh := of_decide_eq_true (List.all_eq_true.mp positives n mem)
  exact ⟨hh.1, witness n, hh.2.1, fun h => by simpa [witness] using
    (mem_Icc.mp (mem_sdiff.mp h).1).1, hh.2.2⟩

theorem finite_range {n : ℕ} (hn : 5 ≤ n) (hn' : n < 107) : a n ≤ a (n+1) := by
  have ub : a n ≤ (row n).1 := Nat.sInf_le (s := feasible n) (supplied hn (by omega))
  have next := supplied (n := n+1) (by omega) (by omega)
  have att : a (n+1) ∈ feasible (n+1) := Nat.sInf_mem (Set.nonempty_of_mem next)
  obtain ⟨_, S, hc, hz, ht⟩ := att
  apply ub.trans
  by_contra! small
  have box : S ⊆ Icc 1 (a (n+1)) := by
    intro x hx
    have pos : x ≠ 0 := fun h => hz (h ▸ hx)
    have pow : x^3 ≤ mass S := single_le_sum (fun i _ => Nat.zero_le (i^3)) hx
    rw [ht] at pow
    exact mem_Icc.mpr ⟨by omega, (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp pow⟩
  have found := complete box
  rw [hc, ht] at found
  have mem : n ∈ List.range' 5 102 := by simpa [List.mem_range'_1] using And.intro hn hn'
  have never := List.all_eq_true.mp (List.all_eq_true.mp negatives n mem) _ (List.mem_range.mpr small)
  simp [found] at never

end YangCubes

theorem OMA.solution : OMA.R_oeis_a130012_R1.H1 := fun _ hn hn' => YangCubes.finite_range hn hn'
