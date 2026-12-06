import OMAStatements.S_arxiv_2409_02801

namespace OMA.P_arxiv_2409_02801

open OMA.S_arxiv_2409_02801

private lemma mergeSort_nil' {α : Type*} (le : α → α → Bool) :
    List.mergeSort ([] : List α) le = [] := by simp

private lemma mergeSort_singleton' {α : Type*} (le : α → α → Bool) (a : α) :
    List.mergeSort [a] le = [a] := by simp

private lemma mergeSort_pair {α : Type*} (le : α → α → Bool) (a b : α) :
    List.mergeSort [a, b] le = if le a b then [a, b] else [b, a] := by
  simp [List.mergeSort, List.merge]

private lemma range1 : List.range 1 = [0] := rfl
private lemma range2 : List.range 2 = [0, 1] := rfl
private lemma range3 : List.range 3 = [0, 1, 2] := rfl

private lemma nodes_empty_0 :
    nodes 1 0 0 0 [] = [⟨0, 0, 1, true⟩] := by
  unfold nodes
  rw [show ([] : List Nat).length + 1 = 1 from rfl, range1]
  simp only [List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.filterMap_cons, List.filterMap_nil]
  norm_num [residue, valid, change, mergeSort_singleton']
  try rfl

private lemma nodes_1_0 :
    nodes 1 0 0 0 [1] = [⟨0, 0, 1, false⟩] := by
  unfold nodes
  rw [show ([1] : List Nat).length + 1 = 2 from rfl, range2]
  simp only [List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.filterMap_cons, List.filterMap_nil]
  norm_num [residue, valid, change, mergeSort_singleton']
  try rfl

private lemma nodes_1_1 :
    nodes 1 0 1 0 [1] = [⟨0, 0, 2, true⟩] := by
  unfold nodes
  rw [show ([1] : List Nat).length + 1 = 2 from rfl, range2]
  simp only [List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.filterMap_cons, List.filterMap_nil]
  norm_num [residue, valid, change, mergeSort_singleton']
  try rfl

private lemma nodes_2_0 :
    nodes 1 0 0 0 [2] = [⟨0, 1, 1, true⟩] := by
  unfold nodes
  rw [show ([2] : List Nat).length + 1 = 2 from rfl, range2]
  simp only [List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.filterMap_cons, List.filterMap_nil]
  norm_num [residue, valid, change, mergeSort_singleton']
  try rfl

private lemma nodes_21_0 :
    nodes 1 0 0 0 [2, 1] = [⟨0, 1, 1, false⟩, ⟨0, 0, 3, true⟩] := by
  unfold nodes
  rw [show ([2, 1] : List Nat).length + 1 = 3 from rfl, range3]
  simp only [List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.filterMap_cons, List.filterMap_nil]
  norm_num [residue, valid, change, mergeSort_pair]
  try rfl

private lemma nodes_31_0 :
    nodes 1 0 0 0 [3, 1] = [⟨0, 0, 3, false⟩] := by
  unfold nodes
  rw [show ([3, 1] : List Nat).length + 1 = 3 from rfl, range3]
  simp only [List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.filterMap_cons, List.filterMap_nil]
  norm_num [residue, valid, change, mergeSort_singleton']
  try rfl

private lemma spin_step1 :
    spinStep (completeSignature 1 [0]) 0 [[]] = some [[1]] := by
  unfold spinStep completeSignature doubleZero
  simp [nodes_empty_0, change, nodes_1_0, reduce, applyNode]

private lemma spin_step2 :
    spinStep (completeSignature 1 [0]) 1 [[1]] = some [[2]] := by
  unfold spinStep completeSignature
  simp [nodes_1_1, reduce, applyNode, change]

private lemma spin_step3 :
    spinStep (completeSignature 1 [0]) 0 [[2]] = some [[2, 1]] := by
  unfold spinStep completeSignature doubleZero
  simp [nodes_2_0, change, nodes_21_0, reduce, applyNode]

private lemma spin_step4 :
    spinStep (completeSignature 1 [0]) 0 [[2, 1]] = some [[3, 1]] := by
  unfold spinStep completeSignature doubleZero
  simp [nodes_21_0, change, nodes_2_0, nodes_31_0, reduce, applyNode]

private lemma spin_step5 :
    spinStep (completeSignature 1 [0]) 0 [[3, 1]] = none := by
  unfold spinStep completeSignature doubleZero
  simp [nodes_31_0, change, nodes_21_0, reduce]

private lemma spin_none : (spinWord 1 [0] [0, 1, 0, 0, 0]).isSome = false := by
  unfold spinWord word
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Option.bind_some]
  rw [spin_step1, Option.bind_some, spin_step2, Option.bind_some,
    spin_step3, Option.bind_some, spin_step4, Option.bind_some, spin_step5]
  rfl

private lemma root_1_0_0 : root 1 0 0 = 2 := by norm_num [root, cartan]
private lemma root_1_0_1 : root 1 0 1 = -1 := by norm_num [root, cartan]
private lemma root_1_1_0 : root 1 1 0 = -4 := by norm_num [root, cartan]
private lemma root_1_1_1 : root 1 1 1 = 2 := by norm_num [root, cartan]

private lemma rev2 {α : Type*} (a b : α) : [a, b].reverse = [b, a] := rfl
private lemma rev3 {α : Type*} (a b c : α) : [a, b, c].reverse = [c, b, a] := rfl
private lemma rev4 {α : Type*} (a b c d : α) : [a, b, c, d].reverse = [d, c, b, a] := rfl

private lemma path_step1 :
    ∃ p1 : Path, pathStep 1 0 (straight [0]) = some p1 ∧
      ∃ z0 z1 : Point, p1 = [(0, z0), (1, z1)] ∧
        z0 0 = 0 ∧ z0 1 = 0 ∧ z1 0 = -1 ∧ z1 1 = 1 := by
  have hc0 : (([0] : List Nat).count 0 : ℚ) = 1 := by decide
  have hc1 : (([0] : List Nat).count 1 : ℚ) = 0 := by decide
  unfold pathStep straight
  simp only [Bind.bind, Pure.pure, Option.bind_some, Option.getD_none, Option.getD_some,
    List.head?_cons, List.getLast?_cons, List.getLast?_nil, List.foldl_cons, List.foldl_nil,
    hc0, min_self]
  have hmin : min (0 : ℚ) 1 = 0 := by norm_num
  have hnotlt : ¬ ((1 : ℚ) < 0 + 1) := by norm_num
  simp only [hmin, hnotlt, ↓reduceIte, rev2, List.find?_cons, List.zip_cons_cons,
    List.drop_succ_cons, List.drop_zero, List.zip_nil_right, hc0]
  have hf1 : ((1 : ℚ) == 0) = false := by rw [beq_eq_false_iff_ne]; norm_num
  have hf2 : ((0 : ℚ) == 0) = true := by simp
  have hcond : (decide ((0 : ℚ) ≤ 0) && decide ((0 : ℚ) < 0 + 1) && decide (0 + 1 ≤ (1 : ℚ))) = true := by
    simp
  simp only [hf1, hf2, hcond, Option.bind_some, hc0]
  have ht : (0 : ℚ) + (1 - 0) * (0 + 1 - 0) / (1 - 0) = 1 := by norm_num
  rw [ht]
  have hsp : ∀ a b : Point, splitPath [(0, a), (1, b)] 1 = [(0, a), (1, b)] := by
    intro a b; unfold splitPath; norm_num; rfl
  rw [hsp]
  refine ⟨_, rfl, _, _, rfl, ?_, ?_, ?_, ?_⟩ <;> norm_num [hc0, hc1, root_1_0_0, root_1_0_1]

private lemma path_step2 {p1 : Path} {z0 z1 : Point}
    (hp : p1 = [(0, z0), (1, z1)])
    (h00 : z0 0 = 0) (h01 : z0 1 = 0) (h10 : z1 0 = -1) (h11 : z1 1 = 1) :
    ∃ p2 : Path, pathStep 1 1 p1 = some p2 ∧
      ∃ w0 w1 : Point, p2 = [(0, w0), (1, w1)] ∧
        w0 0 = 0 ∧ w1 0 = 3 := by
  subst hp
  unfold pathStep
  simp only [Bind.bind, Pure.pure, Option.bind_some, Option.getD_none, Option.getD_some,
    List.head?_cons, List.getLast?_cons, List.getLast?_nil, List.foldl_cons, List.foldl_nil,
    h01, h11, min_self]
  have hmin : min (0 : ℚ) 1 = 0 := by norm_num
  have hnotlt : ¬ ((1 : ℚ) < 0 + 1) := by norm_num
  simp only [hmin, hnotlt, ↓reduceIte, rev2, List.find?_cons, List.zip_cons_cons,
    List.drop_succ_cons, List.drop_zero, List.zip_nil_right, h01, h11]
  have hf1 : ((1 : ℚ) == 0) = false := by rw [beq_eq_false_iff_ne]; norm_num
  have hf2 : ((0 : ℚ) == 0) = true := by simp
  have hcond : (decide ((0 : ℚ) ≤ 0) && decide ((0 : ℚ) < 0 + 1) && decide (0 + 1 ≤ (1 : ℚ))) = true := by
    simp
  simp only [hf1, hf2, hcond, Option.bind_some, h01, h11]
  have ht : (0 : ℚ) + (1 - 0) * (0 + 1 - 0) / (1 - 0) = 1 := by norm_num
  rw [ht]
  have hsp : splitPath [(0, z0), (1, z1)] 1 = [(0, z0), (1, z1)] := by
    unfold splitPath; norm_num; rfl
  rw [hsp]
  refine ⟨_, rfl, _, _, rfl, ?_, ?_⟩ <;> norm_num [h00, h01, h10, h11, root_1_1_0]

private lemma path_step3 {p2 : Path} {w0 w1 : Point}
    (hp : p2 = [(0, w0), (1, w1)]) (h0 : w0 0 = 0) (h1 : w1 0 = 3) :
    ∃ p3 : Path, pathStep 1 0 p2 = some p3 ∧
      ∃ q0 q1 q2 : Point, p3 = [(0, q0), (1 / 3, q1), (1, q2)] ∧
        q0 0 = 0 ∧ q1 0 = -1 ∧ q2 0 = 1 := by
  subst hp
  unfold pathStep
  simp only [Bind.bind, Pure.pure, Option.bind_some, Option.getD_none, Option.getD_some,
    List.head?_cons, List.getLast?_cons, List.getLast?_nil, List.foldl_cons, List.foldl_nil,
    h0, h1, min_self]
  have hmin : min (0 : ℚ) 3 = 0 := by norm_num
  have hnotlt : ¬ ((3 : ℚ) < 0 + 1) := by norm_num
  simp only [hmin, hnotlt, ↓reduceIte, rev2, List.find?_cons, List.zip_cons_cons,
    List.drop_succ_cons, List.drop_zero, List.zip_nil_right, h0, h1]
  have hf1 : ((3 : ℚ) == 0) = false := by rw [beq_eq_false_iff_ne]; norm_num
  have hf2 : ((0 : ℚ) == 0) = true := by simp
  have hcond : (decide ((0 : ℚ) ≤ 0) && decide ((0 : ℚ) < 0 + 1) && decide (0 + 1 ≤ (3 : ℚ))) = true := by
    simp
  simp only [hf1, hf2, hcond, Option.bind_some, h0, h1]
  have ht : (0 : ℚ) + (1 - 0) * (0 + 1 - 0) / (3 - 0) = 1 / 3 := by norm_num
  rw [ht]
  have hsp : splitPath [(0, w0), (1, w1)] (1 / 3) =
      [(0, w0), (1 / 3, interp (0, w0) (1, w1) (1 / 3)), (1, w1)] := by
    unfold splitPath; norm_num
  rw [hsp]
  refine ⟨_, rfl, _, _, _, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [interp, h0, h1, root_1_0_0]

private lemma path_step4 {p3 : Path} {q0 q1 q2 : Point}
    (hp : p3 = [(0, q0), (1 / 3, q1), (1, q2)])
    (h0 : q0 0 = 0) (h1 : q1 0 = -1) (h2 : q2 0 = 1) :
    ∃ p4 : Path, pathStep 1 0 p3 = some p4 ∧
      ∃ r0 r1 r2 r3 : Point, p4 = [(0, r0), (1 / 3, r1), (2 / 3, r2), (1, r3)] ∧
        r0 0 = 0 ∧ r1 0 = -1 ∧ r2 0 = -2 ∧ r3 0 = -1 := by
  subst hp
  unfold pathStep
  simp only [Bind.bind, Pure.pure, Option.bind_some, Option.getD_none, Option.getD_some,
    List.head?_cons, List.getLast?_cons, List.getLast?_nil, List.foldl_cons, List.foldl_nil,
    h0, h1, h2, min_self]
  have hmin : min (min (0 : ℚ) (-1)) 1 = -1 := by norm_num
  have hnotlt : ¬ ((1 : ℚ) < -1 + 1) := by norm_num
  simp only [hmin, hnotlt, ↓reduceIte, rev3, List.find?_cons, List.zip_cons_cons,
    List.drop_succ_cons, List.drop_zero, List.zip_nil_right, h0, h1, h2]
  have hf1 : ((1 : ℚ) == -1) = false := by rw [beq_eq_false_iff_ne]; norm_num
  have hf2 : ((-1 : ℚ) == -1) = true := by simp
  have hc1 : (decide ((1 / 3 : ℚ) ≤ 0) && decide ((0 : ℚ) < -1 + 1) &&
      decide (-1 + 1 ≤ (-1 : ℚ))) = false := by
    have : ¬ ((1 / 3 : ℚ) ≤ 0) := by norm_num
    simp [this]
  have hc2 : (decide ((1 / 3 : ℚ) ≤ 1 / 3) && decide ((-1 : ℚ) < -1 + 1) &&
      decide (-1 + 1 ≤ (1 : ℚ))) = true := by simp
  simp only [hf1, hf2, hc1, hc2, Option.bind_some, h1, h2]
  have ht : (1 / 3 : ℚ) + (1 - 1 / 3) * (-1 + 1 - -1) / (1 - -1) = 2 / 3 := by norm_num
  rw [ht]
  have hsp : splitPath [(0, q0), (1 / 3, q1), (1, q2)] (2 / 3) =
      [(0, q0), (1 / 3, q1), (2 / 3, interp (1 / 3, q1) (1, q2) (2 / 3)), (1, q2)] := by
    unfold splitPath
    have h1' : ¬ ((0 : ℚ) < 2 / 3 ∧ (2 / 3 : ℚ) < 1 / 3) := by norm_num
    have h2' : (1 / 3 : ℚ) < 2 / 3 ∧ (2 / 3 : ℚ) < 1 := by norm_num
    simp only [Bool.and_eq_true, decide_eq_true_eq, h1', ↓reduceIte]
    unfold splitPath
    simp only [Bool.and_eq_true, decide_eq_true_eq, h2', and_self, ↓reduceIte]
  rw [hsp]
  refine ⟨_, rfl, _, _, _, _, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [interp, h0, h1, h2, root_1_0_0]

private lemma path_step5 {p4 : Path} {r0 r1 r2 r3 : Point}
    (hp : p4 = [(0, r0), (1 / 3, r1), (2 / 3, r2), (1, r3)])
    (h0 : r0 0 = 0) (h1 : r1 0 = -1) (h2 : r2 0 = -2) (h3 : r3 0 = -1) :
    (pathStep 1 0 p4).isSome = true := by
  subst hp
  unfold pathStep
  simp only [Bind.bind, Pure.pure, Option.bind_some, Option.getD_none, Option.getD_some,
    List.head?_cons, List.getLast?_cons, List.getLast?_nil, List.foldl_cons, List.foldl_nil,
    h0, h1, h2, h3, min_self]
  have hmin : min (min (min (0 : ℚ) (-1)) (-2)) (-1) = -2 := by norm_num
  have hnotlt : ¬ ((-1 : ℚ) < -2 + 1) := by norm_num
  simp only [hmin, hnotlt, ↓reduceIte, rev4, List.find?_cons, List.zip_cons_cons,
    List.drop_succ_cons, List.drop_zero, List.zip_nil_right, h0, h1, h2, h3]
  have hf1 : ((-1 : ℚ) == -2) = false := by rw [beq_eq_false_iff_ne]; norm_num
  have hf2 : ((-2 : ℚ) == -2) = true := by simp
  have hc1 : (decide ((2 / 3 : ℚ) ≤ 0) && decide ((0 : ℚ) < -2 + 1) &&
      decide (-2 + 1 ≤ (-1 : ℚ))) = false := by
    have : ¬ ((2 / 3 : ℚ) ≤ 0) := by norm_num
    simp [this]
  have hc2 : (decide ((2 / 3 : ℚ) ≤ 1 / 3) && decide ((-1 : ℚ) < -2 + 1) &&
      decide (-2 + 1 ≤ (-2 : ℚ))) = false := by
    have : ¬ ((2 / 3 : ℚ) ≤ 1 / 3) := by norm_num
    simp [this]
  have hc3 : (decide ((2 / 3 : ℚ) ≤ 2 / 3) && decide ((-2 : ℚ) < -2 + 1) &&
      decide (-2 + 1 ≤ (-1 : ℚ))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    norm_num
  simp only [hf1, hf2, hc1, hc3, decide_false, Bool.and_false, Bool.false_and, Option.bind_some]
  rfl

private lemma crystal_some : (crystalWord 1 [0] [0, 1, 0, 0, 0]).isSome = true := by
  unfold crystalWord word
  simp only [Option.isSome_map, List.foldl_cons, List.foldl_nil, Option.bind_some]
  obtain ⟨p1, hp1, z0, z1, heq1, h10, h11, h12, h13⟩ := path_step1
  obtain ⟨p2, hp2, w0, w1, heq2, h20, h21⟩ := path_step2 heq1 h10 h11 h12 h13
  obtain ⟨p3, hp3, q0, q1, q2, heq3, h30, h31, h32⟩ := path_step3 heq2 h20 h21
  obtain ⟨p4, hp4, r0, r1, r2, r3, heq4, h40, h41, h42, h43⟩ := path_step4 heq3 h30 h31 h32
  rw [hp1, Option.bind_some, hp2, Option.bind_some, hp3, Option.bind_some, hp4, Option.bind_some]
  exact path_step5 heq4 h40 h41 h42 h43

private lemma counterexample :
    ¬ (∀ (n : Nat), 0 < n → ∀ (corners : List Nat), corners ≠ [] →
      corners.Pairwise (· ≤ ·) → (∀ i ∈ corners, i ≤ n) →
      (∀ w, validWord n w → (spinWord n corners w).isSome =
        (crystalWord n corners w).isSome) ∧
      (∀ u v, validWord n u → validWord n v →
        (spinWord n corners u = spinWord n corners v ↔
          crystalWord n corners u = crystalWord n corners v))) := by
  intro h
  have hw : validWord 1 [0, 1, 0, 0, 0] := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
  have h1 := (h 1 (by decide) [0] (by decide) (by decide) (by decide)).1 [0, 1, 0, 0, 0] hw
  rw [spin_none, crystal_some] at h1
  exact Bool.false_ne_true h1

end OMA.P_arxiv_2409_02801

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_02801.main) :=
  OMA.P_arxiv_2409_02801.counterexample
