import OMAStatements.S_oeis_a003120
import Mathlib

/-!
# OEIS A003120: Plouffe's conjectured generating function is false at a(11)

Proof: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

The coefficient of z^10 in the cleared identity says -a(11) + 3*a(10) + a(9) - 7*a(8) + 3*a(7) = 0.
From the definition, a(7), ..., a(11) = 31, 66, 159, 365, 900, and
-900 + 3*365 + 159 - 7*66 + 3*31 = -15.

Outline.
1. A forest is read off a binary tree (left subtree: the children of the first tree; right
   subtree: the rest of the forest). This is a bijection between binary trees with n nodes and
   ordered trees with n + 1 nodes (`toF`, `phi_inj`, `surjF`).
2. Sortedness and the omega-valency are computed on the binary tree (`sortedB`, `top`, `omB`).
3. `G n` is a generated list of binary trees; it contains every binary tree with n nodes whose
   forest is sorted (`complete`), its members have n nodes (`sizeG`) and it has no repetition
   (`nodupG`). Its members are filtered again by the three conditions themselves (`good`).
4. Hence a(n + 1) is the length of the filtered list (`a_succ`, `card_F`), which the kernel
   computes, one value per definition.

Controls: the entry's listed terms a(1), ..., a(11).
-/

open OMA.S_oeis_a003120

namespace OMA.P_oeis_a003120

/-! ## Part 1. Forests as binary trees -/

/-- The forest of a binary tree. -/
def toF : BinaryTree Unit → OForest
  | .nil => .nil
  | .node _ l r => .cons (.node (toF l)) (toF r)

theorem toF_nodes (b : BinaryTree Unit) : (toF b).nodes = b.numNodes := by
  induction b with
  | nil => simp [toF, OForest.nodes]
  | node _ l r ihl ihr =>
    simp only [toF, OForest.nodes, OTree.nodes, BinaryTree.numNodes, ihl, ihr]
    omega

theorem toF_inj : ∀ b c : BinaryTree Unit, toF b = toF c → b = c
  | .nil, .nil, _ => rfl
  | .nil, .node _ _ _, h => by simp [toF] at h
  | .node _ _ _, .nil, h => by simp [toF] at h
  | .node () l r, .node () l' r', h => by
    simp only [toF, OForest.cons.injEq, OTree.node.injEq] at h
    rw [toF_inj l l' h.1, toF_inj r r' h.2]

mutual
  theorem surjT : ∀ t : OTree, ∃ b : BinaryTree Unit, OTree.node (toF b) = t
    | .node cs => by
      obtain ⟨b, hb⟩ := surjF cs
      exact ⟨b, by rw [hb]⟩
  theorem surjF : ∀ f : OForest, ∃ b : BinaryTree Unit, toF b = f
    | .nil => ⟨.nil, rfl⟩
    | .cons t r => by
      obtain ⟨b, hb⟩ := surjT t
      obtain ⟨c, hc⟩ := surjF r
      exact ⟨.node () b c, by simp only [toF, hb, hc]⟩
end

theorem phi_inj : Function.Injective (fun b : BinaryTree Unit => OTree.node (toF b)) := by
  intro b c h
  simp only [OTree.node.injEq] at h
  exact toF_inj b c h

/-! ## Part 2. Sortedness and omega-valency on binary trees -/

/-- Comparison of the forests of two binary trees. -/
def cmpT : BinaryTree Unit → BinaryTree Unit → Ordering
  | .nil, .nil => .eq
  | .nil, .node _ _ _ => .lt
  | .node _ _ _, .nil => .gt
  | .node _ l1 r1, .node _ l2 r2 => (cmpT l1 l2).then (cmpT r1 r2)

theorem cmpT_eq : ∀ l m : BinaryTree Unit, cmpT l m = (toF l).cmp (toF m)
  | .nil, .nil => by simp only [cmpT, toF, OForest.cmp]
  | .nil, .node _ _ _ => by simp only [cmpT, toF, OForest.cmp]
  | .node _ _ _, .nil => by simp only [cmpT, toF, OForest.cmp]
  | .node _ l1 r1, .node _ l2 r2 => by
    simp only [cmpT, toF, OForest.cmp, OTree.cmp, cmpT_eq l1 l2, cmpT_eq r1 r2]

/-- The head condition: the tree with children `l` is not smaller than the first tree of `r`. -/
def hcb (l : BinaryTree Unit) : BinaryTree Unit → Bool
  | .nil => true
  | .node _ l2 _ => decide (cmpT l l2 ≠ .lt)

/-- Sortedness of the forest of a binary tree. -/
def sortedB : BinaryTree Unit → Bool
  | .nil => true
  | .node _ l r => sortedB l && (sortedB r && hcb l r)

theorem hcb_iff (l r : BinaryTree Unit) :
    hcb l r = true ↔ OForest.Below (OTree.node (toF l)) (toF r) := by
  cases r with
  | nil => simp [hcb, toF, OForest.Below]
  | node v l2 r2 =>
    simp only [hcb, toF, OForest.Below, OTree.cmp, cmpT_eq, decide_eq_true_eq]

theorem sortedB_iff (b : BinaryTree Unit) : sortedB b = true ↔ (toF b).Sorted := by
  induction b with
  | nil => simp [sortedB, toF, OForest.Sorted]
  | node v l r ihl ihr =>
    simp only [sortedB, toF, OForest.Sorted, OTree.Sorted, Bool.and_eq_true, hcb_iff, ihl, ihr]

/-- The omega-valency of the tree whose children are the forest of `b`, given the sum `s` of the
omega-valencies of those children. -/
def top (b : BinaryTree Unit) (s : ℕ) : ℕ :=
  match b with
  | .nil => 1
  | .node _ _ _ => max 1 (s - 1)

/-- The sum of the omega-valencies of the trees of the forest of a binary tree. -/
def omB : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l r => top l (omB l) + omB r

theorem node_omega (b : BinaryTree Unit) :
    (OTree.node (toF b)).omega = top b ((toF b).omegaSum) := by
  cases b with
  | nil => simp only [toF, OTree.omega, top]
  | node v l r => simp only [toF, OTree.omega, OForest.omegaSum, top]

theorem toF_omegaSum (b : BinaryTree Unit) : (toF b).omegaSum = omB b := by
  induction b with
  | nil => simp only [toF, OForest.omegaSum, omB]
  | node v l r ihl ihr =>
    have h := node_omega l
    simp only [toF, OForest.omegaSum, omB]
    rw [h, ihl, ihr]

/-! ## Part 3. A list that contains every sorted forest with n nodes -/

/-- From the lists for 0, ..., n nodes (newest first), the list for n + 1 nodes. -/
def step (n : ℕ) (t : List (List (BinaryTree Unit))) : List (BinaryTree Unit) :=
  (List.range (n + 1)).flatMap (fun i =>
    (t.getD (n - i) []).flatMap (fun l =>
      ((t.getD i []).filter (fun r => hcb l r)).map (fun r => BinaryTree.node () l r)))

/-- The lists for n, n - 1, ..., 0 nodes. -/
def tab : ℕ → List (List (BinaryTree Unit))
  | 0 => [[.nil]]
  | n + 1 => step n (tab n) :: tab n

/-- The list for n nodes. -/
def G (n : ℕ) : List (BinaryTree Unit) := (tab n).getD 0 []

theorem tab_getD : ∀ (n k : ℕ), k ≤ n → (tab n).getD k [] = G (n - k)
  | 0, k, h => by
    obtain rfl : k = 0 := by omega
    rfl
  | n + 1, 0, _ => rfl
  | n + 1, k + 1, h => by
    have ih := tab_getD n k (by omega)
    have e : n + 1 - (k + 1) = n - k := by omega
    rw [e]
    show (tab n).getD k [] = G (n - k)
    exact ih

theorem complete : ∀ (n : ℕ) (b : BinaryTree Unit),
    sortedB b = true → b.numNodes = n → b ∈ G n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b hs hn
    cases b with
    | nil =>
      simp only [BinaryTree.numNodes] at hn
      subst hn
      simp [G, tab]
    | node v l r =>
      cases v
      simp only [BinaryTree.numNodes] at hn
      simp only [sortedB, Bool.and_eq_true] at hs
      obtain ⟨hl, hr, hh⟩ := hs
      subst hn
      have hl' := ih l.numNodes (by omega) l hl rfl
      have hr' := ih r.numNodes (by omega) r hr rfl
      show BinaryTree.node () l r ∈ step (l.numNodes + r.numNodes) (tab (l.numNodes + r.numNodes))
      unfold step
      rw [List.mem_flatMap]
      refine ⟨l.numNodes, List.mem_range.mpr (by omega), ?_⟩
      rw [List.mem_flatMap]
      refine ⟨l, ?_, ?_⟩
      · rw [tab_getD (l.numNodes + r.numNodes) (l.numNodes + r.numNodes - l.numNodes) (by omega)]
        have e : l.numNodes + r.numNodes - (l.numNodes + r.numNodes - l.numNodes) = l.numNodes := by
          omega
        rw [e]
        exact hl'
      · rw [List.mem_map]
        refine ⟨r, ?_, rfl⟩
        rw [List.mem_filter]
        refine ⟨?_, hh⟩
        rw [tab_getD (l.numNodes + r.numNodes) l.numNodes (by omega)]
        have e : l.numNodes + r.numNodes - l.numNodes = r.numNodes := by omega
        rw [e]
        exact hr'

theorem sizeG : ∀ (n : ℕ) (b : BinaryTree Unit), b ∈ G n → b.numNodes = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b hb
    cases n with
    | zero =>
      have h0 : G 0 = [BinaryTree.nil] := rfl
      rw [h0, List.mem_singleton] at hb
      subst hb
      rfl
    | succ m =>
      have hG : G (m + 1) = step m (tab m) := rfl
      rw [hG] at hb
      unfold step at hb
      rw [List.mem_flatMap] at hb
      obtain ⟨i, hi, hb⟩ := hb
      rw [List.mem_range] at hi
      rw [List.mem_flatMap] at hb
      obtain ⟨l, hl, hb⟩ := hb
      rw [List.mem_map] at hb
      obtain ⟨r, hr, rfl⟩ := hb
      rw [List.mem_filter] at hr
      rw [tab_getD m (m - i) (by omega)] at hl
      rw [tab_getD m i (by omega)] at hr
      have e : m - (m - i) = i := by omega
      rw [e] at hl
      have h1 := ih i (by omega) l hl
      have h2 := ih (m - i) (by omega) r hr.1
      simp only [BinaryTree.numNodes]
      omega

theorem nodupG : ∀ n : ℕ, (G n).Nodup := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      have h0 : G 0 = [BinaryTree.nil] := rfl
      rw [h0]
      exact List.nodup_singleton _
    | succ m =>
      have hG : G (m + 1) = step m (tab m) := rfl
      rw [hG]
      unfold step
      rw [List.nodup_flatMap]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [List.mem_range] at hi
        rw [List.nodup_flatMap]
        refine ⟨fun l _ => ?_, ?_⟩
        · refine List.Nodup.map ?_ (List.Nodup.filter _ ?_)
          · intro r r' h
            exact (BinaryTree.node.inj h).2.2
          · rw [tab_getD m i (by omega)]
            exact ih (m - i) (by omega)
        · have hnd : ((tab m).getD (m - i) []).Nodup := by
            rw [tab_getD m (m - i) (by omega)]
            exact ih _ (by omega)
          refine hnd.pairwise_of_forall_ne (fun l _ l' _ hne => ?_)
          show List.Disjoint _ _
          rw [List.disjoint_left]
          intro x hx hx'
          rw [List.mem_map] at hx hx'
          obtain ⟨r, _, rfl⟩ := hx
          obtain ⟨r', _, h⟩ := hx'
          exact hne (BinaryTree.node.inj h).2.1.symm
      · refine (List.nodup_range (n := m + 1)).pairwise_of_forall_ne (fun i hi j hj hne => ?_)
        show List.Disjoint _ _
        rw [List.disjoint_left]
        intro x hx hx'
        rw [List.mem_range] at hi hj
        rw [List.mem_flatMap] at hx hx'
        obtain ⟨l, hl, hx⟩ := hx
        obtain ⟨l', hl', hx'⟩ := hx'
        rw [List.mem_map] at hx hx'
        obtain ⟨r, _, rfl⟩ := hx
        obtain ⟨r', _, h⟩ := hx'
        rw [tab_getD m (m - i) (by omega)] at hl
        rw [tab_getD m (m - j) (by omega)] at hl'
        have e1 : m - (m - i) = i := by omega
        have e2 : m - (m - j) = j := by omega
        rw [e1] at hl
        rw [e2] at hl'
        have s1 := sizeG i l hl
        have s2 := sizeG j l' hl'
        have h2 : l' = l := (BinaryTree.node.inj h).2.1
        subst h2
        omega


/-! ## Part 4. Counting -/

/-- The forest of `b` is sorted, has `n` nodes, and the tree above it has omega-valency 1. -/
def good (n : ℕ) (b : BinaryTree Unit) : Bool :=
  sortedB b && (decide (b.numNodes = n) && decide (top b (omB b) = 1))

/-- The binary trees with `n` nodes that stand for the trees counted by a(n + 1). -/
def F (n : ℕ) : Finset (BinaryTree Unit) := ((G n).filter (good n)).toFinset

theorem mem_F (n : ℕ) (b : BinaryTree Unit) :
    b ∈ F n ↔ b ∈ G n ∧ sortedB b = true ∧ b.numNodes = n ∧ top b (omB b) = 1 := by
  simp only [F, List.mem_toFinset, List.mem_filter, good, Bool.and_eq_true, decide_eq_true_eq]

theorem set_eq (n : ℕ) :
    {t : OTree | t.Sorted ∧ t.nodes = n + 1 ∧ t.omega = 1} =
      (fun b : BinaryTree Unit => OTree.node (toF b)) '' (↑(F n) : Set (BinaryTree Unit)) := by
  ext t
  constructor
  · rintro ⟨h0, h1, h2⟩
    cases t with
    | node cs =>
      obtain ⟨b, rfl⟩ := surjF cs
      refine ⟨b, ?_, rfl⟩
      have h0' : (toF b).Sorted := by simpa only [OTree.Sorted] using h0
      have hs : sortedB b = true := (sortedB_iff b).mpr h0'
      have hn : b.numNodes = n := by
        simp only [OTree.nodes, toF_nodes] at h1
        omega
      have ho : top b (omB b) = 1 := by
        rw [node_omega, toF_omegaSum] at h2
        exact h2
      exact Finset.mem_coe.mpr ((mem_F n b).mpr ⟨complete n b hs hn, hs, hn, ho⟩)
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨-, hs, hn, ho⟩ := (mem_F n b).mp (Finset.mem_coe.mp hb)
    refine ⟨?_, ?_, ?_⟩
    · simp only [OTree.Sorted]
      exact (sortedB_iff b).mp hs
    · simp only [OTree.nodes, toF_nodes]
      omega
    · rw [node_omega, toF_omegaSum]
      exact ho

theorem a_succ (n : ℕ) : a (n + 1) = (F n).card := by
  unfold a
  rw [set_eq n, Set.ncard_image_of_injective _ phi_inj, Set.ncard_coe_finset]

theorem card_F (n : ℕ) : (F n).card = ((G n).filter (good n)).length := by
  unfold F
  exact List.toFinset_card_of_nodup (List.Nodup.filter _ (nodupG n))

/-! The kernel counts, one definition each. -/

noncomputable def c0 : PLift (((G 0).filter (good 0)).length = 1) := ⟨by decide +kernel⟩
noncomputable def c1 : PLift (((G 1).filter (good 1)).length = 1) := ⟨by decide +kernel⟩
noncomputable def c2 : PLift (((G 2).filter (good 2)).length = 2) := ⟨by decide +kernel⟩
noncomputable def c3 : PLift (((G 3).filter (good 3)).length = 3) := ⟨by decide +kernel⟩
noncomputable def c4 : PLift (((G 4).filter (good 4)).length = 7) := ⟨by decide +kernel⟩
noncomputable def c5 : PLift (((G 5).filter (good 5)).length = 13) := ⟨by decide +kernel⟩
noncomputable def c6 : PLift (((G 6).filter (good 6)).length = 31) := ⟨by decide +kernel⟩
noncomputable def c7 : PLift (((G 7).filter (good 7)).length = 66) := ⟨by decide +kernel⟩
noncomputable def c8 : PLift (((G 8).filter (good 8)).length = 159) := ⟨by decide +kernel⟩
noncomputable def c9 : PLift (((G 9).filter (good 9)).length = 365) := ⟨by decide +kernel⟩
noncomputable def c10 : PLift (((G 10).filter (good 10)).length = 900) := ⟨by decide +kernel⟩

/-! Controls: the entry's listed terms a(1), ..., a(11), from the definition. -/

theorem a_1 : a 1 = 1 := (a_succ 0).trans ((card_F 0).trans c0.down)
theorem a_2 : a 2 = 1 := (a_succ 1).trans ((card_F 1).trans c1.down)
theorem a_3 : a 3 = 2 := (a_succ 2).trans ((card_F 2).trans c2.down)
theorem a_4 : a 4 = 3 := (a_succ 3).trans ((card_F 3).trans c3.down)
theorem a_5 : a 5 = 7 := (a_succ 4).trans ((card_F 4).trans c4.down)
theorem a_6 : a 6 = 13 := (a_succ 5).trans ((card_F 5).trans c5.down)
theorem a_7 : a 7 = 31 := (a_succ 6).trans ((card_F 6).trans c6.down)
theorem a_8 : a 8 = 66 := (a_succ 7).trans ((card_F 7).trans c7.down)
theorem a_9 : a 9 = 159 := (a_succ 8).trans ((card_F 8).trans c8.down)
theorem a_10 : a 10 = 365 := (a_succ 9).trans ((card_F 9).trans c9.down)
theorem a_11 : a 11 = 900 := (a_succ 10).trans ((card_F 10).trans c10.down)

end OMA.P_oeis_a003120

open PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a003120.main) := by
  intro h
  have el : PowerSeries.mk (fun m : ℕ => (a (m + 1) : ℤ)) *
        (-1 + 3 * X + X ^ 2 - 7 * X ^ 3 + 3 * X ^ 4) =
      - PowerSeries.mk (fun m : ℕ => (a (m + 1) : ℤ))
        + C (3 : ℤ) * (PowerSeries.mk (fun m : ℕ => (a (m + 1) : ℤ)) * X ^ 1)
        + PowerSeries.mk (fun m : ℕ => (a (m + 1) : ℤ)) * X ^ 2
        - C (7 : ℤ) * (PowerSeries.mk (fun m : ℕ => (a (m + 1) : ℤ)) * X ^ 3)
        + C (3 : ℤ) * (PowerSeries.mk (fun m : ℕ => (a (m + 1) : ℤ)) * X ^ 4) := by
    simp only [map_ofNat]; ring
  have er : (-(X - 1) * (3 * X ^ 2 + X - 1) : PowerSeries ℤ) =
      C (2 : ℤ) * X ^ 1 + C (2 : ℤ) * X ^ 2 - C (3 : ℤ) * X ^ 3 - C (5 : ℤ) * X ^ 0
        + C (4 : ℤ) * X ^ 0 := by
    simp only [map_ofNat]; ring
  rw [el, er] at h
  have h10 := congrArg (PowerSeries.coeff 10) h
  simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_C, PowerSeries.coeff_mk] at h10
  norm_num [OMA.P_oeis_a003120.a_7, OMA.P_oeis_a003120.a_8, OMA.P_oeis_a003120.a_9,
    OMA.P_oeis_a003120.a_10, OMA.P_oeis_a003120.a_11] at h10
