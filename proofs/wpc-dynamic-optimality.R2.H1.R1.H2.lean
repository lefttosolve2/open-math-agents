import OMAReductions.R_wpc_dynamic_optimality_R2_H1_R1

-- Credit: @vincentkoc
/-!
A linear offline-cost reset for the bottom-up splay tree in this public reduction.
The restricted rotations and their simulation by short access sequences follow
Caleb C. Levy and Robert E. Tarjan, Theorem 3.4, https://arxiv.org/abs/1907.06310 .
They attribute the restricted-rotation construction to Cleary and Taback and Lucas.

First rotate the offline tree to the initial splay tree. A root rotation or a
rotation at its right child is simulated by at most four actual splay accesses
while the offline tree holds its shape. One offline rotation then restores
agreement. The accesses and rotation together cost at most eleven. A final
rotation walk restores the original offline tree. The parent reduction
supplies the search-frame inorder identities used to certify intermediate BSTs.
-/

namespace OMA.S_wpc_dynamic_optimality.LocalSimulation

variable {α : Type}

inductive AtRoot : Tree α → Tree α → Prop where
  | right (a : Tree α) (x : α) (b : Tree α) (y : α) (c : Tree α) :
      AtRoot (.node (.node a x b) y c) (.node a x (.node b y c))
  | left (a : Tree α) (x : α) (b : Tree α) (y : α) (c : Tree α) :
      AtRoot (.node a x (.node b y c)) (.node (.node a x b) y c)

inductive Near : Tree α → Tree α → Prop where
  | root {t u} : AtRoot t u → Near t u
  | right (a : Tree α) (x : α) {t u} : AtRoot t u → Near (.node a x t) (.node a x u)

theorem back_root {t u : Tree α} (e : AtRoot t u) : AtRoot u t := by
  cases e with
  | right => apply AtRoot.left
  | left => apply AtRoot.right

theorem back {t u : Tree α} (e : Near t u) : Near u t := by
  cases e with
  | root e => exact .root (back_root e)
  | right a x e => exact .right a x (back_root e)

theorem root_rotation {t u : Tree α} (e : AtRoot t u) : Rotation t u := by
  cases e with
  | right => apply Rotation.right
  | left => apply Rotation.left

theorem rotation {t u : Tree α} (e : Near t u) : Rotation t u := by
  cases e with
  | root e => exact root_rotation e
  | right a x e => exact .inRight a x (root_rotation e)

theorem inorder_rot {t u : Tree α} (e : Rotation t u) : t.inorder = u.inorder := by
  induction e <;> simp_all [Tree.inorder, List.append_assoc]

inductive Moves : ℕ → Tree α → Tree α → Prop where
  | nil (t) : Moves 0 t t
  | step {j t u v} : Near t u → Moves j u v → Moves (j+1) t v

theorem join {t u v : Tree α} {m n} (p : Moves m t u) (q : Moves n u v) : Moves (m+n) t v := by
  induction p with
  | nil => simpa using q
  | step e _ ih => simpa [Nat.succ_add] using Moves.step e (ih q)

theorem reverse {t u : Tree α} {m} (p : Moves m t u) : Moves m u t := by
  induction p with
  | nil => exact .nil _
  | step e _ ih => exact join ih (.step (back e) (.nil _))

theorem moves_order {t u : Tree α} {m} (p : Moves m t u) : t.inorder = u.inorder := by
  induction p with
  | nil => rfl
  | step e _ ih => exact (inorder_rot (rotation e)).trans ih

def leftChain (a : Tree α) (xs : List α) : Tree α := xs.foldl (fun l x => .node l x .empty) a

def rightLength : Tree α → ℕ
  | .empty => 0
  | .node _ _ r => rightLength r + 1

theorem length_bound (r : Tree α) : rightLength r ≤ r.inorder.length := by
  induction r with
  | empty => simp [Tree.inorder, rightLength]
  | node l x r _ ih => simp [Tree.inorder, rightLength]; omega

/-- Scan the unprocessed right subtree in increasing order. -/
theorem scan (a : Tree α) (x : α) (r : Tree α) :
    ∃ k, k ≤ 2*r.inorder.length - rightLength r ∧
      Moves k (.node a x r) (leftChain (.node a x .empty) r.inorder) := by
  cases r with
  | empty => exact ⟨0, by simp [Tree.inorder, rightLength], .nil _⟩
  | node b y d =>
    cases b with
    | empty =>
      obtain ⟨k, hk, h⟩ := scan (.node a x .empty) y d
      refine ⟨k+1, ?_, .step (.root (.left a x .empty y d)) h⟩
      have := length_bound d
      simp [Tree.inorder, rightLength]
      omega
    | node e z f =>
      obtain ⟨k, hk, h⟩ := scan a x (.node e z (.node f y d))
      refine ⟨k+1, ?_, .step (.right a x (.right e z f y d)) ?_⟩
      · have := length_bound d
        simp [Tree.inorder, rightLength] at hk ⊢
        omega
      · simpa only [Tree.inorder, List.append_assoc, List.cons_append] using h
termination_by 2*r.inorder.length - rightLength r
decreasing_by all_goals
  have := length_bound d
  simp [Tree.inorder, rightLength]
  omega

theorem firstKey (a : Tree α) (x : α) (r : Tree α) :
    ∃ k y d, k ≤ a.inorder.length ∧ Moves k (.node a x r) (.node .empty y d) := by
  induction a generalizing x r with
  | empty => exact ⟨0,x,r, by simp [Tree.inorder], .nil _⟩
  | node b z c ih _ =>
    obtain ⟨k,y,d,hk,h⟩ := ih z (.node c x r)
    refine ⟨k+1,y,d,?_,.step (.root (.right b z c x r)) h⟩
    simp [Tree.inorder]
    omega

theorem normalize (t : Tree α) :
    ∃ k, k ≤ 3*t.inorder.length ∧ Moves k t (leftChain .empty t.inorder) := by
  cases t with
  | empty => exact ⟨0, by simp, .nil _⟩
  | node a x r =>
    obtain ⟨k,y,d,hk,h⟩ := firstKey a x r
    obtain ⟨j,hj,q⟩ := scan .empty y d
    have eqn := moves_order h
    refine ⟨k+j, ?_, ?_⟩
    · have hlen := congrArg List.length eqn
      simp [Tree.inorder] at hlen ⊢
      omega
    · rw [eqn]
      exact join h q

theorem reach {n} (s t : Tree (Fin n)) (hs : IsBST s) (ht : IsBST t) :
    ∃ k ≤ 6*n, Moves k s t := by
  obtain ⟨i,hi,p⟩ := normalize s
  obtain ⟨j,hj,q⟩ := normalize t
  change s.inorder = List.finRange n at hs
  change t.inorder = List.finRange n at ht
  rw [hs] at hi p
  rw [ht] at hj q
  exact ⟨i+j, by simp only [List.length_finRange] at hi hj; omega, join p (reverse q)⟩


variable {n : ℕ}
abbrev B := Tree (Fin n)

inductive Move (s o : B (n := n)) : ℕ → B (n := n) → B (n := n) → Prop where
  | rot {u} (e : Rotation o u) : Move s o 1 s u
  | serve (k : Fin n) {hs ho : SearchHit (Fin n)}
      (es : search k s [] = some hs) (eo : search k o [] = some ho)
      (keep : (splayUp hs.key hs.left hs.right hs.ancestors).inorder = s.inorder) :
      Move s o (1 + ho.ancestors.length) (splayUp hs.key hs.left hs.right hs.ancestors) o

inductive Run : ℕ → B (n := n) → B (n := n) → B (n := n) → B (n := n) → Prop where
  | nil (s o) : Run 0 s o s o
  | step {c d s o t u v w} : Move s o c t u → Run d t u v w → Run (c+d) s o v w

theorem append_run {s o t u v w : B (n := n)} {i j} (p : Run i s o t u)
    (q : Run j t u v w) : Run (i+j) s o v w := by
  induction p with
  | nil => simpa using q
  | step e _ ih => simpa [Nat.add_assoc] using Run.step e (ih q)

theorem rot_run {s o t : B (n := n)} {i} (p : Moves i o t) : Run i s o s t := by
  induction p with
  | nil => exact .nil _ _
  | step e _ ih => simpa [Nat.add_comm] using Run.step (.rot (rotation e)) ih

-- The inorder identities follow the public parent reduction by folding the search frames.
private theorem search_inorder {n : ℕ} (t : OMA.S_wpc_dynamic_optimality.Tree (Fin n)) (k : Fin n)
    (fr : List (Frame (Fin n))) (h : SearchHit (Fin n)) (he : search k t fr = some h) :
    h.ancestors.foldl (fun xs f => match f with
      | .fromLeft p r => xs ++ p :: r.inorder
      | .fromRight l p => l.inorder ++ p :: xs) (h.left.inorder ++ h.key :: h.right.inorder) =
    fr.foldl (fun xs f => match f with
      | .fromLeft p r => xs ++ p :: r.inorder
      | .fromRight l p => l.inorder ++ p :: xs) t.inorder := by
  induction t generalizing fr with
  | empty => simp [search] at he
  | node l x r ihl ihr =>
    rw [search] at he
    split at he
    · simpa [OMA.S_wpc_dynamic_optimality.Tree.inorder] using ihl _ he
    · simp only [Option.some.injEq] at he
      subst h
      rfl
    · simpa [OMA.S_wpc_dynamic_optimality.Tree.inorder] using ihr _ he

private theorem splay_inorder {n : ℕ} (k : Fin n) (l r : OMA.S_wpc_dynamic_optimality.Tree (Fin n))
    (fr : List (Frame (Fin n))) :
    (splayUp k l r fr).inorder =
    fr.foldl (fun xs f => match f with
      | .fromLeft p r => xs ++ p :: r.inorder
      | .fromRight l p => l.inorder ++ p :: xs) (l.inorder ++ k :: r.inorder) := by
  induction fr using List.twoStepInduction generalizing l r with
  | nil => rfl
  | singleton f => cases f <;> simp [splayUp,OMA.S_wpc_dynamic_optimality.Tree.inorder,List.append_assoc]
  | cons_cons f g rest ih _ =>
    cases f <;> cases g <;> simp [splayUp,ih,OMA.S_wpc_dynamic_optimality.Tree.inorder,List.append_assoc]


theorem serve_order {t : B (n := n)} {k : Fin n} {h : SearchHit (Fin n)}
    (e : search k t [] = some h) : (splayUp h.key h.left h.right h.ancestors).inorder = t.inorder := by
  rw [splay_inorder, search_inorder t k [] h e]
  rfl

def simulate (o : B (n := n)) (s : B (n := n)) : List (Fin n) → Option (B (n := n) × ℕ)
  | [] => some (s, 0)
  | k :: ks => do
    let hs ← search k s []
    let ho ← search k o []
    let (t, c) ← simulate o (splayUp hs.key hs.left hs.right hs.ancestors) ks
    return (t, 1 + ho.ancestors.length + c)

theorem simulate_run {s o t : B (n := n)} {c : ℕ} {keys : List (Fin n)}
    (he : simulate o s keys = some (t,c)) : Run c s o t o := by
  induction keys generalizing s c with
  | nil =>
    simp [simulate] at he
    obtain ⟨rfl,rfl⟩ := he
    exact .nil _ _
  | cons k ks ih =>
    cases hs : search k s [] with
    | none => simp [simulate, hs] at he
    | some f =>
      cases ho : search k o [] with
      | none => simp [simulate, hs, ho] at he
      | some g =>
        cases ht : simulate o (splayUp f.key f.left f.right f.ancestors) ks with
        | none => simp [simulate, hs, ho, ht] at he
        | some z =>
          rcases z with ⟨v,c'⟩
          simp [simulate, hs, ho, ht] at he
          obtain ⟨rfl,rfl⟩ := he
          exact .step (.serve k hs ho (serve_order hs)) (ih ht)

theorem ordered (s : B (n := n)) (hs : IsBST s) : s.inorder.Pairwise (· < ·) := by
  rw [hs,List.pairwise_iff_getElem]
  intro i j hi hj h
  simpa using h

theorem root_lt {a b : B (n := n)} {x k : Fin n}
    (h : (Tree.node a x b).inorder.Pairwise (· < ·)) (hk : k ∈ b.inorder) : x < k := by
  exact ((List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1 k hk)

theorem lt_root {a b : B (n := n)} {x k : Fin n}
    (h : (Tree.node a x b).inorder.Pairwise (· < ·)) (hk : k ∈ a.inorder) : k < x := by
  exact (List.pairwise_append.mp h).2.2 k hk x (by simp)

theorem sorted_left {a b : B (n := n)} {x : Fin n}
    (h : (Tree.node a x b).inorder.Pairwise (· < ·)) : a.inorder.Pairwise (· < ·) :=
  (List.pairwise_append.mp h).1

theorem sorted_right {a b : B (n := n)} {x : Fin n}
    (h : (Tree.node a x b).inorder.Pairwise (· < ·)) : b.inorder.Pairwise (· < ·) :=
  (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).2


variable {n : ℕ}

def LocalStep (s t : B (n := n)) : Prop := ∃ cost ≤ 11, Run cost s s t t

theorem rootRight (a b c : B (n := n)) (x y : Fin n)
    (hs : IsBST (.node (.node a x b) y c))
    (edge : Rotation (.node (.node a x b) y c) (.node a x (.node b y c))) :
    LocalStep (.node (.node a x b) y c) (.node a x (.node b y c)) := by
  have h := ordered _ hs
  have hxy : x < y := lt_root h (by simp [Tree.inorder])
  have hc : simulate (.node (.node a x b) y c) (.node (.node a x b) y c) [x] =
      some ((.node a x (.node b y c)), 2) := by
    simp [simulate, search, splayUp, compare_lt_iff_lt.mpr hxy]
  exact ⟨3, by decide, append_run (simulate_run hc) (.step (.rot edge) (.nil _ _))⟩

theorem rootLeft (a b c : B (n := n)) (x y : Fin n)
    (hs : IsBST (.node a x (.node b y c)))
    (edge : Rotation (.node a x (.node b y c)) (.node (.node a x b) y c)) :
    LocalStep (.node a x (.node b y c)) (.node (.node a x b) y c) := by
  have h := ordered _ hs
  have hxy : x < y := root_lt h (by simp [Tree.inorder])
  have hc : simulate (.node a x (.node b y c)) (.node a x (.node b y c)) [y] =
      some ((.node (.node a x b) y c), 2) := by
    simp [simulate, search, splayUp, compare_gt_iff_gt.mpr hxy]
  exact ⟨3, by decide, append_run (simulate_run hc) (.step (.rot edge) (.nil _ _))⟩

theorem rightChildRaise (a b c d : B (n := n)) (x y z : Fin n)
    (hs : IsBST (.node a x (.node (.node b y c) z d)))
    (edge : Rotation (.node a x (.node (.node b y c) z d)) (.node a x (.node b y (.node c z d)))) :
    LocalStep (.node a x (.node (.node b y c) z d)) (.node a x (.node b y (.node c z d))) := by
  have h := ordered _ hs
  have hxy : x < y := root_lt h (by simp [Tree.inorder])
  have hyz : y < z := lt_root (sorted_right h) (by simp [Tree.inorder])
  have hc : simulate (.node a x (.node (.node b y c) z d)) (.node a x (.node (.node b y c) z d)) [y, x] =
      some ((.node a x (.node b y (.node c z d))), 4) := by
    simp [simulate, search, splayUp, compare_lt_iff_lt.mpr hxy, compare_gt_iff_gt.mpr hxy,
      compare_lt_iff_lt.mpr hyz]
  exact ⟨5, by decide, append_run (simulate_run hc) (.step (.rot edge) (.nil _ _))⟩

theorem rightChildLower0 (a b c d e : B (n := n)) (x y z w : Fin n)
    (hs : IsBST (.node (.node a x b) y (.node c z (.node d w e))))
    (edge : Rotation (.node (.node a x b) y (.node c z (.node d w e))) (.node (.node a x b) y (.node (.node c z d) w e))) :
    LocalStep (.node (.node a x b) y (.node c z (.node d w e))) (.node (.node a x b) y (.node (.node c z d) w e)) := by
  have h := ordered _ hs
  have hxy : x < y := lt_root h (by simp [Tree.inorder])
  have hyz : y < z := root_lt h (by simp [Tree.inorder])
  have hzw : z < w := root_lt (sorted_right h) (by simp [Tree.inorder])
  have hxz : x < z := lt_trans hxy hyz
  have hyw : y < w := lt_trans hyz hzw
  have hxw : x < w := lt_trans hxz hzw
  have hc : simulate (.node (.node a x b) y (.node c z (.node d w e))) (.node (.node a x b) y (.node c z (.node d w e))) [x, w, y] =
      some ((.node (.node a x b) y (.node (.node c z d) w e)), 6) := by
    simp [simulate, search, splayUp, compare_lt_iff_lt.mpr hxy, compare_gt_iff_gt.mpr hxy,
      compare_lt_iff_lt.mpr hyz, compare_gt_iff_gt.mpr hzw, compare_lt_iff_lt.mpr hyw,
      compare_gt_iff_gt.mpr hyw, compare_gt_iff_gt.mpr hxw]
  exact ⟨7, by decide, append_run (simulate_run hc) (.step (.rot edge) (.nil _ _))⟩

theorem rightChildLower1 (a b c d e : B (n := n)) (x y z w : Fin n)
    (hs : IsBST (.node a x (.node (.node b y c) z (.node d w e))))
    (edge : Rotation (.node a x (.node (.node b y c) z (.node d w e))) (.node a x (.node (.node (.node b y c) z d) w e))) :
    LocalStep (.node a x (.node (.node b y c) z (.node d w e))) (.node a x (.node (.node (.node b y c) z d) w e)) := by
  have h := ordered _ hs
  have hxy : x < y := root_lt h (by simp [Tree.inorder])
  have hyz : y < z := lt_root (sorted_right h) (by simp [Tree.inorder])
  have hzw : z < w := root_lt (sorted_right h) (by simp [Tree.inorder])
  have hxz : x < z := lt_trans hxy hyz
  have hyw : y < w := lt_trans hyz hzw
  have hxw : x < w := lt_trans hxz hzw
  have hc : simulate (.node a x (.node (.node b y c) z (.node d w e))) (.node a x (.node (.node b y c) z (.node d w e))) [y, x, w, x] =
      some ((.node a x (.node (.node (.node b y c) z d) w e)), 8) := by
    simp [simulate, search, splayUp, compare_lt_iff_lt.mpr hxy, compare_gt_iff_gt.mpr hxy,
      compare_lt_iff_lt.mpr hyz, compare_gt_iff_gt.mpr hzw, compare_gt_iff_gt.mpr hyw,
      compare_lt_iff_lt.mpr hxw, compare_gt_iff_gt.mpr hxw]
  exact ⟨9, by decide, append_run (simulate_run hc) (.step (.rot edge) (.nil _ _))⟩

theorem rightChildLower2 (a b c d e : B (n := n)) (x y z w : Fin n)
    (hs : IsBST (.node a x (.node b y (.node (.node c z d) w e))))
    (edge : Rotation (.node a x (.node b y (.node (.node c z d) w e))) (.node a x (.node (.node b y (.node c z d)) w e))) :
    LocalStep (.node a x (.node b y (.node (.node c z d) w e))) (.node a x (.node (.node b y (.node c z d)) w e)) := by
  have h := ordered _ hs
  have hxy : x < y := root_lt h (by simp [Tree.inorder])
  have hyz : y < z := root_lt (sorted_right h) (by simp [Tree.inorder])
  have hzw : z < w := lt_root (sorted_right (sorted_right h)) (by simp [Tree.inorder])
  have hxz : x < z := lt_trans hxy hyz
  have hyw : y < w := lt_trans hyz hzw
  have hxw : x < w := lt_trans hxz hzw
  have hc : simulate (.node a x (.node b y (.node (.node c z d) w e))) (.node a x (.node b y (.node (.node c z d) w e))) [y, z, w, x] =
      some ((.node a x (.node (.node b y (.node c z d)) w e)), 10) := by
    simp [simulate, search, splayUp, compare_lt_iff_lt.mpr hxy, compare_gt_iff_gt.mpr hxy,
      compare_gt_iff_gt.mpr hyz, compare_lt_iff_lt.mpr hzw, compare_gt_iff_gt.mpr hzw,
      compare_lt_iff_lt.mpr hxz, compare_gt_iff_gt.mpr hxz, compare_gt_iff_gt.mpr hyw,
      compare_lt_iff_lt.mpr hxw, compare_gt_iff_gt.mpr hxw]
  exact ⟨11, by decide, append_run (simulate_run hc) (.step (.rot edge) (.nil _ _))⟩

theorem rightChildLower3 (a b c d e : B (n := n)) (x y z w : Fin n)
    (hs : IsBST (.node a x (.node b y (.node c z (.node d w e)))))
    (edge : Rotation (.node a x (.node b y (.node c z (.node d w e)))) (.node a x (.node (.node b y c) z (.node d w e)))) :
    LocalStep (.node a x (.node b y (.node c z (.node d w e)))) (.node a x (.node (.node b y c) z (.node d w e))) := by
  have h := ordered _ hs
  have hxy : x < y := root_lt h (by simp [Tree.inorder])
  have hyz : y < z := root_lt (sorted_right h) (by simp [Tree.inorder])
  have hzw : z < w := root_lt (sorted_right (sorted_right h)) (by simp [Tree.inorder])
  have hxz : x < z := lt_trans hxy hyz
  have hyw : y < w := lt_trans hyz hzw
  have hxw : x < w := lt_trans hxz hzw
  have hc : simulate (.node a x (.node b y (.node c z (.node d w e)))) (.node a x (.node b y (.node c z (.node d w e)))) [w, z, x] =
      some ((.node a x (.node (.node b y c) z (.node d w e))), 8) := by
    simp [simulate, search, splayUp, compare_gt_iff_gt.mpr hyz, compare_lt_iff_lt.mpr hzw,
      compare_gt_iff_gt.mpr hzw, compare_lt_iff_lt.mpr hxz, compare_gt_iff_gt.mpr hxz,
      compare_gt_iff_gt.mpr hyw, compare_gt_iff_gt.mpr hxw]
  exact ⟨9, by decide, append_run (simulate_run hc) (.step (.rot edge) (.nil _ _))⟩

theorem local_step (hn : 4 ≤ n) {s t : B (n := n)} (e : Near s t) (hs : IsBST s) :
    LocalStep s t := by
  have edge := rotation e
  cases e with
  | root h =>
    cases h with
    | right => exact rootRight _ _ _ _ _ hs edge
    | left => exact rootLeft _ _ _ _ _ hs edge
  | right a x h =>
    cases h with
    | right => exact rightChildRaise _ _ _ _ _ _ _ hs edge
    | left b y c z d =>
      cases a with
      | node => exact rightChildLower0 _ _ _ _ _ _ _ _ _ hs edge
      | empty =>
        cases b with
        | node => exact rightChildLower1 _ _ _ _ _ _ _ _ _ hs edge
        | empty =>
          cases c with
          | node => exact rightChildLower2 _ _ _ _ _ _ _ _ _ hs edge
          | empty =>
            cases d with
            | node => exact rightChildLower3 _ _ _ _ _ _ _ _ _ hs edge
            | empty =>
              have hh := congrArg List.length hs
              simp [Tree.inorder] at hh
              omega

theorem local_path (hn : 4 ≤ n) {s t : B (n := n)} {k} (h : Moves k s t) (hs : IsBST s) :
    ∃ c ≤ 11*k, Run c s s t t := by
  induction h with
  | nil => exact ⟨0, by simp, .nil _ _⟩
  | step e _ ih =>
    obtain ⟨a,ha,u⟩ := local_step hn e hs
    obtain ⟨b,hb,v⟩ := ih ((inorder_rot (rotation e)).symm.trans hs)
    exact ⟨a+b, by omega, append_run u v⟩

theorem reset (hn : 4 ≤ n) (s t o : B (n := n)) (hs : IsBST s) (ht : IsBST t) (ho : IsBST o) :
    ∃ c ≤ 78*n, Run c s o t o := by
  obtain ⟨i,hi,p⟩ := reach o s ho hs
  obtain ⟨j,hj,q⟩ := reach s t hs ht
  obtain ⟨k,hk,r⟩ := reach t o ht ho
  obtain ⟨c,hc,u⟩ := local_path hn q hs
  exact ⟨i+c+k, by omega, append_run (append_run (rot_run p) u) (rot_run r)⟩


variable {n : ℕ}

def Legal (s o t u : B (n := n)) (b : ℕ) : Prop :=
  (t = s ∧ Rotation o u ∧ b = 1) ∨
    ∃ (k : Fin n) (hs ho : SearchHit (Fin n)), search k s [] = some hs ∧
      search k o [] = some ho ∧ t = splayUp hs.key hs.left hs.right hs.ancestors ∧
      u = o ∧ b = 1 + ho.ancestors.length

theorem legal {s o t u : B (n := n)} {c} (e : Move s o c t u) : Legal s o t u c := by
  cases e with
  | rot h => exact .inl ⟨rfl,h,rfl⟩
  | serve k es eo _ => exact .inr ⟨k,_,_,es,eo,rfl,rfl,rfl⟩

theorem preserves {s o t u : B (n := n)} {c} (e : Move s o c t u) (hs : IsBST s) (ho : IsBST o) :
    IsBST t ∧ IsBST u := by
  cases e with
  | rot h => exact ⟨hs,(inorder_rot h).symm.trans ho⟩
  | serve _ _ _ h => exact ⟨h.trans hs,ho⟩

theorem run_states {s o t u : B (n := n)} {c} (p : Run c s o t u) (hs : IsBST s) (ho : IsBST o) :
    ∃ (m : ℕ) (S O : ℕ → B (n := n)) (b : ℕ → ℕ),
      S 0 = s ∧ O 0 = o ∧ S m = t ∧ O m = u ∧
      (∀ i ≤ m, IsBST (S i) ∧ IsBST (O i)) ∧
      (∀ i < m, Legal (S i) (O i) (S (i+1)) (O (i+1)) (b i)) ∧
      (∑ i ∈ Finset.range m, b i) = c := by
  induction p with
  | nil =>
    exact ⟨0,fun _ => _,fun _ => _,fun _ => 0,rfl,rfl,rfl,rfl,fun _ _ => ⟨hs,ho⟩,by simp,by simp⟩
  | @step c d s o t u v w e _ ih =>
    obtain ⟨ht,hu⟩ := preserves e hs ho
    obtain ⟨m,S,O,b,hS,hO,hv,hw,hBST,hstep,hc⟩ := ih ht hu
    refine ⟨m+1,fun i => Nat.casesOn i s S, fun i => Nat.casesOn i o O, fun i => Nat.casesOn i c b,
      rfl,rfl,hv,hw,?_,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨hs,ho⟩
      | succ i => exact hBST i (by omega)
    · intro i hi
      cases i with
      | zero => simpa [hS,hO] using legal e
      | succ i => exact hstep i (by omega)
    · simp [Finset.sum_range_succ', hc, Nat.add_comm]

end OMA.S_wpc_dynamic_optimality.LocalSimulation

theorem OMA.solution : OMA.R_wpc_dynamic_optimality_R2_H1_R1.H2 := by
  refine ⟨78, ?_⟩
  intro n hn s t o hs ht ho
  obtain ⟨c, hc, p⟩ := OMA.S_wpc_dynamic_optimality.LocalSimulation.reset hn s t o hs ht ho
  obtain ⟨m,S,O,b,h0,g0,hm,gm,hBST,hle,hcost⟩ :=
    OMA.S_wpc_dynamic_optimality.LocalSimulation.run_states p hs ho
  exact ⟨m,S,O,b,h0,g0,hm,gm,hBST,hle,hcost.le.trans hc⟩
