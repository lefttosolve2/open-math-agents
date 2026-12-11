import OMAReductions.R_wpc_dynamic_optimality_R3
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Order.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Proof of step wpc-dynamic-optimality.R3.H1 (Sleator-Tarjan Static Optimality Theorem)
-- Credit: @bigdegenenergy

open OMA.S_wpc_dynamic_optimality

namespace SplayStaticOptimality

/-- Reconstruct the full tree from a focused subtree and its ancestor zipper. -/
private def plug {α : Type} :
    OMA.S_wpc_dynamic_optimality.Tree α → List (Frame α) → OMA.S_wpc_dynamic_optimality.Tree α
  | t, [] => t
  | t, .fromLeft p s :: rest => plug (.node t p s) rest
  | t, .fromRight s p :: rest => plug (.node s p t) rest

/-- Total weight of all nodes in a tree. -/
private def treeWeight {α : Type} (w : α → ℝ) : OMA.S_wpc_dynamic_optimality.Tree α → ℝ
  | .empty => 0
  | .node l k r => treeWeight w l + w k + treeWeight w r

/-- Sleator-Tarjan logarithmic potential of a tree (using natural log). -/
private noncomputable def treePot {α : Type} (w : α → ℝ) :
    OMA.S_wpc_dynamic_optimality.Tree α → ℝ
  | .empty => 0
  | .node l k r => treePot w l + treePot w r + Real.log (treeWeight w (.node l k r))

/-- Search depth of a key starting from an ancestor list (0 if not found). -/
private def depthAnc {n : ℕ} (t : OMA.S_wpc_dynamic_optimality.Tree (Fin n))
    (anc : List (Frame (Fin n))) (x : Fin n) : ℕ :=
  ((search x t anc).map fun hit => hit.ancestors.length).getD 0

private lemma plug_inorder {α : Type} :
    ∀ (rest : List (Frame α)) (a b : OMA.S_wpc_dynamic_optimality.Tree α),
      a.inorder = b.inorder → (plug a rest).inorder = (plug b rest).inorder
  | [], _, _, h => h
  | .fromLeft p s :: rest, a, b, h => by
      apply plug_inorder rest
      simp [OMA.S_wpc_dynamic_optimality.Tree.inorder, h]
  | .fromRight s p :: rest, a, b, h => by
      apply plug_inorder rest
      simp [OMA.S_wpc_dynamic_optimality.Tree.inorder, h]

private lemma splayUp_inorder {α : Type} (key : α) :
    ∀ (anc : List (Frame α)) (l r : OMA.S_wpc_dynamic_optimality.Tree α),
      (splayUp key l r anc).inorder = (plug (.node l key r) anc).inorder := by
  intro anc
  induction hlen : anc.length using Nat.strong_induction_on generalizing anc with
  | h k ih =>
    intro l r
    match anc with
    | [] => rfl
    | [.fromLeft p s] =>
      simp [splayUp, plug, OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]
    | [.fromRight s p] =>
      simp [splayUp, plug, OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]
    | .fromLeft p s :: .fromLeft g u :: rest =>
      simp only [splayUp, plug]
      rw [ih rest.length (by subst hlen; simp) rest rfl]
      apply plug_inorder
      simp [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]
    | .fromRight s p :: .fromRight u g :: rest =>
      simp only [splayUp, plug]
      rw [ih rest.length (by subst hlen; simp) rest rfl]
      apply plug_inorder
      simp [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]
    | .fromLeft p s :: .fromRight u g :: rest =>
      simp only [splayUp, plug]
      rw [ih rest.length (by subst hlen; simp) rest rfl]
      apply plug_inorder
      simp [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]
    | .fromRight s p :: .fromLeft g u :: rest =>
      simp only [splayUp, plug]
      rw [ih rest.length (by subst hlen; simp) rest rfl]
      apply plug_inorder
      simp [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]

private lemma search_plug {α : Type} [Ord α] (target : α) :
    ∀ (t : OMA.S_wpc_dynamic_optimality.Tree α) (anc : List (Frame α)) (hit : SearchHit α),
      search target t anc = some hit →
      plug (.node hit.left hit.key hit.right) hit.ancestors = plug t anc
  | .empty, _, _, h => by simp [search] at h
  | .node l k r, anc, hit, h => by
      simp only [search] at h
      cases hcmp : compare target k with
      | lt =>
        rw [hcmp] at h
        exact search_plug target l (.fromLeft k r :: anc) hit h
      | eq =>
        rw [hcmp] at h
        cases h
        rfl
      | gt =>
        rw [hcmp] at h
        exact search_plug target r (.fromRight l k :: anc) hit h

private lemma search_key_eq {n : ℕ} (target : Fin n) :
    ∀ (t : OMA.S_wpc_dynamic_optimality.Tree (Fin n)) (anc : List (Frame (Fin n)))
      (hit : SearchHit (Fin n)),
      search target t anc = some hit → hit.key = target
  | .empty, _, _, h => by simp [search] at h
  | .node l k r, anc, hit, h => by
      simp only [search] at h
      cases hcmp : compare target k with
      | lt =>
        rw [hcmp] at h
        exact search_key_eq target l (.fromLeft k r :: anc) hit h
      | eq =>
        rw [hcmp] at h
        cases h
        exact (compare_eq_iff_eq.mp hcmp).symm
      | gt =>
        rw [hcmp] at h
        exact search_key_eq target r (.fromRight l k :: anc) hit h

private lemma pairwise_lt_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_finRange, Fin.lt_def]
  exact hij

private lemma search_exists_of_sorted {n : ℕ} (target : Fin n) :
    ∀ (t : OMA.S_wpc_dynamic_optimality.Tree (Fin n)),
      t.inorder.Pairwise (· < ·) → target ∈ t.inorder →
      ∀ anc : List (Frame (Fin n)), ∃ hit, search target t anc = some hit
  | .empty, _, hmem, _ => by simp [OMA.S_wpc_dynamic_optimality.Tree.inorder] at hmem
  | .node l k r, hsort, hmem, anc => by
      simp only [OMA.S_wpc_dynamic_optimality.Tree.inorder] at hsort hmem
      rw [List.pairwise_append] at hsort
      rcases hsort with ⟨hl_sort, hkr_sort, hl_lt_kr⟩
      rw [List.pairwise_cons] at hkr_sort
      rcases hkr_sort with ⟨hk_lt_r, hr_sort⟩
      rcases lt_trichotomy target k with hlt | heq | hgt
      · have hcmp : compare target k = .lt := compare_lt_iff_lt.mpr hlt
        have hmem_l : target ∈ l.inorder := by
          rcases List.mem_append.mp hmem with hl | hkr
          · exact hl
          · rcases List.mem_cons.mp hkr with rfl | hr
            · exact absurd hlt (lt_irrefl _)
            · exact absurd (lt_trans hlt (hk_lt_r target hr)) (lt_irrefl _)
        obtain ⟨hit, hhit⟩ := search_exists_of_sorted target l hl_sort hmem_l (.fromLeft k r :: anc)
        exact ⟨hit, by simp only [search, hcmp]; exact hhit⟩
      · have hcmp : compare target k = .eq := compare_eq_iff_eq.mpr heq
        exact ⟨⟨l, k, r, anc⟩, by simp only [search, hcmp]⟩
      · have hcmp : compare target k = .gt := compare_gt_iff_gt.mpr hgt
        have hmem_r : target ∈ r.inorder := by
          rcases List.mem_append.mp hmem with hl | hkr
          · have htk : target < k := hl_lt_kr target hl k List.mem_cons_self
            exact absurd (lt_trans hgt htk) (lt_irrefl _)
          · rcases List.mem_cons.mp hkr with rfl | hr
            · exact absurd hgt (lt_irrefl _)
            · exact hr
        obtain ⟨hit, hhit⟩ := search_exists_of_sorted target r hr_sort hmem_r (.fromRight l k :: anc)
        exact ⟨hit, by simp only [search, hcmp]; exact hhit⟩

private lemma kraft_sum_le {n : ℕ} :
    ∀ (t : OMA.S_wpc_dynamic_optimality.Tree (Fin n)),
      t.inorder.Pairwise (· < ·) →
      ∀ anc : List (Frame (Fin n)),
        (t.inorder.map fun x => (1 / 4 : ℝ) ^ depthAnc t anc x).sum ≤
          2 * (1 / 4 : ℝ) ^ anc.length
  | .empty, _, anc => by
      simp only [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.map_nil, List.sum_nil]
      positivity
  | .node l k r, hsort, anc => by
      simp only [OMA.S_wpc_dynamic_optimality.Tree.inorder] at hsort ⊢
      rw [List.pairwise_append] at hsort
      rcases hsort with ⟨hl_sort, hkr_sort, hl_lt_kr⟩
      rw [List.pairwise_cons] at hkr_sort
      rcases hkr_sort with ⟨hk_lt_r, hr_sort⟩
      have hl_map :
          l.inorder.map (fun x => (1 / 4 : ℝ) ^ depthAnc (.node l k r) anc x) =
          l.inorder.map (fun x => (1 / 4 : ℝ) ^ depthAnc l (.fromLeft k r :: anc) x) := by
        apply List.map_congr_left
        intro x hx
        have hlt : x < k := hl_lt_kr x hx k List.mem_cons_self
        have hcmp : compare x k = .lt := compare_lt_iff_lt.mpr hlt
        simp [depthAnc, search, hcmp]
      have hr_map :
          r.inorder.map (fun x => (1 / 4 : ℝ) ^ depthAnc (.node l k r) anc x) =
          r.inorder.map (fun x => (1 / 4 : ℝ) ^ depthAnc r (.fromRight l k :: anc) x) := by
        apply List.map_congr_left
        intro x hx
        have hgt : k < x := hk_lt_r x hx
        have hcmp : compare x k = .gt := compare_gt_iff_gt.mpr hgt
        simp [depthAnc, search, hcmp]
      have hk_depth : depthAnc (.node l k r) anc k = anc.length := by
        simp [depthAnc, search]
      have ihl := kraft_sum_le l hl_sort (.fromLeft k r :: anc)
      have ihr := kraft_sum_le r hr_sort (.fromRight l k :: anc)
      simp only [List.length_cons] at ihl ihr
      rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        hl_map, hr_map, hk_depth]
      have hpow : (1 / 4 : ℝ) ^ (anc.length + 1) = (1 / 4 : ℝ) ^ anc.length * (1 / 4 : ℝ) :=
        pow_succ _ _
      linarith

private lemma treeWeight_eq_inorder_sum {α : Type} (w : α → ℝ) :
    ∀ t : OMA.S_wpc_dynamic_optimality.Tree α, treeWeight w t = (t.inorder.map w).sum
  | .empty => rfl
  | .node l k r => by
      simp [treeWeight, OMA.S_wpc_dynamic_optimality.Tree.inorder,
        treeWeight_eq_inorder_sum w l, treeWeight_eq_inorder_sum w r, add_assoc]

private lemma treeWeight_nonneg {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x) :
    ∀ t : OMA.S_wpc_dynamic_optimality.Tree α, 0 ≤ treeWeight w t
  | .empty => le_refl 0
  | .node l k r => by
      have hl := treeWeight_nonneg w hw l
      have hr := treeWeight_nonneg w hw r
      have hk := hw k
      simp only [treeWeight]
      linarith

private lemma treeWeight_node_pos {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x)
    (l : OMA.S_wpc_dynamic_optimality.Tree α) (k : α) (r : OMA.S_wpc_dynamic_optimality.Tree α) :
    0 < treeWeight w (.node l k r) := by
  have hl := treeWeight_nonneg w hw l
  have hr := treeWeight_nonneg w hw r
  have hk := hw k
  simp only [treeWeight]
  linarith

private lemma treeWeight_le_plug {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x) :
    ∀ (anc : List (Frame α)) (t : OMA.S_wpc_dynamic_optimality.Tree α),
      treeWeight w t ≤ treeWeight w (plug t anc)
  | [], _ => le_refl _
  | .fromLeft p s :: rest, t => by
      have h1 : treeWeight w t ≤ treeWeight w (.node t p s) := by
        simp only [treeWeight]
        linarith [hw p, treeWeight_nonneg w hw s]
      exact le_trans h1 (treeWeight_le_plug w hw rest (.node t p s))
  | .fromRight s p :: rest, t => by
      have h1 : treeWeight w t ≤ treeWeight w (.node s p t) := by
        simp only [treeWeight]
        linarith [hw p, treeWeight_nonneg w hw s]
      exact le_trans h1 (treeWeight_le_plug w hw rest (.node s p t))

private lemma treeWeight_plug_congr {α : Type} (w : α → ℝ) :
    ∀ (rest : List (Frame α)) (a b : OMA.S_wpc_dynamic_optimality.Tree α),
      treeWeight w b = treeWeight w a →
      treeWeight w (plug b rest) = treeWeight w (plug a rest)
  | [], _, _, h => h
  | .fromLeft p s :: rest, a, b, h => by
      apply treeWeight_plug_congr w rest
      simp [treeWeight, h]
  | .fromRight s p :: rest, a, b, h => by
      apply treeWeight_plug_congr w rest
      simp [treeWeight, h]

private lemma treePot_plug_sub {α : Type} (w : α → ℝ) :
    ∀ (rest : List (Frame α)) (a b : OMA.S_wpc_dynamic_optimality.Tree α),
      treeWeight w b = treeWeight w a →
      treePot w (plug b rest) - treePot w (plug a rest) = treePot w b - treePot w a
  | [], _, _, _ => rfl
  | .fromLeft p s :: rest, a, b, h => by
      have hnode : treeWeight w (.node b p s) = treeWeight w (.node a p s) := by
        simp [treeWeight, h]
      rw [plug, plug, treePot_plug_sub w rest (.node a p s) (.node b p s) hnode]
      simp only [treePot, hnode]
      ring
  | .fromRight s p :: rest, a, b, h => by
      have hnode : treeWeight w (.node s p b) = treeWeight w (.node s p a) := by
        simp [treeWeight, h]
      rw [plug, plug, treePot_plug_sub w rest (.node s p a) (.node s p b) hnode]
      simp only [treePot, hnode]
      ring

private lemma log_add_log_le_two_log {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a + b ≤ c) :
    Real.log a + Real.log b ≤ 2 * Real.log c - 2 * Real.log 2 := by
  have hc : 0 < c := by linarith
  have hsq : 4 * (a * b) ≤ c ^ 2 := by
    have h1 : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have h2 : (a + b) ^ 2 ≤ c ^ 2 := by nlinarith
    linarith
  have hlog : Real.log (4 * (a * b)) ≤ Real.log (c ^ 2) :=
    Real.log_le_log (by positivity) hsq
  have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  rw [h4, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (ne_of_gt ha) (ne_of_gt hb),
    Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma zigzig_left_pot {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x)
    (l r s u : OMA.S_wpc_dynamic_optimality.Tree α) (key p g : α) :
    let A : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node (.node l key r) p s) g u
    let B : OMA.S_wpc_dynamic_optimality.Tree α := .node l key (.node r p (.node s g u))
    treePot w B - treePot w A ≤
      3 * (Real.log (treeWeight w B) - Real.log (treeWeight w (.node l key r))) -
        2 * Real.log 2 := by
  intro A B
  set X : OMA.S_wpc_dynamic_optimality.Tree α := .node l key r
  set P : OMA.S_wpc_dynamic_optimality.Tree α := .node X p s
  set G' : OMA.S_wpc_dynamic_optimality.Tree α := .node s g u
  set P' : OMA.S_wpc_dynamic_optimality.Tree α := .node r p G'
  have hBA : treeWeight w B = treeWeight w A := by
    simp only [A, B, treeWeight]; ring
  have hXpos : 0 < treeWeight w X := treeWeight_node_pos w hw l key r
  have hG'pos : 0 < treeWeight w G' := treeWeight_node_pos w hw s g u
  have hP'pos : 0 < treeWeight w P' := treeWeight_node_pos w hw r p G'
  have hXP : treeWeight w X ≤ treeWeight w P := by
    simp only [P, treeWeight]; linarith [hw p, treeWeight_nonneg w hw s]
  have hP'B : treeWeight w P' ≤ treeWeight w B := by
    simp only [B, P', G', treeWeight]; linarith [hw key, treeWeight_nonneg w hw l]
  have hXG'B : treeWeight w X + treeWeight w G' ≤ treeWeight w B := by
    simp only [X, G', B, treeWeight]; linarith [hw p]
  have hlog_amgm := log_add_log_le_two_log hXpos hG'pos hXG'B
  have hlog_XP : Real.log (treeWeight w X) ≤ Real.log (treeWeight w P) :=
    Real.log_le_log hXpos hXP
  have hlog_P'B : Real.log (treeWeight w P') ≤ Real.log (treeWeight w B) :=
    Real.log_le_log hP'pos hP'B
  have hdiff :
      treePot w B - treePot w A =
        Real.log (treeWeight w G') + Real.log (treeWeight w P') -
          Real.log (treeWeight w X) - Real.log (treeWeight w P) := by
    change treePot w (.node l key P') - treePot w (.node P g u) = _
    simp only [treePot, P, P', G', X]
    have hBA' : treeWeight w (.node l key (.node r p (.node s g u))) =
        treeWeight w (.node (.node (.node l key r) p s) g u) := hBA
    rw [hBA']
    ring
  linarith

private lemma zigzig_right_pot {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x)
    (l r s u : OMA.S_wpc_dynamic_optimality.Tree α) (key p g : α) :
    let A : OMA.S_wpc_dynamic_optimality.Tree α := .node u g (.node s p (.node l key r))
    let B : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node (.node u g s) p l) key r
    treePot w B - treePot w A ≤
      3 * (Real.log (treeWeight w B) - Real.log (treeWeight w (.node l key r))) -
        2 * Real.log 2 := by
  intro A B
  set X : OMA.S_wpc_dynamic_optimality.Tree α := .node l key r
  set P : OMA.S_wpc_dynamic_optimality.Tree α := .node s p X
  set G' : OMA.S_wpc_dynamic_optimality.Tree α := .node u g s
  set P' : OMA.S_wpc_dynamic_optimality.Tree α := .node G' p l
  have hBA : treeWeight w B = treeWeight w A := by
    simp only [A, B, treeWeight]; ring
  have hXpos : 0 < treeWeight w X := treeWeight_node_pos w hw l key r
  have hG'pos : 0 < treeWeight w G' := treeWeight_node_pos w hw u g s
  have hP'pos : 0 < treeWeight w P' := treeWeight_node_pos w hw G' p l
  have hXP : treeWeight w X ≤ treeWeight w P := by
    simp only [P, treeWeight]; linarith [hw p, treeWeight_nonneg w hw s]
  have hP'B : treeWeight w P' ≤ treeWeight w B := by
    simp only [B, P', G', treeWeight]; linarith [hw key, treeWeight_nonneg w hw r]
  have hXG'B : treeWeight w X + treeWeight w G' ≤ treeWeight w B := by
    simp only [X, G', B, treeWeight]; linarith [hw p]
  have hlog_amgm := log_add_log_le_two_log hXpos hG'pos hXG'B
  have hlog_XP : Real.log (treeWeight w X) ≤ Real.log (treeWeight w P) :=
    Real.log_le_log hXpos hXP
  have hlog_P'B : Real.log (treeWeight w P') ≤ Real.log (treeWeight w B) :=
    Real.log_le_log hP'pos hP'B
  have hdiff :
      treePot w B - treePot w A =
        Real.log (treeWeight w G') + Real.log (treeWeight w P') -
          Real.log (treeWeight w X) - Real.log (treeWeight w P) := by
    change treePot w (.node P' key r) - treePot w (.node u g P) = _
    simp only [treePot, P, P', G', X]
    have hBA' : treeWeight w (.node (.node (.node u g s) p l) key r) =
        treeWeight w (.node u g (.node s p (.node l key r))) := hBA
    rw [hBA']
    ring
  linarith

private lemma zigzag_lr_pot {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x)
    (l r s u : OMA.S_wpc_dynamic_optimality.Tree α) (key p g : α) :
    let A : OMA.S_wpc_dynamic_optimality.Tree α := .node u g (.node (.node l key r) p s)
    let B : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node u g l) key (.node r p s)
    treePot w B - treePot w A ≤
      3 * (Real.log (treeWeight w B) - Real.log (treeWeight w (.node l key r))) -
        2 * Real.log 2 := by
  intro A B
  set X : OMA.S_wpc_dynamic_optimality.Tree α := .node l key r
  set P : OMA.S_wpc_dynamic_optimality.Tree α := .node X p s
  set G' : OMA.S_wpc_dynamic_optimality.Tree α := .node u g l
  set P' : OMA.S_wpc_dynamic_optimality.Tree α := .node r p s
  have hBA : treeWeight w B = treeWeight w A := by
    simp only [A, B, treeWeight]; ring
  have hXpos : 0 < treeWeight w X := treeWeight_node_pos w hw l key r
  have hG'pos : 0 < treeWeight w G' := treeWeight_node_pos w hw u g l
  have hP'pos : 0 < treeWeight w P' := treeWeight_node_pos w hw r p s
  have hXP : treeWeight w X ≤ treeWeight w P := by
    simp only [P, treeWeight]; linarith [hw p, treeWeight_nonneg w hw s]
  have hXB : treeWeight w X ≤ treeWeight w B := by
    simp only [X, B, treeWeight]
    linarith [hw p, hw g, treeWeight_nonneg w hw u, treeWeight_nonneg w hw s]
  have hG'P'B : treeWeight w G' + treeWeight w P' ≤ treeWeight w B := by
    simp only [G', P', B, treeWeight]; linarith [hw key]
  have hlog_amgm := log_add_log_le_two_log hG'pos hP'pos hG'P'B
  have hlog_XP : Real.log (treeWeight w X) ≤ Real.log (treeWeight w P) :=
    Real.log_le_log hXpos hXP
  have hlog_XB : Real.log (treeWeight w X) ≤ Real.log (treeWeight w B) :=
    Real.log_le_log hXpos hXB
  have hdiff :
      treePot w B - treePot w A =
        Real.log (treeWeight w G') + Real.log (treeWeight w P') -
          Real.log (treeWeight w X) - Real.log (treeWeight w P) := by
    change treePot w (.node G' key P') - treePot w (.node u g P) = _
    simp only [treePot, P, P', G', X]
    have hBA' : treeWeight w (.node (.node u g l) key (.node r p s)) =
        treeWeight w (.node u g (.node (.node l key r) p s)) := hBA
    rw [hBA']
    ring
  linarith

private lemma zigzag_rl_pot {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x)
    (l r s u : OMA.S_wpc_dynamic_optimality.Tree α) (key p g : α) :
    let A : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node s p (.node l key r)) g u
    let B : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node s p l) key (.node r g u)
    treePot w B - treePot w A ≤
      3 * (Real.log (treeWeight w B) - Real.log (treeWeight w (.node l key r))) -
        2 * Real.log 2 := by
  intro A B
  set X : OMA.S_wpc_dynamic_optimality.Tree α := .node l key r
  set P : OMA.S_wpc_dynamic_optimality.Tree α := .node s p X
  set P' : OMA.S_wpc_dynamic_optimality.Tree α := .node s p l
  set G' : OMA.S_wpc_dynamic_optimality.Tree α := .node r g u
  have hBA : treeWeight w B = treeWeight w A := by
    simp only [A, B, treeWeight]; ring
  have hXpos : 0 < treeWeight w X := treeWeight_node_pos w hw l key r
  have hP'pos : 0 < treeWeight w P' := treeWeight_node_pos w hw s p l
  have hG'pos : 0 < treeWeight w G' := treeWeight_node_pos w hw r g u
  have hXP : treeWeight w X ≤ treeWeight w P := by
    simp only [P, treeWeight]; linarith [hw p, treeWeight_nonneg w hw s]
  have hXB : treeWeight w X ≤ treeWeight w B := by
    simp only [X, B, treeWeight]
    linarith [hw p, hw g, treeWeight_nonneg w hw u, treeWeight_nonneg w hw s]
  have hP'G'B : treeWeight w P' + treeWeight w G' ≤ treeWeight w B := by
    simp only [P', G', B, treeWeight]; linarith [hw key]
  have hlog_amgm := log_add_log_le_two_log hP'pos hG'pos hP'G'B
  have hlog_XP : Real.log (treeWeight w X) ≤ Real.log (treeWeight w P) :=
    Real.log_le_log hXpos hXP
  have hlog_XB : Real.log (treeWeight w X) ≤ Real.log (treeWeight w B) :=
    Real.log_le_log hXpos hXB
  have hdiff :
      treePot w B - treePot w A =
        Real.log (treeWeight w P') + Real.log (treeWeight w G') -
          Real.log (treeWeight w X) - Real.log (treeWeight w P) := by
    change treePot w (.node P' key G') - treePot w (.node P g u) = _
    simp only [treePot, P, P', G', X]
    have hBA' : treeWeight w (.node (.node s p l) key (.node r g u)) =
        treeWeight w (.node (.node s p (.node l key r)) g u) := hBA
    rw [hBA']
    ring
  linarith

/-- Sleator-Tarjan Access Lemma for `splayUp` (multiplied by `Real.log 2`). -/
private lemma splayUp_access_lemma {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x) (key : α) :
    ∀ (anc : List (Frame α)) (l r : OMA.S_wpc_dynamic_optimality.Tree α),
      (2 * anc.length : ℝ) * Real.log 2 +
        2 * (treePot w (splayUp key l r anc) - treePot w (plug (.node l key r) anc)) ≤
      6 * (Real.log (treeWeight w (plug (.node l key r) anc)) -
            Real.log (treeWeight w (.node l key r))) +
        2 * Real.log 2 := by
  intro anc
  induction hlen : anc.length using Nat.strong_induction_on generalizing anc with
  | h k ih =>
    intro l r
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    match anc with
    | [] =>
      subst hlen
      simp only [List.length_nil, Nat.cast_zero, mul_zero, zero_mul, splayUp, plug, sub_self,
        zero_add]
      linarith
    | [.fromLeft p s] =>
      subst hlen
      simp only [List.length_singleton, Nat.cast_one, mul_one, splayUp, plug]
      set X : OMA.S_wpc_dynamic_optimality.Tree α := .node l key r
      set P : OMA.S_wpc_dynamic_optimality.Tree α := .node X p s
      set P' : OMA.S_wpc_dynamic_optimality.Tree α := .node r p s
      set X' : OMA.S_wpc_dynamic_optimality.Tree α := .node l key P'
      have hX'P : treeWeight w X' = treeWeight w P := by
        simp only [X', P', P, X, treeWeight]; ring
      have hXpos : 0 < treeWeight w X := treeWeight_node_pos w hw l key r
      have hP'pos : 0 < treeWeight w P' := treeWeight_node_pos w hw r p s
      have hXP : treeWeight w X ≤ treeWeight w P := by
        simp only [P, treeWeight]; linarith [hw p, treeWeight_nonneg w hw s]
      have hP'P : treeWeight w P' ≤ treeWeight w P := by
        rw [← hX'P]; simp only [X', treeWeight]; linarith [hw key, treeWeight_nonneg w hw l]
      have hlog_XP : Real.log (treeWeight w X) ≤ Real.log (treeWeight w P) :=
        Real.log_le_log hXpos hXP
      have hlog_P'P : Real.log (treeWeight w P') ≤ Real.log (treeWeight w P) :=
        Real.log_le_log hP'pos hP'P
      have hdiff : treePot w X' - treePot w P = Real.log (treeWeight w P') - Real.log (treeWeight w X) := by
        simp only [X', P, P', X, treePot]
        have hX'P' : treeWeight w (.node l key (.node r p s)) =
            treeWeight w (.node (.node l key r) p s) := hX'P
        rw [hX'P']
        ring
      linarith
    | [.fromRight s p] =>
      subst hlen
      simp only [List.length_singleton, Nat.cast_one, mul_one, splayUp, plug]
      set X : OMA.S_wpc_dynamic_optimality.Tree α := .node l key r
      set P : OMA.S_wpc_dynamic_optimality.Tree α := .node s p X
      set P' : OMA.S_wpc_dynamic_optimality.Tree α := .node s p l
      set X' : OMA.S_wpc_dynamic_optimality.Tree α := .node P' key r
      have hX'P : treeWeight w X' = treeWeight w P := by
        simp only [X', P', P, X, treeWeight]; ring
      have hXpos : 0 < treeWeight w X := treeWeight_node_pos w hw l key r
      have hP'pos : 0 < treeWeight w P' := treeWeight_node_pos w hw s p l
      have hXP : treeWeight w X ≤ treeWeight w P := by
        simp only [P, treeWeight]; linarith [hw p, treeWeight_nonneg w hw s]
      have hP'P : treeWeight w P' ≤ treeWeight w P := by
        rw [← hX'P]; simp only [X', treeWeight]; linarith [hw key, treeWeight_nonneg w hw r]
      have hlog_XP : Real.log (treeWeight w X) ≤ Real.log (treeWeight w P) :=
        Real.log_le_log hXpos hXP
      have hlog_P'P : Real.log (treeWeight w P') ≤ Real.log (treeWeight w P) :=
        Real.log_le_log hP'pos hP'P
      have hdiff : treePot w X' - treePot w P = Real.log (treeWeight w P') - Real.log (treeWeight w X) := by
        simp only [X', P, P', X, treePot]
        have hX'P' : treeWeight w (.node (.node s p l) key r) =
            treeWeight w (.node s p (.node l key r)) := hX'P
        rw [hX'P']
        ring
      linarith
    | .fromLeft p s :: .fromLeft g u :: rest =>
      subst hlen
      set A : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node (.node l key r) p s) g u
      set B : OMA.S_wpc_dynamic_optimality.Tree α := .node l key (.node r p (.node s g u))
      have hBA : treeWeight w B = treeWeight w A := by simp only [A, B, treeWeight]; ring
      have hstep := zigzig_left_pot w hw l r s u key p g
      have hplug_sub := treePot_plug_sub w rest A B hBA
      have hplug_w := treeWeight_plug_congr w rest A B hBA
      have hih := ih rest.length (by simp) rest rfl l (.node r p (.node s g u))
      simp only [splayUp, plug, List.length_cons, Nat.cast_add, Nat.cast_one]
      change (2 * (rest.length + 1 + 1 : ℝ)) * Real.log 2 +
        2 * (treePot w (splayUp key l (.node r p (.node s g u)) rest) - treePot w (plug A rest)) ≤
        6 * (Real.log (treeWeight w (plug A rest)) - Real.log (treeWeight w (.node l key r))) +
        2 * Real.log 2
      change (2 * (rest.length : ℝ)) * Real.log 2 +
        2 * (treePot w (splayUp key l (.node r p (.node s g u)) rest) - treePot w (plug B rest)) ≤
        6 * (Real.log (treeWeight w (plug B rest)) - Real.log (treeWeight w B)) +
        2 * Real.log 2 at hih
      rw [hplug_w] at hih
      linarith
    | .fromRight s p :: .fromRight u g :: rest =>
      subst hlen
      set A : OMA.S_wpc_dynamic_optimality.Tree α := .node u g (.node s p (.node l key r))
      set B : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node (.node u g s) p l) key r
      have hBA : treeWeight w B = treeWeight w A := by simp only [A, B, treeWeight]; ring
      have hstep := zigzig_right_pot w hw l r s u key p g
      have hplug_sub := treePot_plug_sub w rest A B hBA
      have hplug_w := treeWeight_plug_congr w rest A B hBA
      have hih := ih rest.length (by simp) rest rfl (.node (.node u g s) p l) r
      simp only [splayUp, plug, List.length_cons, Nat.cast_add, Nat.cast_one]
      change (2 * (rest.length + 1 + 1 : ℝ)) * Real.log 2 +
        2 * (treePot w (splayUp key (.node (.node u g s) p l) r rest) - treePot w (plug A rest)) ≤
        6 * (Real.log (treeWeight w (plug A rest)) - Real.log (treeWeight w (.node l key r))) +
        2 * Real.log 2
      change (2 * (rest.length : ℝ)) * Real.log 2 +
        2 * (treePot w (splayUp key (.node (.node u g s) p l) r rest) - treePot w (plug B rest)) ≤
        6 * (Real.log (treeWeight w (plug B rest)) - Real.log (treeWeight w B)) +
        2 * Real.log 2 at hih
      rw [hplug_w] at hih
      linarith
    | .fromLeft p s :: .fromRight u g :: rest =>
      subst hlen
      set A : OMA.S_wpc_dynamic_optimality.Tree α := .node u g (.node (.node l key r) p s)
      set B : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node u g l) key (.node r p s)
      have hBA : treeWeight w B = treeWeight w A := by simp only [A, B, treeWeight]; ring
      have hstep := zigzag_lr_pot w hw l r s u key p g
      have hplug_sub := treePot_plug_sub w rest A B hBA
      have hplug_w := treeWeight_plug_congr w rest A B hBA
      have hih := ih rest.length (by simp) rest rfl (.node u g l) (.node r p s)
      simp only [splayUp, plug, List.length_cons, Nat.cast_add, Nat.cast_one]
      change (2 * (rest.length + 1 + 1 : ℝ)) * Real.log 2 +
        2 * (treePot w (splayUp key (.node u g l) (.node r p s) rest) - treePot w (plug A rest)) ≤
        6 * (Real.log (treeWeight w (plug A rest)) - Real.log (treeWeight w (.node l key r))) +
        2 * Real.log 2
      change (2 * (rest.length : ℝ)) * Real.log 2 +
        2 * (treePot w (splayUp key (.node u g l) (.node r p s) rest) - treePot w (plug B rest)) ≤
        6 * (Real.log (treeWeight w (plug B rest)) - Real.log (treeWeight w B)) +
        2 * Real.log 2 at hih
      rw [hplug_w] at hih
      linarith
    | .fromRight s p :: .fromLeft g u :: rest =>
      subst hlen
      set A : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node s p (.node l key r)) g u
      set B : OMA.S_wpc_dynamic_optimality.Tree α := .node (.node s p l) key (.node r g u)
      have hBA : treeWeight w B = treeWeight w A := by simp only [A, B, treeWeight]; ring
      have hstep := zigzag_rl_pot w hw l r s u key p g
      have hplug_sub := treePot_plug_sub w rest A B hBA
      have hplug_w := treeWeight_plug_congr w rest A B hBA
      have hih := ih rest.length (by simp) rest rfl (.node s p l) (.node r g u)
      simp only [splayUp, plug, List.length_cons, Nat.cast_add, Nat.cast_one]
      change (2 * (rest.length + 1 + 1 : ℝ)) * Real.log 2 +
        2 * (treePot w (splayUp key (.node s p l) (.node r g u) rest) - treePot w (plug A rest)) ≤
        6 * (Real.log (treeWeight w (plug A rest)) - Real.log (treeWeight w (.node l key r))) +
        2 * Real.log 2
      change (2 * (rest.length : ℝ)) * Real.log 2 +
        2 * (treePot w (splayUp key (.node s p l) (.node r g u) rest) - treePot w (plug B rest)) ≤
        6 * (Real.log (treeWeight w (plug B rest)) - Real.log (treeWeight w B)) +
        2 * Real.log 2 at hih
      rw [hplug_w] at hih
      linarith

private lemma treePot_le_mul_log {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x) (W : ℝ) :
    ∀ t : OMA.S_wpc_dynamic_optimality.Tree α, treeWeight w t ≤ W →
      treePot w t ≤ (t.inorder.length : ℝ) * Real.log W
  | .empty, _ => by simp [treePot, OMA.S_wpc_dynamic_optimality.Tree.inorder]
  | .node l k r, hle => by
      have hl_le : treeWeight w l ≤ W := by
        simp only [treeWeight] at hle
        linarith [hw k, treeWeight_nonneg w hw r]
      have hr_le : treeWeight w r ≤ W := by
        simp only [treeWeight] at hle
        linarith [hw k, treeWeight_nonneg w hw l]
      have ihl := treePot_le_mul_log w hw W l hl_le
      have ihr := treePot_le_mul_log w hw W r hr_le
      have hlog : Real.log (treeWeight w (.node l k r)) ≤ Real.log W :=
        Real.log_le_log (treeWeight_node_pos w hw l k r) hle
      simp only [treePot, OMA.S_wpc_dynamic_optimality.Tree.inorder, List.length_append,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

private lemma sum_log_le_treePot {α : Type} (w : α → ℝ) (hw : ∀ x, 0 < w x) :
    ∀ t : OMA.S_wpc_dynamic_optimality.Tree α,
      (t.inorder.map fun x => Real.log (w x)).sum ≤ treePot w t
  | .empty => by simp [treePot, OMA.S_wpc_dynamic_optimality.Tree.inorder]
  | .node l k r => by
      have ihl := sum_log_le_treePot w hw l
      have ihr := sum_log_le_treePot w hw r
      have hk_le : w k ≤ treeWeight w (.node l k r) := by
        simp only [treeWeight]
        linarith [treeWeight_nonneg w hw l, treeWeight_nonneg w hw r]
      have hlog : Real.log (w k) ≤ Real.log (treeWeight w (.node l k r)) :=
        Real.log_le_log (hw k) hk_le
      simp only [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, treePot]
      linarith

private lemma splayCost_amortized_bound {n : ℕ} (w : Fin n → ℝ) (hw : ∀ x, 0 < w x)
    (hW : ((List.finRange n).map w).sum ≤ 2) :
    ∀ (requests : List (Fin n)) (t : OMA.S_wpc_dynamic_optimality.Tree (Fin n)) (cost : ℕ),
      IsBST t → splayCost requests t = some cost →
      ∃ finalTree : OMA.S_wpc_dynamic_optimality.Tree (Fin n), IsBST finalTree ∧
        (cost : ℝ) * Real.log 2 + 2 * (treePot w finalTree - treePot w t) ≤
          (requests.map fun x => 3 * Real.log 2 + 6 * (Real.log 2 - Real.log (w x))).sum
  | [], t, cost, hbst, hcost => by
      simp only [splayCost, Option.some.injEq] at hcost
      subst hcost
      exact ⟨t, hbst, by simp⟩
  | target :: rest, t, cost, hbst, hcost => by
      cases hsearch : search target t [] with
      | none => simp [splayCost, hsearch] at hcost
      | some hit =>
        set next := splayUp hit.key hit.left hit.right hit.ancestors
        cases hrem : splayCost rest next with
        | none => simp [splayCost, hsearch, hrem, next] at hcost
        | some rem =>
          simp [splayCost, hsearch, hrem, next] at hcost
          have hplug : plug (.node hit.left hit.key hit.right) hit.ancestors = t :=
            search_plug target t [] hit hsearch
          have hkey : hit.key = target := search_key_eq target t [] hit hsearch
          have hnext_bst : IsBST next := by
            unfold IsBST
            rw [splayUp_inorder, hplug]
            exact hbst
          obtain ⟨finalTree, hfinal_bst, hih⟩ :=
            splayCost_amortized_bound w hw hW rest next rem hnext_bst hrem
          have hacc := splayUp_access_lemma w hw hit.key hit.ancestors hit.left hit.right
          rw [hplug] at hacc
          have ht_weight : treeWeight w t ≤ 2 := by
            rw [treeWeight_eq_inorder_sum, hbst]
            exact hW
          have hXpos : 0 < treeWeight w (.node hit.left hit.key hit.right) :=
            treeWeight_node_pos w hw hit.left hit.key hit.right
          have ht_pos : 0 < treeWeight w t := by
            rw [← hplug]
            exact lt_of_lt_of_le hXpos (treeWeight_le_plug w hw hit.ancestors _)
          have hlog_t : Real.log (treeWeight w t) ≤ Real.log 2 :=
            Real.log_le_log ht_pos ht_weight
          have hkey_le : w target ≤ treeWeight w (.node hit.left hit.key hit.right) := by
            rw [← hkey]
            simp only [treeWeight]
            linarith [treeWeight_nonneg w hw hit.left, treeWeight_nonneg w hw hit.right]
          have hlog_key : Real.log (w target) ≤ Real.log (treeWeight w (.node hit.left hit.key hit.right)) :=
            Real.log_le_log (hw target) hkey_le
          refine ⟨finalTree, hfinal_bst, ?_⟩
          rw [← hcost]
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
            Nat.cast_ofNat]
          linarith

private lemma sum_map_le_of_nodup_subset {α : Type} [DecidableEq α] (f : α → ℕ) :
    ∀ (l req : List α), l.Nodup → (∀ x ∈ l, x ∈ req) →
      (l.map f).sum ≤ (req.map f).sum
  | [], req, _, _ => by simp
  | a :: l', req, hnd, hsub => by
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨ha_not_mem, hl'_nd⟩
      have ha_req : a ∈ req := hsub a List.mem_cons_self
      have hsub' : ∀ x ∈ l', x ∈ req.erase a := by
        intro x hx
        have hne : x ≠ a := fun heq => ha_not_mem (heq ▸ hx)
        exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem a hx))
      have hih := sum_map_le_of_nodup_subset f l' (req.erase a) hl'_nd hsub'
      have herase_sum : (req.map f).sum = f a + ((req.erase a).map f).sum := by
        have hperm : req.Perm (a :: req.erase a) := List.perm_cons_erase ha_req
        simpa [List.map_cons, List.sum_cons] using (hperm.map f).sum_eq
      simp only [List.map_cons, List.sum_cons]
      omega

private lemma log_quarter_pow (d : ℕ) :
    Real.log ((1 / 4 : ℝ) ^ d) = -(2 * (d : ℝ)) * Real.log 2 := by
  rw [Real.log_pow]
  have h14 : (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ := by norm_num
  rw [h14, Real.log_inv, Real.log_pow]
  push_cast
  ring

private lemma list_sum_map_le {α : Type} (f g : α → ℝ) (l : List α)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    linarith

private lemma list_sum_map_mul_right {α : Type} (f : α → ℝ) (c : ℝ) (l : List α) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_sum_map_sub {α : Type} (f g : α → ℝ) (l : List α) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_sum_map_cast {α : Type} (f : α → ℕ) (l : List α) :
    (l.map fun x => (f x : ℝ)).sum = ((l.map f).sum : ℝ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add]

end SplayStaticOptimality

open SplayStaticOptimality in
theorem OMA.solution : OMA.R_wpc_dynamic_optimality_R3.H1 := by
  refine ⟨16, 0, by norm_num, ?_⟩
  intro n initial staticTree requests cost hinit hstat hsurj hcost
  let d : Fin n → ℕ := depthAnc staticTree []
  let w : Fin n → ℝ := fun x => (1 / 4 : ℝ) ^ d x
  have hw : ∀ x : Fin n, 0 < w x := fun x => by dsimp [w]; positivity
  have hstat_sort : staticTree.inorder.Pairwise (· < ·) := by
    rw [hstat]
    exact pairwise_lt_finRange n
  have hW : ((List.finRange n).map w).sum ≤ 2 := by
    have hk := kraft_sum_le staticTree hstat_sort []
    rw [hstat] at hk
    simpa [w, d] using hk
  obtain ⟨finalTree, hfinal_bst, hamort⟩ :=
    splayCost_amortized_bound w hw hW requests initial cost hinit hcost
  have hpot_init : treePot w initial ≤ (n : ℝ) * Real.log 2 := by
    have hle := treePot_le_mul_log w hw 2 initial (by rw [treeWeight_eq_inorder_sum, hinit]; exact hW)
    rw [hinit, List.length_finRange] at hle
    exact hle
  have hpot_final : ((List.finRange n).map fun x => Real.log (w x)).sum ≤ treePot w finalTree := by
    have hle := sum_log_le_treePot w hw finalTree
    rw [hfinal_bst] at hle
    exact hle
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpot_diff :
      2 * (treePot w initial - treePot w finalTree) ≤
        4 * (((List.finRange n).map fun x => 1 + d x).sum : ℝ) * Real.log 2 := by
    have hconst : ((List.finRange n).map fun _ => Real.log 2).sum = (n : ℝ) * Real.log 2 := by
      simp [List.sum_replicate, nsmul_eq_mul]
    have h1 : treePot w initial - treePot w finalTree ≤
        ((List.finRange n).map fun x => Real.log 2 - Real.log (w x)).sum := by
      rw [list_sum_map_sub, hconst]
      linarith
    have h2 :
        ((List.finRange n).map fun x => Real.log 2 - Real.log (w x)).sum ≤
          ((List.finRange n).map fun x => (2 * ((1 + d x : ℕ) : ℝ)) * Real.log 2).sum := by
      apply list_sum_map_le
      intro x _
      dsimp [w]
      rw [log_quarter_pow]
      push_cast
      nlinarith
    have h3 :
        ((List.finRange n).map fun x => (2 * ((1 + d x : ℕ) : ℝ)) * Real.log 2).sum =
          2 * (((List.finRange n).map fun x => 1 + d x).sum : ℝ) * Real.log 2 := by
      rw [list_sum_map_mul_right]
      have hpull :
          ((List.finRange n).map fun x => 2 * ((1 + d x : ℕ) : ℝ)).sum =
            2 * ((List.finRange n).map fun x => ((1 + d x : ℕ) : ℝ)).sum := by
        have := list_sum_map_mul_right (fun x => ((1 + d x : ℕ) : ℝ)) 2 (List.finRange n)
        simpa [mul_comm] using this
      rw [hpull, list_sum_map_cast]
    linarith
  have hreq_sum :
      (requests.map fun x => 3 * Real.log 2 + 6 * (Real.log 2 - Real.log (w x))).sum ≤
        12 * ((requests.map fun x => 1 + d x).sum : ℝ) * Real.log 2 := by
    have h1 :
        (requests.map fun x => 3 * Real.log 2 + 6 * (Real.log 2 - Real.log (w x))).sum ≤
          (requests.map fun x => (12 * ((1 + d x : ℕ) : ℝ)) * Real.log 2).sum := by
      apply list_sum_map_le
      intro x _
      dsimp [w]
      rw [log_quarter_pow]
      push_cast
      nlinarith
    have h2 :
        (requests.map fun x => (12 * ((1 + d x : ℕ) : ℝ)) * Real.log 2).sum =
          12 * ((requests.map fun x => 1 + d x).sum : ℝ) * Real.log 2 := by
      rw [list_sum_map_mul_right]
      have hpull :
          (requests.map fun x => 12 * ((1 + d x : ℕ) : ℝ)).sum =
            12 * (requests.map fun x => ((1 + d x : ℕ) : ℝ)).sum := by
        have := list_sum_map_mul_right (fun x => ((1 + d x : ℕ) : ℝ)) 12 requests
        simpa [mul_comm] using this
      rw [hpull, list_sum_map_cast]
    linarith
  have hfin_le_req :
      ((List.finRange n).map fun x => 1 + d x).sum ≤ (requests.map fun x => 1 + d x).sum :=
    sum_map_le_of_nodup_subset (fun x => 1 + d x) (List.finRange n) requests
      (List.nodup_finRange n) (fun x _ => hsurj x)
  have hfin_le_req_real :
      (((List.finRange n).map fun x => 1 + d x).sum : ℝ) ≤
        ((requests.map fun x => 1 + d x).sum : ℝ) := by
    exact_mod_cast hfin_le_req
  have hstatic_eq :
      (requests.map fun x =>
        ((search x staticTree []).map fun hit => 1 + hit.ancestors.length).getD 0).sum =
      (requests.map fun x => 1 + d x).sum := by
    congr 1
    apply List.map_congr_left
    intro x _
    have hmem : x ∈ staticTree.inorder := by rw [hstat]; exact List.mem_finRange x
    obtain ⟨hit, hhit⟩ := search_exists_of_sorted x staticTree hstat_sort hmem []
    simp [d, depthAnc, hhit]
  have hreal :
      (cost : ℝ) * Real.log 2 ≤
        16 * ((requests.map fun x => 1 + d x).sum : ℝ) * Real.log 2 := by
    nlinarith
  have hreal' : (cost : ℝ) ≤ (16 * (requests.map fun x => 1 + d x).sum : ℝ) := by
    have : (cost : ℝ) ≤ 16 * ((requests.map fun x => 1 + d x).sum : ℝ) :=
      le_of_mul_le_mul_right hreal hlog2
    simpa [Nat.cast_mul] using this
  have hnat : cost ≤ 16 * (requests.map fun x => 1 + d x).sum := by
    exact_mod_cast hreal'
  rw [hstatic_eq]
  omega
