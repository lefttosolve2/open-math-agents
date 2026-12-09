import OMAStatements.S_mo_373354
import Mathlib

-- Problem: mo-373354
-- Upstream: https://mathoverflow.net/questions/373354
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux373354
open OMA.S_mo_373354

def unp : PaintedTree → BinTree
  | .unpainted t => t
  | .painted l r => .node (unp l) (unp r)

def psi : PaintedTree → BinTree
  | .unpainted t => .node t .leaf
  | .painted l r => .node (unp l) (psi r)

def paint (thr : Nat) : LTree → PaintedTree
  | .leaf => .unpainted .leaf
  | .node k l r =>
    if thr < k then .painted (paint thr l) (paint thr r)
    else .unpainted (BinTree.node l.forget r.forget)

def theta : LTree → PaintedTree
  | .leaf => .unpainted .leaf
  | .node _ l .leaf => .unpainted l.forget
  | .node _ l (.node j a b) => .painted (paint j l) (theta (.node j a b))

theorem unp_leaves (p : PaintedTree) : (unp p).leaves = p.leaves := by
  induction p with
  | unpainted t => rfl
  | painted l r ihl ihr => simp [unp, BinTree.leaves, PaintedTree.leaves, ihl, ihr]

theorem psi_leaves (p : PaintedTree) : (psi p).leaves = p.leaves + 1 := by
  induction p with
  | unpainted t => rfl
  | painted l r ihl ihr =>
    simp [psi, BinTree.leaves, PaintedTree.leaves, ihr, unp_leaves]; omega

theorem forget_leaves (t : LTree) : t.forget.leaves = t.leaves := by
  induction t with
  | leaf => rfl
  | node k l r ihl ihr => simp [LTree.forget, BinTree.leaves, LTree.leaves, ihl, ihr]

theorem paint_leaves (thr : Nat) (t : LTree) : (paint thr t).leaves = t.leaves := by
  induction t with
  | leaf => rfl
  | node k l r ihl ihr =>
    simp only [paint]; split
    · simp [PaintedTree.leaves, LTree.leaves, ihl, ihr]
    · simp [PaintedTree.leaves, BinTree.leaves, LTree.leaves, forget_leaves]

theorem unp_paint (thr : Nat) (t : LTree) : unp (paint thr t) = t.forget := by
  induction t with
  | leaf => rfl
  | node k l r ihl ihr =>
    simp only [paint]; split
    · simp [unp, LTree.forget, ihl, ihr]
    · simp [unp, LTree.forget]

theorem theta_leaves (r : LTree) : ∀ (k : Nat) (l : LTree),
    (theta (.node k l r)).leaves + 1 = (LTree.node k l r).leaves := by
  induction r with
  | leaf => intro k l; simp [theta, PaintedTree.leaves, LTree.leaves, forget_leaves]
  | node j a b iha ihb =>
    intro k l
    have := ihb j a
    simp only [theta, PaintedTree.leaves, LTree.leaves, paint_leaves] at this ⊢
    omega

theorem psi_theta (r : LTree) : ∀ (k : Nat) (l : LTree),
    psi (theta (.node k l r)) = (LTree.node k l r).forget := by
  induction r with
  | leaf => intro k l; simp [theta, psi, LTree.forget]
  | node j a b iha ihb =>
    intro k l
    have := ihb j a
    simp only [theta, psi, LTree.forget, unp_paint] at this ⊢
    rw [this]

theorem LTree_leaves_pos (t : LTree) : 1 ≤ t.leaves := by
  induction t with
  | leaf => simp [LTree.leaves]
  | node k l r ihl ihr => simp [LTree.leaves]; omega

theorem theta_leaves' (t : LTree) (h : 2 ≤ t.leaves) : (theta t).leaves + 1 = t.leaves := by
  cases t with
  | leaf => simp [LTree.leaves] at h
  | node k l r => exact theta_leaves r k l

theorem psi_theta' (t : LTree) (h : 2 ≤ t.leaves) : psi (theta t) = t.forget := by
  cases t with
  | leaf => simp [LTree.leaves] at h
  | node k l r => exact psi_theta r k l

/-! ### section of psi -/

def psec : BinTree → PaintedTree
  | .leaf => .unpainted .leaf
  | .node a .leaf => .unpainted a
  | .node a (.node b c) => .painted (.unpainted a) (psec (.node b c))

theorem psi_psec (b : BinTree) : ∀ a : BinTree, psi (psec (.node a b)) = .node a b := by
  induction b with
  | leaf => intro a; rfl
  | node b c ihb ihc => intro a; simp only [psec, psi, unp]; rw [ihc b]

/-! ### section of theta -/

def size : BinTree → Nat
  | .leaf => 0
  | .node a b => size a + size b + 1

def lo : PaintedTree → Nat
  | .unpainted t => size t
  | .painted l r => lo l + lo r

def hi : PaintedTree → Nat
  | .unpainted _ => 0
  | .painted l r => hi l + hi r + 1

def loF : PaintedTree → Nat
  | .unpainted t => size t
  | .painted l r => lo l + loF r

def hF : PaintedTree → Nat
  | .unpainted _ => 0
  | .painted l r => hi l + hF r + 1

def lab (c : Nat) : BinTree → LTree
  | .leaf => .leaf
  | .node a b => .node (c + size a + size b) (lab c a) (lab (c + size a) b)

def g (c d : Nat) : PaintedTree → LTree
  | .unpainted t => lab c t
  | .painted l r => .node (d + hi l + hi r) (g c d l) (g (c + lo l) (d + hi l) r)

def sec (c d : Nat) : PaintedTree → LTree
  | .unpainted a => .node d (lab c a) .leaf
  | .painted l r =>
    .node (d + hF r + 1 + hi l) (g (c + loF r) (d + hF r + 1) l) (sec c d r)

theorem size_leaves (t : BinTree) : size t + 1 = t.leaves := by
  induction t with
  | leaf => rfl
  | node a b iha ihb => simp [size, BinTree.leaves]; omega

theorem lo_hi_leaves (p : PaintedTree) : lo p + hi p + 1 = p.leaves := by
  induction p with
  | unpainted t => simp [lo, hi, PaintedTree.leaves, size_leaves]
  | painted l r ihl ihr => simp [lo, hi, PaintedTree.leaves]; omega

theorem loF_hF_leaves (p : PaintedTree) : loF p + hF p + 1 = p.leaves := by
  induction p with
  | unpainted t => simp [loF, hF, PaintedTree.leaves, size_leaves]
  | painted l r ihl ihr =>
    have := lo_hi_leaves l
    simp [loF, hF, PaintedTree.leaves]; omega

theorem labels_length (t : LTree) : t.labels.length + 1 = t.leaves := by
  induction t with
  | leaf => rfl
  | node k l r ihl ihr => simp [LTree.labels, LTree.leaves]; omega

theorem nodup_mid {l r : List Nat} {k : Nat} (hl : l.Nodup) (hr : r.Nodup) (hkl : k ∉ l)
    (hkr : k ∉ r) (hlr : ∀ x ∈ l, x ∉ r) : (l ++ k :: r).Nodup := by
  refine List.Nodup.append hl (List.nodup_cons.2 ⟨hkr, hr⟩) ?_
  intro x hx hx'
  rcases List.mem_cons.1 hx' with rfl | h
  · exact hkl hx
  · exact hlr x hx h

theorem lab_forget (t : BinTree) : ∀ c, (lab c t).forget = t := by
  induction t with
  | leaf => intro c; rfl
  | node a b iha ihb => intro c; simp [lab, LTree.forget, iha, ihb]

theorem lab_leaves (t : BinTree) (c : Nat) : (lab c t).leaves = t.leaves := by
  rw [← forget_leaves, lab_forget]

theorem lab_mem (t : BinTree) : ∀ c x, x ∈ (lab c t).labels → c ≤ x ∧ x < c + size t := by
  induction t with
  | leaf => intro c x hx; simp [lab, LTree.labels] at hx
  | node a b iha ihb =>
    intro c x hx
    simp only [lab, LTree.labels, List.mem_append, List.mem_cons] at hx
    simp only [size]
    rcases hx with h | h | h
    · have := iha _ _ h; omega
    · omega
    · have := ihb _ _ h; omega

theorem lab_nodup (t : BinTree) : ∀ c, (lab c t).labels.Nodup := by
  induction t with
  | leaf => intro c; simp [lab, LTree.labels]
  | node a b iha ihb =>
    intro c
    simp only [lab, LTree.labels]
    refine nodup_mid (iha _) (ihb _) ?_ ?_ ?_
    · intro h; have := lab_mem _ _ _ h; omega
    · intro h; have := lab_mem _ _ _ h; omega
    · intro x h h'; have := lab_mem _ _ _ h; have := lab_mem _ _ _ h'; omega

theorem lab_dec (t : BinTree) : ∀ c, (lab c t).IsDecreasing := by
  induction t with
  | leaf => intro c; simp [lab, LTree.IsDecreasing]
  | node a b iha ihb =>
    intro c
    simp only [lab, LTree.IsDecreasing]
    refine ⟨?_, ?_, iha _, ihb _⟩
    · intro x h; have := lab_mem _ _ _ h; omega
    · intro x h; have := lab_mem _ _ _ h; omega

theorem paint_lab (t : BinTree) (c thr : Nat) (h : c + size t ≤ thr + 1) :
    paint thr (lab c t) = .unpainted t := by
  cases t with
  | leaf => rfl
  | node a b =>
    simp only [size] at h
    simp only [lab, paint]
    rw [if_neg (by omega), lab_forget, lab_forget]

theorem g_leaves (p : PaintedTree) : ∀ c d, (g c d p).leaves = p.leaves := by
  induction p with
  | unpainted t => intro c d; simp [g, lab_leaves, PaintedTree.leaves]
  | painted l r ihl ihr => intro c d; simp [g, LTree.leaves, PaintedTree.leaves, ihl, ihr]

theorem g_mem (p : PaintedTree) : ∀ c d x, x ∈ (g c d p).labels →
    (c ≤ x ∧ x < c + lo p) ∨ (d ≤ x ∧ x < d + hi p) := by
  induction p with
  | unpainted t => intro c d x hx; left; exact lab_mem _ _ _ hx
  | painted l r ihl ihr =>
    intro c d x hx
    simp only [g, LTree.labels, List.mem_append, List.mem_cons] at hx
    simp only [lo, hi]
    rcases hx with h | h | h
    · have := ihl _ _ _ h; omega
    · omega
    · have := ihr _ _ _ h; omega

theorem g_nodup (p : PaintedTree) : ∀ c d, c + lo p ≤ d → (g c d p).labels.Nodup := by
  induction p with
  | unpainted t => intro c d _; exact lab_nodup _ _
  | painted l r ihl ihr =>
    intro c d h
    simp only [lo] at h
    simp only [g, LTree.labels]
    refine nodup_mid (ihl _ _ (by omega)) (ihr _ _ (by omega)) ?_ ?_ ?_
    · intro h'; have := g_mem _ _ _ _ h'; omega
    · intro h'; have := g_mem _ _ _ _ h'; omega
    · intro x h1 h2; have := g_mem _ _ _ _ h1; have := g_mem _ _ _ _ h2; omega

theorem g_dec (p : PaintedTree) : ∀ c d, c + lo p ≤ d → (g c d p).IsDecreasing := by
  induction p with
  | unpainted t => intro c d _; exact lab_dec _ _
  | painted l r ihl ihr =>
    intro c d h
    simp only [lo] at h
    simp only [g, LTree.IsDecreasing]
    refine ⟨?_, ?_, ihl _ _ (by omega), ihr _ _ (by omega)⟩
    · intro x h'; have := g_mem _ _ _ _ h'; omega
    · intro x h'; have := g_mem _ _ _ _ h'; omega

theorem g_paint (p : PaintedTree) : ∀ c d thr, c + lo p ≤ thr + 1 → thr < d →
    paint thr (g c d p) = p := by
  induction p with
  | unpainted t => intro c d thr h _; exact paint_lab _ _ _ h
  | painted l r ihl ihr =>
    intro c d thr h h'
    simp only [lo] at h
    simp only [g, paint]
    rw [if_pos (by omega), ihl _ _ _ (by omega) h', ihr _ _ _ (by omega) (by omega)]

theorem sec_root (p : PaintedTree) (c d : Nat) :
    ∃ L R, sec c d p = .node (d + hF p) L R := by
  cases p with
  | unpainted a => exact ⟨_, _, rfl⟩
  | painted l r =>
    refine ⟨g (c + loF r) (d + hF r + 1) l, sec c d r, ?_⟩
    simp only [sec, hF]; congr 1; omega

theorem sec_leaves (p : PaintedTree) (c d : Nat) : (sec c d p).leaves = p.leaves + 1 := by
  induction p with
  | unpainted t => simp [sec, LTree.leaves, lab_leaves, PaintedTree.leaves]
  | painted l r ihl ihr =>
    simp [sec, LTree.leaves, PaintedTree.leaves, ihr, g_leaves]; omega

theorem sec_mem (p : PaintedTree) (c d : Nat) : ∀ x, x ∈ (sec c d p).labels →
    (c ≤ x ∧ x < c + loF p) ∨ (d ≤ x ∧ x ≤ d + hF p) := by
  induction p with
  | unpainted t =>
    intro x hx
    simp only [sec, LTree.labels, List.mem_append, List.mem_cons] at hx
    simp only [loF, hF]
    rcases hx with h | h | h
    · have := lab_mem _ _ _ h; omega
    · omega
    · simp at h
  | painted l r ihl ihr =>
    intro x hx
    simp only [sec, LTree.labels, List.mem_append, List.mem_cons] at hx
    simp only [loF, hF]
    rcases hx with h | h | h
    · have := g_mem _ _ _ _ h; omega
    · omega
    · have := ihr _ h; omega

theorem sec_nodup (p : PaintedTree) (c d : Nat) (h : c + loF p ≤ d) :
    (sec c d p).labels.Nodup := by
  induction p with
  | unpainted t =>
    simp only [loF] at h
    simp only [sec, LTree.labels]
    refine nodup_mid (lab_nodup _ _) List.nodup_nil ?_ (by simp) (by simp)
    intro h'; have := lab_mem _ _ _ h'; omega
  | painted l r ihl ihr =>
    simp only [loF] at h
    simp only [sec, LTree.labels]
    refine nodup_mid (g_nodup _ _ _ (by omega)) (ihr (by omega)) ?_ ?_ ?_
    · intro h'; have := g_mem _ _ _ _ h'; omega
    · intro h'; have := sec_mem _ _ _ _ h'; omega
    · intro x h1 h2; have := g_mem _ _ _ _ h1; have := sec_mem _ _ _ _ h2; omega

theorem sec_dec (p : PaintedTree) (c d : Nat) (h : c + loF p ≤ d) :
    (sec c d p).IsDecreasing := by
  induction p with
  | unpainted t =>
    simp only [loF] at h
    simp only [sec, LTree.IsDecreasing]
    refine ⟨?_, by simp [LTree.labels], lab_dec _ _, trivial⟩
    intro x h'; have := lab_mem _ _ _ h'; omega
  | painted l r ihl ihr =>
    simp only [loF] at h
    simp only [sec, LTree.IsDecreasing]
    refine ⟨?_, ?_, g_dec _ _ _ (by omega), ihr (by omega)⟩
    · intro x h'; have := g_mem _ _ _ _ h'; omega
    · intro x h'; have := sec_mem _ _ _ _ h'; omega

theorem sec_theta (p : PaintedTree) (c d : Nat) (h : c + loF p ≤ d) :
    theta (sec c d p) = p := by
  induction p with
  | unpainted t => simp [sec, theta, lab_forget]
  | painted l r ihl ihr =>
    simp only [loF] at h
    obtain ⟨L, R, e⟩ := sec_root r c d
    simp only [sec]
    rw [e]
    simp only [theta]
    rw [← e, ihr (by omega), g_paint _ _ _ _ (by omega) (by omega)]

theorem pigeon (l : List Nat) (n : Nat) (hn : l.Nodup) (hlt : ∀ x ∈ l, x < n)
    (hlen : l.length = n) : ∀ x, x < n → x ∈ l := by
  intro x hx
  have hsub : l.toFinset ⊆ Finset.range n := by
    intro y hy; simp at hy; simpa using hlt y hy
  have hcard : l.toFinset.card = n := by rw [List.toFinset_card_of_nodup hn, hlen]
  have := Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
  have hx' : x ∈ l.toFinset := by rw [this]; simpa using hx
  simpa using hx'

theorem sec_valid (p : PaintedTree) : (sec 0 (loF p) p).IsValid p.leaves := by
  have hlen := labels_length (sec 0 (loF p) p)
  rw [sec_leaves] at hlen
  have hc := loF_hF_leaves p
  have hlt : ∀ x ∈ (sec 0 (loF p) p).labels, x < p.leaves := by
    intro x hx; have := sec_mem _ _ _ _ hx; omega
  refine ⟨sec_leaves _ _ _, sec_dec _ _ _ (by omega), sec_nodup _ _ _ (by omega), ?_⟩
  intro x
  exact ⟨hlt x, pigeon _ _ (sec_nodup _ _ _ (by omega)) hlt (by omega) x⟩

/-! ### n = 3 enumeration -/

theorem l1 (t : LTree) (h : t.leaves = 1) : t = .leaf := by
  cases t with
  | leaf => rfl
  | node k l r =>
    simp only [LTree.leaves] at h
    have := LTree_leaves_pos l; have := LTree_leaves_pos r; omega

theorem l2 (t : LTree) (h : t.leaves = 2) : ∃ k, t = .node k .leaf .leaf := by
  cases t with
  | leaf => simp [LTree.leaves] at h
  | node k l r =>
    simp only [LTree.leaves] at h
    have := LTree_leaves_pos l; have := LTree_leaves_pos r
    obtain rfl := l1 l (by omega); obtain rfl := l1 r (by omega)
    exact ⟨k, rfl⟩

theorem l3 (t : LTree) (h : t.leaves = 3) :
    ∃ k j, t = .node k (.node j .leaf .leaf) .leaf ∨ t = .node k .leaf (.node j .leaf .leaf) := by
  cases t with
  | leaf => simp [LTree.leaves] at h
  | node k l r =>
    simp only [LTree.leaves] at h
    have := LTree_leaves_pos l; have := LTree_leaves_pos r
    have hc : (l.leaves = 1 ∧ r.leaves = 2) ∨ (l.leaves = 2 ∧ r.leaves = 1) := by omega
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl := l1 l h1; obtain ⟨j, rfl⟩ := l2 r h2; exact ⟨k, j, Or.inr rfl⟩
    · obtain rfl := l1 r h2; obtain ⟨j, rfl⟩ := l2 l h1; exact ⟨k, j, Or.inl rfl⟩

def list6 : List LTree :=
  [.node 2 .leaf (.node 1 (.node 0 .leaf .leaf) .leaf),
   .node 2 .leaf (.node 1 .leaf (.node 0 .leaf .leaf)),
   .node 2 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf,
   .node 2 (.node 1 .leaf (.node 0 .leaf .leaf)) .leaf,
   .node 2 (.node 1 .leaf .leaf) (.node 0 .leaf .leaf),
   .node 2 (.node 0 .leaf .leaf) (.node 1 .leaf .leaf)]

theorem enum3 (t : LTree) (h : t.IsValid 3) : t ∈ list6 := by
  obtain ⟨hl, hd, hn, hm⟩ := h
  cases t with
  | leaf => simp [LTree.leaves] at hl
  | node k l r =>
    simp only [LTree.leaves] at hl
    have := LTree_leaves_pos l; have := LTree_leaves_pos r
    have hc : (l.leaves = 1 ∧ r.leaves = 3) ∨ (l.leaves = 2 ∧ r.leaves = 2) ∨
        (l.leaves = 3 ∧ r.leaves = 1) := by omega
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl := l1 l h1
      obtain ⟨a, b, rfl | rfl⟩ := l3 r h2 <;>
      · simp [LTree.labels, LTree.IsDecreasing] at hd hn hm
        have h0 := hm 0; have h1 := hm 1; have h2 := hm 2
        have ha := hm a; have hb := hm b; have hk := hm k
        obtain ⟨rfl, rfl, rfl⟩ : k = 2 ∧ a = 1 ∧ b = 0 := by omega
        simp [list6]
    · obtain ⟨a, rfl⟩ := l2 l h1
      obtain ⟨b, rfl⟩ := l2 r h2
      simp [LTree.labels, LTree.IsDecreasing] at hd hn hm
      have h0 := hm 0; have h1 := hm 1; have h2 := hm 2
      have ha := hm a; have hb := hm b; have hk := hm k
      obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ :
          (k = 2 ∧ a = 1 ∧ b = 0) ∨ (k = 2 ∧ a = 0 ∧ b = 1) := by omega
      · simp [list6]
      · simp [list6]
    · obtain rfl := l1 r h2
      obtain ⟨a, b, rfl | rfl⟩ := l3 l h1 <;>
      · simp [LTree.labels, LTree.IsDecreasing] at hd hn hm
        have h0 := hm 0; have h1 := hm 1; have h2 := hm 2
        have ha := hm a; have hb := hm b; have hk := hm k
        obtain ⟨rfl, rfl, rfl⟩ : k = 2 ∧ a = 1 ∧ b = 0 := by omega
        simp [list6]

theorem inj3 (t1 t2 : LTree) (h1 : t1.IsValid 3) (h2 : t2.IsValid 3)
    (e : theta t1 = theta t2) : t1 = t2 := by
  have m1 := enum3 t1 h1
  have m2 := enum3 t2 h2
  simp only [list6, List.mem_cons, List.not_mem_nil, or_false] at m1 m2
  rcases m1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases m2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | rfl
  | exact absurd e (by decide)

def tA : LTree := .node 3 (.node 2 (.node 1 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf
def tB : LTree := .node 3 (.node 2 (.node 0 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf

theorem tA_valid : tA.IsValid 4 := by
  refine ⟨rfl, by simp [tA, LTree.IsDecreasing, LTree.labels], by simp [tA, LTree.labels], ?_⟩
  intro x; simp [tA, LTree.labels]; omega

theorem tB_valid : tB.IsValid 4 := by
  refine ⟨rfl, by simp [tB, LTree.IsDecreasing, LTree.labels], by simp [tB, LTree.labels], ?_⟩
  intro x; simp [tB, LTree.labels]; omega

end OMA.Aux373354

open OMA.S_mo_373354 OMA.Aux373354 in
theorem OMA.solution : type_of% @OMA.S_mo_373354.main := by
  have hsurj : ∀ (n : Nat), ∀ p : MultVertex n, ∃ t : PermVertex n, theta t.1 = p.1 := by
    intro n p
    refine ⟨⟨sec 0 (loF p.1) p.1, ?_⟩, ?_⟩
    · have := sec_valid p.1; rwa [p.2] at this
    · exact sec_theta _ _ _ (by omega)
  refine ⟨fun n hn t => ⟨theta t.1, by
      have h1 := t.2.1
      have := theta_leaves' t.1 (by omega); omega⟩,
    fun n hn p => ⟨psi p.1, by rw [psi_leaves, p.2]⟩, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro n hn t
    exact psi_theta' t.1 (by have := t.2.1; omega)
  · intro n hn p
    obtain ⟨t, ht⟩ := hsurj n p
    exact ⟨t, Subtype.ext ht⟩
  · intro n hn T
    obtain ⟨T, hT⟩ := T
    cases T with
    | leaf => simp [BinTree.leaves] at hT; omega
    | node a b =>
      refine ⟨⟨psec (.node a b), ?_⟩, Subtype.ext (psi_psec b a)⟩
      have := psi_leaves (psec (.node a b))
      rw [psi_psec, hT] at this; omega
  · intro t1 t2 h
    exact Subtype.ext (inj3 t1.1 t2.1 t1.2 t2.2 (congrArg Subtype.val h))
  · intro p
    obtain ⟨t, ht⟩ := hsurj 3 p
    exact ⟨t, Subtype.ext ht⟩
  · intro hinj
    have := @hinj ⟨.painted (.unpainted (.node .leaf .leaf)) (.unpainted .leaf), rfl⟩
      ⟨.painted (.painted (.unpainted .leaf) (.unpainted .leaf)) (.unpainted .leaf), rfl⟩
      (Subtype.ext rfl)
    exact absurd (congrArg Subtype.val this) (by decide)
  · intro hinj
    have := @hinj ⟨tA, tA_valid⟩ ⟨tB, tB_valid⟩ (Subtype.ext rfl)
    exact absurd (congrArg Subtype.val this) (by decide)
