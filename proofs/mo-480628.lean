import OMAStatements.S_mo_480628

-- Problem: MathOverflow 480628 (percolation on a grid after deleting edges on the left), as formalized.
-- Refutation: N = 1, delete the two edges inside the left column, p = 1/2. Of the 1024 edge
-- configurations of the remaining 10 edges, 761 join the centre to the left column and only 736
-- join it to the right column (verified bitmask enumeration by kernel evaluation).

namespace OMA.P_mo_480628
open OMA.S_mo_480628 Classical

abbrev c0 : V 1 := (⟨1, by omega⟩, ⟨1, by omega⟩)

def L10 : List (V 1 × V 1) :=
  [((0,0),(1,0)), ((1,0),(2,0)), ((0,1),(1,1)), ((1,1),(2,1)), ((0,2),(1,2)), ((1,2),(2,2)),
   ((1,0),(1,1)), ((1,1),(1,2)), ((2,0),(2,1)), ((2,1),(2,2))]

def E10' : List (Sym2 (V 1)) := L10.map (fun e => s(e.1, e.2))

def idx (v : V 1) : ℕ := 3 * v.1.val + v.2.val
def emask (e : V 1 × V 1) : ℕ := 2 ^ idx e.1 ||| 2 ^ idx e.2
def M10 : List ℕ := [9, 72, 18, 144, 36, 288, 24, 48, 192, 384]

lemma hM10 : L10.map emask = M10 := by decide +kernel

def SofL : List (Sym2 (V 1)) → ℕ → Finset (Sym2 (V 1))
  | [], _ => ∅
  | e :: l, n => if n % 2 = 1 then insert e (SofL l (n / 2)) else SofL l (n / 2)

def HasEdge : List (V 1 × V 1) → ℕ → V 1 → V 1 → Prop
  | [], _, _, _ => False
  | e :: l, n, u, v => (n % 2 = 1 ∧ s(u, v) = s(e.1, e.2)) ∨ HasEdge l (n / 2) u v

def stepN : List ℕ → ℕ → ℕ → ℕ
  | [], _, C => C
  | m :: l, n, C => stepN l (n / 2) (if n % 2 == 1 && (C &&& m != 0) then C ||| m else C)

def compN (n : ℕ) : ℕ := (stepN M10 n)^[9] 16

def closedN : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | m :: l, n, C => (!(n % 2 == 1) || (C &&& m == 0) || (C &&& m == m)) && closedN l (n / 2) C

def PLb (n : ℕ) : Bool := compN n &&& 7 != 0
def PRb (n : ℕ) : Bool := compN n &&& 448 != 0

lemma F3 : (List.range 1024).all
    (fun n => (compN n).testBit 4 && closedN M10 n (compN n)) = true := by
  decide +kernel

lemma F1 : ((Finset.range 1024).filter (fun n => PLb n = true)).card = 761 := by
  decide +kernel

lemma F2 : ((Finset.range 1024).filter (fun n => PRb n = true)).card = 736 := by
  decide +kernel

lemma sum_range_two_mul (g : ℕ → ℝ) (m : ℕ) :
    ∑ n ∈ Finset.range (2 * m), g n = ∑ k ∈ Finset.range m, (g (2 * k) + g (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

lemma sum_pow (l : List (Sym2 (V 1))) (hl : l.Nodup) :
    ∀ f : Finset (Sym2 (V 1)) → ℝ,
      ∑ S ∈ l.toFinset.powerset, f S = ∑ n ∈ Finset.range (2 ^ l.length), f (SofL l n) := by
  induction l with
  | nil => intro f; simp [SofL]
  | cons e l ih =>
    intro f
    have hnd := List.nodup_cons.1 hl
    have he : e ∉ l.toFinset := by simpa using hnd.1
    rw [List.toFinset_cons, Finset.sum_powerset_insert he, ih hnd.2 f,
      ih hnd.2 (fun T => f (insert e T)), List.length_cons, pow_succ,
      show 2 ^ l.length * 2 = 2 * 2 ^ l.length from Nat.mul_comm _ _,
      sum_range_two_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    have h3 : (2 * k) % 2 = 0 := by omega
    have h4 : (2 * k) / 2 = k := by omega
    simp [SofL, h1, h2, h3, h4]

lemma hasEdge_iff (l : List (V 1 × V 1)) : ∀ (n : ℕ) (u v : V 1),
    s(u, v) ∈ SofL (l.map (fun e => s(e.1, e.2))) n ↔ HasEdge l n u v := by
  induction l with
  | nil => intro n u v; simp [SofL, HasEdge]
  | cons e l ih =>
    intro n u v
    simp only [List.map_cons, SofL, HasEdge]
    split_ifs with h
    · rw [Finset.mem_insert, ih]; simp [h]
    · rw [ih]; simp [h]

lemma idx_inj {u v : V 1} (h : idx u = idx v) : u = v := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  have h' : 3 * a.val + b.val = 3 * c.val + d.val := h
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  exact Prod.ext (Fin.ext (show a.val = c.val by omega)) (Fin.ext (show b.val = d.val by omega))

lemma testBit_emask (e : V 1 × V 1) (w : V 1) :
    (emask e).testBit (idx w) = true ↔ w = e.1 ∨ w = e.2 := by
  unfold emask
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact Or.inl (idx_inj h.symm)
    · exact Or.inr (idx_inj h.symm)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

lemma reach_step (T : Set (Sym2 (V 1))) {u v : V 1} (hS : s(u, v) ∈ T)
    (hu : (SimpleGraph.fromEdgeSet T).Reachable c0 u) :
    (SimpleGraph.fromEdgeSet T).Reachable c0 v := by
  by_cases huv : u = v
  · subst huv; exact hu
  · have hadj : (SimpleGraph.fromEdgeSet T).Adj u v := by
      rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hS, huv⟩
    exact hu.trans hadj.reachable

abbrev Inv (T : Set (Sym2 (V 1))) (C : ℕ) : Prop :=
  ∀ v : V 1, C.testBit (idx v) = true → (SimpleGraph.fromEdgeSet T).Reachable c0 v

lemma stepN_inv (T : Set (Sym2 (V 1))) : ∀ (l : List (V 1 × V 1)) (n C : ℕ),
    (∀ u v, HasEdge l n u v → s(u, v) ∈ T) → Inv T C → Inv T (stepN (l.map emask) n C) := by
  intro l
  induction l with
  | nil => intro n C _ h; exact h
  | cons e l ih =>
    intro n C hE hC
    simp only [List.map_cons, stepN]
    apply ih
    · intro u v h; exact hE u v (Or.inr h)
    · split_ifs with hcond
      · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
        obtain ⟨hn, hne⟩ := hcond
        have hin : s(e.1, e.2) ∈ T := hE _ _ (Or.inl ⟨hn, rfl⟩)
        have hin' : s(e.2, e.1) ∈ T := by rw [Sym2.eq_swap]; exact hin
        obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hne
        rw [Nat.testBit_and, Bool.and_eq_true] at hj
        have hboth : (SimpleGraph.fromEdgeSet T).Reachable c0 e.1 ∧
            (SimpleGraph.fromEdgeSet T).Reachable c0 e.2 := by
          have hj2 := hj.2
          unfold emask at hj2
          rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow,
            decide_eq_true_eq, decide_eq_true_eq] at hj2
          rcases hj2 with h | h
          · have r := hC e.1 (by rw [h]; exact hj.1)
            exact ⟨r, reach_step T hin r⟩
          · have r := hC e.2 (by rw [h]; exact hj.1)
            exact ⟨reach_step T hin' r, r⟩
        intro v hv
        rw [Nat.testBit_or, Bool.or_eq_true] at hv
        rcases hv with hv | hv
        · exact hC v hv
        · rcases (testBit_emask e v).1 hv with rfl | rfl
          · exact hboth.1
          · exact hboth.2
      · exact hC

lemma closedN_spec : ∀ (l : List (V 1 × V 1)) (n C : ℕ), closedN (l.map emask) n C = true →
    ∀ u v, HasEdge l n u v → C.testBit (idx u) = true → C.testBit (idx v) = true := by
  intro l
  induction l with
  | nil => intro n C _ u v h; exact h.elim
  | cons e l ih =>
    intro n C hcl u v h hu
    simp only [List.map_cons, closedN, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hcl
    rcases h with ⟨hn, huv⟩ | h
    · have hmem : (emask e).testBit (idx u) = true ∧ (emask e).testBit (idx v) = true := by
        rw [Sym2.eq_iff] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(testBit_emask e _).2 (Or.inl rfl), (testBit_emask e _).2 (Or.inr rfl)⟩
        · exact ⟨(testBit_emask e _).2 (Or.inr rfl), (testBit_emask e _).2 (Or.inl rfl)⟩
      have hand : (C &&& emask e).testBit (idx u) = true := by
        rw [Nat.testBit_and, hu, hmem.1]; rfl
      rcases hcl.1 with (h1 | h1) | h1
      · simp [hn] at h1
      · rw [h1, Nat.zero_testBit] at hand; exact absurd hand (by simp)
      · have h2 : (C &&& emask e).testBit (idx v) = true := by rw [h1]; exact hmem.2
        rw [Nat.testBit_and, Bool.and_eq_true] at h2; exact h2.1
    · exact ih _ _ hcl.2 u v h hu

lemma key_n (n : ℕ) (hn : n < 1024) (v : V 1) :
    (SimpleGraph.fromEdgeSet (SofL E10' n : Set (Sym2 (V 1)))).Reachable c0 v ↔
      (compN n).testBit (idx v) = true := by
  have hF := List.all_eq_true.1 F3 n (List.mem_range.2 hn)
  simp only [Bool.and_eq_true] at hF
  obtain ⟨hc, hcl⟩ := hF
  have hE : ∀ u v, HasEdge L10 n u v → s(u, v) ∈ (SofL E10' n : Set (Sym2 (V 1))) :=
    fun u v h => Finset.mem_coe.2 ((hasEdge_iff L10 n u v).2 h)
  constructor
  · rintro ⟨w⟩
    have gen : ∀ {a b : V 1},
        (SimpleGraph.fromEdgeSet (SofL E10' n : Set (Sym2 (V 1)))).Walk a b →
        (compN n).testBit (idx a) = true → (compN n).testBit (idx b) = true := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hadj p ih =>
        intro ha
        apply ih
        rw [SimpleGraph.fromEdgeSet_adj] at hadj
        exact closedN_spec L10 n (compN n) (by rw [hM10]; exact hcl) _ _
          ((hasEdge_iff L10 n _ _).1 (Finset.mem_coe.1 hadj.1)) ha
    exact gen w hc
  · intro hv
    have h9 : ∀ k, Inv (SofL E10' n : Set (Sym2 (V 1))) ((stepN M10 n)^[k] 16) := by
      intro k
      induction k with
      | zero =>
        intro x hx
        change Nat.testBit (2 ^ 4) (idx x) = true at hx
        rw [Nat.testBit_two_pow, decide_eq_true_eq] at hx
        have hxc : x = c0 := idx_inj hx.symm
        subst hxc
        exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have h := stepN_inv _ L10 n _ hE ih
        rw [hM10] at h
        exact h
    exact h9 9 v hv

lemma t7 : ∀ m : Fin (2 * 1 + 1), Nat.testBit 7 m.val = true := by decide
lemma t448 : ∀ m : Fin (2 * 1 + 1), Nat.testBit 448 (6 + m.val) = true := by decide
lemma t448' : ∀ j < 9, Nat.testBit 448 j = true → 6 ≤ j := by decide

lemma left_iff (n : ℕ) (hn : n < 1024) :
    ReachesColumn (SofL E10' n) (⟨0, by omega⟩ : Fin (2 * 1 + 1)) ↔ PLb n = true := by
  unfold ReachesColumn PLb
  rw [bne_iff_ne]
  constructor
  · rintro ⟨m, hm⟩
    have h := (key_n n hn (⟨0, by omega⟩, m)).1 hm
    have e : idx ((⟨0, by omega⟩, m) : V 1) = m.val := by
      show 3 * 0 + m.val = m.val; omega
    rw [e] at h
    intro h0
    have hb : (compN n &&& 7).testBit m.val = true := by
      rw [Nat.testBit_and, h, t7 m]; rfl
    rw [h0, Nat.zero_testBit] at hb
    exact absurd hb (by simp)
  · intro h
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    have hj3 : j < 3 := by
      by_contra hge
      have h7 : (7 : ℕ).testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : (7 : ℕ) < 2 ^ 3)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [h7] at hj
      exact absurd hj.2 (by simp)
    refine ⟨⟨j, by omega⟩, (key_n n hn (⟨0, by omega⟩, ⟨j, by omega⟩)).2 ?_⟩
    have e : idx ((⟨0, by omega⟩, ⟨j, by omega⟩) : V 1) = j := by
      show 3 * 0 + j = j; omega
    rw [e]; exact hj.1

lemma right_iff (n : ℕ) (hn : n < 1024) :
    ReachesColumn (SofL E10' n) (⟨2 * 1, by omega⟩ : Fin (2 * 1 + 1)) ↔ PRb n = true := by
  unfold ReachesColumn PRb
  rw [bne_iff_ne]
  constructor
  · rintro ⟨m, hm⟩
    have h := (key_n n hn (⟨2 * 1, by omega⟩, m)).1 hm
    have e : idx ((⟨2 * 1, by omega⟩, m) : V 1) = 6 + m.val := by
      show 3 * (2 * 1) + m.val = 6 + m.val; omega
    rw [e] at h
    intro h0
    have hb : (compN n &&& 448).testBit (6 + m.val) = true := by
      rw [Nat.testBit_and, h, t448 m]; rfl
    rw [h0, Nat.zero_testBit] at hb
    exact absurd hb (by simp)
  · intro h
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    have hj9 : j < 9 := by
      by_contra hge
      have h7 : (448 : ℕ).testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : (448 : ℕ) < 2 ^ 9)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [h7] at hj
      exact absurd hj.2 (by simp)
    have hj6 : 6 ≤ j := t448' j hj9 hj.2
    refine ⟨⟨j - 6, by omega⟩, (key_n n hn (⟨2 * 1, by omega⟩, ⟨j - 6, by omega⟩)).2 ?_⟩
    have e : idx ((⟨2 * 1, by omega⟩, ⟨j - 6, by omega⟩) : V 1) = j := by
      show 3 * (2 * 1) + (j - 6) = j; omega
    rw [e]; exact hj.1

end OMA.P_mo_480628

open OMA.S_mo_480628 OMA.P_mo_480628 Classical in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480628.main) := by
  intro H
  obtain ⟨R, hRdef⟩ : ∃ R : Set (Sym2 (V 1)),
      R = {s(((0, 0) : V 1), (0, 1)), s(((0, 1) : V 1), (0, 2))} := ⟨_, rfl⟩
  have hR : ∀ e ∈ R, ∀ v ∈ e, (v.1 : ℕ) < 1 := by
    intro e he v hv
    rw [hRdef] at he
    rcases he with rfl | rfl
    · rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> decide
    · rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> decide
  have hE : ∀ (inst : Fintype ((grid 1).deleteEdges R).edgeSet),
      @SimpleGraph.edgeFinset _ ((grid 1).deleteEdges R) inst = E10'.toFinset := by
    intro inst
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, hRdef]
      simp only [grid, SimpleGraph.fromRel_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert u v
      decide +kernel
  have hnd : E10'.Nodup := by decide +kernel
  have hcard : E10'.toFinset.card = 10 := by
    rw [List.toFinset_card_of_nodup hnd]; rfl
  have hterm : ∀ (E : Finset (Sym2 (V 1)) → Prop),
      prob ((grid 1).deleteEdges R) (1 / 2) E =
        (1 / 2) ^ 10 * ∑ n ∈ Finset.range 1024, (if E (SofL E10' n) then (1 : ℝ) else 0) := by
    intro E
    unfold prob
    rw [hE]
    have h1024 : (1024 : ℕ) = 2 ^ E10'.length := by decide
    rw [h1024, ← sum_pow E10' hnd (fun S => if E S then (1 : ℝ) else 0), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    have hc : S.card ≤ 10 := by
      have := Finset.card_le_card (Finset.mem_powerset.1 hS); omega
    rw [hcard]
    have e2 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [e2, ← pow_add, Nat.add_sub_cancel' hc]
  have hl : ∑ n ∈ Finset.range 1024,
      (if ReachesColumn (SofL E10' n) (⟨0, by omega⟩ : Fin (2 * 1 + 1)) then (1 : ℝ) else 0)
        = ((761 : ℕ) : ℝ) := by
    rw [← F1, ← Finset.sum_boole]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have := left_iff n (Finset.mem_range.1 hn)
    by_cases hp : PLb n = true
    · rw [if_pos (this.2 hp), if_pos hp]
    · rw [if_neg (mt this.1 hp), if_neg hp]
  have hr : ∑ n ∈ Finset.range 1024,
      (if ReachesColumn (SofL E10' n) (⟨2 * 1, by omega⟩ : Fin (2 * 1 + 1)) then (1 : ℝ) else 0)
        = ((736 : ℕ) : ℝ) := by
    rw [← F2, ← Finset.sum_boole]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have := right_iff n (Finset.mem_range.1 hn)
    by_cases hp : PRb n = true
    · rw [if_pos (this.2 hp), if_pos hp]
    · rw [if_neg (mt this.1 hp), if_neg hp]
  have h := H 1 R hR (1 / 2) (by norm_num) (by norm_num)
  rw [hterm, hterm] at h
  have h' : (1 / 2 : ℝ) ^ 10 * ((761 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ 10 * ((736 : ℕ) : ℝ) := by
    rw [← hl, ← hr]; exact h
  norm_num at h'
