import OMAReductions.R_oeis_a049486_R1

-- Step oeis-a049486.R1.H2: hypothesis H2 of reduction oeis-a049486.R1
-- Credit: @weeeny560
-- H2 := ∀ n : ℕ, 2 < n → ∀ m ∈ lengths n, m ≤ answer n

namespace OMA.OeisA049486Upper

open OMA.S_oeis_a049486

lemma adjacent_symm {n : ℕ} {p q : Point n} (h : Adjacent p q) : Adjacent q p := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

def gridGraph (n : ℕ) : SimpleGraph (Point n) where
  Adj := Adjacent
  symm := ⟨fun _ _ h => adjacent_symm h⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;> omega⟩

lemma adjacent_ne {n : ℕ} {p q : Point n} (h : Adjacent p q) : p ≠ q :=
  (gridGraph n).ne_of_adj h

lemma length_edgeList {n : ℕ} (vs : List (Point n)) :
    (edgeList vs).length = vs.length - 1 := by
  match vs with
  | [] => rfl
  | [_] => rfl
  | _ :: q :: rest =>
    simp only [edgeList, List.length_cons]
    have ih := length_edgeList (q :: rest)
    simp only [List.length_cons] at ih
    omega

lemma edgeList_subset_edges {n : ℕ} [DecidableRel (gridGraph n).Adj]
    (vs : List (Point n)) (he : Edgewise vs) :
    ∀ e ∈ edgeList vs, e ∈ (gridGraph n).edgeFinset := by
  match vs with
  | [] => intro e h; simp [edgeList] at h
  | [_] => intro e h; simp [edgeList] at h
  | p :: q :: rest =>
    intro e h
    simp only [edgeList, List.mem_cons] at h
    rcases h with rfl | hrest
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact he.1
    · exact edgeList_subset_edges (q :: rest) he.2 e hrest

lemma countP_edgeList_parity {n : ℕ} (p : Point n) (rest : List (Point n))
    (he : Edgewise (p :: rest)) (v : Point n) :
    Odd ((edgeList (p :: rest)).countP (fun e => decide (v ∈ e))) ↔
      (v = p ∧ v ≠ (p :: rest).getLast (List.cons_ne_nil p rest)) ∨
      (v ≠ p ∧ v = (p :: rest).getLast (List.cons_ne_nil p rest)) := by
  induction rest generalizing p with
  | nil =>
    simp [edgeList]
  | cons q tail ih =>
    have hpq : p ≠ q := adjacent_ne he.1
    have hlast : (p :: q :: tail).getLast (List.cons_ne_nil p (q :: tail)) =
        (q :: tail).getLast (List.cons_ne_nil q tail) := rfl
    rw [hlast]
    have hih := ih q he.2
    generalize (q :: tail).getLast (List.cons_ne_nil q tail) = w at hih ⊢
    simp only [edgeList, List.countP_cons]
    have hmem : v ∈ s(p, q) ↔ v = p ∨ v = q := Sym2.mem_iff
    by_cases hvp : v = p
    · have hnq : v ≠ q := hvp ▸ hpq
      have hdec : decide (v ∈ s(p, q)) = true := by simp [hvp]
      rw [hdec]
      simp only [ite_true]
      by_cases hvw : v = w
      · have hodd : Odd ((edgeList (q :: tail)).countP (fun e => decide (v ∈ e))) :=
          hih.mpr (Or.inr ⟨hnq, hvw⟩)
        have hev : Even ((edgeList (q :: tail)).countP (fun e => decide (v ∈ e)) + 1) :=
          hodd.add_one
        rw [iff_false_intro (Nat.not_odd_iff_even.mpr hev)]
        simp [hvp]
        exact hvp.symm.trans hvw
      · have hnot : ¬ Odd ((edgeList (q :: tail)).countP (fun e => decide (v ∈ e))) := by
          rw [hih]; simp [hnq, hvw]
        have hev : Even ((edgeList (q :: tail)).countP (fun e => decide (v ∈ e))) :=
          Nat.not_odd_iff_even.mp hnot
        rw [iff_true_intro hev.add_one]
        simp [hvp]
        exact fun h => hvw (hvp.trans h)
    · by_cases hvq : v = q
      · have hdec : decide (v ∈ s(p, q)) = true := by simp [hvq]
        rw [hdec]
        simp only [ite_true]
        by_cases hvw : v = w
        · have hnot : ¬ Odd ((edgeList (q :: tail)).countP (fun e => decide (v ∈ e))) := by
            rw [hih]; simp [hvq]; exact hvq.symm.trans hvw
          have hev : Even ((edgeList (q :: tail)).countP (fun e => decide (v ∈ e))) :=
            Nat.not_odd_iff_even.mp hnot
          rw [iff_true_intro hev.add_one]
          simp [hvw]
          exact fun h => hvp (hvw.trans h)
        · have hodd : Odd ((edgeList (q :: tail)).countP (fun e => decide (v ∈ e))) :=
            hih.mpr (Or.inl ⟨hvq, hvw⟩)
          have hev : Even ((edgeList (q :: tail)).countP (fun e => decide (v ∈ e)) + 1) :=
            hodd.add_one
          rw [iff_false_intro (Nat.not_odd_iff_even.mpr hev)]
          simp [hvp, hvw]
      · have hdec : decide (v ∈ s(p, q)) = false := by
          simp [hmem, hvp, hvq]
        rw [hdec]
        simp only [Bool.false_eq_true, ite_false, add_zero]
        rw [hih]
        simp [hvp, hvq]

lemma deg_card_eq_countP {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (P : α → Bool) :
    (l.toFinset.filter (fun x => P x = true)).card = l.countP P := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, Finset.filter_insert, List.countP_cons]
    have ha : a ∉ t.toFinset.filter (fun x => P x = true) := by
      simp [hl.1]
    cases hPa : P a
    · simp [ih hl.2]
    · simp [Finset.card_insert_of_notMem ha, ih hl.2]

def deg {n : ℕ} (E : Finset (Sym2 (Point n))) (v : Point n) : ℕ :=
  (E.filter (fun e => v ∈ e)).card

lemma sum_deg_eq_two_mul {n : ℕ} (E : Finset (Sym2 (Point n)))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    ∑ v : Point n, deg E v = 2 * E.card := by
  classical
  have hswap : ∑ v : Point n, deg E v =
      ∑ e ∈ E, (Finset.univ.filter (fun v : Point n => v ∈ e)).card := by
    simp only [deg, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  have htwo : ∀ e ∈ E, (Finset.univ.filter (fun v : Point n => v ∈ e)).card = 2 := by
    intro e he
    have hnd := hE e he
    refine Sym2.ind (fun a b => ?_) e hnd
    intro hab
    have hne : a ≠ b := by
      intro h; subst h; exact hab rfl
    have hset : Finset.univ.filter (fun v : Point n => v ∈ s(a, b)) = {a, b} := by
      ext v
      simp [Sym2.mem_iff]
    rw [hset, Finset.card_pair hne]
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]

lemma sum_deg_subset_eq_two_mul {n : ℕ} (S : Finset (Point n)) (E : Finset (Sym2 (Point n)))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hS : ∀ e ∈ E, ∀ v : Point n, v ∈ e → v ∈ S) :
    ∑ v ∈ S, deg E v = 2 * E.card := by
  classical
  have hswap : ∑ v ∈ S, deg E v =
      ∑ e ∈ E, (S.filter (fun v : Point n => v ∈ e)).card := by
    simp only [deg, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  have htwo : ∀ e ∈ E, (S.filter (fun v : Point n => v ∈ e)).card = 2 := by
    intro e he
    have hnd := hE e he
    have hmemS := hS e he
    refine Sym2.ind (fun a b => ?_) e hnd hmemS
    intro hab hmem
    have hne : a ≠ b := by
      intro h; subst h; exact hab rfl
    have ha : a ∈ S := hmem a (Sym2.mem_mk_left a b)
    have hb : b ∈ S := hmem b (Sym2.mem_mk_right a b)
    have hset : S.filter (fun v : Point n => v ∈ s(a, b)) = {a, b} := by
      ext v
      simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h; exact h.2
      · rintro (rfl | rfl)
        · exact ⟨ha, Or.inl rfl⟩
        · exact ⟨hb, Or.inr rfl⟩
    rw [hset, Finset.card_pair hne]
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]

lemma deg_edgeFinset_eq_degree {n : ℕ} [DecidableRel (gridGraph n).Adj] (v : Point n) :
    deg (gridGraph n).edgeFinset v = (gridGraph n).degree v := by
  classical
  rw [deg, ← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨hw, Sym2.mem_mk_left v w⟩
  · intro w1 _ w2 _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  · intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    rcases he with ⟨hedge, hv⟩
    refine Sym2.ind (fun a b => ?_) e hedge hv
    intro hab hmem
    rw [SimpleGraph.mem_edgeSet] at hab
    rw [Sym2.mem_iff] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).mpr hab, rfl⟩
    · exact ⟨a, (SimpleGraph.mem_neighborFinset _ _ _).mpr (adjacent_symm hab), Sym2.eq_swap⟩

lemma card_filter_eq_ite {n : ℕ} (P : Point n → Prop) [DecidablePred P]
    (huniq : ∀ p q, P p → P q → p = q) (C : Prop) [Decidable C]
    (hex : (∃ p, P p) ↔ C) :
    (Finset.univ.filter P).card = if C then 1 else 0 := by
  split_ifs with hC
  · obtain ⟨p, hp⟩ := hex.mpr hC
    have hset : Finset.univ.filter P = {p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hq => huniq q p hq hp, fun h => h ▸ hp⟩
    rw [hset, Finset.card_singleton]
  · have hemp : Finset.univ.filter P = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ hp
      exact hC (hex.mp ⟨p, hp⟩)
    rw [hemp, Finset.card_empty]

lemma degree_gridGraph {n : ℕ} [DecidableRel (gridGraph n).Adj] (p : Point n) :
    (gridGraph n).degree p =
      (if 0 < p.1.val then 1 else 0) + (if p.1.val + 1 < n then 1 else 0) +
      (if 0 < p.2.val then 1 else 0) + (if p.2.val + 1 < n then 1 else 0) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let A1 := Finset.univ.filter (fun q : Point n => q.2 = p.2 ∧ q.1.val + 1 = p.1.val)
  let A2 := Finset.univ.filter (fun q : Point n => q.2 = p.2 ∧ p.1.val + 1 = q.1.val)
  let A3 := Finset.univ.filter (fun q : Point n => q.1 = p.1 ∧ q.2.val + 1 = p.2.val)
  let A4 := Finset.univ.filter (fun q : Point n => q.1 = p.1 ∧ p.2.val + 1 = q.2.val)
  have hunion : (gridGraph n).neighborFinset p = ((A1 ∪ A2) ∪ A3) ∪ A4 := by
    ext q
    rw [SimpleGraph.mem_neighborFinset]
    change Adjacent p q ↔ q ∈ ((A1 ∪ A2) ∪ A3) ∪ A4
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A1, A2, A3, A4, Adjacent]
    constructor
    · rintro (⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩)
      · exact Or.inr ⟨h1.symm, h2⟩
      · exact Or.inl (Or.inr ⟨h1.symm, h2⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨h2.symm, h1⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨h2.symm, h1⟩))
    · rintro (((⟨h2, h1⟩ | ⟨h2, h1⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact Or.inr ⟨h2.symm, Or.inr h1⟩
      · exact Or.inr ⟨h2.symm, Or.inl h1⟩
      · exact Or.inl ⟨h1.symm, Or.inr h2⟩
      · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  have hd12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A1, A2] at h1 h2
    omega
  have hd123 : Disjoint (A1 ∪ A2) A3 := by
    rw [Finset.disjoint_left]
    intro q h12 h3
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A1, A2, A3] at h12 h3
    rcases h12 with ⟨_, h⟩ | ⟨_, h⟩ <;> [have := congrArg Fin.val h3.1; have := congrArg Fin.val h3.1] <;> omega
  have hd1234 : Disjoint ((A1 ∪ A2) ∪ A3) A4 := by
    rw [Finset.disjoint_left]
    intro q h123 h4
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A1, A2, A3, A4] at h123 h4
    rcases h123 with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩
    · have := congrArg Fin.val h4.1; omega
    · have := congrArg Fin.val h4.1; omega
    · omega
  rw [hunion, Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd12]
  have hc1 : A1.card = if 0 < p.1.val then 1 else 0 := by
    refine card_filter_eq_ite _ (fun a b ha hb => Prod.ext (Fin.ext (by omega)) (ha.1.trans hb.1.symm)) _ ?_
    exact ⟨fun ⟨q, _, hq⟩ => by omega, fun h => ⟨(⟨p.1.val - 1, by omega⟩, p.2), rfl, by dsimp; omega⟩⟩
  have hc2 : A2.card = if p.1.val + 1 < n then 1 else 0 := by
    refine card_filter_eq_ite _ (fun a b ha hb => Prod.ext (Fin.ext (by omega)) (ha.1.trans hb.1.symm)) _ ?_
    exact ⟨fun ⟨q, _, hq⟩ => by have := q.1.isLt; omega, fun h => ⟨(⟨p.1.val + 1, h⟩, p.2), rfl, rfl⟩⟩
  have hc3 : A3.card = if 0 < p.2.val then 1 else 0 := by
    refine card_filter_eq_ite _ (fun a b ha hb => Prod.ext (ha.1.trans hb.1.symm) (Fin.ext (by omega))) _ ?_
    exact ⟨fun ⟨q, _, hq⟩ => by omega, fun h => ⟨(p.1, ⟨p.2.val - 1, by omega⟩), rfl, by dsimp; omega⟩⟩
  have hc4 : A4.card = if p.2.val + 1 < n then 1 else 0 := by
    refine card_filter_eq_ite _ (fun a b ha hb => Prod.ext (ha.1.trans hb.1.symm) (Fin.ext (by omega))) _ ?_
    exact ⟨fun ⟨q, _, hq⟩ => by have := q.2.isLt; omega, fun h => ⟨(p.1, ⟨p.2.val + 1, h⟩), rfl, rfl⟩⟩
  rw [hc1, hc2, hc3, hc4]

lemma card_fin_pos (n : ℕ) : (Finset.univ.filter (fun i : Fin n => 0 < i.val)).card = n - 1 := by
  cases n with
  | zero => simp
  | succ m =>
    have hset : Finset.univ.filter (fun i : Fin (m + 1) => 0 < i.val) = Finset.univ.erase 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h h0 => by rw [h0, Fin.val_zero] at h; omega,
             fun h => Nat.pos_of_ne_zero (fun h0 => h (Fin.ext h0))⟩
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]

lemma card_fin_lt_pred (n : ℕ) :
    (Finset.univ.filter (fun i : Fin n => i.val + 1 < n)).card = n - 1 := by
  cases n with
  | zero => simp
  | succ m =>
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hset : Finset.univ.filter (fun i : Fin (m + 1) => i.val + 1 < m + 1) =
        Finset.univ.erase last := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      have hi := i.isLt
      exact ⟨fun h hlast => by rw [hlast] at h; dsimp [last] at h; omega, fun h => by
        by_contra hge
        exact h (Fin.ext (by dsimp [last]; omega))⟩
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin]

lemma card_gridGraph_edges (n : ℕ) [DecidableRel (gridGraph n).Adj] :
    (gridGraph n).edgeFinset.card = 2 * n * (n - 1) := by
  classical
  have hshake := (gridGraph n).sum_degrees_eq_twice_card_edges
  have hsum : ∑ p : Point n, (gridGraph n).degree p = 4 * n * (n - 1) := by
    simp only [degree_gridGraph, Finset.sum_add_distrib]
    have h1 : ∑ p : Fin n × Fin n, (if 0 < p.1.val then (1 : ℕ) else 0) = n * (n - 1) := by
      rw [Fintype.sum_prod_type_right]
      simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, card_fin_pos,
        Finset.card_univ, Fintype.card_fin]
    have h2 : ∑ p : Fin n × Fin n, (if p.1.val + 1 < n then (1 : ℕ) else 0) = n * (n - 1) := by
      rw [Fintype.sum_prod_type_right]
      simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, card_fin_lt_pred,
        Finset.card_univ, Fintype.card_fin]
    have h3 : ∑ p : Fin n × Fin n, (if 0 < p.2.val then (1 : ℕ) else 0) = n * (n - 1) := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, card_fin_pos,
        Finset.card_univ, Fintype.card_fin]
    have h4 : ∑ p : Fin n × Fin n, (if p.2.val + 1 < n then (1 : ℕ) else 0) = n * (n - 1) := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, card_fin_lt_pred,
        Finset.card_univ, Fintype.card_fin]
    rw [h1, h2, h3, h4]
    ring
  have htwice : 2 * (gridGraph n).edgeFinset.card = 2 * (2 * n * (n - 1)) := by
    rw [← hshake, hsum]; ring
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) htwice

def side1 (n : ℕ) : Finset (Point n) :=
  Finset.univ.filter (fun p => p.1.val = 0 ∧ 0 < p.2.val ∧ p.2.val + 1 < n)

def side2 (n : ℕ) : Finset (Point n) :=
  Finset.univ.filter (fun p => p.1.val + 1 = n ∧ 0 < p.2.val ∧ p.2.val + 1 < n)

def side3 (n : ℕ) : Finset (Point n) :=
  Finset.univ.filter (fun p => p.2.val = 0 ∧ 0 < p.1.val ∧ p.1.val + 1 < n)

def side4 (n : ℕ) : Finset (Point n) :=
  Finset.univ.filter (fun p => p.2.val + 1 = n ∧ 0 < p.1.val ∧ p.1.val + 1 < n)

def oddVerts (n : ℕ) : Finset (Point n) :=
  ((side1 n ∪ side2 n) ∪ side3 n) ∪ side4 n

lemma card_fin_interior (n : ℕ) (hn : 2 < n) :
    (Finset.univ.filter (fun i : Fin n => 0 < i.val ∧ i.val + 1 < n)).card = n - 2 := by
  let zero : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have hne : zero ≠ last := by intro h; have := congrArg Fin.val h; dsimp [zero, last] at this; omega
  have hset : Finset.univ.filter (fun i : Fin n => 0 < i.val ∧ i.val + 1 < n) =
      (Finset.univ.erase zero).erase last := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    have hi := i.isLt
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => by have := congrArg Fin.val h; dsimp [last] at this; omega,
             fun h => by have := congrArg Fin.val h; dsimp [zero] at this; omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.pos_of_ne_zero (fun h0 => h2 (Fin.ext (by dsimp [zero]; exact h0))), by
        by_contra hge; exact h1 (Fin.ext (by dsimp [last]; omega))⟩
  rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ last⟩),
    Finset.card_erase_of_mem (Finset.mem_univ zero), Finset.card_univ, Fintype.card_fin]
  omega

lemma card_side1 (n : ℕ) (hn : 2 < n) : (side1 n).card = n - 2 := by
  rw [← card_fin_interior n hn]
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp; simp only [side1, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.2
  · intro p hp q hq heq
    simp only [side1, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact Prod.ext (Fin.ext (hp.1.trans hq.1.symm)) heq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨(⟨0, by omega⟩, j), by simp [side1, hj], rfl⟩

lemma card_side2 (n : ℕ) (hn : 2 < n) : (side2 n).card = n - 2 := by
  rw [← card_fin_interior n hn]
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp; simp only [side2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.2
  · intro p hp q hq heq
    simp only [side2, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact Prod.ext (Fin.ext (by omega)) heq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨(⟨n - 1, by omega⟩, j), by simp [side2, hj]; omega, rfl⟩

lemma card_side3 (n : ℕ) (hn : 2 < n) : (side3 n).card = n - 2 := by
  rw [← card_fin_interior n hn]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp; simp only [side3, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.2
  · intro p hp q hq heq
    simp only [side3, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact Prod.ext heq (Fin.ext (hp.1.trans hq.1.symm))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨(i, ⟨0, by omega⟩), by simp [side3, hi], rfl⟩

lemma card_side4 (n : ℕ) (hn : 2 < n) : (side4 n).card = n - 2 := by
  rw [← card_fin_interior n hn]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp; simp only [side4, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.2
  · intro p hp q hq heq
    simp only [side4, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact Prod.ext heq (Fin.ext (by omega))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨(i, ⟨n - 1, by omega⟩), by simp [side4, hi]; omega, rfl⟩

lemma sides_disjoint12 (n : ℕ) (hn : 2 < n) : Disjoint (side1 n) (side2 n) := by
  rw [Finset.disjoint_left]; intro p h1 h2
  simp only [side1, side2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega

lemma sides_disjoint123 (n : ℕ) : Disjoint (side1 n ∪ side2 n) (side3 n) := by
  rw [Finset.disjoint_left]; intro p h12 h3
  simp only [side1, side2, side3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h12 h3
  rcases h12 with h1 | h2 <;> omega

lemma sides_disjoint1234 (n : ℕ) : Disjoint ((side1 n ∪ side2 n) ∪ side3 n) (side4 n) := by
  rw [Finset.disjoint_left]; intro p h123 h4
  simp only [side1, side2, side3, side4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h123 h4
  rcases h123 with (h1 | h2) | h3 <;> omega

lemma card_oddVerts (n : ℕ) (hn : 2 < n) : (oddVerts n).card = 4 * (n - 2) := by
  rw [oddVerts, Finset.card_union_of_disjoint (sides_disjoint1234 n),
    Finset.card_union_of_disjoint (sides_disjoint123 n),
    Finset.card_union_of_disjoint (sides_disjoint12 n hn),
    card_side1 n hn, card_side2 n hn, card_side3 n hn, card_side4 n hn]
  omega

lemma degree_eq_three_of_mem_oddVerts (n : ℕ) (hn : 2 < n) [DecidableRel (gridGraph n).Adj]
    {p : Point n} (hp : p ∈ oddVerts n) : (gridGraph n).degree p = 3 := by
  rw [degree_gridGraph]
  simp only [oddVerts, side1, side2, side3, side4, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and] at hp
  rcases hp with ((h | h) | h) | h
  · simp [h.1, h.2.1, h.2.2, show 0 + 1 < n by omega]
  · simp [show 0 < p.1.val by omega, show ¬ (p.1.val + 1 < n) by omega, h.2.1, h.2.2]
  · simp [h.1, h.2.1, h.2.2, show 0 + 1 < n by omega]
  · simp [show 0 < p.2.val by omega, show ¬ (p.2.val + 1 < n) by omega, h.2.1, h.2.2]

lemma mem_side1_of_adj {n : ℕ} (hn : 2 < n) {p q : Point n}
    (hp : p ∈ side1 n) (hq : q ∈ oddVerts n) (hadj : Adjacent p q) : q ∈ side1 n := by
  simp only [side1, side2, side3, side4, oddVerts, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and] at hp hq ⊢
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · have hq1 : q.1.val = 0 := by rw [← h1]; exact hp.1
    rcases hq with ((h | h) | h) | h <;> [exact h; omega; omega; omega]
  · have hq1 : q.1.val = 0 := by rw [← h1]; exact hp.1
    rcases hq with ((h | h) | h) | h <;> [exact h; omega; omega; omega]
  · have hq2 : q.2.val = p.2.val := congrArg Fin.val h2.symm
    rcases hq with ((h | h) | h) | h <;> omega
  · have hq2 : q.2.val = p.2.val := congrArg Fin.val h2.symm
    rcases hq with ((h | h) | h) | h <;> omega

lemma mem_side2_of_adj {n : ℕ} (hn : 2 < n) {p q : Point n}
    (hp : p ∈ side2 n) (hq : q ∈ oddVerts n) (hadj : Adjacent p q) : q ∈ side2 n := by
  simp only [side1, side2, side3, side4, oddVerts, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and] at hp hq ⊢
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · have hq1 : q.1.val = p.1.val := congrArg Fin.val h1.symm
    rcases hq with ((h | h) | h) | h <;> [omega; exact h; omega; omega]
  · have hq1 : q.1.val = p.1.val := congrArg Fin.val h1.symm
    rcases hq with ((h | h) | h) | h <;> [omega; exact h; omega; omega]
  · have hq2 : q.2.val = p.2.val := congrArg Fin.val h2.symm
    rcases hq with ((h | h) | h) | h <;> omega
  · have hq2 : q.2.val = p.2.val := congrArg Fin.val h2.symm
    rcases hq with ((h | h) | h) | h <;> omega

lemma mem_side3_of_adj {n : ℕ} (hn : 2 < n) {p q : Point n}
    (hp : p ∈ side3 n) (hq : q ∈ oddVerts n) (hadj : Adjacent p q) : q ∈ side3 n := by
  simp only [side1, side2, side3, side4, oddVerts, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and] at hp hq ⊢
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · have hq1 : q.1.val = p.1.val := congrArg Fin.val h1.symm
    rcases hq with ((h | h) | h) | h <;> omega
  · have hq1 : q.1.val = p.1.val := congrArg Fin.val h1.symm
    rcases hq with ((h | h) | h) | h <;> omega
  · have hq2 : q.2.val = p.2.val := congrArg Fin.val h2.symm
    rcases hq with ((h | h) | h) | h <;> [omega; omega; exact h; omega]
  · have hq2 : q.2.val = p.2.val := congrArg Fin.val h2.symm
    rcases hq with ((h | h) | h) | h <;> [omega; omega; exact h; omega]

lemma mem_side4_of_adj {n : ℕ} (hn : 2 < n) {p q : Point n}
    (hp : p ∈ side4 n) (hq : q ∈ oddVerts n) (hadj : Adjacent p q) : q ∈ side4 n := by
  simp only [side1, side2, side3, side4, oddVerts, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and] at hp hq ⊢
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · have hq1 : q.1.val = p.1.val := congrArg Fin.val h1.symm
    rcases hq with ((h | h) | h) | h <;> omega
  · have hq1 : q.1.val = p.1.val := congrArg Fin.val h1.symm
    rcases hq with ((h | h) | h) | h <;> omega
  · have hq2 : q.2.val = p.2.val := congrArg Fin.val h2.symm
    rcases hq with ((h | h) | h) | h <;> [omega; omega; omega; exact h]
  · have hq2 : q.2.val = p.2.val := congrArg Fin.val h2.symm
    rcases hq with ((h | h) | h) | h <;> [omega; omega; omega; exact h]

lemma side_sdiff_pos_of_odd {n : ℕ} [DecidableRel (gridGraph n).Adj]
    (hodd : ¬ Even n) (hn : 2 < n)
    (S O : Finset (Point n)) (D : Finset (Sym2 (Point n)))
    (hScard : S.card = n - 2)
    (hDsub : D ⊆ (gridGraph n).edgeFinset)
    (hOsub : O ⊆ oddVerts n)
    (hdeg_one : ∀ v ∈ O, deg D v = 1)
    (hdeg_zero : ∀ v, v ∉ O → deg D v = 0)
    (hclosed : ∀ p ∈ S, ∀ q ∈ oddVerts n, Adjacent p q → q ∈ S) :
    1 ≤ (S \ O).card := by
  classical
  let DS := D.filter (fun e => ∃ v ∈ S, v ∈ e)
  have hDS_nodiag : ∀ e ∈ DS, ¬ e.IsDiag := by
    intro e he
    have heG : e ∈ (gridGraph n).edgeFinset := hDsub (Finset.mem_filter.mp he).1
    exact (gridGraph n).not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp heG)
  have hDS_in_S : ∀ e ∈ DS, ∀ v : Point n, v ∈ e → v ∈ S := by
    intro e he v hv
    obtain ⟨heD, u, huS, hue⟩ := Finset.mem_filter.mp he
    by_cases huv : v = u
    · exact huv ▸ huS
    · have heG : e ∈ (gridGraph n).edgeSet := SimpleGraph.mem_edgeFinset.mp (hDsub heD)
      have hadj : Adjacent u v := by
        refine Sym2.ind (fun a b => ?_) e heG hue hv
        intro hab ha hb
        rw [SimpleGraph.mem_edgeSet] at hab
        rw [Sym2.mem_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl huv
        · exact hab
        · exact adjacent_symm hab
        · exact absurd rfl huv
      have hdegv : 0 < deg D v := by
        rw [deg, Finset.card_pos]
        exact ⟨e, Finset.mem_filter.mpr ⟨heD, hv⟩⟩
      have hvO : v ∈ O := by
        by_contra hnot
        have := hdeg_zero v hnot
        omega
      exact hclosed u huS v (hOsub hvO) hadj
  have hdeg_eq : ∀ v ∈ S, deg D v = deg DS v := by
    intro v hv
    simp only [deg]
    congr 1
    ext e
    simp only [DS, Finset.mem_filter]
    constructor
    · rintro ⟨heD, hve⟩; exact ⟨⟨heD, v, hv, hve⟩, hve⟩
    · rintro ⟨⟨heD, _⟩, hve⟩; exact ⟨heD, hve⟩
  have hsum_even : Even (∑ v ∈ S, deg D v) := by
    rw [Finset.sum_congr rfl hdeg_eq, sum_deg_subset_eq_two_mul S DS hDS_nodiag hDS_in_S]
    exact even_two_mul _
  have hsum_card : ∑ v ∈ S, deg D v = (S ∩ O).card := by
    have hdisj : Disjoint (S ∩ O) (S \ O) :=
      Disjoint.mono Finset.inter_subset_right (Finset.Subset.refl _) Finset.disjoint_sdiff
    have hunion : (S ∩ O) ∪ (S \ O) = S := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hsum_u : ∑ v ∈ S, deg D v = ∑ v ∈ S ∩ O, deg D v + ∑ v ∈ S \ O, deg D v := by
      conv_lhs => rw [← hunion]
      exact Finset.sum_union hdisj
    have h1 : ∑ v ∈ S ∩ O, deg D v = (S ∩ O).card := by
      have : ∀ v ∈ S ∩ O, deg D v = 1 := fun v hv => hdeg_one v (Finset.mem_inter.mp hv).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ v ∈ S \ O, deg D v = 0 := by
      refine Finset.sum_eq_zero fun v hv => hdeg_zero v (Finset.mem_sdiff.mp hv).2
    omega
  rw [hsum_card] at hsum_even
  have hpart : (S ∩ O).card + (S \ O).card = S.card := Finset.card_inter_add_card_sdiff S O
  have hSodd : Odd S.card := by
    rw [hScard]
    rcases Nat.even_or_odd n with hev | ⟨k, hk⟩
    · exact absurd hev hodd
    · exact ⟨k - 1, by omega⟩
  by_contra hlt
  have hzero : (S \ O).card = 0 := by omega
  have heq : (S ∩ O).card = S.card := by omega
  rw [heq] at hsum_even
  exact (Nat.not_odd_iff_even.mpr hsum_even) hSodd

lemma main_bound (n : ℕ) (hn : 2 < n) (m : ℕ) (hm : m ∈ lengths n) : m ≤ answer n := by
  classical
  rcases hm with ⟨vs, ⟨he, hnodup⟩, rfl⟩
  cases vs with
  | nil =>
    simp [answer]
  | cons p rest =>
    let u : Point n := p
    let w : Point n := (p :: rest).getLast (List.cons_ne_nil p rest)
    let T : Finset (Sym2 (Point n)) := (edgeList (p :: rest)).toFinset
    let G := (gridGraph n).edgeFinset
    let D : Finset (Sym2 (Point n)) := G \ T
    have hTG : T ⊆ G := by
      intro e h
      exact edgeList_subset_edges (p :: rest) he e (List.mem_toFinset.mp h)
    have hTcard : T.card = (p :: rest).length - 1 := by
      rw [List.toFinset_card_of_nodup hnodup, length_edgeList]
    have hGcard : G.card = 2 * n * (n - 1) := card_gridGraph_edges n
    have hTD : T.card + D.card = G.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTG]
    have hdeg_split : ∀ v : Point n, deg T v + deg D v = (gridGraph n).degree v := by
      intro v
      rw [← deg_edgeFinset_eq_degree v]
      simp only [deg]
      have hdisj : Disjoint (T.filter (fun e => v ∈ e)) (D.filter (fun e => v ∈ e)) :=
        Finset.disjoint_filter_filter Finset.disjoint_sdiff
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union,
        Finset.union_sdiff_of_subset hTG]
    have hT_even : ∀ v : Point n, v ≠ u → v ≠ w → Even (deg T v) := by
      intro v hvu hvw
      have hdegT : deg T v = (edgeList (p :: rest)).countP (fun e => decide (v ∈ e)) := by
        simpa [deg, T] using deg_card_eq_countP (edgeList (p :: rest)) hnodup (fun e => decide (v ∈ e))
      rw [hdegT, ← Nat.not_odd_iff_even, countP_edgeList_parity p rest he v]
      simp [u, w, hvu, hvw]
    let B : Finset (Point n) := oddVerts n \ ({u, w} : Finset (Point n))
    let O : Finset (Point n) := (oddVerts n).filter (fun v => Odd (deg D v))
    have hBO : B ⊆ O := by
      intro v hv
      simp only [B, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      refine Finset.mem_filter.mpr ⟨hv.1, ?_⟩
      have h3 := degree_eq_three_of_mem_oddVerts n hn hv.1
      have hsplit := hdeg_split v
      have hev := hT_even v hv.2.1 hv.2.2
      rcases hev with ⟨k, hk⟩
      exact ⟨1 - k, by omega⟩
    have hBcard : 4 * n - 10 ≤ B.card := by
      have hBsplit : B.card + (oddVerts n ∩ ({u, w} : Finset (Point n))).card = (oddVerts n).card :=
        Finset.card_sdiff_add_card_inter (oddVerts n) ({u, w} : Finset (Point n))
      have hle : (oddVerts n ∩ ({u, w} : Finset (Point n))).card ≤ ({u, w} : Finset (Point n)).card :=
        Finset.card_le_card Finset.inter_subset_right
      have h2 : ({u, w} : Finset (Point n)).card ≤ 2 := Finset.card_le_two
      have h3 := card_oddVerts n hn
      omega
    have hOcard_ge : 4 * n - 10 ≤ O.card := hBcard.trans (Finset.card_le_card hBO)
    have hO_pos : ∀ v ∈ O, 1 ≤ deg D v := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨k, hk⟩
      omega
    have hD_nodiag : ∀ e ∈ D, ¬ e.IsDiag := by
      intro e he
      exact (gridGraph n).not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (Finset.sdiff_subset he))
    have hsumD : ∑ v : Point n, deg D v = 2 * D.card := sum_deg_eq_two_mul D hD_nodiag
    have hO_le_sum : O.card ≤ ∑ v ∈ O, deg D v := by
      simpa using Finset.sum_le_sum hO_pos
    have hsumO_le : ∑ v ∈ O, deg D v ≤ ∑ v : Point n, deg D v :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hD_ge : 2 * n - 5 ≤ D.card := by omega
    by_cases heven : Even n
    · simp only [answer, heven, ite_true]
      rw [← hTcard]
      have hmul : 2 * n * (n - 1) = 2 * n ^ 2 - 2 * n := by
        cases n with
        | zero => omega
        | succ k => simp only [Nat.add_sub_cancel]; ring_nf; omega
      omega
    · have hD_ge_odd : 2 * n - 4 ≤ D.card := by
        by_contra hlt
        have hDeq : D.card = 2 * n - 5 := by omega
        have hOcard_eq : O.card = 4 * n - 10 := by omega
        have hsumO_eq : ∑ v ∈ O, deg D v = O.card := by omega
        have hsum_rest_zero : ∑ v ∈ Finset.univ \ O, deg D v = 0 := by
          have := Finset.sum_sdiff (Finset.subset_univ O) (f := deg D)
          omega
        have hdeg_zero : ∀ v, v ∉ O → deg D v = 0 := by
          intro v hv
          exact Finset.sum_eq_zero_iff.mp hsum_rest_zero v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
        have hdeg_one : ∀ v ∈ O, deg D v = 1 := by
          intro v hv
          have hsub : ∑ x ∈ O, (deg D x - 1) = 0 := by
            have h1 : ∀ x ∈ O, deg D x - 1 + 1 = deg D x := fun x hx => Nat.sub_add_cancel (hO_pos x hx)
            have h2 : ∑ x ∈ O, (deg D x - 1) + ∑ _x ∈ O, 1 = ∑ x ∈ O, deg D x := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl h1
            rw [Finset.sum_const, smul_eq_mul, mul_one] at h2
            omega
          have hv0 := Finset.sum_eq_zero_iff.mp hsub v hv
          have := hO_pos v hv
          omega
        have hOsub : O ⊆ oddVerts n := Finset.filter_subset _ _
        have hDsub : D ⊆ (gridGraph n).edgeFinset := Finset.sdiff_subset
        have h1 := side_sdiff_pos_of_odd heven hn (side1 n) O D (card_side1 n hn) hDsub hOsub hdeg_one hdeg_zero (fun p hp q hq h => mem_side1_of_adj hn hp hq h)
        have h2 := side_sdiff_pos_of_odd heven hn (side2 n) O D (card_side2 n hn) hDsub hOsub hdeg_one hdeg_zero (fun p hp q hq h => mem_side2_of_adj hn hp hq h)
        have h3 := side_sdiff_pos_of_odd heven hn (side3 n) O D (card_side3 n hn) hDsub hOsub hdeg_one hdeg_zero (fun p hp q hq h => mem_side3_of_adj hn hp hq h)
        have h4 := side_sdiff_pos_of_odd heven hn (side4 n) O D (card_side4 n hn) hDsub hOsub hdeg_one hdeg_zero (fun p hp q hq h => mem_side4_of_adj hn hp hq h)
        have hsdiff_card : (oddVerts n \ O).card =
            (side1 n \ O).card + (side2 n \ O).card + (side3 n \ O).card + (side4 n \ O).card := by
          have hd12 : Disjoint (side1 n \ O) (side2 n \ O) :=
            Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (sides_disjoint12 n hn)
          have hd123 : Disjoint (side1 n \ O ∪ side2 n \ O) (side3 n \ O) :=
            Disjoint.mono (Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_left)
              (Finset.sdiff_subset.trans Finset.subset_union_right))
              Finset.sdiff_subset (sides_disjoint123 n)
          have hd1234 : Disjoint ((side1 n \ O ∪ side2 n \ O) ∪ side3 n \ O) (side4 n \ O) :=
            Disjoint.mono (Finset.union_subset
              (Finset.union_subset
                ((Finset.sdiff_subset.trans Finset.subset_union_left).trans Finset.subset_union_left)
                ((Finset.sdiff_subset.trans Finset.subset_union_right).trans Finset.subset_union_left))
              (Finset.sdiff_subset.trans Finset.subset_union_right))
              Finset.sdiff_subset (sides_disjoint1234 n)
          simp only [oddVerts, Finset.union_sdiff_distrib]
          rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
            Finset.card_union_of_disjoint hd12]
        have htot : O.card + (oddVerts n \ O).card = (oddVerts n).card := by
          rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hOsub]
        have hOV := card_oddVerts n hn
        omega
      simp only [answer, heven, ite_false]
      rw [← hTcard]
      have hmul : 2 * n * (n - 1) = 2 * n ^ 2 - 2 * n := by
        cases n with
        | zero => omega
        | succ k => simp only [Nat.add_sub_cancel]; ring_nf; omega
      omega

end OMA.OeisA049486Upper

theorem OMA.solution : OMA.R_oeis_a049486_R1.H2 :=
  OMA.OeisA049486Upper.main_bound
