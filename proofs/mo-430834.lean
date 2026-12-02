import OMAStatements.S_mo_430834

/-!
The spanning subgraph uses the shuffle-q61 construction of Feldmann and
Mysliwietz (1996), DOI 10.1007/BF01184811. We use lists with the q61 bit
last. A cut removes the outgoing left shift, and each q53 body retains its
q61 edge. Gray-code moves connect words in each q8.
-/

namespace Proof_S_mo_430834

open OMA.S_mo_430834

private abbrev Z (n : ℕ) := List.replicate n false
private abbrev T (n : ℕ) := List.replicate n true

private def q4 : List Bool → Option ℕ
  | [] => none
  | true :: _ => some 0
  | false :: l => (q4 l).map Nat.succ

@[simp] private theorem q83 (j : ℕ) (u : List Bool) :
    q4 (Z j ++ true :: u) = some j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ, q4, ih]

@[simp] private theorem q84 (j : ℕ) : q4 (Z j) = none := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ, q4, ih]

private theorem q28 {l : List Bool} {j : ℕ} (h : q4 l = some j) :
    ∃ u, l = Z j ++ true :: u := by
  induction l generalizing j with
  | nil => simp [q4] at h
  | cons a l ih =>
    cases a
    · cases e : q4 l with
      | none => simp [q4, e] at h
      | some k =>
        have hj : k + 1 = j := by simpa [q4, e] using h
        obtain ⟨u, rfl⟩ := ih e
        exact ⟨u, by simp [← hj, List.replicate_succ]⟩
    · have hj : j = 0 := by simpa [q4] using h.symm
      subst j
      exact ⟨l, rfl⟩

private def q29 (l : List Bool) : Prop := l.Pairwise (fun a b => a = true ∨ b = false)

private theorem q51 (i j : ℕ) : q29 (T i ++ Z j) := by
  induction i with
  | zero =>
    simp [q29, List.pairwise_replicate]
  | succ i ih => simpa [List.replicate_succ, q29] using ih

private theorem q68 {l : List Bool} (h : q29 l) :
    ∃ i j, l = T i ++ Z j := by
  induction l with
  | nil => exact ⟨0, 0, rfl⟩
  | cons a l ih =>
    cases a
    · have hall : ∀ x ∈ l, x = false := by simpa [q29] using (List.pairwise_cons.mp h).1
      have he : l = Z l.length := List.eq_replicate_of_mem hall
      exact ⟨0, l.length + 1, by simpa [List.replicate_succ] using congrArg (false :: ·) he⟩
    · obtain ⟨i, j, rfl⟩ := ih (List.pairwise_cons.mp h).2
      exact ⟨i + 1, j, by simp [List.replicate_succ]⟩

private theorem q12 (a b c : List Bool) :
    ¬ q29 (a ++ false :: b ++ true :: c) := by
  simp [q29, List.pairwise_append]

/-- The head bit is followed by an odd run of zeros and then a one. -/
private def q31 (l : List Bool) : Prop :=
  ∃ j, q4 l.tail = some j ∧ j % 2 = 1

/-- A left shift of a word whose body satisfies `q31` has this body. -/
private def q52 (l : List Bool) : Prop :=
  ∃ j, q4 l = some j ∧ j % 2 = 1 ∧ j + 1 < l.length

private def cut (l : List Bool) : Prop :=
  q31 l.dropLast ∨ ∃ u, q29 u ∧ l = u ++ [false]

private def q53 (l : List Bool) : Prop := q31 l ∨ q52 l ∨ q29 l

@[simp] private theorem q27 (a : Bool) (j : ℕ) (u : List Bool) :
    q31 (a :: Z j ++ true :: u) ↔ j % 2 = 1 := by simp [q31]

@[simp] private theorem q75 (j : ℕ) (u : List Bool) :
    q52 (Z j ++ true :: u) ↔ j % 2 = 1 ∧ u ≠ [] := by
  simp [q52, List.length_pos_iff]

@[simp] private theorem q87 (u : List Bool) : ¬ q52 (true :: u) := by
  simp [q52, q4]

private theorem q60 {l : List Bool} (h : q31 l) :
    ∃ a j u, j % 2 = 1 ∧ l = a :: Z j ++ true :: u := by
  obtain ⟨j, hj, ho⟩ := h
  cases l with
  | nil => simp [q4] at hj
  | cons a l =>
    obtain ⟨u, hu⟩ := q28 hj
    exact ⟨a, j, u, ho, congrArg (a :: ·) hu⟩

private theorem q79 {l : List Bool} (h : q52 l) :
    ∃ j u, j % 2 = 1 ∧ u ≠ [] ∧ l = Z j ++ true :: u := by
  obtain ⟨j, hj, ho, hl⟩ := h
  obtain ⟨u, rfl⟩ := q28 hj
  exact ⟨j, u, ho, by simpa [List.length_pos_iff] using hl, rfl⟩

@[simp] private theorem q20 (u : List Bool) (b : Bool) :
    cut (u ++ [b]) ↔ q31 u ∨ (q29 u ∧ b = false) := by
  simp [cut]

private inductive q76 : List Bool → List Bool → Prop
  | shift (a : Bool) (u : List Bool) (h : ¬ cut (a :: u)) : q76 (a :: u) (u ++ [a])
  | flip (u : List Bool) (h : q53 u) : q76 (u ++ [false]) (u ++ [true])

private def H : SimpleGraph (List Bool) := SimpleGraph.fromRel q76

private abbrev q1 := H.Reachable

private theorem q88 {u v : List Bool} (h : q76 u v) : q1 u v := by
  by_cases e : u = v
  · subst v
    exact SimpleGraph.Reachable.rfl
  · exact (show H.Adj u v from (SimpleGraph.fromRel_adj _ _ _).2 ⟨e, Or.inl h⟩).reachable

private theorem left (a : Bool) (u : List Bool) (h : ¬ cut (a :: u)) :
    q1 (a :: u) (u ++ [a]) := q88 (.shift a u h)

private theorem right (a : Bool) (u : List Bool) (h : ¬ cut (a :: u)) :
    q1 (u ++ [a]) (a :: u) := (left a u h).symm

private theorem q61 (u : List Bool) (h : q53 u) (b : Bool) :
    q1 (u ++ [b]) (u ++ [!b]) := by
  cases b
  · exact q88 (.flip u h)
  · exact (q88 (.flip u h)).symm



@[simp] private theorem q6 (b : Bool) (n : ℕ) :
    List.replicate (n+1) b = List.replicate n b ++ [b] := by
  rw [List.replicate_add]
  rfl

private theorem q0 (b : Bool) (n : ℕ) :
    List.replicate (n+1) b = b :: List.replicate n b := List.replicate_succ

private theorem q7 {l : List Bool} (h : l ≠ []) :
    ∃ u b, l = u ++ [b] := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton u b _ => exact ⟨u, b, rfl⟩



private theorem q13 (a : List Bool) {j : ℕ} (hj : 0 < j) (u : List Bool) :
    ¬ q29 (a ++ Z j ++ true :: u) := by
  cases j with
  | zero => omega
  | succ j =>
    simpa only [q0, List.append_assoc] using q12 a (Z j) u

private theorem q72 (a : Bool) {j : ℕ} (hj : j % 2 = 0) (u : List Bool) (b : Bool)
    (hm : b = true ∨ ¬ q29 (a :: Z j ++ true :: u)) :
    ¬ cut ((a :: Z j ++ true :: u) ++ [b]) := by
  rw [q20, q27, not_or]
  constructor
  · omega
  · rcases hm with rfl | hm
    · simp
    · exact fun h => hm h.1

private theorem q15 (a : Bool) {j : ℕ} (hj : j % 2 = 0) (hp : 0 < j)
    (u : List Bool) (b : Bool) :
    ¬ cut ((a :: Z j ++ true :: u) ++ [b]) :=
  q72 a hj u b (Or.inr (q13 [a] hp u))

private theorem q2 (a : Bool) (u : List Bool) (b : Bool)
    (hm : b = true ∨ ¬ q29 (a :: true :: u)) : ¬ cut ((a :: true :: u) ++ [b]) :=
  q72 a (j := 0) (by decide) u b hm

private theorem q56 (a : Bool) (u : List Bool) (b : Bool)
    (hm : b = true ∨ ¬ q29 (a :: true :: u)) :
    q1 ((a :: true :: u) ++ [b]) ((true :: u) ++ [b, a]) := by
  simpa [List.append_assoc] using left a ((true :: u) ++ [b]) (q2 a u b hm)

private theorem q36 (a : Bool) {j : ℕ} (hj : j % 2 = 1)
    (u : List Bool) (b : Bool) :
    q1 ((a :: Z j ++ true :: u) ++ [b]) ((a :: Z j ++ true :: u) ++ [!b]) :=
  q61 _ (Or.inl ((q27 a j u).2 hj)) b

private theorem q19 {j : ℕ} (hj : j % 2 = 1) (u : List Bool) (hu : u ≠ []) (b : Bool) :
    q1 ((Z j ++ true :: u) ++ [b]) ((Z j ++ true :: u) ++ [!b]) :=
  q61 _ (Or.inr (Or.inl ((q75 j u).2 ⟨hj, hu⟩))) b

private theorem q43 (i j : ℕ) (b : Bool) :
    q1 ((T i ++ Z j) ++ [b]) ((T i ++ Z j) ++ [!b]) :=
  q61 _ (Or.inr (Or.inr (q51 i j))) b

private def q8 (a : Bool) (j : ℕ) (u : List Bool) (b : Bool) :=
  (a :: Z j ++ true :: u) ++ [b]

private theorem q3 (a : Bool) {j : ℕ} (hj : j % 2 = 1)
    (u : List Bool) (b c : Bool) : q1 (q8 a j u b) (q8 a j u c) := by
  cases b <;> cases c
  · rfl
  · exact q36 a hj u false
  · exact q36 a hj u true
  · rfl

/-- Flipping the last bit and flipping the bit immediately before the last
zero suffice to connect all lists of a fixed length. -/
private theorem q62 {R : List Bool → List Bool → Prop}
    (hr : ∀ u, R u u) (hs : ∀ {u v}, R u v → R v u)
    (ht : ∀ {u v w}, R u v → R v w → R u w) {k : ℕ}
    (hLast : ∀ u b, u.length + 1 = k → R (u ++ [b]) (u ++ [!b]))
    (hSkip : ∀ u b q, u.length + q + 2 = k →
      R (u ++ b :: false :: T q) (u ++ (!b) :: false :: T q))
    {u v : List Bool} (hu : u.length = k) (hv : v.length = k) : R u v := by
  induction k generalizing R u v with
  | zero =>
    simp at hu hv
    subst u
    subst v
    exact hr _
  | succ k ih =>
    obtain ⟨u', a, rfl⟩ := q7 (l := u) (by rintro rfl; simp at hu)
    obtain ⟨v', b, rfl⟩ := q7 (l := v) (by rintro rfl; simp at hv)
    have toTrue (w : List Bool) (c : Bool) (hw : w.length + 1 = k + 1) :
        R (w ++ [c]) (w ++ [true]) := by
      cases c
      · exact hLast _ _ hw
      · exact hr _
    refine ht (toTrue u' a (by simpa using hu)) (ht ?_ (hs (toTrue v' b (by simpa using hv))))
    apply ih (R := fun x y => R (x ++ [true]) (y ++ [true]))
    · exact fun _ => hr _
    · exact hs
    · exact ht
    · intro w x hx
      apply ht (hs (hLast (w ++ [x]) false (by simp; omega)))
      apply ht ?_ (hLast (w ++ [!x]) false (by simp; omega))
      simpa [List.append_assoc] using hSkip w x 0 (by omega)
    · intro w x q hx
      simpa [q6, List.append_assoc] using hSkip w x (q + 1) (by omega)
    · simpa using hu
    · simpa using hv


private theorem q57 (a : Bool) {j : ℕ} (hj : j % 2 = 1)
    (u : List Bool) (b : Bool) (ha : a = true ∨ u ≠ []) :
    q1 (q8 a j (u ++ [b]) true) (q8 a j (u ++ [!b]) true) := by
  have hp : 0 < j := by omega
  have go (c : Bool) :
      q1 (q8 a j (u ++ [c]) true) ((false :: a :: Z j ++ true :: u) ++ [c]) := by
    refine (q3 a hj _ true false).trans ?_
    have hc : ¬ cut ((false :: a :: Z j ++ true :: u) ++ [c]) := by
      cases a
      · simpa only [q0] using
          q15 false (j := j + 1) (by omega) (by omega) u c
      · exact q2 false (Z j ++ true :: u) c
          (Or.inr (q12 [] [] (Z j ++ true :: u)))
    simpa only [q8, List.append_assoc, List.cons_append] using
      right false ((a :: Z j ++ true :: u) ++ [c]) hc
  have swap :
      q1 ((false :: a :: Z j ++ true :: u) ++ [b])
        ((false :: a :: Z j ++ true :: u) ++ [!b]) := by
    cases a
    · have hu : u ≠ [] := ha.resolve_left (by decide)
      simpa only [q0] using q19 (j := j + 2) (by omega) u hu b
    · have hu : Z j ++ true :: u ≠ [] := by simp
      simpa only [q0, List.replicate_zero, List.nil_append, List.cons_append] using
        q19 (j := 1) (by decide) (Z j ++ true :: u) hu b
  exact (go b).trans (swap.trans (go (!b)).symm)

/-- q76 the trailing ones past the front of the word by right shifts. -/
private theorem q45 (a : Bool) {j : ℕ} (hj : j % 2 = 1)
    (v : List Bool) (b : Bool) (k q : ℕ) :
    q1 (T k ++ (a :: Z j ++ true :: (v ++ [b, false])) ++ T q)
      (T (q+k) ++ (a :: Z j ++ true :: (v ++ [b, false]))) := by
  induction q generalizing k with
  | zero => simp
  | succ q ih =>
    have e : T (q+1+k) = T (q+(k+1)) := congrArg T (by omega)
    rw [e]
    refine SimpleGraph.Reachable.trans ?_ (ih (k+1))
    let w := T k ++ (a :: Z j ++ true :: (v ++ [b, false])) ++ T q
    have e1 : T k ++ (a :: Z j ++ true :: (v ++ [b, false])) ++ T (q+1) = w ++ [true] := by
      simp [w, List.append_assoc]
    have e2 : T (k+1) ++ (a :: Z j ++ true :: (v ++ [b, false])) ++ T q = true :: w := by
      simp only [w, q0, List.cons_append]
    rw [e1, e2]
    apply right
    obtain ⟨r, c, hr⟩ := q7 (l := v ++ [b, false] ++ T q) (by simp)
    have ew : w = (T k ++ (a :: Z j ++ true :: r)) ++ [c] := by
      unfold w
      simp only [List.append_assoc, List.cons_append] at hr ⊢
      rw [hr]
    rw [ew, ← List.cons_append]
    cases k with
    | zero =>
      cases a
      · simpa only [q0, List.replicate_zero, List.nil_append, List.cons_append] using
          q15 true (j := j+1) (by omega) (by omega) r c
      · simpa only [List.replicate_zero, List.nil_append, List.cons_append] using
          q2 true (Z j ++ true :: r) c
            (Or.inr (q13 [true, true] (j := j) (by omega) r))
    | succ k =>
      have hm : ¬ q29 (true :: true :: T k ++ (a :: Z j ++ true :: r)) := by
        simpa only [List.cons_append, List.nil_append, List.append_assoc] using
          q13 ([true, true] ++ T k ++ [a]) (j := j) (by omega) r
      simpa only [q0, List.cons_append] using
        q2 true (T k ++ (a :: Z j ++ true :: r)) c (Or.inr hm)

private theorem q32 (a : Bool) {j : ℕ} (hj : j % 2 = 1)
    (v : List Bool) (b : Bool) (q : ℕ) :
    q1 (q8 a j (v ++ b :: false :: T q) true)
      (q8 a j (v ++ (!b) :: false :: T q) true) := by
  let p := a :: Z j ++ true :: v
  have go (c : Bool) :
      q1 (q8 a j (v ++ c :: false :: T q) true)
        ((false :: T (q+1) ++ p) ++ [c]) := by
    have h1 : q1 (q8 a j (v ++ c :: false :: T q) true)
        (T (q+1) ++ p ++ [c, false]) := by
      simpa [q8, p, List.append_assoc] using q45 a hj v c 0 (q+1)
    refine h1.trans ?_
    have hm : ¬ q29 (false :: true :: (T q ++ p)) := q12 [] [] _
    simpa only [q0, List.cons_append, List.nil_append, List.append_assoc] using
      right false ((true :: (T q ++ p)) ++ [c]) (q2 false _ c (Or.inr hm))
  have hswap :
      q1 ((false :: T (q+1) ++ p) ++ [b]) ((false :: T (q+1) ++ p) ++ [!b]) := by
    simpa only [q0, List.replicate_zero, List.nil_append, List.cons_append] using
      q19 (j := 1) (by decide) (T q ++ p) (by simp [p]) b
  exact (go b).trans (hswap.trans (go (!b)).symm)

private theorem q16 (a : Bool) {j : ℕ} (hj : j % 2 = 1)
    {u v : List Bool} (hlen : u.length = v.length)
    (ha : a = true ∨ u.length ≠ 1) (b c : Bool) :
    q1 (q8 a j u b) (q8 a j v c) := by
  refine (q3 a hj _ b true).trans
    (SimpleGraph.Reachable.trans ?_ (q3 a hj _ true c))
  apply q62 (R := fun x y => q1 (q8 a j x true) (q8 a j y true))
    (fun _ => .rfl) (fun h => h.symm) (fun h h' => h.trans h')
    (k := u.length)
  · intro w x hx
    apply q57 a hj
    rcases ha with h | h
    · exact Or.inl h
    · apply Or.inr
      rintro rfl
      simp at hx
      omega
  · intro w x q _
    exact q32 a hj w x q
  · rfl
  · exact hlen.symm



/-- The monotone bodies connect the blocks at their ends. -/
private def q11 (i j : ℕ) (b : Bool) := (T i ++ Z j) ++ [b]
private def q10 (i j : ℕ) (b : Bool) := (T i ++ Z j ++ [true]) ++ [b]

private theorem q5 (i j : ℕ) (b c : Bool) :
    q1 (q11 i j b) (q11 i j c) := by
  cases b <;> cases c
  · rfl
  · exact q43 i j false
  · exact q43 i j true
  · rfl

private theorem q63 {u : List Bool} (h : q29 u) : ¬ q31 u := by
  intro hb
  obtain ⟨a,j,r,hj,rfl⟩ := q60 hb
  exact q13 [a] (by omega : 0 < j) r h

private theorem q14 (i j : ℕ) : ¬ cut (q11 i j true) := by
  rw [q11, q20]
  simp [q63 (q51 i j)]

private theorem q21 (i j : ℕ) :
    q1 (q11 (i+1) j true) (q10 i j true) := by
  have h := q14 (i+1) j
  simp only [q11, q0, List.cons_append] at h
  simpa only [q11, q10, q0, List.cons_append, List.append_assoc, List.nil_append] using
    left true ((T i ++ Z j) ++ [true]) h

private theorem q18 (i j : ℕ) (hij : 0 < i+j) :
    q1 (q11 (i+1) (j+1) false) (q10 (i+1) j false) := by
  let u := T i ++ Z j
  have hu : u ≠ [] := by
    intro e
    have hl := congrArg List.length e
    simp [u] at hl
    omega
  have h1 : q1 (q11 (i+1) (j+1) false) ((false :: true :: u) ++ [false]) := by
    simpa only [q11, u, q0 (b := true), q6 (b := false),
      List.cons_append, List.append_assoc] using
      right false ((true :: u) ++ [false])
        (q2 false u false (Or.inr (q12 [] [] u)))
  have h2 : q1 ((false :: true :: u) ++ [false]) ((false :: true :: u) ++ [true]) := by
    simpa only [q0, List.replicate_zero, List.nil_append, List.cons_append, Bool.not_false] using
      q19 (j := 1) (by decide) u hu false
  have h3 : q1 ((false :: true :: u) ++ [true]) (q10 (i+1) j false) := by
    simpa only [q10, u, q0, List.cons_append, List.append_assoc, List.nil_append] using
      q56 false u true (Or.inl rfl)
  exact h1.trans (h2.trans h3)

private theorem q64 (a b : List Bool) {j : ℕ} (hj : 0 < j) (hb : b ≠ []) :
    ¬ cut (true :: true :: a ++ Z j ++ true :: b) := by
  obtain ⟨u,c,rfl⟩ := q7 hb
  have hm : ¬ q29 (true :: true :: a ++ Z j ++ true :: u) := by
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using
      q13 ([true,true] ++ a) hj u
  simpa only [List.cons_append, List.append_assoc] using
    q2 true (a ++ Z j ++ true :: u) c (Or.inr hm)

private theorem q48 (j : ℕ) (hj : 0 < j) (b : Bool) (i k t : ℕ) :
    q1 (T (k+(i+1)) ++ Z j ++ [true,b] ++ T t)
      (T (i+1) ++ Z j ++ [true,b] ++ T (t+k)) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hk : k+1+(i+1) = (k+(i+1))+1 := by omega
    have ht : t+(k+1) = (t+1)+k := by omega
    rw [hk, ht]
    refine SimpleGraph.Reachable.trans ?_ (ih (t+1))
    have hcut : ¬ cut (true :: (T (k+(i+1)) ++ Z j ++ [true,b] ++ T t)) := by
      rw [show k+(i+1) = (k+i)+1 by omega]
      simpa only [q0, List.cons_append, List.nil_append, List.append_assoc] using
        q64 (T (k+i)) (b :: T t) hj (by simp)
    simpa only [q0 (b := true) (n := k+(i+1)),
      q6 (b := true) (n := t), List.cons_append, List.append_assoc] using
      left true (T (k+(i+1)) ++ Z j ++ [true,b] ++ T t) hcut

private theorem q85 (i j : ℕ) (hj : 0 < j) (b : Bool) :
    q1 (q10 (i+1) j b) (true :: Z j ++ true :: b :: T i) := by
  simpa only [q10, Nat.add_zero, Nat.zero_add, List.replicate_zero,
    List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
    q0 (b := true) (n := 0)] using
    q48 j hj b 0 i 0

private theorem q25 (i j : ℕ) (hj : j % 2 = 1) (b : Bool) :
    q1 (q10 (i+2) j b) (q8 true j (b :: T i) true) := by
  simpa only [q8, q6 (b := true) (n := i), List.cons_append,
    List.append_assoc] using q85 (i+1) j (by omega) b

private theorem q23 (i j : ℕ) (hj : j % 2 = 1) (b : Bool) :
    q1 (q10 (i+1) (j+1) b) (q8 false j (b :: T i) true) := by
  refine (q85 i (j+1) (by omega) b).trans ?_
  let u := Z (j+1) ++ true :: b :: T i
  have hc : ¬ cut (true :: u) := by
    cases i with
    | zero =>
      simpa only [u, List.replicate_zero, List.cons_append, List.append_assoc, List.nil_append] using
        q15 true (j := j+1) (by omega) (by omega) [] b
    | succ i =>
      simpa only [u, q6 (b := true) (n := i), List.cons_append,
        List.append_assoc] using
        q15 true (j := j+1) (by omega) (by omega) (b :: T i) true
  simpa only [u, q8, q0 (b := false) (n := j), List.cons_append,
    List.append_assoc] using left true u hc

private theorem q73 (i j : ℕ) (h : i ≠ 0 ∨ j % 2 = 1 ∨ j = 0) :
    q1 (q10 (i+1) j false) (q10 (i+1) j true) := by
  by_cases hj0 : j = 0
  · subst j
    simpa only [q10, q11, List.replicate_zero, List.nil_append, List.append_nil,
      ← q6 (b := true) (n := i+1)] using q5 (i+2) 0 false true
  by_cases hj : j % 2 = 1
  · cases i with
    | zero =>
      simpa only [q10, q8, q0, List.replicate_zero, List.nil_append,
        List.cons_append, List.append_nil] using q3 true hj [] false true
    | succ i =>
      exact (q25 i j hj false).trans (SimpleGraph.Reachable.trans
        (q16 true hj (u := false :: T i) (v := true :: T i) (by simp)
          (Or.inl rfl) true true) (q25 i j hj true).symm)
  · have hi : i ≠ 0 := h.resolve_right (by omega)
    obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
    have hk : k % 2 = 1 := by omega
    exact (q23 i k hk false).trans (SimpleGraph.Reachable.trans
      (q16 false hk (u := false :: T i) (v := true :: T i) (by simp)
        (Or.inr (by simp [hi])) true true) (q23 i k hk true).symm)



private theorem q40 (j : ℕ) : q1 (Z (j+2)) (q10 0 j false) := by
  have h1 : q1 (Z (j+2)) (q11 0 (j+1) true) := by
    simpa only [q11, List.replicate_zero, List.nil_append,
      q6 (b := false) (n := j+1)] using q5 0 (j+1) false true
  have hc : ¬ cut (false :: (Z j ++ [true])) := by
    simpa only [q11, List.replicate_zero, List.nil_append, q0, List.cons_append] using
      q14 0 (j+1)
  exact h1.trans (by
    simpa only [q11, q10, List.replicate_zero, List.nil_append,
      q0 (b := false) (n := j), List.cons_append] using
      left false (Z j ++ [true]) hc)

private theorem q37 (k : ℕ) (b : Bool) :
    q10 0 (k+1) b = q8 false k [] b := by
  simp only [q10, q8, List.replicate_zero, List.nil_append,
    q0 (b := false) (n := k), List.cons_append]

private theorem q46 (k : ℕ) (hk : k % 2 = 1) (b : Bool) :
    q1 (q10 0 (k+2) b) (q8 false k [b] false) := by
  have hc : ¬ cut (false :: (Z (k+1) ++ [true,b])) := by
    simpa only [List.cons_append, List.append_assoc, List.nil_append] using
      q15 false (j := k+1) (by omega) (by omega) [] b
  simpa only [q10, q8, List.replicate_zero, List.nil_append, q0 (b := false),
    List.cons_append, List.append_assoc] using left false (Z (k+1) ++ [true,b]) hc

private theorem q34 (k : ℕ) (hk : k % 2 = 1) (b : Bool) :
    q1 (q8 false k [b] false) (q10 1 (k+1) b) := by
  refine (q3 false hk [b] false true).trans ?_
  have hc : ¬ cut (true :: (Z (k+1) ++ [true,b])) := by
    simpa only [List.cons_append, List.append_assoc, List.nil_append] using
      q15 true (j := k+1) (by omega) (by omega) [] b
  simpa only [q10, q8, List.replicate_zero, List.nil_append, q0 (b := false),
    q0 (b := true) (n := 0), List.cons_append, List.append_assoc] using
    right true (Z (k+1) ++ [true,b]) hc

private theorem q89 (i j : ℕ) (h : 2 ≤ i+j) :
    q1 (q11 i (j+1) false) (q11 (i+1) j false) := by
  cases i with
  | zero =>
    have h0 : q11 0 (j+1) false = Z (j+2) := by
      simpa only [q11, List.replicate_zero, List.nil_append] using
        (q6 false (j+1)).symm
    rw [h0]
    by_cases hj : j % 2 = 0
    · obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
      refine (q40 (k+1)).trans ?_
      have hf : q1 (q10 0 (k+1) false) (q10 0 (k+1) true) := by
        simp only [q37]
        exact q3 false (by omega) [] false true
      exact hf.trans ((q21 0 (k+1)).symm.trans (q5 1 (k+1) true false))
    · obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
      have hk : k % 2 = 1 := by omega
      exact (q40 (k+2)).trans ((q46 k hk false).trans
        ((q34 k hk false).trans (q18 0 (k+1) (by omega)).symm))
  | succ i =>
    by_cases he : i ≠ 0 ∨ j % 2 = 1 ∨ j = 0
    · exact (q18 i j (by omega)).trans ((q73 i j he).trans
        ((q21 (i+1) j).symm.trans (q5 (i+2) j true false)))
    · have hi : i = 0 := by omega
      subst i
      obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
      have hk : k % 2 = 1 := by omega
      exact (q5 1 (k+2) false true).trans ((q21 0 (k+2)).trans
        ((q46 k hk true).trans ((q34 k hk true).trans
        ((q21 1 (k+1)).symm.trans (q5 2 (k+1) true false)))))

private theorem q17 (i j : ℕ) (b : Bool) (hn : 4 ≤ i+j+1) :
    q1 (Z (i+j+1)) (q11 i j b) := by
  refine SimpleGraph.Reachable.trans ?_ (q5 i j false b)
  induction i generalizing j with
  | zero =>
    have e : q11 0 j false = Z (j+1) := by
      simpa only [q11, List.replicate_zero, List.nil_append] using (q6 false j).symm
    simp [e]
  | succ i ih =>
    have e : i+1+j+1 = i+(j+1)+1 := by omega
    rw [e]
    exact (ih (j+1) (by omega)).trans (q89 i j (by omega))

private theorem q58 (a : Bool) {j : ℕ} (hj : j % 2 = 1) (u : List Bool) (b : Bool)
    (hn : 4 ≤ j+u.length+3) :
    q1 (Z (j+u.length+3)) (q8 a j u b) := by
  cases a
  · cases u with
    | nil =>
      simpa only [List.length_nil, Nat.add_zero, q37] using
        (q40 (j+1)).trans ((q37 j false) ▸ q3 false hj [] false b)
    | cons c u =>
      by_cases hu : u = []
      · subst u
        have h0 : q1 (Z (j+1+3)) (q10 0 (j+2) c) := by
          cases c
          · simpa only [show j+1+3 = j+2+2 by omega] using q40 (j+2)
          · have hp := q17 1 (j+2) true (by omega)
            simpa only [show j+1+3 = 1+(j+2)+1 by omega] using
              hp.trans (q21 0 (j+2))
        exact h0.trans ((q46 j hj c).trans (q3 false hj [c] false b))
      · let i := u.length
        have hi : 0 < i := List.length_pos_iff.mpr hu
        have h0 := q17 (i+1) (j+2) false (by omega)
        have h1 := q18 i (j+1) (by omega)
        have h2 := q23 i j hj false
        have h3 := q16 false hj
          (u := false :: T i) (v := c :: u) (by simp [i])
          (Or.inr (by simp; omega)) true b
        rw [show j+(c::u).length+3 = i+1+(j+2)+1 by simp [i]; omega]
        exact h0.trans (h1.trans (h2.trans h3))
  · cases u with
    | nil =>
      have h0 := q17 1 (j+1) false (by omega)
      have h1 := q18 0 j (by omega)
      have e : q10 1 j false = q8 true j [] false := by
        simp only [q10, q8, q0 (b := true) (n := 0),
          List.replicate_zero, List.nil_append, List.cons_append]
      rw [e] at h1
      rw [show j+([] : List Bool).length+3 = 1+(j+1)+1 by simp; omega]
      exact h0.trans (h1.trans (q3 true hj [] false b))
    | cons c u =>
      let i := u.length
      have h0 := q17 (i+2) (j+1) false (by omega)
      have h1 := q18 (i+1) j (by omega)
      have h2 := q25 i j hj false
      have h3 := q16 true hj
        (u := false :: T i) (v := c :: u) (by simp [i]) (Or.inl rfl) true b
      rw [show j+(c::u).length+3 = i+2+(j+1)+1 by simp [i]; omega]
      exact h0.trans (h1.trans (h2.trans h3))


private theorem q30 {u v : List Bool} (h : q76 u v) :
    (∃ a w, u = a :: w ∧ v = w ++ [a] ∧ ¬ cut u) ∨
    (∃ w, u = w ++ [false] ∧ v = w ++ [true] ∧ q53 w) := by
  cases h with
  | shift a w hc => exact Or.inl ⟨a, w, rfl, rfl, hc⟩
  | flip w h => exact Or.inr ⟨w, rfl, rfl, h⟩

private theorem q77 {u v : List Bool} (h : H.Adj u v) : u.length = v.length := by
  have same {u v} (m : q76 u v) : List.length u = List.length v := by
    cases m <;> simp
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with m | m
  · exact same m
  · exact (same m).symm

private theorem q38 {u v : List Bool} (p : H.Walk u v)
    {w : List Bool} (hw : w ∈ p.support) : w.length = u.length := by
  induction p with
  | nil => exact congrArg List.length (List.mem_singleton.mp hw)
  | cons h p ih =>
    rcases List.mem_cons.mp hw with e | hm
    · rw [e]
    · exact (ih hm).trans (q77 h).symm

private theorem q65 {w : List Bool} (h : true ∈ w) : ∃ j, q4 w = some j := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    cases a
    · have h' : true ∈ w := by simpa using h
      obtain ⟨j,hj⟩ := ih h'
      exact ⟨j+1, by simp [q4, hj]⟩
    · exact ⟨0, rfl⟩

/-- In a mixed word, rotate an occurrence of zero followed by one to the
second and third positions. The resulting word has a cut. -/
private theorem q39 {w : List Bool} (hn : 4 ≤ w.length)
    (hz : false ∈ w) (ht : true ∈ w) :
    ∃ i, cut (w.rotate i) := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hz
  have ha : List.IsRotated (p ++ false :: q) (false :: q ++ p) :=
    ⟨p.length, by simpa only [List.cons_append] using
      List.rotate_append_length_eq p (false :: q)⟩
  have hb : true ∈ false :: q ++ p := by
    simpa [List.mem_append, or_comm] using ht
  obtain ⟨j,hj⟩ := q65 hb
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp [q4] at hj
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
  obtain ⟨u,hu⟩ := q28 hj
  have hb' : List.IsRotated (false :: q ++ p) (false :: true :: (u ++ Z k)) := by
    refine ⟨k, ?_⟩
    rw [hu]
    simpa only [q6 (b := false) (n := k), List.append_assoc, List.cons_append,
      List.nil_append, List.length_replicate] using List.rotate_append_length_eq (Z k) (false :: true :: u)
  generalize eu : u ++ Z k = v at hb'
  have hlen : 2 ≤ v.length := by
    obtain ⟨i,hi⟩ := ha.trans hb'
    have e := congrArg List.length hi
    simp only [List.length_rotate, List.length_append, List.length_cons] at e hn
    omega
  obtain ⟨s,c,hs⟩ := q7 (l := v) (by rintro rfl; simp at hlen)
  rw [hs] at hb' hlen
  obtain ⟨r,b,rfl⟩ := q7 (l := s) (by rintro rfl; simp at hlen)
  have hc : List.IsRotated (false :: true :: (r ++ [b]) ++ [c])
      ((c :: false :: true :: r) ++ [b]) := by
    refine ⟨(false :: true :: (r ++ [b])).length, ?_⟩
    simpa only [List.cons_append, List.nil_append] using
      List.rotate_append_length_eq (false :: true :: (r ++ [b])) [c]
  obtain ⟨i,hi⟩ := ha.trans (hb'.trans hc)
  refine ⟨i, ?_⟩
  rw [hi, q20]
  exact Or.inl ((q27 c 1 r).2 (by decide))

private theorem q80 {w : List Bool} {i : ℕ} (h : cut (w.rotate i)) :
    ∃ u, q1 w u ∧ cut u := by
  induction i generalizing w with
  | zero => exact ⟨w, .rfl, by simpa using h⟩
  | succ i ih =>
    by_cases hw : cut w
    · exact ⟨w, .rfl, hw⟩
    · have hrot : q1 w (w.rotate 1) := by
        cases w with
        | nil => simp
        | cons a u => simpa using left a u hw
      have h' : cut ((w.rotate 1).rotate i) := by
        simpa only [List.rotate_rotate, Nat.add_comm 1 i] using h
      obtain ⟨u, hu, hc⟩ := ih h'
      exact ⟨u,hrot.trans hu,hc⟩

private theorem q66 {l : List Bool} (hl : 4 ≤ l.length) (h : cut l) :
    q1 (Z l.length) l := by
  obtain ⟨u,b,rfl⟩ := q7 (l := l) (by rintro rfl; simp at hl)
  rcases (q20 _ _).mp h with hf | ⟨hp,_⟩
  · obtain ⟨a,j,v,hj,rfl⟩ := q60 hf
    have he : ((a :: Z j ++ true :: v) ++ [b]).length = j+v.length+3 := by simp; omega
    rw [he] at hl ⊢
    exact q58 a hj v b hl
  · obtain ⟨i,j,rfl⟩ := q68 hp
    simpa only [q11, List.length_append, List.length_replicate, List.length_singleton] using
      q17 i j b (by simpa only [List.length_append, List.length_replicate,
        List.length_singleton] using hl)

private theorem q33 (n : ℕ) (hn : 4 ≤ n) : q1 (Z n) (T n) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  simpa only [q11, List.replicate_zero, List.append_nil, Nat.add_zero,
    ← q6 (b := true) (n := k)] using q17 k 0 true (by omega)

private theorem q59 {w : List Bool} (hn : 4 ≤ w.length) :
    q1 (Z w.length) w := by
  by_cases hz : false ∈ w
  · by_cases ht : true ∈ w
    · obtain ⟨i,hi⟩ := q39 hn hz ht
      obtain ⟨u,⟨p⟩,hc⟩ := q80 hi
      have he : u.length = w.length := q38 p p.end_mem_support
      have r := q66 (he.symm ▸ hn) hc
      exact (he ▸ r).trans p.reachable.symm
    · have he : w = Z w.length := List.eq_replicate_of_mem (by
        intro x hx
        cases x
        · rfl
        · exact (ht hx).elim)
      conv_rhs => rw [he]
  · have he : w = T w.length := List.eq_replicate_of_mem (by
      intro x hx
      cases x
      · exact (hz hx).elim
      · rfl)
    conv_rhs => rw [he]
    exact q33 w.length hn

private theorem q49 {u v : List Bool} {b c : Bool} (h : u ++ [b] = v ++ [c]) :
    u = v ∧ b = c := by
  rcases List.append_inj' h (by simp) with ⟨e, f⟩
  exact ⟨e, by simpa using f⟩

private theorem q22 {u v : List Bool} {b : Bool} (h : H.Adj (u ++ [b]) v) :
    (v = (u ++ [b]).rotate 1 ∧ ¬ cut (u ++ [b])) ∨
    (v = b :: u ∧ ¬ cut (b :: u)) ∨
    (v = u ++ [!b] ∧ q53 u) := by
  rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_,h | h⟩
  · rcases q30 h with ⟨a,w,e,g,hc⟩ | ⟨w,e,g,ha⟩
    · exact Or.inl ⟨by rw [e,g]; simp, hc⟩
    · obtain ⟨rfl,rfl⟩ := q49 e
      exact Or.inr (Or.inr ⟨g,ha⟩)
  · rcases q30 h with ⟨a,w,e,g,hc⟩ | ⟨w,e,g,ha⟩
    · obtain ⟨rfl,rfl⟩ := q49 g
      exact Or.inr (Or.inl ⟨e, e ▸ hc⟩)
    · obtain ⟨rfl,rfl⟩ := q49 g
      exact Or.inr (Or.inr ⟨e,ha⟩)

private theorem q41 {u : List Bool} {b : Bool} (h : q53 u) :
    cut (u ++ [b]) ∨ cut (b :: u) ∨ b :: u = u ++ [b] := by
  rcases h with hf | hb | hm
  · exact Or.inl ((q20 _ _).2 (Or.inl hf))
  · obtain ⟨j,v,hj,hv,rfl⟩ := q79 hb
    obtain ⟨r,c,rfl⟩ := q7 hv
    right
    left
    have hc := (q20 (b :: Z j ++ true :: r) c).2
      (Or.inl ((q27 b j r).2 hj))
    simpa only [List.cons_append, List.append_assoc] using hc
  · cases b
    · exact Or.inl ((q20 _ _).2 (Or.inr ⟨hm,rfl⟩))
    · obtain ⟨i,j,rfl⟩ := q68 hm
      cases j with
      | zero =>
        right
        right
        simp only [List.replicate_zero, List.append_nil]
        rw [← q0, ← q6]
      | succ j =>
        right
        left
        have hc := (q20 (T (i+1) ++ Z j) false).2 (Or.inr ⟨q51 (i+1) j,rfl⟩)
        simpa only [q0 (b := true) (n := i), q6 (b := false) (n := j),
          List.cons_append, List.append_assoc] using hc

private theorem q78 (x : List Bool) :
    ∃ u v, ∀ w, H.Adj x w → w = u ∨ w = v := by
  by_cases hx : x = []
  · subst x
    refine ⟨[],[],fun w hw => ?_⟩
    rcases (SimpleGraph.fromRel_adj _ _ _).mp hw with ⟨_,h | h⟩
    · rcases q30 h with ⟨a,l,e,_,_⟩ | ⟨l,e,_,_⟩ <;> simp at e
    · rcases q30 h with ⟨a,l,_,e,_⟩ | ⟨l,_,e,_⟩ <;> simp at e
  · obtain ⟨l,b,rfl⟩ := q7 hx
    by_cases ha : q53 l
    · rcases q41 (b := b) ha with hc | hc | he
      · refine ⟨b :: l,l ++ [!b],fun w hw => ?_⟩
        rcases q22 hw with ⟨_,hn⟩ | ⟨e,_⟩ | ⟨e,_⟩
        · exact (hn hc).elim
        · exact Or.inl e
        · exact Or.inr e
      · refine ⟨(l ++ [b]).rotate 1,l ++ [!b],fun w hw => ?_⟩
        rcases q22 hw with ⟨e,_⟩ | ⟨_,hn⟩ | ⟨e,_⟩
        · exact Or.inl e
        · exact (hn hc).elim
        · exact Or.inr e
      · refine ⟨(l ++ [b]).rotate 1,l ++ [!b],fun w hw => ?_⟩
        rcases q22 hw with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩
        · exact Or.inl e
        · exact (hw.ne (e.trans he).symm).elim
        · exact Or.inr e
    · refine ⟨(l ++ [b]).rotate 1,b :: l,fun w hw => ?_⟩
      rcases q22 hw with ⟨e,_⟩ | ⟨e,_⟩ | ⟨_,h⟩
      · exact Or.inl e
      · exact Or.inr e
      · exact (ha h).elim

private theorem q81 {x u v w : List Bool}
    (hu : H.Adj x u) (hv : H.Adj x v) (hw : H.Adj x w) : u = v ∨ u = w ∨ v = w := by
  obtain ⟨a,b,h⟩ := q78 x
  rcases h u hu with rfl | rfl <;> rcases h v hv with rfl | rfl <;>
    rcases h w hw with rfl | rfl <;> simp

private theorem q24 (b : Bool) (n : ℕ) {w : List Bool}
    (h : H.Adj (List.replicate (n+1) b) w) : w = List.replicate n b ++ [!b] := by
  have hh : H.Adj (List.replicate n b ++ [b]) w := q6 b n ▸ h
  rcases q22 hh with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩
  · have he : w = List.replicate (n+1) b := by
      simpa only [← q6, List.rotate_replicate] using e
    exact (h.ne he.symm).elim
  · have he : w = List.replicate (n+1) b := by
      simpa only [← q0] using e
    exact (h.ne he.symm).elim
  · exact e



private theorem q42 (a b : Bool) : q1 (Z 2) [a,b] := by
  have h01 : q1 (Z 2) [false,true] := q5 0 1 false true
  have h10 : q1 (Z 2) [true,false] := h01.trans (left false [true] (q14 0 1))
  have h11 : q1 (Z 2) [true,true] := h10.trans (q5 1 0 false true)
  cases a <;> cases b
  · rfl
  · exact h01
  · exact h10
  · exact h11

private theorem q35 (a b c : Bool) : q1 (Z 3) [a,b,c] := by
  have h001 : q1 (Z 3) [false,false,true] := q5 0 2 false true
  have h010 : q1 (Z 3) [false,true,false] :=
    h001.trans (left false [false,true] (q14 0 2))
  have h010' (d : Bool) : ¬ cut ([false,true] ++ [d]) :=
    q2 false [] d (Or.inr (q12 [] [] []))
  have h100 : q1 (Z 3) [true,false,false] := h010.trans (left false [true,false] (h010' false))
  have h101 : q1 (Z 3) [true,false,true] := h100.trans (q5 1 1 false true)
  have h011 : q1 (Z 3) [false,true,true] := h101.trans (left true [false,true] (q14 1 1))
  have h110 : q1 (Z 3) [true,true,false] := h011.trans (left false [true,true] (h010' true))
  have h111 : q1 (Z 3) [true,true,true] := h110.trans (q5 2 0 false true)
  cases a <;> cases b <;> cases c
  · rfl
  · exact h001
  · exact h010
  · exact h011
  · exact h100
  · exact h101
  · exact h110
  · exact h111

private theorem q44 (w : List Bool) (h : 2 ≤ w.length) :
    q1 (Z w.length) w := by
  by_cases hl : 4 ≤ w.length
  · exact q59 hl
  · rcases w with _ | ⟨a,_ | ⟨b,_ | ⟨c,w⟩⟩⟩
    · simp at h
    · simp at h
    · exact q42 a b
    · have hw : w = [] := by
        simp only [List.length_cons] at hl
        exact List.length_eq_zero_iff.mp (by omega)
      subst w
      exact q35 a b c

/-- A path between the two constant words is closed under adjacency. The
endpoints have at most one neighbor and each interior vertex already has two. -/
private theorem q70 {n : ℕ} (hn : 1 < n) {p : H.Walk (Z n) (T n)}
    (hp : p.IsPath) (w : List Bool) (hw : w.length = n) : w ∈ p.support := by
  have hEnds : Z n ≠ T n := by
    intro e
    obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    simp only [q0, List.cons.injEq, Bool.false_eq_true, false_and] at e
  have hLen : 0 < p.length := Nat.pos_of_ne_zero fun h =>
    hEnds (SimpleGraph.Walk.eq_of_length_eq_zero h)
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  have closed : ∀ {x y : List Bool}, x ∈ p.support → H.Adj x y → y ∈ p.support := by
    intro x y hx hxy
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    have hi' : i ≤ p.length := by rw [p.length_support] at hi; omega
    rw [p.support_getElem_eq_getVert] at hxy
    by_cases h0 : i = 0
    · subst i
      rw [p.getVert_zero] at hxy
      have hd := p.adj_getVert_succ (i := 0) hLen
      rw [p.getVert_zero] at hd
      have e : y = p.getVert 1 := (q24 false k hxy).trans (q24 false k hd).symm
      rw [e]
      exact p.getVert_mem_support _
    · have hPrev := p.adj_getVert_succ (i := i-1) (by omega)
      rw [show i-1+1 = i by omega] at hPrev
      by_cases he : i = p.length
      · rw [he, p.getVert_length] at hxy hPrev
        have e := (q24 true k hxy).trans (q24 true k hPrev.symm).symm
        rw [e]
        exact p.getVert_mem_support _
      · have hNext := p.adj_getVert_succ (i := i) (by omega)
        rcases q81 hPrev.symm hNext hxy with h | h | h
        · have h' := hp.getVert_injOn (by show i-1 ≤ p.length; omega)
            (by show i+1 ≤ p.length; omega) h
          omega
        · rw [← h]; exact p.getVert_mem_support _
        · rw [← h]; exact p.getVert_mem_support _
  have propagate {x y : List Bool} (q : H.Walk x y) :
      x ∈ p.support → y ∈ p.support := by
    induction q with
    | nil => exact id
    | cons e q ih =>
      intro hx
      exact ih (closed hx e)
  have hr : q1 (Z (k+1)) w := hw ▸ q44 w (by omega)
  obtain ⟨q⟩ := hr
  exact propagate q p.start_mem_support

/-- q76 coordinate zero to the end so that q61 acts on the last bit. -/
private def q9 {n : ℕ} (x : Fin n → Bool) : List Bool :=
  (List.ofFn x).rotate 1

@[simp] private theorem q67 {n : ℕ} (x : Fin n → Bool) :
    (q9 x).length = n := by simp [q9]

private theorem q47 {n : ℕ} : Function.Injective (@q9 n) :=
  (List.rotate_injective 1).comp List.ofFn_injective

private theorem q54 {n : ℕ} (hn : 0 < n) (w : List Bool) (h : w.length = n) :
    ∃ x : Fin n → Bool, q9 x = w := by
  have surj {z : List Bool} {m : ℕ} (hz : z.length = m) :
      ∃ x : Fin m → Bool, List.ofFn x = z := by
    subst m
    exact ⟨z.get, List.ofFn_get z⟩
  obtain ⟨x,hx⟩ : ∃ x : Fin n → Bool, List.ofFn x = w.rotate (n-1) :=
    surj (by simpa using h)
  exact ⟨x, by
    rw [q9, hx, List.rotate_rotate, Nat.sub_add_cancel (by omega : 1 ≤ n),
      ← h, List.rotate_length]⟩

private theorem q82 {n : ℕ} (x : Fin n → Bool) :
    List.ofFn (rotL n x) = (List.ofFn x).rotate 1 := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_ofFn, List.getElem_rotate, List.length_ofFn, rotL, Function.comp_apply]
    congr 1
    apply Fin.ext
    have hiN : i < n := by simpa using hi
    have : NeZero n := ⟨by omega⟩
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

private theorem q74 {n : ℕ} (x : Fin n → Bool) :
    q9 (rotL n x) = (q9 x).rotate 1 := by
  simp only [q9, q82]

private theorem q55 {n : ℕ} (x : Fin (n+1) → Bool) :
    q9 x = List.ofFn (fun i : Fin n => x i.succ) ++ [x 0] ∧
      q9 (flip0 (n+1) x) = List.ofFn (fun i : Fin n => x i.succ) ++ [!(x 0)] := by
  constructor
  · rw [q9, List.ofFn_succ, List.rotate_cons_succ, List.rotate_zero]
  · rw [q9, List.ofFn_succ, List.rotate_cons_succ, List.rotate_zero]
    simp [flip0]

private theorem q69 {n : ℕ} (hn : 0 < n) {x y : Fin n → Bool}
    (h : q76 (q9 x) (q9 y)) :
    y = rotL n x ∨ y = flip0 n x := by
  rcases q30 h with ⟨a,w,ex,ey,_⟩ | ⟨w,ex,ey,_⟩
  · left
    apply q47
    rw [q74, ex, ey]
    simp
  · right
    apply q47
    obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    obtain ⟨e, f⟩ := q49 ((q55 x).1.symm.trans ex)
    rw [ey, (q55 x).2, e, f]
    rfl

private theorem q86 {n : ℕ} (hn : 0 < n) {x y : Fin n → Bool}
    (h : H.Adj (q9 x) (q9 y)) : (G n).Adj x y := by
  rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨hne,m | m⟩
  · refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun e => hne (congrArg q9 e), Or.inl ?_⟩
    exact (q69 hn m).imp_right Or.inr
  · refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun e => hne (congrArg q9 e), Or.inr ?_⟩
    exact (q69 hn m).imp_right Or.inr

private noncomputable def q71 {n : ℕ} (hn : 0 < n)
    (w : {l : List Bool // l.length = n}) : Fin n → Bool :=
  (q54 hn w.val w.property).choose

@[simp] private theorem q26 {n : ℕ} (hn : 0 < n)
    (w : {l : List Bool // l.length = n}) : q9 (q71 hn w) = w.val :=
  (q54 hn w.val w.property).choose_spec

private theorem q50 {n : ℕ} (hn : 0 < n) : Function.Bijective (q71 hn) := by
  constructor
  · intro u v h
    apply Subtype.ext
    simpa only [q26] using congrArg q9 h
  · intro x
    use ⟨q9 x, q67 x⟩
    apply q47
    rw [q26]

private noncomputable def toG {n : ℕ} (hn : 0 < n) :
    H.induce {l | l.length = n} →g G n where
  toFun := q71 hn
  map_rel' {u v} huv := q86 hn (by
    simpa only [q26] using (SimpleGraph.induce_adj.mp huv))

private theorem hamiltonian (n : ℕ) (hn : 1 < n) :
    ∃ (a b : Fin n → Bool) (p : (G n).Walk a b), p.IsHamiltonian := by
  classical
  have hr : q1 (Z n) (T n) := by
    have h := q44 (T n) (by simp; omega)
    simpa using h
  obtain ⟨p,hp⟩ := hr.exists_isPath
  have hl : ∀ x ∈ p.support, x ∈ ({l : List Bool | l.length = n} : Set (List Bool)) := by
    intro x hx
    simpa using q38 p hx
  let q := p.induce {l : List Bool | l.length = n} hl
  have hqPath : q.IsPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    simp only [q, SimpleGraph.Walk.support_induce]
    apply List.Nodup.of_map Subtype.val
    simpa only [List.attachWith_map_subtype_val] using hp.support_nodup
  have hq : q.IsHamiltonian := by
    apply hqPath.isHamiltonian_of_mem
    intro w
    simp only [q, SimpleGraph.Walk.support_induce, List.mem_attachWith]
    exact q70 hn hp w.val w.property
  have hpos : 0 < n := by omega
  exact ⟨_, _, q.map (toG hpos), hq.map (toG hpos) (q50 hpos)⟩

end Proof_S_mo_430834

theorem OMA.solution : type_of% @OMA.S_mo_430834.main := by
  exact Proof_S_mo_430834.hamiltonian
