import OMAReductions.R_oeis_a323831_R1

namespace A323831Bridge

/-- Keep each digit whose two neighbors differ from it. The neighbors just
outside the list are supplied separately. -/
def scan (left : Option ℕ) (w : List ℕ) (right : Option ℕ) : List ℕ :=
  match w with
  | [] => []
  | a :: rest =>
    let next := rest.head?.or right
    let kept := scan (some a) rest right
    if left = some a ∨ next = some a then kept else a :: kept

theorem scan_append (left right : Option ℕ) (u v : List ℕ) :
    scan left (u ++ v) right =
      scan left u (v.head?.or right) ++ scan (u.getLast?.or left) v right := by
  induction u generalizing left with
  | nil => simp [scan, Option.or]
  | cons a u ih =>
    cases u with
    | nil =>
      simp only [List.cons_append, List.nil_append, scan, List.head?_nil,
        Option.none_or, List.getLast?_singleton, Option.some_or]
      split <;> rename_i h <;> simp only [h, if_true, if_false, List.nil_append, List.cons_append]
    | cons b u =>
      rw [List.cons_append, scan.eq_2 left right a, scan.eq_2 left (v.head?.or right) a, ih]
      simp only [List.cons_append, List.head?_cons, Option.some_or, List.getLast?_cons_cons]
      have same : (b :: u).getLast?.or (some a) = (b :: u).getLast?.or left := by
        cases e : (b :: u).getLast? <;> simp_all
      rw [same]
      let p := scan (some a) (b :: u) (v.head?.or right)
      let q := scan ((b :: u).getLast?.or left) v right
      change (if left = some a ∨ some b = some a then p ++ q else a :: (p ++ q)) =
        (if left = some a ∨ some b = some a then p else a :: p) ++ q
      by_cases h : left = some a ∨ some b = some a
      · simp only [if_pos h]
      · simp only [if_neg h, List.cons_append]

theorem scan_sublist (left right : Option ℕ) (u : List ℕ) :
    (scan left u right).Sublist u := by
  induction u generalizing left with
  | nil => simp [scan]
  | cons a u ih =>
    rw [scan]
    split
    · exact (ih (some a)).cons a
    · exact (ih (some a)).cons_cons a

def LastSingleton (u : List ℕ) (a : ℕ) : Prop :=
  ∃ r, u = r ++ [a] ∧ r.getLast? ≠ some a

theorem scan_change_right (left right : Option ℕ) (u : List ℕ) :
    scan left u right = scan left u none ∨
      ∃ v a, scan left u none = v ++ [a] ∧ LastSingleton u a ∧
        right = some a ∧ scan left u right = v := by
  induction u using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton u a ih =>
    rw [scan_append, scan_append]
    simp only [List.head?_cons, Option.some_or, scan, List.head?_nil, Option.or_none,
      Option.none_or]
    by_cases h : u.getLast?.or left = some a
    · left
      simp [h]
    · by_cases hr : right = some a
      · right
        refine ⟨scan left u (some a), a, ?_⟩
        have hs : u.getLast? ≠ some a := fun e => h (by simp [e])
        simp [h, hr, LastSingleton, hs]
      · left
        simp [h, hr]

def localPass (u : List ℕ) : List ℕ := scan none u none

theorem fixed_prefix {u v : List ℕ} (pref : u <+: v) (hv : localPass v = v) :
    localPass u = u := by
  obtain ⟨w, rfl⟩ := pref
  unfold localPass at *
  rw [scan_append] at hv
  have sizes := congrArg List.length hv
  simp only [List.length_append] at sizes
  have le₁ := (scan_sublist none (w.head?.or none) u).length_le
  have le₂ := (scan_sublist (u.getLast?.or none) none w).length_le
  have l := (scan_sublist none none u).length_le
  rcases scan_change_right none (w.head?.or none) u with h | ⟨v, a, h₁, _, _, h₂⟩
  · rw [h] at sizes
    exact (scan_sublist none none u).eq_of_length (by omega)
  · rw [h₂] at sizes
    rw [h₁] at l
    simp at l
    omega

/-- When the global word is fixed, its outside prefix is fixed locally. When
the global word takes a pass, the tracked prefix follows either the local
pass or the branch that deletes its last surviving digit. -/
theorem prefix_step (u v : List ℕ) :
    ∃ u' v', localPass (u ++ v) = u' ++ v' ∧
      (u' = localPass u ∨
        ∃ a, localPass u = u' ++ [a] ∧ LastSingleton u a ∧ v.head? = some a) := by
  unfold localPass
  rw [scan_append]
  have h := scan_change_right none (v.head?.or none) u
  rcases h with h | ⟨w, a, h₁, h₂, h₃, h₄⟩
  · exact ⟨_, _, rfl, Or.inl h⟩
  · refine ⟨_, _, rfl, Or.inr ⟨a, ?_, h₂, ?_⟩⟩
    · rw [h₄, h₁]
    · simpa only [Option.or_none] using h₃

/-- The boundary-drop move is allowed only if the last position survives the
local pass. This is the consequence of boundarySingle used by the trace. -/
def BoundaryMove (u v : List ℕ) : Prop :=
  v = localPass u ∨ ∃ a, localPass u = v ++ [a] ∧ LastSingleton u a

/-- Recursive calls in strip before the first locally stable word. -/
inductive StripTerminal : List ℕ → List ℕ → Prop
  | stop {u} : localPass u = u → StripTerminal u u
  | next {u v w} : localPass u ≠ u → BoundaryMove u v →
      StripTerminal v w → StripTerminal u w

/-- The completed global run ends with a prefix of a local terminal. This
includes further erosion from the interior after local stabilization. -/
theorem trace_terminal (x : ℕ → List ℕ)
    (step : ∀ i, BoundaryMove (x i) (x (i + 1)))
    (n : ℕ) (last : localPass (x n) = x n) :
    ∃ w, StripTerminal (x 0) w ∧ x n <+: w := by
  have stable_step {u v : List ℕ} (h : localPass u = u) (move : BoundaryMove u v) :
      v <+: u := by
    rcases move with eq | ⟨a, eq, _⟩
    · rw [h] at eq
      subst v
      exact List.prefix_rfl
    · exact ⟨[a], eq.symm.trans h⟩
  have persist {i : ℕ} (stable : localPass (x i) = x i) :
      ∀ j, x (i + j) <+: x i := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have p := stable_step (fixed_prefix ih stable) (step (i + j))
      exact (show x (i + (j + 1)) <+: x (i+j) by simpa [Nat.add_assoc] using p).trans ih
  have aux : ∀ m i, localPass (x (i + m)) = x (i + m) →
      ∃ w, StripTerminal (x i) w ∧ x (i + m) <+: w := by
    intro m
    induction m with
    | zero =>
      intro i h
      exact ⟨x i, .stop (by simpa using h), by simp⟩
    | succ m ih =>
      intro i h
      by_cases stable : localPass (x i) = x i
      · exact ⟨x i, .stop stable, persist stable (m+1)⟩
      · rw [show i + (m + 1) = i + 1 + m by omega] at h ⊢
        obtain ⟨w, hw, pw⟩ := ih (i + 1) h
        exact ⟨w, .next stable (step i) hw, pw⟩
  simpa using aux n 0 (by simpa using last)

/-- Reversal interchanges the two exterior neighbors and reverses the survivors. -/
theorem scan_reverse (left right : Option ℕ) (u : List ℕ) :
    scan right u.reverse left = (scan left u right).reverse := by
  induction u generalizing left right with
  | nil => simp [scan]
  | cons a u ih =>
    rw [List.reverse_cons, scan_append]
    simp only [List.head?_cons, Option.some_or, List.getLast?_reverse]
    rw [ih (some a) right, scan.eq_2 left right a, scan.eq_2 (u.head?.or right) left a]
    simp only [List.head?_nil, Option.none_or, scan.eq_1]
    by_cases h : left = some a ∨ u.head?.or right = some a
    · rw [if_pos h, if_pos (or_comm.mp h), List.append_nil]
    · rw [if_neg h, if_neg (fun hh => h (or_comm.mp hh)), List.reverse_cons]

/-- The indexed presentation uses the same tests as the neighbor scan. -/
def indexedPass (left right : Option ℕ) (u : List ℕ) : List ℕ :=
  ((List.range u.length).filter fun i => decide (
    (if i = 0 then left ≠ some (u.getD i 0) else u.getD (i - 1) 0 ≠ u.getD i 0) ∧
    (if i + 1 = u.length then right ≠ some (u.getD i 0) else u.getD (i + 1) 0 ≠ u.getD i 0)
  )).map fun i => u.getD i 0

theorem indexedPass_cons (left right : Option ℕ) (a : ℕ) (u : List ℕ) :
    indexedPass left right (a :: u) =
      if left = some a ∨ u.head?.or right = some a then indexedPass (some a) right u
      else a :: indexedPass (some a) right u := by
  have prev (i : ℕ) :
      ((a :: u).getD i 0 ≠ u.getD i 0) =
        (if i = 0 then some a ≠ some (u.getD i 0) else u.getD (i - 1) 0 ≠ u.getD i 0) := by
    cases i <;> simp [List.getD]
  have first :
      (if 0 = u.length then right ≠ some a else u.getD 0 0 ≠ a) =
        (u.head?.or right ≠ some a) := by
    cases u <;> simp [List.getD]
  unfold indexedPass
  simp only [List.length_cons, List.range_succ_eq_map (n := u.length),
    List.filter_cons, List.filter_map, List.getD_cons_zero, List.getD_cons_succ,
    first, Function.comp_def, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel,
    Nat.succ_eq_add_one, Nat.add_left_inj, prev, ite_true]
  by_cases h : left = some a ∨ u.head?.or right = some a
  · have hn : ¬(left ≠ some a ∧ u.head?.or right ≠ some a) := by tauto
    rw [if_pos h, if_neg (fun hh => hn (of_decide_eq_true hh)), List.map_map]
    rfl
  · have hp : left ≠ some a ∧ u.head?.or right ≠ some a := not_or.mp h
    rw [if_neg h, if_pos (decide_eq_true hp), List.map_cons, List.map_map]
    rfl

theorem indexedPass_eq_scan (left right : Option ℕ) (u : List ℕ) :
    indexedPass left right u = scan left u right := by
  induction u generalizing left with
  | nil => simp [indexedPass, scan]
  | cons a u ih =>
    rw [indexedPass_cons, scan.eq_2 left right a, ih]

end A323831Bridge

namespace A323831Bridge

/-- The two window recurrences supply lower bounds along actual large transitions. -/
theorem block_descent {X H C : Type*}
    (x : ℕ → X) (len : X → ℕ) (head : X → H) (tail : X → C)
    (vh : ℕ → H → ℤ) (vc : ℕ → C → ℤ) (threshold t : ℕ)
    (a b : ℤ)
    (zeroH : ∀ u, threshold ≤ len u → vh 0 (head u) ≤ 0)
    (zeroC : ∀ u, threshold ≤ len u → vc 0 (tail u) ≤ 0)
    (minH : ∀ u, threshold ≤ len u → a ≤ vh t (head u))
    (minC : ∀ u, threshold ≤ len u → b ≤ vc t (tail u))
    (positive : 0 < a + b)
    (step : ∀ i, threshold ≤ len (x i) → threshold ≤ len (x (i + 1)) →
      ∃ h c : ℤ, (len (x (i + 1)) : ℤ) + h + c ≤ len (x i) ∧
        (∀ j < t, vh (j + 1) (head (x i)) ≤ h + vh j (head (x (i + 1)))) ∧
        (∀ j < t, vc (j + 1) (tail (x i)) ≤ c + vc j (tail (x (i + 1)))) ) :
    ∀ i, (∀ j ≤ t, threshold ≤ len (x (i + j))) →
      len (x (i + t)) < len (x i) := by
  have aux : ∀ k ≤ t, ∀ i, (∀ j ≤ k, threshold ≤ len (x (i + j))) →
      (len (x (i + k)) : ℤ) + vh k (head (x i)) + vc k (tail (x i)) ≤ len (x i) := by
    intro k
    induction k with
    | zero =>
      intro _ i large
      have h : threshold ≤ len (x i) := by simpa using large 0 (by omega)
      simpa using show (len (x i) : ℤ) + vh 0 (head (x i)) + vc 0 (tail (x i)) ≤ len (x i) by
        have := zeroH (x i) h
        have := zeroC (x i) h
        omega
    | succ k ih =>
      intro kt i large
      obtain ⟨h, c, size, hh, hc⟩ := step i (by simpa using large 0 (by omega))
        (large 1 (by omega))
      have suffix := ih (by omega) (i + 1) (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using large (1 + j) (by omega))
      rw [show i + (k + 1) = (i + 1) + k by omega]
      have := hh k (by omega)
      have := hc k (by omega)
      omega
  intro i large
  have := aux t le_rfl i large
  have h : threshold ≤ len (x i) := by simpa using large 0 (by omega)
  have := minH (x i) h
  have := minC (x i) h
  omega

/-- An infinite sequence with strict descent on each entirely large block must
visit a small value. The same rule bounds its subsequent excursions. -/
theorem visit_and_bound (l : ℕ → ℕ) {t K : ℕ} (ht : 0 < t)
    (desc : ∀ i, (∀ j ≤ t, K ≤ l (i + j)) → l (i + t) < l i)
    (grow : ∀ i, l (i + 1) ≤ l i + 1) :
    (∃ i, l i < K) ∧ ∀ i, l i ≤ max (l 0) K + (t - 1) := by
  constructor
  · by_contra! large
    have aux : ∀ k, l (k * t) + k ≤ l 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h := desc (k * t) (fun j _ => large (k * t + j))
        rw [Nat.succ_mul]
        omega
    have := aux (l 0 + 1)
    omega
  · have interval : ∀ i j, l (i + j) ≤ l i + j := by
      intro i j
      induction j with
      | zero => simp
      | succ j ih =>
        have := grow (i + j)
        rw [Nat.add_succ, ← Nat.add_one (i + j)]
        omega
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases early : i < t
      · have h := interval 0 i
        simp only [Nat.zero_add] at h
        omega
      · let s := i - t
        have si : s + t = i := by dsimp [s]; omega
        by_cases large : ∀ j ≤ t, K ≤ l (s + j)
        · have d := desc s large
          rw [si] at d
          exact (Nat.le_of_lt d).trans (ih s (by omega))
        · push Not at large
          obtain ⟨j, hj, small⟩ := large
          have h := interval (s + j) (t - j)
          rw [show s + j + (t - j) = i by omega] at h
          omega

/-- A map whose next value is always a point of an ordinary orbit inherits
boundedness of every ordinary orbit. -/
theorem sampled_bounded {F J : ℕ → ℕ}
    (reach : ∀ x, ∃ k, F^[k] x = J x)
    (bounded : ∀ x, ∃ B, ∀ k, F^[k] x ≤ B) :
    ∀ x, ∃ B, ∀ i, J^[i] x ≤ B := by
  intro x
  obtain ⟨B, hb⟩ := bounded x
  refine ⟨B, fun i => ?_⟩
  have lift : ∃ k, F^[k] x = J^[i] x := by
    induction i with
    | zero => exact ⟨0, rfl⟩
    | succ i ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨j, hj⟩ := reach (J^[i] x)
      exact ⟨j + k, by rw [Function.iterate_add_apply, hk, hj, Function.iterate_succ_apply']⟩
  obtain ⟨k, hk⟩ := lift
  rw [← hk]
  exact hb k

end A323831Bridge

namespace A323831Bridge


theorem localPass_eq_pass (w : List ℕ) : localPass w = OMA.S_oeis_a323831.pass w := by
  rw [localPass, ← indexedPass_eq_scan]
  unfold indexedPass OMA.S_oeis_a323831.pass
  congr 1
  apply congrArg (fun f => List.filter f (List.range w.length))
  funext i
  by_cases h₁ : i = 0 <;> by_cases h₂ : i + 1 = w.length <;> simp [h₁, h₂]

theorem localPass_iterate_stable (w : List ℕ) {i : ℕ} (hi : w.length ≤ i) :
    localPass (localPass^[i] w) = localPass^[i] w := by
  induction i generalizing w with
  | zero =>
    have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hw, localPass, scan]
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    by_cases hw : localPass w = w
    · rw [hw, Function.iterate_fixed hw]
      exact hw
    · have short := (scan_sublist none none w).length_le
      change (localPass w).length ≤ w.length at short
      have ne : (localPass w).length ≠ w.length := fun h =>
        hw ((scan_sublist none none w).eq_of_length h)
      exact ih _ (by omega)

private structure Parts where
  head : List ℕ
  middle : List ℕ
  tail : List ℕ

private def Parts.join (p : Parts) : List ℕ := p.head ++ p.middle ++ p.tail

private def Parts.step (p : Parts) : Parts :=
  ⟨scan none p.head (p.middle.head?.or p.tail.head?),
    scan p.head.getLast? p.middle p.tail.head?,
    scan (p.middle.getLast?.or p.head.getLast?) p.tail none⟩

private theorem Parts.step_join (p : Parts) : p.step.join = localPass p.join := by
  simp only [Parts.step, Parts.join, localPass, List.append_assoc]
  rw [scan_append, scan_append]
  simp only [List.head?_append, Option.or_none]

private theorem Parts.step_middle (p : Parts) :
    p.step.middle.length ≤ p.middle.length :=
  (scan_sublist p.head.getLast? p.tail.head? p.middle).length_le

private theorem move_of_scan_right (u : List ℕ) (o : Option ℕ) :
    BoundaryMove u (scan none u o) := by
  rcases scan_change_right none o u with h | ⟨v,a,keep,last,_,eq⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, by rw [eq]; exact keep, last⟩

private theorem Parts.step_head (p : Parts) : BoundaryMove p.head p.step.head :=
  move_of_scan_right _ _

private theorem Parts.step_tail (p : Parts) :
    BoundaryMove p.tail.reverse p.step.tail.reverse := by
  unfold Parts.step
  rw [← scan_reverse]
  exact move_of_scan_right _ _

/-- A stable iterate of the real pass preserves a middle of at most its original
size. Each outside piece is covered by a terminal of its local recursion. -/
theorem simultaneous_terminal (h m c : List ℕ) (i : ℕ) (hi : (h ++ m ++ c).length ≤ i) :
    ∃ h' m' c' u v : List ℕ,
      OMA.S_oeis_a323831.pass^[i] (h ++ m ++ c) = h' ++ m' ++ c' ∧ m'.length ≤ m.length ∧
        StripTerminal h u ∧ h' <+: u ∧ StripTerminal c.reverse v ∧ c'.reverse <+: v := by
  let p : Parts := ⟨h,m,c⟩
  let x (j : ℕ) := Parts.step^[j] p
  have next (j : ℕ) : x (j + 1) = (x j).step := Function.iterate_succ_apply' _ _ _
  have joined (j : ℕ) : (x j).join = localPass^[j] p.join := by
    induction j with
    | zero => rfl
    | succ j ih => rw [next, Parts.step_join, ih, Function.iterate_succ_apply']
  have middle (j : ℕ) : (x j).middle.length ≤ m.length := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [next]; exact (Parts.step_middle _).trans ih
  have stable : localPass (x i).join = (x i).join := by
    rw [joined]
    exact localPass_iterate_stable _ hi
  have headStable : localPass (x i).head = (x i).head := by
    apply fixed_prefix _ stable
    exact ⟨(x i).middle ++ (x i).tail, by simp [Parts.join, List.append_assoc]⟩
  have revStable : localPass (x i).join.reverse = (x i).join.reverse := by
    exact (scan_reverse none none _).trans (congrArg List.reverse stable)
  have tailStable : localPass (x i).tail.reverse = (x i).tail.reverse := by
    apply fixed_prefix _ revStable
    exact ⟨(x i).middle.reverse ++ (x i).head.reverse, by simp [Parts.join, List.reverse_append, List.append_assoc]⟩
  obtain ⟨u, hu, prefixH⟩ := trace_terminal (fun j => (x j).head)
    (fun j => by rw [next]; exact Parts.step_head _) i headStable
  obtain ⟨v, hv, prefixC⟩ := trace_terminal (fun j => (x j).tail.reverse)
    (fun j => by rw [next]; exact Parts.step_tail _) i tailStable
  refine ⟨(x i).head, (x i).middle, (x i).tail, u, v, ?_, middle i,
    hu, prefixH, hv, prefixC⟩
  have same : localPass = OMA.S_oeis_a323831.pass := funext localPass_eq_pass
  rw [← same]
  exact (joined i).symm

end A323831Bridge

namespace A323831Bridge

open OMA.S_oeis_a323831
open OMA.R_oeis_a323831_R1

def decimalLength (n : ℕ) := (Nat.digits 10 n).length

def fixedDigits (n : ℕ) : Prop := localPass (Nat.digits 10 n) = Nat.digits 10 n

theorem canonical_prefix (w : List ℕ) (digits : ∀ a ∈ w, a < 10) :
    Nat.digits 10 (Nat.ofDigits 10 w) <+: w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    by_cases ha : a = 0
    · subst a
      rw [Nat.ofDigits_append_zero]
      exact (ih (fun a h => digits a (List.mem_append_left _ h))).trans ⟨[0], rfl⟩
    · rw [Nat.digits_ofDigits 10 (by decide) _ digits (by simpa using ha)]

theorem T_fixedDigits (n : ℕ) : fixedDigits (T n) := by
  let w := Nat.digits 10 (2 * n)
  have same : localPass = OMA.S_oeis_a323831.pass := funext localPass_eq_pass
  have fixed : localPass (strip w) = strip w := by
    simpa only [strip, same] using localPass_iterate_stable w le_rfl
  apply fixed_prefix _ fixed
  exact canonical_prefix _ (fun _ h => Nat.digits_lt_base (by decide) (iter_pass_mem h))

private theorem ofDigits_sublist {u v : List ℕ} (h : u.Sublist v) :
    Nat.ofDigits 10 u ≤ Nat.ofDigits 10 v := by
  induction h with
  | slnil => exact le_rfl
  | cons a h ih => rw [Nat.ofDigits_cons]; omega
  | cons_cons a h ih => simp only [Nat.ofDigits_cons]; omega

theorem T_length_grows (n : ℕ) : decimalLength (T n) ≤ decimalLength n + 1 := by
  let w := Nat.digits 10 (2 * n)
  have hs : (strip w).Sublist w := by
    have hs (i : ℕ) : (OMA.S_oeis_a323831.pass^[i] w).Sublist w := by
      induction i with
      | zero => exact List.Sublist.refl _
      | succ i ih =>
        rw [Function.iterate_succ_apply', ← localPass_eq_pass]
        exact (scan_sublist none none _).trans ih
    exact hs _
  have hv : T n ≤ 2 * n := by
    have sub := ofDigits_sublist hs
    rw [Nat.ofDigits_digits] at sub
    exact sub
  unfold decimalLength
  apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
  have hn := Nat.lt_base_pow_length_digits (m := n) (by decide : 1 < 10)
  rw [pow_succ]
  omega

open Classical in
private noncomputable def jump (n : ℕ) : ℕ :=
  if h : ∃ i : ℕ, i < 21 ∧ T (2 ^ i * n) ≠ 2 ^ (i + 1) * n then
    T (2 ^ (Nat.find h) * n) else 0

private theorem jump_reach (n : ℕ) : ∃ k, T^[k] n = jump n := by
  classical
  by_cases hn : n = 0
  · subst n
    exact ⟨0, by simp [jump, show T 0 = 0 by decide]⟩
  obtain ⟨i, hi⟩ := deletion_within_21 (Nat.pos_of_ne_zero hn)
  have hex : ∃ j : ℕ, j < 21 ∧ T (2 ^ j * n) ≠ 2 ^ (j + 1) * n :=
    ⟨i.val, i.isLt, ne_of_lt hi⟩
  let j := Nat.find hex
  have before (k : ℕ) (hk : k ≤ j) : T^[k] n = 2 ^ k * n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      by_contra! bad
      apply Nat.find_min hex (show k < j by omega)
      exact ⟨lt_of_lt_of_le (show k < j by omega) (Nat.find_spec hex).1.le, bad⟩
  refine ⟨j + 1, ?_⟩
  rw [Function.iterate_succ_apply', before j le_rfl]
  simp [jump, hex, j]

theorem bounded_implies_H2 (bounded : ∀ n, ∃ B, ∀ i, T^[i] n ≤ B) : H2 := by
  unfold H2
  exact sampled_bounded jump_reach bounded

/-- The window inequalities, once established for actual one-step updates,
imply entry into the small interval and the exact boundedness premise of R1. -/
theorem window_certificate {Head Tail : Type*}
    (head : ℕ → Head) (tail : ℕ → Tail)
    (vh : ℕ → Head → ℤ) (vc : ℕ → Tail → ℤ) (t : ℕ) (ht : 0 < t)
    (a b : ℤ)
    (zeroH : ∀ n, 16 ≤ decimalLength n → vh 0 (head n) ≤ 0)
    (zeroC : ∀ n, 16 ≤ decimalLength n → vc 0 (tail n) ≤ 0)
    (minH : ∀ n, 16 ≤ decimalLength n → a ≤ vh t (head n))
    (minC : ∀ n, 16 ≤ decimalLength n → b ≤ vc t (tail n))
    (positive : 0 < a + b)
    (step : ∀ n, fixedDigits n → 16 ≤ decimalLength n → 16 ≤ decimalLength (T n) →
      ∃ h c : ℤ, (decimalLength (T n) : ℤ) + h + c ≤ decimalLength n ∧
        (∀ j < t, vh (j+1) (head n) ≤ h + vh j (head (T n))) ∧
        (∀ j < t, vc (j+1) (tail n) ≤ c + vc j (tail (T n)))) :
    (∀ n, ∃ k, T^[k] n < 10 ^ 15) ∧ H2 := by
  have excursion (n : ℕ) :
        (∃ i, decimalLength (T^[i] (T n)) < 16) ∧
        ∀ i, decimalLength (T^[i] (T n)) ≤ max (decimalLength (T n)) 16 + (t-1) := by
    let x (i : ℕ) := T^[i] (T n)
    have next (i : ℕ) : x (i+1) = T (x i) := Function.iterate_succ_apply' _ _ _
    have stable (i : ℕ) : fixedDigits (x i) := by
      cases i with
      | zero => exact T_fixedDigits _
      | succ i => rw [next]; exact T_fixedDigits _
    apply visit_and_bound (fun i => decimalLength (x i)) ht
    · apply block_descent x decimalLength head tail vh vc 16 t a b
        zeroH zeroC minH minC positive
      intro i hi hj
      rw [next] at hj ⊢
      exact step _ (stable i) hi hj
    · intro i
      rw [next]
      exact T_length_grows _
  constructor
  · intro n
    obtain ⟨i, hi⟩ := (excursion n).1
    refine ⟨i+1, ?_⟩
    rw [Function.iterate_succ_apply]
    apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mp
    exact Nat.le_of_lt_succ hi
  · unfold H2
    change ∀ n, ∃ B, ∀ i, jump^[i] n ≤ B
    apply sampled_bounded jump_reach
    intro n
    let L := max (decimalLength n) (max (decimalLength (T n)) 16 + (t-1))
    refine ⟨10^L, ?_⟩
    intro i
    apply Nat.le_of_lt
    apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mp
    cases i with
    | zero => exact le_max_left _ _
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact ((excursion n).2 i).trans (le_max_right _ _)

/-- Convergence on the remaining finite interval suffices once every orbit
enters that interval. -/
theorem convergence_of_finite_interval
    (enters : ∀ n, ∃ k, T^[k] n < 10 ^ 15)
    (small : ∀ n < 10 ^ 15, ∃ k, T^[k] n = 0 ∨ T^[k] n = 1 ∨ T^[k] n = 5) :
    ∀ n, ∃ k, T^[k] n = 0 ∨ T^[k] n = 1 ∨ T^[k] n = 5 := by
  intro n
  obtain ⟨i, hi⟩ := enters n
  obtain ⟨j, hj⟩ := small _ hi
  exact ⟨j + i, by simpa only [Function.iterate_add_apply] using hj⟩

end A323831Bridge

namespace A323831Bridge

/-- One column per input digit, in units-first order, followed by the carry. -/
def doubleColumns (carry : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([], carry)
  | d :: w =>
    let s := 2*d + carry
    let r := doubleColumns (s/10) w
    (s%10 :: r.1, r.2)

theorem doubleColumns_append (c : ℕ) (u v : List ℕ) :
    doubleColumns c (u ++ v) =
      ((doubleColumns c u).1 ++ (doubleColumns (doubleColumns c u).2 v).1,
        (doubleColumns (doubleColumns c u).2 v).2) := by
  induction u generalizing c with
  | nil => simp [doubleColumns]
  | cons d u ih => simp [doubleColumns, ih]

theorem doubleColumns_length (c : ℕ) (w : List ℕ) :
    (doubleColumns c w).1.length = w.length := by
  induction w generalizing c with
  | nil => rfl
  | cons d w ih => simp [doubleColumns, ih]

theorem doubleColumns_digits (c : ℕ) (w : List ℕ) :
    ∀ a ∈ (doubleColumns c w).1, a < 10 := by
  induction w generalizing c with
  | nil => simp [doubleColumns]
  | cons d w ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.mod_lt _ (by decide)
    · exact ih _ _ ha

theorem doubleColumns_carry {c : ℕ} (hc : c ≤ 1) {w : List ℕ}
    (hw : ∀ a ∈ w, a < 10) : (doubleColumns c w).2 ≤ 1 := by
  induction w generalizing c with
  | nil => exact hc
  | cons d w ih =>
    have hd := hw d (by simp)
    exact ih (by omega) (fun a ha => hw a (List.mem_cons_of_mem _ ha))

theorem doubleColumns_value (c : ℕ) (w : List ℕ) :
    Nat.ofDigits 10 (doubleColumns c w).1 + 10^w.length * (doubleColumns c w).2 =
      2*Nat.ofDigits 10 w + c := by
  induction w generalizing c with
  | nil => simp [doubleColumns]
  | cons d w ih =>
    have ihc := ih ((2*d+c)/10)
    have mod := Nat.mod_add_div (2*d+c) 10
    simp only [doubleColumns, Nat.ofDigits_cons, List.length_cons, pow_succ]
    simp only [Nat.mul_right_comm (10^w.length) 10]
    omega

/-- Little-endian result of the most significant columns, including any
extra digit. Calling code proves the carry is at most one. -/
def doubleHeadLE (c : ℕ) (w : List ℕ) : List ℕ :=
  let r := doubleColumns c w
  r.1 ++ if r.2 = 0 then [] else [r.2]

theorem doubleHeadLE_value (c : ℕ) (w : List ℕ) :
    Nat.ofDigits 10 (doubleHeadLE c w) = 2*Nat.ofDigits 10 w + c := by
  have h := doubleColumns_value c w
  by_cases z : (doubleColumns c w).2 = 0
  · simpa [doubleHeadLE, z] using h
  · simpa [doubleHeadLE, z, Nat.ofDigits_append, doubleColumns_length] using h

theorem doubleHeadLE_digits {c : ℕ} (hc : c ≤ 1) {w : List ℕ}
    (hw : ∀ a ∈ w, a < 10) : ∀ a ∈ doubleHeadLE c w, a < 10 := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact doubleColumns_digits _ _ _ h
  · have hb := doubleColumns_carry hc hw
    split at h
    · simp at h
    · simp only [List.mem_singleton] at h
      omega

theorem doubleHeadLE_append (c : ℕ) (u v : List ℕ) :
    doubleHeadLE c (u ++ v) =
      (doubleColumns c u).1 ++ doubleHeadLE (doubleColumns c u).2 v := by
  simp only [doubleHeadLE, doubleColumns_append, List.append_assoc]

theorem digits_double (n : ℕ) :
    Nat.digits 10 (2*n) = doubleHeadLE 0 (Nat.digits 10 n) := by
  let w := Nat.digits 10 n
  have hd : ∀ a ∈ w, a < 10 := fun _ h => Nat.digits_lt_base (by decide) h
  have val : Nat.ofDigits 10 (doubleHeadLE 0 w) = 2*n := by
    simp [doubleHeadLE_value, w, Nat.ofDigits_digits]
  rw [← val]
  by_cases z : (doubleColumns 0 w).2 = 0
  · have pref := canonical_prefix _ (doubleHeadLE_digits (c := 0) (by decide) hd)
    apply pref.eq_of_length_le
    rw [val]
    have le := Nat.le_length_digits_le 10 n (2*n) (by omega)
    have len : (doubleHeadLE 0 w).length = w.length := by
      simp [doubleHeadLE, z, doubleColumns_length]
    rw [len]
    exact le
  · apply Nat.digits_ofDigits 10 (by decide) _ (doubleHeadLE_digits (c := 0) (by decide) hd)
    simp [doubleHeadLE, z]

def trimLeading (w : List ℕ) : List ℕ := w.dropWhile (· == 0)

theorem trimLeading_prefix {u v : List ℕ} (h : u <+: v) :
    trimLeading u <+: trimLeading v := by
  obtain ⟨w, rfl⟩ := h
  unfold trimLeading
  rw [List.dropWhile_append]
  split
  · rename_i hempty
    rw [List.isEmpty_iff.mp hempty]
    exact List.nil_prefix
  · exact List.prefix_append _ _

theorem trimLeading_length (w : List ℕ) : (trimLeading w).length ≤ w.length :=
  (List.dropWhile_suffix (l := w) (· == 0)).length_le

theorem digits_of_bigEndian (w : List ℕ) (hd : ∀ a ∈ w, a < 10) :
    (Nat.digits 10 (Nat.ofDigits 10 w.reverse)).reverse = trimLeading w := by
  induction w with
  | nil => simp [trimLeading]
  | cons a w ih =>
    by_cases ha : a = 0
    · subst a
      simp only [List.reverse_cons, Nat.ofDigits_append_zero, trimLeading,
        List.dropWhile_cons, beq_self_eq_true, if_true]
      exact ih (fun a h => hd a (List.mem_cons_of_mem _ h))
    · have h : Nat.digits 10 (Nat.ofDigits 10 (a :: w).reverse) = (a :: w).reverse := by
        apply Nat.digits_ofDigits 10 (by decide)
        · intro l hl
          exact hd l (List.mem_reverse.mp hl)
        · simpa using ha
      rw [h, List.reverse_reverse]
      simp [trimLeading, ha]

theorem trimLeading_split (h m c : List ℕ) (hc : c.length ≤ 8)
    (long : 16 ≤ (trimLeading (h ++ m ++ c)).length) :
    ∃ m', trimLeading (h ++ m ++ c) = trimLeading h ++ m' ++ c ∧ m'.length ≤ m.length := by
  rw [List.append_assoc]
  by_cases hh : trimLeading h = []
  · by_cases hm : trimLeading m = []
    · have eq : trimLeading (h ++ (m ++ c)) = trimLeading c := by
        simp [trimLeading, List.dropWhile_append, show h.dropWhile (· == 0) = [] from hh,
          show m.dropWhile (· == 0) = [] from hm]
      rw [List.append_assoc, eq] at long
      have := trimLeading_length c
      omega
    · refine ⟨trimLeading m, ?_, trimLeading_length m⟩
      have h' : h.dropWhile (· == 0) = [] := hh
      have m' : (m.dropWhile (· == 0)).isEmpty = false := by rw [List.isEmpty_eq_false_iff]; exact hm
      simp [trimLeading, List.dropWhile_append, h', m']
  · refine ⟨m, ?_, le_rfl⟩
    have h' : (h.dropWhile (· == 0)).isEmpty = false := by rw [List.isEmpty_eq_false_iff]; exact hh
    simp [trimLeading, List.dropWhile_append, h', List.append_assoc]

end A323831Bridge

namespace A323831Bridge

open OMA.S_oeis_a323831

/-- Windows are stored from the outside toward the unknown interior. -/
def outside (front : Bool) (n : ℕ) : List ℕ :=
  if front then (Nat.digits 10 n).reverse else Nat.digits 10 n

def doubledWindow (front : Bool) (carry : ℕ) (w : List ℕ) : List ℕ :=
  if front then (doubleHeadLE carry w.reverse).reverse else (doubleColumns carry w).1

def normalizePiece (front : Bool) (w : List ℕ) : List ℕ :=
  if front then trimLeading w else w

theorem stripTerminal_sublist {x y : List ℕ} (h : StripTerminal x y) : y.Sublist x := by
  induction h with
  | stop => exact List.Sublist.refl _
  | @next u v w _ move _ ih =>
    have sub : (localPass u).Sublist u := scan_sublist none none _
    rcases move with e | ⟨a, e, _⟩
    · exact ih.trans (e ▸ sub)
    · exact ih.trans ((List.prefix_append v [a]).sublist.trans (e ▸ sub))

private theorem inputParts (w : List ℕ) (a b : ℕ) (hab : a + b ≤ w.length) :
    ∃ m, w = w.take b ++ m ++ (w.reverse.take a).reverse := by
  refine ⟨(w.drop b).take (w.length - a - b), ?_⟩
  rw [List.reverse_take, List.reverse_reverse, List.length_reverse, List.append_assoc]
  have sum : b + (w.length - a - b) = w.length - a := by omega
  have dropEq : w.drop (w.length - a) = (w.drop b).drop (w.length - a - b) := by
    rw [List.drop_drop, sum]
  rw [dropEq, List.take_append_drop, List.take_append_drop]

private theorem take_eight_of_prefix {p w : List ℕ} (hp : p <+: w) :
    p.take 8 <+: w.take 8 :=
  List.prefix_take_iff.mpr ⟨(List.take_prefix _ _).trans hp, by simp⟩

/-- One genuine large-to-large step has a local terminal and a surviving
prefix on each end. Both charges count distinct positions. -/
theorem actual_window_step (n a b : ℕ)
    (ha : a ≤ 8) (hb : b ≤ 8)
    (hn : 16 ≤ decimalLength n) (hn' : 16 ≤ decimalLength (T n)) :
    ∃ carry ≤ 1, ∃ uh uc sh sc : List ℕ,
      StripTerminal (doubledWindow true carry ((outside true n).take a)) uh ∧
      StripTerminal (doubledWindow false 0 ((outside false n).take b)) uc ∧
      sh <+: uh ∧ sc <+: uc ∧
      (trimLeading sh).take 8 <+: (outside true (T n)).take 8 ∧
      sc.take 8 <+: (outside false (T n)).take 8 ∧
      (decimalLength (T n) : ℤ) + ((a : ℤ) - (trimLeading sh).length) +
        ((b : ℤ) - sc.length) ≤ decimalLength n := by
  let w := Nat.digits 10 n
  change 16 ≤ w.length at hn
  let h := (w.reverse.take a).reverse
  let c := w.take b
  have aLen : h.length = a := by
    simp [h, List.length_take, min_eq_left (show a ≤ w.length from by omega)]
  have bLen : c.length = b := by
    simp [c, List.length_take, min_eq_left (show b ≤ w.length from by omega)]
  obtain ⟨m, hm⟩ := inputParts w a b (by omega)
  change w = c ++ m ++ h at hm
  let dc := doubleColumns 0 c
  let dm := doubleColumns dc.2 m
  let dh := doubleHeadLE dm.2 h
  have cBound : dc.2 ≤ 1 :=
    doubleColumns_carry (by decide : 0 ≤ 1) (fun _ hx =>
      Nat.digits_lt_base (by decide) ((List.take_prefix b w).sublist.subset hx))
  have mBound : dm.2 ≤ 1 := by
    apply doubleColumns_carry cBound
    intro x hx
    apply Nat.digits_lt_base (by decide : 1 < 10)
    change x ∈ w
    rw [hm]
    simp [hx]
  have doubled : Nat.digits 10 (2*n) = dc.1 ++ dm.1 ++ dh := by
    rw [digits_double]
    change doubleHeadLE 0 w = _
    rw [hm, List.append_assoc, doubleHeadLE_append, doubleHeadLE_append]
    exact (List.append_assoc _ _ _).symm
  have dcl : dc.1.length = b := (doubleColumns_length _ _).trans bLen
  have dml : dm.1.length = m.length := doubleColumns_length _ _
  let k := (Nat.digits 10 (2*n)).length
  obtain ⟨c', m', h', uc, uh, joined, middle, tc, pc, th, ph⟩ :=
    simultaneous_terminal dc.1 dm.1 dh k (by rw [← doubled])
  have stripEq : strip (Nat.digits 10 (2*n)) = c' ++ m' ++ h' := by
    unfold strip
    change OMA.S_oeis_a323831.pass^[k] _ = _
    rw [doubled]
    exact joined
  have norm : outside true (T n) = trimLeading (h'.reverse ++ m'.reverse ++ c'.reverse) := by
    have hd : ∀ x ∈ strip (Nat.digits 10 (2*n)), x < 10 := fun _ hx =>
      Nat.digits_lt_base (by decide) (OMA.R_oeis_a323831_R1.iter_pass_mem hx)
    have eq := digits_of_bigEndian (strip (Nat.digits 10 (2*n))).reverse
      (fun x hx => hd x (List.mem_reverse.mp hx))
    rw [List.reverse_reverse, stripEq] at eq
    simpa [outside, T, stripEq, List.reverse_append, List.append_assoc] using eq
  have cb : c'.reverse.length ≤ 8 := by
    rw [List.length_reverse]
    exact pc.length_le.trans ((stripTerminal_sublist tc).length_le.trans (dcl.le.trans hb))
  obtain ⟨m'', normEq, mid⟩ := trimLeading_split h'.reverse m'.reverse c'.reverse cb
    (by rw [← norm]; simpa [outside, decimalLength] using hn')
  have dec : outside true (T n) = trimLeading h'.reverse ++ m'' ++ c'.reverse :=
    norm.trans normEq
  have rev : outside false (T n) = c' ++ (m''.reverse ++ (trimLeading h'.reverse).reverse) := by
    have eq := congrArg List.reverse dec
    simpa [outside, List.reverse_append, List.append_assoc] using eq
  refine ⟨dm.2, mBound, uh, uc, h'.reverse, c', ?_, ?_, ph, pc, ?_, ?_, ?_⟩
  · exact th
  · exact tc
  · apply take_eight_of_prefix
    rw [dec, List.append_assoc]
    exact List.prefix_append _ _
  · apply take_eight_of_prefix
    rw [rev]
    exact List.prefix_append _ _
  · have hs := congrArg List.length hm
    have ht := congrArg List.length dec
    simp only [List.length_append, aLen, bLen] at hs
    simp only [outside, if_true, List.length_reverse, List.length_append] at ht
    rw [dml] at middle
    rw [List.length_reverse] at mid
    change (decimalLength (T n) : ℤ) + _ + _ ≤ w.length
    change decimalLength (T n) = _ at ht
    omega

end A323831Bridge

namespace A323831Bridge

open OMA.S_oeis_a323831
open OMA.R_oeis_a323831_R1

def ValidWindow (front : Bool) (w : List ℕ) : Prop :=
  w.length = 8 ∧ (∀ a ∈ w, a < 10) ∧ localPass w = w ∧
    (front = true → w.head? ≠ some 0)

def window (front : Bool) (n : ℕ) : List ℕ := (outside front n).take 8

theorem valid_window (front : Bool) {n : ℕ} (hn : 16 ≤ decimalLength n)
    (hs : fixedDigits n) : ValidWindow front (window front n) := by
  have bound : ∀ a ∈ outside front n, a < 10 := by
    cases front <;> simp only [outside, Bool.false_eq_true, if_false, if_true, List.mem_reverse]
    all_goals exact fun _ h => Nat.digits_lt_base (by decide) h
  have len : (outside front n).length = decimalLength n := by
    cases front <;> simp [outside, decimalLength]
  have fixed : localPass (outside front n) = outside front n := by
    cases front
    · exact hs
    · exact (scan_reverse none none _).trans (congrArg List.reverse hs)
  refine ⟨by simp [window, len, min_eq_left (show 8 ≤ decimalLength n by omega)], ?_,
    fixed_prefix (List.take_prefix _ _) fixed, ?_⟩
  · exact fun a h => bound a ((List.take_prefix _ _).sublist.subset h)
  · intro hf
    subst front
    have nz : n ≠ 0 := by
      intro h
      subst n
      simp [decimalLength] at hn
    have nl : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr nz
    rw [window, List.head?_take]
    simp only [show (8 : ℕ) ≠ 0 by decide, if_false, outside, if_true, List.head?_reverse]
    rw [List.getLast?_eq_some_getLast nl]
    exact fun he => Nat.getLast_digit_ne_zero 10 nz (Option.some.inj he)

/-- At each valid full window, choose a tested, nonempty prefix. For each
allowed carry and each possible surviving prefix of a local terminal, check
the score against every valid completion. The actual retained length is
measured before truncating the prefix for the lookup. -/
def PrefixCertificate (front : Bool) (factor target : ℤ) (P : List ℕ → ℤ) : Prop :=
  ∀ x, ValidWindow front x → ∃ d : Fin 8,
    ∀ c : Fin 2, (front = false → c.val = 0) →
    ∀ u s, StripTerminal (doubledWindow front c.val (x.take (d.val + 1))) u →
      s <+: u → ∀ y, ValidWindow front y → (normalizePiece front s).take 8 <+: y →
      P x ≤ factor * (((d.val + 1 : ℕ) : ℤ) - (normalizePiece front s).length) -
        target + P y

/-- The finite checks on a leaf use a lower bound on all output completions.
The input label is constant on the cylinder certified by this leaf. -/
def CheckedLeaf (front : Bool) (factor target input : ℤ)
    (lower : List ℕ → ℤ) (w : List ℕ) : Prop :=
  ∀ c : Fin 2, (front = false → c.val = 0) →
  ∀ u s, StripTerminal (doubledWindow front c.val w) u → s <+: u →
    input ≤ factor * ((w.length : ℤ) - (normalizePiece front s).length) -
      target + lower ((normalizePiece front s).take 8)

/-- An accepted leaf may cover all valid full windows extending it. -/
def CheckedCover (front : Bool) (factor target : ℤ) (P lower : List ℕ → ℤ) : Prop :=
  ∀ x, ValidWindow front x → ∃ d : Fin 8,
    CheckedLeaf front factor target (P x) lower (x.take (d.val + 1))

def CompletionLowerBound (front : Bool) (P lower : List ℕ → ℤ) : Prop :=
  ∀ y, ValidWindow front y → ∀ p, p <+: y → lower p ≤ P y

theorem prefix_certificate_of_cover {front : Bool} {factor target : ℤ} {P lower : List ℕ → ℤ}
    (cover : CheckedCover front factor target P lower)
    (lowerBound : CompletionLowerBound front P lower) :
    PrefixCertificate front factor target P := by
  intro x hx
  obtain ⟨d, leaf⟩ := cover x hx
  refine ⟨d, fun c carry u s term survivor y hy pref => ?_⟩
  have checked := leaf c carry u s term survivor
  have len : (x.take (d.val+1)).length = d.val+1 := by
    rw [List.length_take, hx.1, min_eq_left]
    have := d.isLt
    omega
  rw [len] at checked
  have h := lowerBound y hy _ pref
  omega

def twoEndPotential (ph pc : List ℕ → ℤ) (n : ℕ) : ℤ :=
  150 * (decimalLength n : ℤ) - 6 * ph (window true n) - 25 * pc (window false n)

theorem twoEndPotential_descent {ph pc : List ℕ → ℤ}
    (headCert : PrefixCertificate true 25 (-4) ph)
    (tailCert : PrefixCertificate false 6 1 pc) {n : ℕ}
    (stable : fixedDigits n) (large : 16 ≤ decimalLength n)
    (large' : 16 ≤ decimalLength (T n)) :
    twoEndPotential ph pc (T n) < twoEndPotential ph pc n := by
  have stable' := T_fixedDigits n
  obtain ⟨a, certH⟩ := headCert _ (valid_window true large stable)
  obtain ⟨b, certC⟩ := tailCert _ (valid_window false large stable)
  have ha : a.val + 1 ≤ 8 := by have := a.isLt; omega
  have hb : b.val + 1 ≤ 8 := by have := b.isLt; omega
  obtain ⟨c, hc, u, v, s, r, hu, hv, hs, hr, outH, outC, len⟩ :=
    actual_window_step n (a.val+1) (b.val+1) ha hb large large'
  have inputH : (window true n).take (a.val+1) = (outside true n).take (a.val+1) := by
    simp [window, List.take_take]
  have inputC : (window false n).take (b.val+1) = (outside false n).take (b.val+1) := by
    simp [window, List.take_take]
  rw [← inputH] at hu
  rw [← inputC] at hv
  have h := certH ⟨c, by omega⟩ (by simp) u s hu hs _
    (valid_window true large' stable') outH
  have k := certC 0 (by simp) v r hv hr _ (valid_window false large' stable') outC
  change ph (window true n) ≤ 25 * (((a.val+1 : ℕ) : ℤ) - (trimLeading s).length) -
    (-4) + ph (window true (T n)) at h
  change pc (window false n) ≤ 6 * (((b.val+1 : ℕ) : ℤ) - r.length) -
    1 + pc (window false (T n)) at k
  unfold twoEndPotential
  omega

/-- Finite window checks imply entry into the interval below 10^15 and
boundedness for the ordinary orbit and for the sampled orbit of R1. -/
theorem prefix_certificates_sound {ph pc : List ℕ → ℤ} {M : ℤ}
    (nonneg : 0 ≤ M)
    (headRange : ∀ x, ValidWindow true x → -M ≤ ph x ∧ ph x ≤ M)
    (tailRange : ∀ x, ValidWindow false x → -M ≤ pc x ∧ pc x ≤ M)
    (headCert : PrefixCertificate true 25 (-4) ph)
    (tailCert : PrefixCertificate false 6 1 pc) :
    (∀ n, ∃ k, T^[k] n < 10^15) ∧ (∀ n, ∃ B, ∀ i, T^[i] n ≤ B) ∧ H2 := by
  let V := twoEndPotential ph pc
  have range (n : ℕ) (stable : fixedDigits n) (large : 16 ≤ decimalLength n) :
      150 * (decimalLength n : ℤ) - 31 * M ≤ V n ∧
        V n ≤ 150 * (decimalLength n : ℤ) + 31 * M := by
    obtain ⟨h₁,h₂⟩ := headRange _ (valid_window true large stable)
    obtain ⟨c₁,c₂⟩ := tailRange _ (valid_window false large stable)
    change _ ≤ twoEndPotential ph pc n ∧ twoEndPotential ph pc n ≤ _
    unfold twoEndPotential
    omega
  have excursion (n : ℕ) :
      (∃ i, decimalLength (T^[i] (T n)) < 16) ∧
      ∃ L : ℕ, ∀ i, decimalLength (T^[i] (T n)) ≤ L := by
    let x (i : ℕ) := T^[i] (T n)
    have next (i : ℕ) : x (i+1) = T (x i) := Function.iterate_succ_apply' _ _ _
    have stable (i : ℕ) : fixedDigits (x i) := by
      cases i with
      | zero => exact T_fixedDigits _
      | succ i => rw [next]; exact T_fixedDigits _
    have desc (i : ℕ) (hi : 16 ≤ decimalLength (x i))
        (hj : 16 ≤ decimalLength (x (i+1))) : V (x (i+1)) < V (x i) := by
      rw [next] at hj ⊢
      exact twoEndPotential_descent headCert tailCert (stable i) hi hj
    constructor
    · by_contra! allLarge
      have drops (i : ℕ) : V (x i) + (i : ℤ) ≤ V (x 0) := by
        induction i with
        | zero => simp
        | succ i ih =>
          have := desc i (allLarge i) (allLarge (i+1))
          omega
      let i := (V (x 0) + 31*M + 1).toNat
      have d := drops i
      have low := (range _ (stable i) (allLarge i)).1
      omega
    · let B := max (V (x 0)) (2400 + 31*M)
      have vb (i : ℕ) : 16 ≤ decimalLength (x i) → V (x i) ≤ B := by
        induction i with
        | zero => intro _; exact le_max_left _ _
        | succ i ih =>
          intro large
          by_cases prev : 16 ≤ decimalLength (x i)
          · exact (desc i prev large).le.trans (ih prev)
          · have grow := T_length_grows (x i)
            rw [← next] at grow
            have top := (range _ (stable (i+1)) large).2
            apply le_trans _ (le_max_right (V (x 0)) _)
            omega
      refine ⟨(B + 31*M + 16).toNat, fun i => ?_⟩
      change decimalLength (x i) ≤ _
      have floor : 2400 + 31*M ≤ B := le_max_right _ _
      by_cases large : 16 ≤ decimalLength (x i)
      · have low := (range _ (stable i) large).1
        have high := vb i large
        omega
      · omega
  have bounded (n : ℕ) : ∃ B, ∀ i, T^[i] n ≤ B := by
    obtain ⟨L, lim⟩ := (excursion n).2
    let bound := max L (decimalLength n)
    refine ⟨10^bound, fun i => Nat.le_of_lt ?_⟩
    apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mp
    cases i with
    | zero => exact le_max_right _ _
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact (lim i).trans (le_max_left _ _)
  refine ⟨?_, bounded, bounded_implies_H2 bounded⟩
  intro n
  obtain ⟨i, hi⟩ := (excursion n).1
  refine ⟨i+1, ?_⟩
  rw [Function.iterate_succ_apply]
  exact (Nat.digits_length_le_iff (by decide : 1 < 10) _).mp (Nat.le_of_lt_succ hi)

/-- The assumptions concern finite lists and table values. No assumptions
about orbits are needed to deduce the reduction to the remaining interval. -/
theorem checked_covers_sound {ph pc lh lc : List ℕ → ℤ} {M : ℤ}
    (nonneg : 0 ≤ M)
    (headRange : ∀ x, ValidWindow true x → -M ≤ ph x ∧ ph x ≤ M)
    (tailRange : ∀ x, ValidWindow false x → -M ≤ pc x ∧ pc x ≤ M)
    (headCover : CheckedCover true 25 (-4) ph lh)
    (tailCover : CheckedCover false 6 1 pc lc)
    (headLower : CompletionLowerBound true ph lh)
    (tailLower : CompletionLowerBound false pc lc) :
    (∀ n, ∃ k, T^[k] n < 10^15) ∧ (∀ n, ∃ B, ∀ i, T^[i] n ≤ B) ∧ H2 :=
  prefix_certificates_sound nonneg headRange tailRange
    (prefix_certificate_of_cover headCover headLower)
    (prefix_certificate_of_cover tailCover tailLower)

/-- Complete the conjecture by proving the finite-window checks and
convergence from the remaining finite set. -/
theorem convergence_of_checked_covers {ph pc lh lc : List ℕ → ℤ} {M : ℤ}
    (nonneg : 0 ≤ M)
    (headRange : ∀ x, ValidWindow true x → -M ≤ ph x ∧ ph x ≤ M)
    (tailRange : ∀ x, ValidWindow false x → -M ≤ pc x ∧ pc x ≤ M)
    (headCover : CheckedCover true 25 (-4) ph lh)
    (tailCover : CheckedCover false 6 1 pc lc)
    (headLower : CompletionLowerBound true ph lh)
    (tailLower : CompletionLowerBound false pc lc)
    (small : ∀ n < 10^15, ∃ k, T^[k] n = 0 ∨ T^[k] n = 1 ∨ T^[k] n = 5) :
    ∀ n, ∃ k, T^[k] n = 0 ∨ T^[k] n = 1 ∨ T^[k] n = 5 :=
  convergence_of_finite_interval
    (checked_covers_sound nonneg headRange tailRange headCover tailCover headLower tailLower).1
    small

end A323831Bridge

namespace A323831Verify

def evalScan (left : Option Nat) (w : List Nat) (right : Option Nat) : List Nat :=
  match w with
  | [] => []
  | a :: rest =>
    let next := rest.head?.or right
    let kept := evalScan (some a) rest right
    if left = some a ∨ next = some a then kept else a :: kept

def evalPass (w : List Nat) : List Nat := evalScan none w none

def evalColumns (carry : Nat) : List Nat → List Nat × Nat
  | [] => ([], carry)
  | d :: w =>
    let s := 2*d + carry
    let r := evalColumns (s/10) w
    (s%10 :: r.1, r.2)

def evalHead (c : Nat) (w : List Nat) : List Nat :=
  let r := evalColumns c w
  r.1 ++ if r.2 = 0 then [] else [r.2]

def evalDouble (front : Bool) (carry : Nat) (w : List Nat) : List Nat :=
  if front then (evalHead carry w.reverse).reverse else (evalColumns carry w).1

def evalNormalize (front : Bool) (w : List Nat) : List Nat :=
  if front then w.dropWhile (· == 0) else w

/-- Each internal row stores an eight-bit bound followed by nine fixed-width children. -/
structure Table where
  root : Nat → Nat
  row : Nat → Nat
  top : Nat
  width : Nat
  modulus : Nat

/-- Evaluate a numeric coordinate before passing it to multiple kernel calls. -/
def withNat (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | n + 1 => k (n + 1)

@[simp] theorem withNat_eq (n : Nat) (k : Nat → α) : withNat n k = k n := by
  cases n <;> rfl

def withPair (p : Nat × Nat) (k : Nat → Nat → α) : α :=
  match p with | (x, y) => k x y

@[simp] theorem withPair_eq (p : Nat × Nat) (k : Nat → Nat → α) :
    withPair p k = k p.1 p.2 := by
  cases p
  rfl

def label (table : Table) (node : Nat) : Nat :=
  if node < 256 then node else (table.row node) % 256

def advance (table : Table) (prev node digit : Nat) : Nat :=
  if node < 256 then node
  else ((table.row node) / 2 ^ (8 + table.width * (digit - (if prev < digit then 1 else 0)))) % table.modulus

def descend (table : Table) (prev node bound digit : Nat) : Nat × Nat :=
  if node < 256 then (node, bound) else
    withNat (advance table prev node digit) fun child =>
      withNat (min bound (label table child)) fun nextBound => (child, nextBound)

def descendUsingRow (table : Table) (row prev node bound digit : Nat) : Nat × Nat :=
  if node < 256 then (node, bound) else
    withNat ((row / 2 ^ (8 + table.width * (digit - (if prev < digit then 1 else 0)))) % table.modulus) fun child =>
      withNat (min bound (label table child)) fun nextBound => (child, nextBound)

theorem descendUsingRow_eq (table : Table) (prev node bound digit : Nat) :
    descendUsingRow table (table.row node) prev node bound digit =
      descend table prev node bound digit := by
  by_cases h : node < 256 <;> simp only [descendUsingRow, descend, advance, h, if_true, if_false]

def follow (table : Table) (prev node bound : Nat) : List Nat → Nat
  | [] => bound
  | digit :: rest =>
    if node < 256 then bound else
      withPair (descend table prev node bound digit) fun child nextBound =>
        follow table digit child nextBound rest

def initial (table : Table) (digit : Nat) : Nat × Nat :=
  withNat (table.root digit) fun node =>
    withNat (min (table.top % 256) (label table node)) fun bound => (node, bound)

def queryCode (table : Table) : List Nat → Nat
  | [] => table.top % 256
  | digit :: rest =>
    withPair (initial table digit) fun node bound => follow table digit node bound rest

def potential (table : Table) (w : List Nat) : Int := 1 - (queryCode table w : Int)

def fits (factor target : Int) (input depth len code : Nat) : Bool :=
  if 0 ≤ factor then
    decide (code + target.toNat + factor.toNat * len ≤ input + (-target).toNat + factor.toNat * depth)
  else
    decide ((code : Int) + target ≤ factor * ((depth : Int) - len) + input)

def checkRest (table : Table) (factor target : Int) (input depth : Nat) :
    List Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | [], len, _, _, _, bound => fits factor target input depth len bound
  | d :: r, len, cap, prev, node, bound =>
    if 0 ≤ factor && fits factor target input depth (len + 1 + r.length) bound then true
    else
      fits factor target input depth len bound &&
      match cap with
      | 0 => checkRest table factor target input depth r (len+1) 0 prev node bound
      | cap + 1 =>
        withPair (descend table prev node bound d) fun child nextBound =>
          checkRest table factor target input depth r (len+1) cap d child nextBound

def scanOutputs (table : Table) (front : Bool) (factor target : Int)
    (input depth : Nat) (w : List Nat) : Bool :=
  let word := evalNormalize front w
  if 0 ≤ factor && fits factor target input depth word.length (table.top % 256) then true
  else
    fits factor target input depth 0 (table.top % 256) &&
    match word with
    | [] => true
    | a :: r =>
      withPair (initial table a) fun node bound =>
        checkRest table factor target input depth r 1 7 a node bound

/-- The input to the continuation has ground digit values. -/
def withDigits (k : List Nat → α) : List Nat → α
  | [] => k []
  | a :: w => withNat a fun a => withDigits (fun rest => k (a :: rest)) w

@[simp] theorem withDigits_eq (w : List Nat) (k : List Nat → α) :
    withDigits k w = k w := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih =>
    simp only [withDigits, withNat_eq, ih]

def capped (table : Table) (factor target : Int) (input depth len : Nat) : Bool :=
  decide (0 ≤ factor ∧ (table.top % 256 : Nat) + target ≤
    factor * ((depth : Int) - len) + input)

def fastPass (table : Table) (front : Bool) (factor target : Int)
    (input depth : Nat) : Nat → List Nat → Bool
  | 0, _ => false
  | fuel + 1, w =>
    if capped table factor target input depth w.length then true
    else withDigits (fun kept =>
      if kept == w then scanOutputs table front factor target input depth kept
      else
        fastPass table front factor target input depth fuel kept &&
        (!cutLast w ||
          withDigits (fastPass table front factor target input depth fuel) kept.dropLast)) (evalPass w)
where cutLast (w : List Nat) : Bool :=
  match w.reverse with
  | a :: b :: _ => a != b
  | _ => true

def fastLeaf (table : Table) (front : Bool) (factor target : Int)
    (input : Nat) (w : List Nat) : Bool :=
  withNat w.length fun depth =>
    withDigits (fastPass table front factor target input depth 11) (evalDouble front 0 w) &&
      (!front ||
        withDigits (fastPass table front factor target input depth 11) (evalDouble front 1 w))

def checkTree (table : Table) (front : Bool) (factor target : Int) :
    Nat → List Nat → Nat → Nat → Nat → Bool
  | fuel, w, prev, node, bound =>
    if node < 256 && fastLeaf table front factor target bound w then true
    else
      match fuel with
      | 0 => false
      | rest + 1 =>
        withNat (table.row node) fun row =>
          (List.range 10).all fun digit =>
            if digit = prev then true
            else
              withPair (descendUsingRow table row prev node bound digit) fun child nextBound =>
                checkTree table front factor target rest (w ++ [digit]) digit child nextBound

def checkRoot (table : Table) (front : Bool) (factor target : Int) (digit : Nat) : Bool :=
  withPair (initial table digit) fun node bound =>
    checkTree table front factor target 7 [digit] digit node bound

/-- Replay exactly one shard of an exhaustive check. A split still permits
acceptance at any ancestor to retain short cylinders. -/
def checkShard (table : Table) (front : Bool) (factor target : Int) :
    List Nat → Nat → List Nat → Nat → Nat → Nat → Bool
  | [], fuel, w, prev, node, bound => checkTree table front factor target fuel w prev node bound
  | digit :: rest, fuel, w, prev, node, bound =>
    if node < 256 && fastLeaf table front factor target bound w then true
    else if digit = prev then true
    else
      match fuel with
      | 0 => false
      | n + 1 =>
        withPair (descend table prev node bound digit) fun child nextBound =>
          checkShard table front factor target rest n (w ++ [digit]) digit child nextBound

def rootShard (table : Table) (front : Bool) (factor target : Int)
    (first : Nat) (forced : List Nat) : Bool :=
  withPair (initial table first) fun node bound =>
    checkShard table front factor target forced 7 [first] first node bound

def checkBatch (table : Table) (front : Bool) (factor target : Int)
    (first : Nat) : Nat → List Nat → Bool
  | 0, forced => rootShard table front factor target first forced
  | depth + 1, forced =>
    (List.range 10).all fun digit => checkBatch table front factor target first depth (forced ++ [digit])

end A323831Verify

namespace A323831Verify

open A323831Bridge

theorem evalScan_eq (l r : Option Nat) (w : List Nat) :
    evalScan l w r = scan l w r := by
  induction w generalizing l with
  | nil => rfl
  | cons a w ih => simp [evalScan, scan, ih]

theorem evalPass_eq (w : List Nat) : evalPass w = localPass w :=
  evalScan_eq none none w

theorem evalColumns_eq (c : Nat) (w : List Nat) : evalColumns c w = doubleColumns c w := by
  induction w generalizing c with
  | nil => rfl
  | cons a w ih => simp [evalColumns, doubleColumns, ih]

theorem evalHead_eq (c : Nat) (w : List Nat) : evalHead c w = doubleHeadLE c w := by
  simp [evalHead, doubleHeadLE, evalColumns_eq]

theorem evalDouble_eq (front : Bool) (c : Nat) (w : List Nat) :
    evalDouble front c w = doubledWindow front c w := by
  simp [evalDouble, doubledWindow, evalColumns_eq, evalHead_eq]

theorem evalNormalize_eq (front : Bool) (w : List Nat) :
    evalNormalize front w = normalizePiece front w := rfl

private theorem follow_append_le (table : Table) (w : List Nat)
    (v : List Nat) (prev node bound : Nat) :
    follow table prev node bound (w ++ v) ≤ follow table prev node bound w := by
  induction w generalizing prev node bound with
  | nil =>
    induction v generalizing prev node bound with
    | nil => rfl
    | cons d tail ih =>
      simp only [List.nil_append, follow, withPair_eq]
      split
      · rfl
      · rename_i hn
        simp only [descend, if_neg hn, withNat_eq]
        exact (ih _ _ _).trans (Nat.min_le_left _ _)
  | cons d w ih =>
    simp only [List.cons_append, follow, withPair_eq]
    split
    · rfl
    · exact ih _ _ _

theorem query_append_le (table : Table) (w v : List Nat) :
    queryCode table (w ++ v) ≤ queryCode table w := by
  cases w with
  | nil =>
    cases v with
    | nil => rfl
    | cons d v =>
      simp only [List.nil_append, queryCode, withPair_eq, initial, withNat_eq]
      exact (follow_append_le table [] v _ _ _).trans (Nat.min_le_left _ _)
  | cons d w =>
    simpa only [List.cons_append, queryCode, withPair_eq] using
      follow_append_le table w v d (initial table d).1 (initial table d).2

theorem completion_lower (table : Table) (front : Bool) :
    CompletionLowerBound front (potential table) (potential table) := by
  intro y _ p hp
  obtain ⟨r, rfl⟩ := hp
  have h := query_append_le table p r
  unfold potential
  omega

theorem potential_range (table : Table) (w : List Nat) :
    -255 ≤ potential table w ∧ potential table w ≤ 255 := by
  have h := query_append_le table [] w
  change queryCode table w ≤ table.top % 256 at h
  have htop := Nat.mod_lt table.top (by decide : 0 < 256)
  unfold potential
  omega

end A323831Verify

namespace A323831Verify

open A323831Bridge

private theorem fits_spec (factor target : Int) (input depth len code : Nat) :
    fits factor target input depth len code = true ↔
      (code : Int) + target ≤ factor * ((depth : Int) - len) + input := by
  unfold fits
  split
  · rename_i nonneg
    simp only [decide_eq_true_eq]
    have cast (x y : Nat) : x ≤ y ↔ (x : Int) ≤ (y : Int) := by omega
    rw [cast]
    push_cast
    rw [Int.toNat_of_nonneg nonneg]
    have targetSplit : (target.toNat : Int) - ((-target).toNat : Int) = target := by omega
    have mul (a b : Nat) : factor * ((a : Int) - b) =
        factor * (a : Int) - factor * (b : Int) := by ring
    rw [mul]
    omega
  · rw [decide_eq_true_eq]

private theorem follow_le (table : Table) (prev node bound : Nat) (w : List Nat) :
    follow table prev node bound w ≤ bound := by
  induction w generalizing prev node bound with
  | nil => rfl
  | cons d r ih =>
    simp only [follow]
    split
    · rfl
    · rename_i hn
      simp only [withPair_eq, descend, if_neg hn, withNat_eq]
      exact (ih _ _ _).trans (Nat.min_le_left _ _)

private theorem follow_step (table : Table) (prev node bound digit : Nat) (q : List Nat) :
    follow table prev node bound (digit :: q) =
    follow table digit (descend table prev node bound digit).1
      (descend table prev node bound digit).2 q := by
  by_cases h : node < 256
  · simp only [follow, descend, if_pos h]
    cases q <;> simp [follow, h]
  · simp only [follow, if_neg h, withPair_eq]

private theorem checkRest_sound {table : Table} {factor target : Int} {input depth : Nat}
    {w : List Nat} {len cap prev node bound : Nat}
    (checked : checkRest table factor target input depth w len cap prev node bound = true)
    {s : List Nat} (pref : s <+: w) :
    fits factor target input depth (len+s.length)
      (follow table prev node bound (s.take cap)) = true := by
  induction w generalizing len cap prev node bound s with
  | nil =>
    have eq : s = [] := List.prefix_nil.mp pref
    simpa [eq, follow, checkRest] using checked
  | cons d r ih =>
    simp only [checkRest] at checked
    split at checked
    · rename_i all
      rw [Bool.and_eq_true, decide_eq_true_eq, fits_spec] at all
      rw [fits_spec]
      have q := follow_le table prev node bound (s.take cap)
      have le := pref.length_le
      simp only [List.length_cons] at le
      have h : (depth : Int) - (len + 1 + r.length : Nat) ≤
          (depth : Int) - (len + s.length : Nat) := by omega
      have mul := mul_le_mul_of_nonneg_left h all.1
      omega
    · rw [Bool.and_eq_true] at checked
      cases s with
      | nil => simpa [follow] using checked.1
      | cons d' s =>
        obtain ⟨ee, hp⟩ := List.cons_prefix_cons.mp pref
        subst d'
        have ln : len + (d :: s).length = len + 1 + s.length := by simp; omega
        rw [ln]
        cases cap with
        | zero =>
          simpa [follow] using (ih checked.2 hp)
        | succ cap =>
          have h := checked.2
          change withPair (descend table prev node bound d) (fun child nextBound =>
            checkRest table factor target input depth r (len+1) cap d child nextBound) = true at h
          rw [withPair_eq] at h
          simpa only [List.take_succ_cons, follow_step] using (ih h hp)

theorem scanOutputs_sound {table : Table} {front : Bool} {factor target : Int}
    {input depth : Nat} {w s : List Nat}
    (checked : scanOutputs table front factor target input depth w = true) (pref : s <+: w) :
    (queryCode table ((normalizePiece front s).take 8) : Int) + target ≤
      factor * ((depth : Int) - (normalizePiece front s).length) + input := by
  have hp : normalizePiece front s <+: normalizePiece front w := by
    cases front
    · exact pref
    · exact trimLeading_prefix pref
  generalize normalizePiece front s = x at hp ⊢
  unfold scanOutputs at checked
  rw [evalNormalize_eq] at checked
  generalize normalizePiece front w = y at hp checked
  dsimp only at checked
  split at checked
  · rename_i all
    rw [Bool.and_eq_true, decide_eq_true_eq, fits_spec] at all
    have bound := query_append_le table [] (x.take 8)
    change queryCode table (x.take 8) ≤ table.top % 256 at bound
    have le := hp.length_le
    have h : (depth : Int) - y.length ≤ (depth : Int) - x.length := by omega
    have mul := mul_le_mul_of_nonneg_left h all.1
    omega
  · rw [Bool.and_eq_true] at checked
    apply (fits_spec factor target input depth x.length (queryCode table (x.take 8))).mp
    cases x with
    | nil => simpa [queryCode] using checked.1
    | cons a x =>
      cases y with
      | nil => simp at hp
      | cons b y =>
        obtain ⟨eq, pre⟩ := List.cons_prefix_cons.mp hp
        subst b
        have h := checked.2
        simp only [withPair_eq] at h
        simpa only [List.length_cons, Nat.add_comm 1, List.take_succ_cons, queryCode, withPair_eq]
          using checkRest_sound h pre

end A323831Verify

namespace A323831Verify

open A323831Bridge

private theorem capped_score {table : Table} {factor target : Int} {input depth len : Nat}
    {w : List Nat} {front : Bool}
    (h : capped table factor target input depth len = true)
    (short : (normalizePiece front w).length ≤ len) :
    (queryCode table ((normalizePiece front w).take 8) : Int) + target ≤
      factor * ((depth : Int) - (normalizePiece front w).length) + input := by
  rw [capped, decide_eq_true_eq] at h
  have bound := query_append_le table [] ((normalizePiece front w).take 8)
  change queryCode table ((normalizePiece front w).take 8) ≤ table.top % 256 at bound
  have h₁ : (queryCode table ((normalizePiece front w).take 8) : Int) + target ≤
      (table.top % 256 : Nat) + target := by omega
  have h₂ : (depth : Int) - len ≤ (depth : Int) - (normalizePiece front w).length := by omega
  exact h₁.trans (h.2.trans (add_le_add_left (mul_le_mul_of_nonneg_left h₂ h.1) _))

private theorem norm_short (front : Bool) (w : List Nat) :
    (normalizePiece front w).length ≤ w.length := by
  cases front
  · rfl
  · exact trimLeading_length w

private theorem cutLast_true {w : List Nat} {a : Nat} (h : LastSingleton w a) :
    fastPass.cutLast w = true := by
  obtain ⟨r, rfl, hh⟩ := h
  unfold fastPass.cutLast
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append]
  cases e : r.reverse with
  | nil => rfl
  | cons b rest =>
    have eq : r.getLast? = some b := by
      rw [← List.head?_reverse, e]
      rfl
    simpa [eq, eq_comm (a := a)] using hh

private theorem fastPass_sound {table : Table} {front : Bool} {factor target : Int}
    {input depth : Nat} {w u : List Nat} (ht : StripTerminal w u)
    {s : List Nat} (hp : s <+: u) {fuel : Nat}
    (h : fastPass table front factor target input depth fuel w = true) :
    (queryCode table ((normalizePiece front s).take 8) : Int) + target ≤
      factor * ((depth : Int) - (normalizePiece front s).length) + input := by
  induction fuel generalizing w u with
  | zero => simp [fastPass] at h
  | succ fuel ih =>
    simp only [fastPass] at h
    split at h
    · exact capped_score (by assumption) <|
        (norm_short front s).trans (hp.length_le.trans (stripTerminal_sublist ht).length_le)
    · simp only [withDigits_eq, evalPass_eq] at h
      cases ht with
      | stop eq =>
        simp only [eq, beq_self_eq_true, if_true] at h
        exact scanOutputs_sound h hp
      | @next w v u ne move terminal =>
        simp only [beq_eq_false_iff_ne.mpr ne, Bool.false_eq_true, if_false,
          Bool.and_eq_true] at h
        rcases move with rfl | ⟨a, eq, single⟩
        · exact ih terminal hp h.1
        · have hv := h.2
          simp [cutLast_true single, eq] at hv
          exact ih terminal hp hv

theorem fastLeaf_sound {table : Table} {front : Bool} {factor target : Int}
    {input : Nat} {w : List Nat}
    (h : fastLeaf table front factor target input w = true) :
    CheckedLeaf front factor target (1 - (input : Int)) (potential table) w := by
  intro c hc u s ht hs
  simp only [fastLeaf, withNat_eq, withDigits_eq, evalDouble_eq, Bool.and_eq_true] at h
  have c01 : c.val = 0 ∨ c.val = 1 := by have := c.isLt; omega
  have check : fastPass table front factor target input w.length 11
      (doubledWindow front c.val w) = true := by
    rcases c01 with zero | one
    · simpa only [zero] using h.1
    · have hf : front = true := by cases e : front <;> simp_all
      simpa only [one, hf, Bool.not_true, Bool.false_or] using h.2
  have inequality := fastPass_sound ht hs check
  unfold potential
  omega

end A323831Verify

namespace A323831Verify

open A323831Bridge

private theorem no_adjacent_repeat {a : Nat} {p q : List Nat}
    (h : localPass (p ++ a :: a :: q) = p ++ a :: a :: q) : False := by
  unfold localPass at h
  rw [scan_append] at h
  simp only [List.head?_cons, Option.some_or, scan.eq_2 _ _ a (a :: q),
    or_true, if_true] at h
  have len := congrArg List.length h
  simp only [List.length_append, List.length_cons] at len
  have h₁ := (scan_sublist none (some a) p).length_le
  have h₂ := (scan_sublist (some a) none (a :: q)).length_le
  simp only [List.length_cons] at h₂
  omega

private theorem getLast?_ne_next {x w v : List Nat} {prev digit : Nat}
    (last : w.getLast? = some prev) (eq : x = w ++ digit :: v)
    (stable : localPass x = x) : digit ≠ prev := by
  intro same
  subst digit
  have hn : w ≠ [] := by intro h; simp [h] at last
  have repr : w.dropLast ++ [prev] = w := by
    rw [List.getLast?_eq_some_getLast hn] at last
    rw [← Option.some.inj last, List.dropLast_concat_getLast hn]
  rw [eq, ← repr, List.append_assoc] at stable
  exact no_adjacent_repeat stable

private theorem follow_cons (table : Table) (digit prev node bound : Nat) (r : List Nat) :
    follow table prev node bound (digit :: r) =
      follow table digit (descend table prev node bound digit).1
        (descend table prev node bound digit).2 r := by
  by_cases h : node < 256
  · simp only [follow, descend, if_pos h]
    cases r <;> simp [follow, h]
  · simp only [follow, if_neg h, withPair_eq]

/-- Every accepted cylinder contains the checked prefix as a prefix of the
input. Transparent lower bounds are carried forward along the same path. -/
theorem checkTree_sound {table : Table} {front : Bool} {factor target : Int}
    {fuel : Nat} {w r : List Nat} {prev node bound : Nat}
    (h : checkTree table front factor target fuel w prev node bound = true)
    (len : (w ++ r).length = 8) (remaining : r.length = fuel) (positive : 0 < w.length)
    (last : w.getLast? = some prev) (valid : ValidWindow front (w ++ r))
    (lookup : queryCode table (w ++ r) = follow table prev node bound r) :
    ∃ d : Fin 8, CheckedLeaf front factor target (potential table (w ++ r)) (potential table)
      ((w ++ r).take (d.val + 1)) := by
  induction fuel generalizing w r prev node bound with
  | zero =>
    simp only [checkTree, withNat_eq, descendUsingRow_eq] at h
    split at h
    · rename_i accepted
      rw [Bool.and_eq_true] at accepted
      have hnd : node < 256 := of_decide_eq_true accepted.1
      have hb := accepted.2
      have eqb : follow table prev node bound r = bound := by
        cases r <;> simp [follow, hnd]
      let d : Fin 8 := ⟨w.length - 1, by simp at len; omega⟩
      have hd : d.val + 1 = w.length := by dsimp [d]; omega
      refine ⟨d, ?_⟩
      simpa [hd, potential, lookup, eqb] using fastLeaf_sound hb
    · contradiction
  | succ fuel ih =>
    simp only [checkTree, withNat_eq, descendUsingRow_eq] at h
    split at h
    · rename_i accepted
      rw [Bool.and_eq_true] at accepted
      have hnd : node < 256 := of_decide_eq_true accepted.1
      have hb := accepted.2
      have eqb : follow table prev node bound r = bound := by
        cases r <;> simp [follow, hnd]
      let d : Fin 8 := ⟨w.length - 1, by simp at len; omega⟩
      have hd : d.val + 1 = w.length := by dsimp [d]; omega
      refine ⟨d, ?_⟩
      simpa [hd, potential, lookup, eqb] using fastLeaf_sound hb
    · cases r with
      | nil =>
        simp at remaining
      | cons digit r =>
        have hd : digit < 10 := valid.2.1 _ (by simp)
        have neq : digit ≠ prev := getLast?_ne_next last rfl valid.2.2.1
        rw [List.all_eq_true] at h
        have sub := h digit (List.mem_range.mpr hd)
        rw [if_neg neq, withPair_eq] at sub
        have eq : (w ++ [digit]) ++ r = w ++ digit :: r := by simp
        rw [← eq]
        apply ih sub (by rwa [eq]) (by simpa using remaining) (by simp) (by simp) (by rwa [eq])
        rw [eq, lookup, follow_cons]

theorem cover_of_roots {table : Table} {front : Bool} {factor target : Int}
    (roots : ∀ digit : Nat, digit < 10 → (front = true → digit ≠ 0) →
      checkRoot table front factor target digit = true) :
    CheckedCover front factor target (potential table) (potential table) := by
  intro x hx
  cases x with
  | nil => have := hx.1; simp at this
  | cons digit tail =>
    have hd : digit < 10 := hx.2.1 _ (by simp)
    have lead : front = true → digit ≠ 0 := by
      intro isFront eq
      apply hx.2.2.2 isFront
      simp [eq]
    have check := roots digit hd lead
    simp only [checkRoot, withPair_eq] at check
    have len : tail.length = 7 := by have := hx.1; simp at this; omega
    exact checkTree_sound check hx.1 len (by simp) (by simp) hx (by simp only [queryCode, withPair_eq, List.singleton_append])

theorem certificate_of_roots {table : Table} {front : Bool} {factor target : Int}
    (roots : ∀ digit : Nat, digit < 10 → (front = true → digit ≠ 0) →
      checkRoot table front factor target digit = true) :
    PrefixCertificate front factor target (potential table) :=
  prefix_certificate_of_cover (cover_of_roots roots) (completion_lower table front)

end A323831Verify

namespace A323831Verify

theorem checkTree_of_shards {table : Table} {front : Bool} {factor target : Int}
    {fuel depth : Nat} {w : List Nat} {prev node bound : Nat} (small : depth ≤ fuel)
    (checks : ∀ forced : List Nat, forced.length = depth → (∀ d ∈ forced, d < 10) →
      checkShard table front factor target forced fuel w prev node bound = true) :
    checkTree table front factor target fuel w prev node bound = true := by
  induction depth generalizing fuel w prev node bound with
  | zero => exact checks [] rfl (by simp)
  | succ depth ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [checkTree, withNat_eq, descendUsingRow_eq]
      split
      · rfl
      · rename_i rejected
        rw [List.all_eq_true]
        intro digit mem
        split
        · rfl
        · rename_i different
          rw [withPair_eq]
          apply ih (by omega)
          intro forced len valid
          have digits : ∀ d ∈ digit :: forced, d < 10 := by
            intro d hd
            simp only [List.mem_cons] at hd
            rcases hd with rfl | hd
            · exact List.mem_range.mp mem
            · exact valid d hd
          have h := checks (digit :: forced) (by simp [len]) digits
          simpa only [checkShard, rejected, Bool.false_eq_true, if_false, if_neg different, withPair_eq] using h

theorem checkRoot_of_shards {table : Table} {front : Bool} {factor target : Int}
    {depth first : Nat} (small : depth ≤ 7)
    (checks : ∀ forced : List Nat, forced.length = depth → (∀ d ∈ forced, d < 10) →
      rootShard table front factor target first forced = true) :
    checkRoot table front factor target first = true := by
  simp only [checkRoot, withPair_eq]
  exact checkTree_of_shards small (by simpa only [rootShard, withPair_eq] using checks)

theorem checkBatch_of_next {table : Table} {front : Bool} {factor target : Int}
    {first depth : Nat} {forced : List Nat}
    (checks : ∀ digit : Nat, digit < 10 →
      checkBatch table front factor target first depth (forced ++ [digit]) = true) :
    checkBatch table front factor target first (depth + 1) forced = true := by
  simpa only [checkBatch, List.all_eq_true, List.mem_range] using checks

theorem checkBatch_sound {table : Table} {front : Bool} {factor target : Int}
    {first depth : Nat} {forced : List Nat}
    (checked : checkBatch table front factor target first depth forced = true)
    {rest : List Nat} (len : rest.length = depth) (digits : ∀ d ∈ rest, d < 10) :
    rootShard table front factor target first (forced ++ rest) = true := by
  induction depth generalizing forced rest with
  | zero =>
    have eq := List.length_eq_zero_iff.mp len
    simpa only [eq, List.append_nil, checkBatch] using checked
  | succ n ih =>
    cases rest with
    | nil => simp at len
    | cons a r =>
      simp only [checkBatch, List.all_eq_true, List.mem_range] at checked
      have sub := checked a (digits a (by simp))
      have short : r.length = n := by simpa using len
      have valid : ∀ d ∈ r, d < 10 := fun d h => digits d (List.mem_cons_of_mem a h)
      simpa only [List.append_assoc, List.singleton_append] using ih sub short valid

theorem checkRoot_of_batch {table : Table} {front : Bool} {factor target : Int}
    {first depth : Nat} (small : depth ≤ 7)
    (checked : checkBatch table front factor target first depth [] = true) :
    checkRoot table front factor target first = true := by
  apply checkRoot_of_shards small
  intro forced len digits
  simpa only [List.nil_append] using checkBatch_sound checked len digits

end A323831Verify

namespace A323831Verify

inductive PackedTable where
  | empty
  | leaf (bits : Nat)
  | branch (zero one two three : PackedTable)

def PackedTable.get (index width base : Nat) : Nat → PackedTable → Nat
  | _, .empty => 0
  | _, .leaf bits => (bits / 2 ^ (width * (index % 8))) % base
  | 0, .branch _ _ _ _ => 0
  | level + 1, .branch zero one two three =>
    let branch := (index / 2 ^ (2 * level + 3)) % 4
    match branch with
    | 0 => PackedTable.get index width base level zero
    | 1 => PackedTable.get index width base level one
    | 2 => PackedTable.get index width base level two
    | _ => PackedTable.get index width base level three

end A323831Verify

namespace A323831Verify

private def headBlock0 : PackedTable := (.branch (.branch (.branch (.branch (.leaf 0x8c01f0418105041002300c403100c8e00050048019007803500d403500d40353500a803500d4035008c03500e003800e0e003800e003800a402900a402900400123800d403500d410200d8032012c10104012c0050048006007802a0070023008c0232a012c04b012c04b012c02100e803a00e92c03a00e803a00e803a00c803200c80373a)
(.leaf 0xe803a00e803a00e803a00e80210084e803600d803600d803600e003800e00383800e0038008c02300d403500d40350119180460118046011804600c802d00b402d4600ac02b00d803600ac10a00d003c04211002b00ac02b00ac02b00e4109011003e4400ac02b00ac02b00ac044011004401111003c00f003c00f003c00c803400d00353c)
(.leaf 0xd403500ac02b00ac023008c03500d4d403700dc037045404100d0042010804a4a00dc03700dc03700dc03700dc114011110041010404100ac02b0014005001400f410448110043410c00b8037042c107040d2c01f0070023007c023008c03b00ec1113b00d403500d4035007002200880220088d403a00e810f00e8023007c03600d810e3a)
(.leaf 0x1480520148052013c04f013c04f01394800a0074023007811d047003c010011b49008002000b402d00e403900e403900e4e403900e403900e4020010c043010803c4300c003000c0049012403000c003000c12403f00fc03f046402d011804600b402d46010404101040410104041010404100e9040410104041010404100fc03f00fc03f41))
(.branch (.leaf 0x1c004001001d00e003800e003c00f0f0015007802900b812500c803600d803a4900c804301240490124041010403f00c92403500d403900dc04400f0032010403d4400cc03601100440130047011c04d04893c04d013412100d8036011804601180464f013c04f013c045007401d007401d00753c052047c11e04680390110118045c11652)
(.leaf 0x144051011012e00e403600d812b04a94403f00fc03f04b404e00fc12c00d40354e00fc03f00fc03f00fc03f00fc03500d4fc01c007003100c4031007001c007001c3100d803600d803600d803600d8036013d3c03604a4128012c12700f003c00c80324b00d8036007401d00c803200c803200c8d8026009802600980400110044011004444)
(.leaf 0xf403d00f0136012013504d013300f52002f00bc02f00bc021008403a00e803a3a00bc02f00bc02f00bc03900e40390080e403a00e8040010404101040410104041410104041010402800a003d00f403d00f50403200c803900e4034008401f005c01239010c043010c043010c03300cc03301313003100d8048012804a012804000c40314a)
(.leaf 0xb003900e4024008402c00b002e00a4e403200c8032012804a0110044012804a4a00f413c04ec13a04dc13204c413000cd3c02c00b002400b002400c803200d803636013c04f013c04f00fc03f00fc02600993c03f00fc03f00fc03700e413900ec1383f008002000e403900cc03300cc03300cce403b00ec03b00f403d0048024002c01d3d))
(.branch (.leaf 0xf803e00f803e00f804b012c047011d2c042010c043010c03a00f014500c80324300f003c00a802a008c03200c803200c8f003200c803200c803a00e803a00e80323a00b002c00b002c00b0024007c0170048b003900e403900e40390504140011404547011404501140450114047011c047011d1c047011c047011c04700e803a011c04747)
(.leaf 0x538047053404c052c047011c04700c96804d013404d011c047011c047011c0474d011c047016414c015c059016405901656805901640590164041016805a01040415a010c04301580560100040010004001015814904f412f049812400f012304801135201081480518144050c03a050813f04f92c03400d003600c8147011c04200c80324b)
(.leaf 0x110044011003a00e403900e403900e51003b00ec03b00d403a00e803900e40393b00b002200d403500c4013004c013004cd403200d8153054404101140450114045450098152008002000d803600d803600d8e402b00ac02b00ac03700dc03100c40393900d803600e8029008402c00d403500d4e804501140450114045013c04f014c04f53)
(.leaf 0x140050013403700dc04a012804a0129400480120048012002f013804e013804e4e013804e013804e0138010004002100893804e013804e00e403900e403900e40394e0568158055c156010c039055402a00a95003b00ec03b00ec03900e4159013c0454f00d803600d8043010c04d013404d013534054013404501140450114045011404554))
(.branch (.leaf 0x598164014816300dc162057815d05714c165013404d013403a00e803a00e803a53014c053014c053013404d013404d00d14c047011c047011c03900e403900e402d47014805201480520114045011404501154803600d803900e4161057c04a01280485000dc037012804a013c04f013c04f05813c04f013c04f013c04d0010004001c0074f)
(.leaf 0xb402d0118046011803d00e403900e51803900e403100c403101000400100040400144051014416c00e404805ac16900e94c014003800e0084043010c043010c04343012004801200480120048014c16a011d4c05001400500140050011c047011c04750011c04700e803a00b803a00e803a00e91c03a00e803a014c05300e803a00e805053)
(.leaf 0xec02a00e403900e403a00e803a00e8ec03a00e803a00e803a00e803a05d40354e013803500d403500d403500d403500d538034013404d00d003d00b003e00f80454d05c817105c0167056c154054014f012d6803800e003800e003500d403500d40353800ac02b00ac02b00c803200c803200c8c8015007802400b816f05b804005b416853)
(.leaf 0x5f817d00a0017005c17c00b802400550403b010403f00fc02c00d002c00b002c4100040010004001009c02700a8027009ca800a002800a002800a0038014008c0232305e817800e402f00bc04b05dc17605d13804401100440110048012004805e404348010c043010c02a00a8043010c043010d0c03500d403500d4020008003200e403939)))
(.branch (.branch (.leaf 0x2800a002800a002800a005401500545418500ac02b00b418405fc02d00b402d410028012004801e008c023008c023008c8c02a00a802a00b018300641820604180320044011004801d006403200a40260098c80190064019006401900380200040010200048012001c007001c01200480120068680100048015006c014000400100040011b)
(.leaf 0x480120048012003801c007001c00707002800a002800a002800b802e007c01f2e009c032009c040009c013004c013004d0002b00ac02b00ac03400d0034062c1883400ac01206280120048017005c1890098ac018006000e00280120048012004801218004801200480120048017005c017005c5c02c004c013061c0150018001000400e2c)
(.leaf 0x40010004001002800a002800a005858020007c01f00640120048012003400d20007401d0010004001000d003401900989819300a8191064018f063818d009c02c40007001c0058192002800e008c02300648c01e007801e0078017005c01700640212100500140050014006801a0068012004868018009c02300380150054015005401527)
(.leaf 0x400100040010004001000400290098a401600580160058016007802a00900122a0670022007419b004c01600580160058b002100840210084021008402100b00202c0060023008c023008c023008c023008c8c016005802600bc02f001800100380022f00a002c00b002c00b002c00b002c00b0b0016005802b00901970058196005c1952b))
(.branch (.leaf 0x698025009400f003c02f00bc02f00bcbc023008c01a00a0027009c027009c0272800541a4009002e00ac02b00ac01a0084b801000401a30688013008401e00a00192800840150080020001401e007001c00708401d00880120024011001c003000400122068001f00c4018067819d06681990660c401b0080021009c0280094025067c02629)
(.leaf 0xac02b00ac02b00ac02b00ac02e00d8d802800e41ad00d0028008c023008c038410004004002400300ac03b010403f00fd041ab06a802b00ac02b00b002c00b002c4100a002800a002800a002800b00340105040370080026007800f003c01c007001c3706a01a506841940630186011004405ed3803400d003400d002c00b0038069c01f38)
(.leaf 0x7801e008c027007001c007001c00709c01200280120048013004c1b500b01b42c001c007001c007001c014003802100848401d008801200240170004001000400122004c1b206c41b0006403200c803200c8c8013004c013004c01d007401d008401d21007401e007801e007401d007401d00747802800a002800900150054015005401528)
(.leaf 0x580160058016004c013004c013005c5c0150074026007401e007801e007801e26003400b003c00f008002000800200080800250094025009401000a4022004c02529009c01d007401d007001c007001c00709c1b9008c01900541b606cc1af06b80354100941b8007c1b7003400f00940260080ac01f007c01f007c01e00a002b00480122b))
(.branch (.leaf 0xa802a00a4033009c02900a402900a4cc01c007001c007003500a002c004c0133507101c006f41bc06ec02e00ac0210070bc014070c010070801a006401700641c1250050014007c0160040010004001000407c00400100080060007001c007001c00718005c017005c017005c017005c01700949402f06fc1be006801a009002400580112f)
(.leaf 0x7381cd07301cb07241c8071c1c60070f403100c402c00b002600c003000c0030310034001003c00f00e003800ec0360088ec0220088022008802900a402900400102900901ca00f403800ec03b00ec03b00ecf403000c003000c0026009803b00ec0223b00e0038009c02700b803600b00270080e0021009c0200080021006801a006801a27)
(.leaf 0xec03b00ec03b00bc02200880220088ec02c00b0038075402400901d407441d03d00e403900e402d00a802a00a802a00a8e401e00d81d3074801e00d803600d8036370004001001000b00dc03700d4027009cdc02700d003400d003400d003400d00343400d803600d802900a4001004800f0034d802000cc03400e403300f403d00f40323d)
(.leaf 0x180010038002003c00a00480120078781dd00b01dc00a402c07681d8008c02c410104041010404100d803600a002800a10402800a01db008c01300b002c00a402930008802200c0017008c023008c023008cc002c00b002c00b002c076402000b802e2e00b402d00b402d00b402000800200080b41d700f002b00ac02d0004012004400d3c))
(.branch (.leaf 0xa802100a802a00a802a00a802a00a8a8027009c027009c02700ec03b00880223b007c01f007c01f00c401400b402d00a8c40210044017005c0080018012002801821002c01500480120048017009401f009c9c00d007002500980200070011004801226078004407781d600fc1cf07141ba06b1101df00a402400b802d00b402d00b402d2e)
(.leaf 0x7b81ec009c027007801900940250094bc02700b002c00b002c07b402a00b402a2d00b002c00b002b00ac00100040010004b002b00bc0200080027009c027009c0272f00b402b00ac02b00ac02b00ac02b00acb402b00ac02b00ac02b00ac02c00b002c2c001c001003801607a01e600881e500a8ec013004c020008002a079c02100b002c2c)
(.leaf 0xec03b00ec03b00ec03b00ec03d011514048012004200bc02f00f003c00f003c4807d01f200b002e00b0027009c027009d1402f00bc1f3011403f010c043010c0434500bc02f00bc02f00bc02f00bc02e00fcfc03007c403800e003800e003800e00383800c003000e001f00e003800e003800e0e01ef07ac02b07a81e900781e4078c1e23b)
(.leaf 0x94025009402500901fe07f40240088c002400900240090030000400100040013000b402d008c023008c02400900240090b4007000400e002402d07ec02a00a802a3000c003000c003000c0030005c02800a0c003600d80360074024009002400900243600580160058016005802f00bc02f00bcbc021008403a00e802d00bc02f07dc1f648)))
(.branch (.branch (.leaf 0xbc02300cc03300cc03100c402b00accc205008403a00e803500f803e081001640009402b007c1b7009802600980260098ac04000b0027009c027008c023008c01a40007420208001fc07e81f907e01f500ed200250094025009402e00b802808040162e00800200080020008001b005800c00308002507fc02600780190064019009403030)
(.leaf 0x8003400e00350838207081820307c12020d082c20900c403300b020800c003039000400e0058009083003000a802a00a8c001d007401d007402b000800100040012b00d020a006c01b0058016005802200b4d001a006801a000801a006801a006801a1a00ac02b00b401e008c023008c023008cb403900e402a00a802000c003000c003039)
(.leaf 0x148052014805200e4039014803900e54804e013821500e804f013c04f013c04f4f013c04f00d803600e803a00e803a00e93c04b012c04b013804a012804a012804a4e012804a012803100c403200c803200c92803100c403100c4031011004e013804e4e013c04f013c04f013c03200d804b012d3c032007403600d80360104041010c02e43)
(.leaf 0x128032012c04b012c04b012c04b012d2c03f087421b086004e0840044011004457012804a012804a013804e087004300d53804e013804e013804e00e003800e00384e012c04b012c04b0110044011021a01455c03e00f803e00f803e014c057086405757015c057015c05700f8057015c057015d5c052085c216085004a084c212084404b52))
(.branch (.leaf 0x13404d013404d00c8041010404b012d340410104041011c047011c04600b802e4701102240144051014405101442230105440440110044011005001400500140050500144051012004e00e003c00f003c00f14405001402210880051013821f013404d59014005001400500154055015405501555404e013804e013804e013804e016405959)
(.leaf 0x8b8048012003900c804b08b422c00f95c0480120048012004a012804a00fc0484a00f803e00f803e00f8057015c057015d5c031012804a012804a08ac03100e00384a012804a012804a012804a012803100c5280380140229089c2260078021009801650005c025007c02700dc050014022800dd4005001400500140050014003700dc03750)
(.leaf 0xd803600d803608d803508d403100c4f403600d803700f403d005401200480123d00d403500c403100c401c007001c0070d423308c802e00cc03900e403900e42304400c403100c403100c403100ec03b00ecec0410104041010403c00f003c08c402c4400f0044011003d00f402b007c03800e11003000c0030005c0170108042010804242)
(.leaf 0x11004401100440110044011004400c91003500d423d008c03808ec03500880383c00d403500d403500cc03c08f0030008cf003c00f003000c0030000c00300040063c00e003800e003800e003800ec03b00d4ec23900e80220088022011004a012804a4a0098026009802600b802e00ec03b00ecec23708d0044011004908bc22a089422259))
(.branch (.leaf 0xa4029010804200a4048012004901252403500d403500d40350084011005c0083500fc03f00fc0490910039011002b00ad2403600d803600d803600c003000c003036007c24200d801f00a803500d403500d4e002b00ac02b00ac021090401f007c0273800e003600d803000d400100100010004e0020008002c00c803900bc03f011023f44)
(.leaf 0x9c027009c027009c02700c803600d8d803f010003a00e800f0038021008401a4000ac02b00ac02b00b002c00b002c00b0b002d00b402d00b4014005802800a00282d002800f004800d006802000ac02b00acac249092024500d824300c424008f823a53014c052013c04300e803a00e803a00fd4c043010c043010c030091c246011804649)
(.leaf 0x9425600f8025009402f095025100fcfc021008425500c003000c003000c00173000c003000c003000c003000c0017005cc0012004802b094c01a094801600b002c2c00ac02b00ac02b005c017005c0010004ac02c00b002c00b002c005c013004c0132c00b002c009c028004c01900ac03200c8c824f093824d093024b009c020008402540)
(.leaf 0x110044097825c00ac25b00a025a09651000a003c00d003825d00d002d00b802e3400c003000c003000c003400d003400d0d002300b003c00a401200a4029008c0233c00a0028010404100dc03700c803200c90402600e803a00e803a00e803a00e803a3a00d003400d0034096003500dc01e0078dc00f0004001002002f00bc02f00d403535))
(.branch (.leaf 0x9c027009c027009002a00a802a00a8a802a00a801e0078013004c013004c0132a0084021008402100a802a00a802a00a8a801600a402f00b002c00d802d00b402d3600f003c00f003500d0021009c0260058f0261098002800a0036010404100a00284100900240090024009002b00880220088ac00a004800d00380150054015008001d20)
(.leaf 0x9402b007c03200ac02b00ac02b00acc802c00b002c00b002c009003200c80323200a003909b026b00a002e00b802e00b9040010010001000402b00ec04100fc03f4100b003400b002c00d003400d003400d0d002e00b8027005402b007400800780132e009c0270084027009c027009c027009c9c2670998265099003f011404500ec03645)
(.leaf 0x500140050014007801e00a402900b4b401e007801e0078028007401e003c013280090024008c023009002e00b802e00b8b802a00a802a00a802a00dc27300e80353a00dc03700dc03700dc03700dc03a00e8e803b00ec04309c402e00b802e00b802e4300dc023008c02d00b402d00a801e0078dc26f008c01e00b426e06bc26d09a826941)
(.leaf 0x13004c013004c013004e013804401616027d0928238087820f07841a905cc14a5a09f027209c0268098c262097c25709411427b09e4030008427809d827500b42743a00d0034008001d0078027009c02709e8d0027009c027009c027009002400940252700e803a00e802100c003000c003000c0e802d00b402d09dc02d00a802a00a802a2d)))
(.branch (.branch (.leaf 0xcc03300d403500d403800cc03300bce004001000590a142840a0c282013804c5b0164059016405900e0051013804e01396404e013804e013804a012804a00c40314e00dc037014005001400560108042016d6c05b01440510164042013804e013804e5b0170280013004c013004c013027f01657005a01080420108043010c043010c0435a)
(.leaf 0xb802e0094025007001c007001c0070b801a006801a00a8033009c027009c0273300e803a00e803a00b028c0a2c02b0a28e8023008c023008c023008c02700b40152d006801a006801a006801a006802a00cccc02800a002800a802a00a802a00a802a2a007c28800d801f00cc03300cc03300b0e0012005802b004802100e001f007c02738)
(.leaf 0x8802200880220088022008802800a0a00280a5403f00f803e00a429300d00343f00a0028006c294009802600a003f00fcfc02500940250094027009c03400d001b3400b402d00b402d00b403300ec03400d0ec291010403d0a342890a1c0430a182815c0a4028f0a3803500ec04101040410105040210088022008802200b802800ec0253b)
(.leaf 0xcc03300e003800b401400a402900a4e029d00bc03200c802c00d803600d8036360048006002c00d00c002900a402900a4c002b00ac02b00ac02b00e40390a6c2994400ac03600ac0370a6804100ac02800a11004101040410104044011004400ac02b44008c03b00ec022008803500d403500d4ec0350a5c03200c803200d403500d403535))
(.branch (.leaf 0xb002c00b002c00b002c00b003000e8e82a500d803300cc03600d803601000274200fc04200ec03b00e803f00fc03f00fd08042010803c0a8c03800e00380a880384200c403100c403100b803700dc01e0078dc03800e003800e003800bc03b00e00383b007c03800d802a00fc03f00fc02d00acfc03f00fc0430a7c03800b003500d403543)
(.leaf 0xa40420ab8037009c027009c027009d0803900e4027009c020008003700dc03739013804e013804e0138035013804e0139382ab0a982a40a842a00a7829c0a60296480aa8042010804200b002c01082a80a9d2004201082a900b0048012004801080424801040410104041011404500dc02c00b114042010804201080420110044011002c44)
(.leaf 0x7c01f007c0200080020008002000808003600d803600d802f00bc02f00b802e3600ac02b00ac02b00ac02b00800200088ac01f009c02d00b402d00b402d00802b32d00580160058016005801e007801e00787803300e003500e001f009c02e00d802c380ac00420abc0400100042012004b0ab564059014004d01340490124042010804259)
(.leaf 0x14c053014c05300e803a00e803a00e94c2bd0af00420aec03800f003c00f00395000e40490124049014004901240490125400490108042010803800e0039011404549010804200e003800e003800e003800e10803800e40390ae42b60ad42b40ac8051510084038007c02700e403900e42b80adce403900e403900d40350018007001c00639))
(.branch (.leaf 0xb1803000e02c500e003800e003800e10804201080420108042010802900a40294200e403900e403900e403900e40200080e403800e003800e002c00b003f00fc04444011003e00fc04200fc03f00fc03000c11003a00e803a00e803a00e403900e40393a01480520148052014805201480520b014c04f013c04f013c04f00e803a014c05353)
(.leaf 0xb382cc0b1c2c40b0c03f0b082c10afd4c038007c01f009c03300cc03000c82cd420104041010403f00fc03f00fc03f0109080480b2c041010403b00a42ca0b2403948010804201080290104041010404101050802900a402900a402900dc04101080424200fc03f00fc03f01082c800a403900e50803200c803200c803200a402900a402932)
(.leaf 0x84011005c0170020006002400900248403801102d50b502d00b3c2be0ae82b15d00e003800e003800e00460108048012120042010804201280500b4c2d201100445d0140050014005001400500140050014d4c053016805a0b4404400ac02b00ac02b5d016805a0140050011005d01100440111740440110044011003200c803200ac02b44)
(.leaf 0xb4026008c01f0b7802000800200080d801e007801e007801e00d8029007401d3600ac034007c023007001f00bc02a00b4d02db0b6003b00ec03b00e003800e00383b00e02da007c2d900a4030007c02f00c8e002e00d802700800010008006000c00136003c00f002c008004401100a402a0098a8025007c01f007c01f0b5c032009801f32))
(.branch (.leaf 0xa42e60b9003600b402d00b402d00b4ec02c00b002c00b003000c00380b940293b00e003800ec02c00b002c00b002c00b0ec02c00ec03100c403600d803600d80363b00b402d00b402d00b402c0b8802c00b0e003200c80330b8403300b002c00b002c3800c803200c803200e003800e003800d4e003000c003000b003b00cc033008c0233b)
(.leaf 0x50014007802d009802f00bc02f00bcbc2ed00f42eb0b9c2e30b802df00bc2dd4500bc2ec00ac03100bc02f00bc02f00bcc4025009402f00a0018006001800600182f00d803600e82ea0ba403f0ba003900e51402f00bc02f011404500e003800b002c45009c027009c027009c027009c03100f0f003900e403600e4020000400b002400139)
(.leaf 0xa002a00b402d00b402600980260098b401400500160058016005001400500141600980290bd00280bcc0260bc82ef00acd802500cc01a006802c00b002c00b002c330034021009800d00b803600b402a00a8d801e007801e007801e00640260bc42f029007c01f007c01b0044010004001000407c01b00740160010004008401d006c02929)
(.leaf 0x34021003400d010804201080420bf90803700dc03700dc03700c003000c003037010c2fc01602fb00b80470be802e00b960043010c03f00fc03f00fc03f00fc03f4301600580160058011c047011c047011d6003f00fc044011002b00a802a00a802a4400fc03f00fc03f0be02f700980260098fc02600980260098026009c027008802227))))
(.branch (.branch (.branch (.leaf 0x1183060144051012c02800a002800a1440460118046011803800e0038014405151012430400c00300c0c3020c0430000c124041010404200a403000c003000c00304200b002c00b002c00b00420108042010908042010804200dc042007c010009800d42011404501140450114045011404500d91403600d803600d8036007401f00c003036)
(.leaf 0xb002c00b002c00b000100040160054b002f00c00300120048010802f00bc02f48011c30c011c047010c043010c0430c2d1c047011c047011c02e00b8047011c04747010c043010c0450114001000400100591403f00fc03a00e803a00ec03b00ec03b3f0c203050bfc2fd0be42f6011803c00e960038010c043010c03800e0307010404151)
(.leaf 0xc803200c803200b003400a001b00a4d0315005801f007c01f007001c006801a23003400d003400d0044011005402300288c018006001c007001c004c013006c01b1c007001c0070016009801f00980290070a402f0c443100c3830d011430a0110044480034026003400d005801600580160058980160058016005802100b030f00c003030)
(.leaf 0x14c05300e803a0118046011804601194c04c013004c00cc03300d403500d40354c00d403500d403500d4042010803800e10803800e0030010804200b404201100444401100440c6804e0104017007001f00b5440440110319014404e013804e013804e5100e003800e003800e0038014405101454402e00b802e0c5c0320c583140c4c03535))
(.branch (.leaf 0x13804a0124049012404901240490125383250c8831f014404e0c7831d0c7031b5300a802d00c003000dc324011832301254002b00ac02d00b402d00e8046011802d4601400500140050014004f012404901254004d0c8404c013003500d404e0c8003a4e00f403d00f4024013004c013004c01313004e013804e013804e0138047011c03a4e)
(.leaf 0xfc03f00fc03f00fc04d0144051014544045011404501140450124049012404949012404900fc03f00c003d00f403d00f52403d00f403d0cac32a010c043010c0475000f403d00f403d00ec03b00fc03f01414002600a8025009804e013804e013003f4e0ca032701443260c603120c2403f0bd5600420118046011003000c0049012403f49)
(.leaf 0x15c057015c04d00a803e010004001015c3350cc8046010c043010c3310cb403f58013004c013033400cc033013004c0ccd3004c013004c013004c013004c01080424c00f803e00f803e00f802900a402900a4f804201180460118046011804601180464600b002a010c0430cc032f016032e012560043010c043010c03f00fc03f00fc03f43)
(.leaf 0x11c047011c0470098026009802600991c03c00f003c00f003c0118046011804646011c047011c047011c04e013804e013938035012804a012804a00c404a012804a4a0ce83390ce0337010001f00bc02d00595c03f01180460118041010404100b002c46014005001400500140050014005001014002600a8026007803e010c043015c05757))
(.branch (.leaf 0x118046011804600b803900e403b00ed180260094026007803f015c057015c051570144057015c03e00c404a012804a01295c03900e403900c403100e403f00fc03f3f00b404401180460d08048012834101292804601180460118040010004001000404600c403100a802a006804a012804a012928049012433f00c00300cf833d013833c4e)
(.leaf 0x140050014005001240490d3803f00fd40026009803f00fc03f00fc03f00fc03f3f011c03f00fc03900e403900e403900991c04601180460d2c0540d280540d24052540118046011804601180460148052014948054015005401500540150054011c0475400ec03b00ec03b00ec05201480520149483470d1834508ac03e0d1004c0d0c34057)
(.leaf 0x11035600b402d010c043010c043010d180440110046011802d00b402d00b402d46010c043010c04300bc01d00d803600b90c02000d003500b83530d2033b0cd832c5800fc03f0d483510d3c34d011c0470d316002600980260098041010404100a002a4100fc350016004f0140050014005001416004b012c04b012c04b012c04b012c0324b)
(.leaf 0x140050014005a016805a016835e01696804101040410104041016805a016805a5a01700520184061012005a016805a016984047011c0460118046011804601200484801200480120047011c047011c0460119200370140050011835900dc037010c043500108042010804200bc02f00bc0200081083570d5404200bc0350148052014805252))
(.branch (.leaf 0x17005c0d9805d017405a0168044010574043010c02b00ac05d017405d017405d5d015c057015c057015c03e00f803e00f95c057015c057015c0550154055016c05b5b016c05b016c05b0108042016c05b016d6c05b016c05b016c046011804600b802d5b01200480120048012004801203600d7d68046011804601180460118046011804346)
(.leaf 0x8402f0078020011c0600180060011d8005d017405d0174047018036d016805a60016805a016805a010402c00b802800896805a016805a0168047011c04700b802e5a015005401500540118046011804600e9503690d9005b0d8c3620d8435d0d7035b61011004601180460da03670d94057015d740440110057015c05700a402900a402957)
(.leaf 0x11c047011c047011c3760dd437401354c03b00ec03b00ec03b014c053014c03a53012804a01180460118046011803e00f92803e013404d00d0034013404d013404d4d0dc836f0db836c0dac01f00a802d00598005e017805e014004601540550dc40475e0154055015403c00f0370015005401517405d017405d017405d017405d01500545d)
(.leaf 0x90024009001c007001c007001c002490021008403000c00300088022008802230014437c0de003f0ddc3730da835a0d618437b011c37a0104045011404501140455201200460118046011c047011c047011d20379012804b012c039014805200e403952012804a012804a00c4031012804a01292804501140450114042010804200a403545)))
(.branch (.branch (.leaf 0x7c01f007c01f007c02200a0021003ca000f003c00e003800d004c013004c01313006c01b006c00f007001f007c01f0e107c01f007c01f007c01f007c01f007c0141f0e0803a00e803a00e803800e003800e0ec3810e0003500900240dfc37e00ec03b3b00e4039008002000d403500d403500d4e403700dc03400d003500d403500d403537)
(.leaf 0x1801a007c01f00800200088022004c88020008001b003c01f007c01f007c01f2000c003000c003000c003000c00170070c038b0e2803f00983890e203870e180133f00980260098026003400d007001c00709800d007801e007801f00a802a00980112a0098026009802600b402d00b401d0074b401f007c01f0050014007c01f007c01f1f)
(.leaf 0x8802200880220088022008801f007c8802c00b003400d003f00d004d00d00344d006c01b0080020008003400d003400d0d003800e003800e003800bc02a00b439338000400b0e480090004006002400400044c0040010008004c00a0034007001c007130e4038f0e3838d00e003a00e838c0e14fc038009401f007c0240090024009002438)
(.leaf 0xe7802400a839d006802900a402900a4cc02d00b402c009801f007c01f007c01f2d00980260098026006803300cc01a0068cc39b00b801b00c0030004c00a001801b3000ac02b00ac02b002c00b00900240090ac0270e643980e5c03b0e5839500e40394d007c01f004c013007001c007001c00707c02900a402900a402500d003400c001b34))
(.branch (.leaf 0xc003000c003000c0280088035009cd40250e943a40e880390e8439f0e700373c00940250094025008c023008c02300309403700dc03700dc02e0e8c02f00c00303900e402d00bc02f00bc02f00bc02f00bce403c00f003c00f0023008c023006c00f3c008c023008c023008c03800e03a0008ce0017005c017005c017005c023008c02323)
(.leaf 0x7401d00743ae00b43ad00b802e00acb801500540150054015005402e00b80222e003800e00800200080020008002000808003800e002e00b83ab0ea802c00a43a83800b802e00b802e00b803500d403200c8d43a900cc03300b002c00b002c00b002c36007401d007401d007401d007403600d8d802100b802f0078020007001c0e9c03135)
(.leaf 0x13004c0104041010404101040410105300420108042010804200d403500d40354200b403300cc02b00ac02b00ac02b00a4cc3b30df43540ca42ee0b702d60ab0292610ec83ac0e9839a0e503910e0c0510145443b100b002900a43af00d403b00ec0383c0ec003200c803200f003c00f003c00f0f003400d003200c803200c803200c803234)
(.leaf 0x5801600380070080020008002000808002a00a802a00a802a00a802e00b802a2e00a802b00ac02b00ac02b00ac02b00acac02a00a803500d4035000c00d005001c3500880220088022008802600980260098980180040006001c03b010c0460118046460ee03b7010403500d403500d404501153803500d403500d403800e0048013804e4e))
(.branch (.leaf 0x7002300b802e00a43c600cc03500d4e001f007c3c500e002c0f1001c00c803238001c007001c00700b002c00b0013004cb002900a4029006801a006c01b006c01b290f083c000fc3ba0ee402901083b60ed538020008001f007c01c00700200f0402e2e00800200080020008002000800200050800390efc0200ef83bd0ef03bb009801c39)
(.leaf 0x50027009c027009c027009c027009c9c024009003200c801900600180060018320f303cb0f2802700c403100c40230078c4023008c023008c023008c0230080020230090024008802a00ac02b00ac02b00acac02b00ac02b00ac027009c027009c0272b007401d007401d007402d00b402d00b4b403600d802000c803200d003400a802a36)
(.leaf 0xd002d00b802e00d002d00b802e0060d0027009c027009c027007801e00dc0373700d8040010003600d803600d803600d9003d300a43d20f403cd0f243c800ec03b4200a402900a40290108042010803900a50802900a4029006002100840210f4401d29008c023008c023008c01d007401d00748c0250f3c027009002600903ce006401932)
(.leaf 0x5c01c007c02d009000d00843de0034b401f005c010009800d00500140050014260f703db0f683d901283d7009c3d60f5528010001801c001c03900e403d00f403d3d00f403d00f403d00bc02f00bc0450115140450120043010c03100c403100c40314800d803600d803600bc02f00c40310f612003d00f403d00f403300cc048012004848))
(.branch (.leaf 0xac02b00ac02b00ac044011004401091003400d00410104041000401100380184101040410104041010402b00ac02b00ad0403600d803600d8027009c02d00b40404000ac034007c023007c3e20f843df0070d402900a402900a4029008402f00780202f007001c0f80031009802c00b002c00b0d400100040010004028008802200d402735)
(.leaf 0xe43ee00b4021008403b00ec3ed01252403a00e803a00e803a00e803a00e80213a00ec03b00ec03b00ec048012004801212003a00e803a00e803a00c003000c001e3a00e403900e403900b402d01183ea00c51803700dc03700dc03700dc03700dc0313700c43e80f9022b0080020008002000812803100c402b010c3e70f983e5010c04344)
(.leaf 0x5c0250088022007c01f007c024009094023003000a007c02900a402900cc03333007c01f007c01f007c01b006c01c00707c3f30fac3e900d43e30f743d40f1c3c34e0fc803900d43f100e403900e43ef0fb12403500e403900e403900e403900e40393900f43f000c003000e403900e403600d8f403000c001c00700240090024009002430)
(.leaf 0x803fe0ff402f00bc3fb00dc03700acf80070080020008002d00b403700dc01e3700dc3fc00e403900d003400d003400d0e403700dc02e00b802e00b802e00b802e3700b002c00b002c00b003e00e803a00e8f802f00bc02f00bc02f00ac02b00ac02b2f0fe03f70fd802d008c0230fd403600c4d802e00900240090023008c023008c0232e)))
(.branch (.branch (.leaf 0xf003c00f003c00f003c00f003c01313003900ec03b00e403900e403900e40343b008c023101040000e003800e43ff0fe8f801c007001c0070021100c40200d00343a006c01b00d0034006c03900e403900e4e4039100403a00e8037000400100080063a007803700dc03700dc03700dc03700dcdc03400d003200c803200c8032008c01934)
(.leaf 0x90024009003a103840d00dc03700dcf403d00f403d00f403d00f403d00900243d00d403500dc03700dc03700dc03700dcdc03100c4031008c023008c023008c0233100f003c00f003c00f003c00f0047011d1c03a00f003c008c0231024055102004555012004801200480120048012004a0129280490124049012403000cc03c00f04074c)
(.leaf 0xd003400c003000c001b009c027008cd0023008c023008c023000c00e00500062300a803b1050410103c40c102c40a10195403b00ec413008c03200c841200900243d00b402d00b402d0028019008c023008cb403d104403100c402f0004009002c00b3d008403a00e803a00c003000c003100c4e802b00ac02b00ac03200f403d00900243d)
(.leaf 0x9c02800a002800a002800bc03a00e8e803a00e803a00e803a00c003000c00303a00e441c00f403d010004001000400101180390118046011803700dc03700f403d4600ac034007c01c00e003800e041a00b8e0034106403300cc033000c00e005001b3400a403300cc03300cc03300cc03300cccc04b012c04b012c04b012c04d105c4164d))
(.branch (.leaf 0x1098423107441b106041510143f901455402e00b8034109401c008c01c00a403535009842400b402d007c01f007c01f007cc803200b0019006401900640190064019321088024108441f107803e0100040009d0002c00b002c00b001f007c01f00b40252d009042000f403d00dc03700dc01e0078f402a00a802a00a802a00a803800e001f38)
(.leaf 0xfc058016003f00fc42e012c04b017574057015c057015c057015c05701140455710b042b10a44280110044011004400cd7404401100440110044011005d017405d5d10a805a016805a016805a016805a01697405d017405d017405d017405d01100445d013804e0160058013804e013805401516003b0150054014c03b00ec03b00ac02b54)
(.leaf 0x13804e013804e013804e013804901253843500e443400ec03b006001d007c01f5101440510144051012804a00e004501154403900e4039008003b00ec03b00ec03b3b0118046011843200e003800e003800e13c04f013c04f013c04f013c04f00d80364f015805601580560158430015405501195c05501540550154055015c057015c05757)
(.leaf 0x1140480120042010804201080420109200450114045011404500cc03300cc0334500f803e00f8051014400b002c01c00814443b10e44330144051015843110bc42d5d00d001f008c01c010c04a10e80420ccd2803100c401f007c01f010804201080424200f803e10e003410dc436010004601194404801200480120048012004800bc02f48))
(.branch (.leaf 0xe003800e003800e044600b002c00d11404501140450114045010804200a40294500f803e00f802d00b403f011804600f11803800e005101444430108042110803051014405101440510144051014403800e1440420108049012444100f403000c00304900f403d00f403d00c003000c0017005cf4045011443f010802f00bc04510f804748)
(.leaf 0x113844a014444800f8445111044010f55805001400500140050014044d113044b5601400500140050014003d00f404f013d4005501540550154055015805601580425601080420108042010802900a4029009108053014c04c013003d00f4056015844956010c043010c043010c03d00f403d00f50c043010c043010c043010c04300b044745)
(.leaf 0x13404d013404700d003400d002e009d3403800e003800e003800e403900e40393900d403500d403500d401f007c01f007cd403800e003800e003800e003800e00343800d003400c8032008002000800200080d001c007001c007001c002c00b00700242400ac450007c023007001f00bc03500b4d402c00a001b00a402d00b402d00b402d2d)
(.leaf 0xf403d0090024009003d00f403d00f4f403c00f003c00f003c008002000e045d3c00e003800e003800e002400900240038e0027116c024008002000e403900e40393900e403900e403900e403900e40390080e403400d4035009802600e003800fc03f3f00d003400d0458115c456115445400d13403400d003400fc043010c04300a802a43))
(.branch (.leaf 0xe003800e003800e003800e003500d4e003500d4035007001c0080020008002035011c047011c047011c02e011c04701051c0410104041118c4620080017001c01f4200f003c00f003c01080420108042010908003000c0150054042010804201080424200c8460012c04b00c803c117845c11692c03200c803200c802e00f445f00f403d3d)
(.leaf 0x12004901240490124049012404901252403400d0033008c46d11b046b00d40353800c403100c403100c403100e003800bce002f00bc02f007001c008802200880222f008802200b402d00a8020005c01f0054b446911a0038119c035119804711944644700a002800a002800a003d010404100e90403b00ec03000e401d007c03600d801f3b)
(.leaf 0xd403500d403500d4038012004e0139380410104041010404100d403500d403541008802200ec03b00ec03b00ec03b00ecec03800e002b00ac02b007002000d00343811c846f11b846a1184459114c45211454803711c4470010c03900e40520148052520080020008002000b802e00b802e00b8b803700dc03700dc03700dc037008c03637)
(.leaf 0x11004401100440110047011c02e00b91c47d11f003b00ec03b00ec03b11ec03044011004400e803a008402100e803a00dd1002b00ec03b00ec03b00ec03b00ec03b3b00ec03b00ec03b00ec03200c803800b0ec02b00ac03a00e847900e047811d44744e000c015005401200fc03f00fc03f00fcfc03b010c04300d404611dc47600ec03b4e)))
(.branch (.branch (.leaf 0xc803200c8032006400200080020008c8047011c047011c04700f403d00f403d4700e803a1210021008403700dc03700dce803600d803a00e8008002000800200083a120848100e848011fc00b002c02000911c02b00ac02b00ac03500d402b00ac02b35007003100c403100c003000c403b00ecec03a00e803a00e803a00e803a00dc0373a)
(.leaf 0x94018006003100b002c00b002c00b0c402000800261234016005801600580162e00b80270098025008802200880220088b803300cc03300cc48b122448311f847a4e0080024009448a00c8023008c02900d4d403200c803200c802c00d002900a40293400b4028010448800a048600f403a12151c02a00ac03400d003400d0487006c01b34)
(.leaf 0x880200068010125800b007002000909400c006001e0094024009002400900242500b802800d0025006c01c007001c0070d000e0070493006c01f1248029006c4912b00800200080020006c01b006c021009c9c01b006c01b006c01b009001d00ac01c2b006c01b006c01b006c00d003400d00949448f00ac48e00600180074023004802531)
(.leaf 0x7c01f007c02300e002e00b802e00b8e002000e0035127449c125c4951250490380078021009c026005401e00a402400b8b849b00c801f12680280088498007c01e350004002000800100c803500ac02e00b4d400f003c00f003c00d003401d126401a26007001a003c00d0098003000400100049801e007801e007801e0030014009401925))
(.branch (.leaf 0x40010024006009c027009c03100f0f003600d0039008003200c803200c80323912900200058026008802d00b402d00b4b401d007801e00a4027009c027009c0272900c402c128801f007c030009402900ecec03100c803800cc016005801600580163800c802e128001a006849f00d001f007ce002300cc01a00680200080020008002033)
(.leaf 0xa402900a402900a4023008c0360080d8007001c01c008001d00a402a00900212a00800080020015001c00b005801500548000e004401100540150014007000400b15005801600580160058017003c01a005c6803100c403100c403000d802f00e84a93d00a802700bc03d00bc005001c0010010f44a7129803900b4023002c01c00800243c)
(.leaf 0x540150054015006001a006801a00686802800a002800a0028007002600c802d3212d04b112c001912bc4ae12b44ac12acd8021007c00c12cc00100104b2002001722003400d003400d0088015002400900248800100100010020016000400100040011600580160058016004c01000440120010580250044015005401c007001c007001c25)
(.leaf 0x12f849e1230473113c43c01444270fd17403912f44b512a84a8129402d128c4a13d12f04bb00ac4b812d802f00bc0190064c802000800240090023008c023008c02324007801e007801e004401912e801f12e4a401900640190064019007c01f008402121007401d007401d0074021008402100a4a44b7006801a006801a006801a006801a1a))
(.branch (.leaf 0x10c03b00dc03700ac02b00ac02b00ad0c017005c017005c0170060018006000d180060012005401100040150054015003c604c313084c10050014130002400a002929002400b0020008003000c003000c0030300110004001000400e003800e003800e110050011001800800500140050004005858006002001300640190058011004402020)
(.leaf 0x900240090024008401e00780080020900220088022133402d000400a00340053a00e003800e003800b402d00b402f00e8e84cb13284c900f40410100040010004046004400100180080084021008403a0088e801e005c01700500140050018008c0292900b402d011803d00e403900e403900e51803500ec4c700ac02b008801b13184c543)
(.leaf 0x3800e003800e003c00f003c02700849c01c007001c007001c009001a006801a24005c017005c017005c0131350017005c5c0170054013004c013004c013004c0131700184d200604d1134002500880221338e8012000801900340180008015003800119003000c003000c0044017000400100045c02100844cf005401f0084021008402124)
(.leaf 0xc003000c04de00fc03a00e803a00e92403400d003400d003c012403000c00304900c403c13704da134c4cc13204c400e11803400d003400d003000c003000e44db3f00fc03f00fc03a009c03100c403100c4fc01e136403713604d6006801700684d53700dc03700dc03700d802200d803600d8dc4d7009803000dc01e007801e007801e37))
(.branch (.leaf 0x10004001000400100040010004000c90003100c44e5138c043138803e00f803e470060018006001800e04e4011c02e00b91c02e00b802e00b802e00fc043010c0424300dc04500fc0380100040010004001011402e00b802e00a404000f8040009c0274000f803e00f803e00f84e0137c03100c52402b010c04300f403d00f403d00f403d43)
(.leaf 0xa802c00e84ee00c403a00d403100c4f003400d003400d003300f003400c40313c00cc03300cc03300944ec00dc03613acf403600d803600d803600d803500cc0333600c003d00e402a00a802e00b802e00b8f44e900d003800e004013a003e00a802a4000b802e00d802d00e403900e403900e4e40400100040010004000c803200a84e740)
(.leaf 0xc403100c40310120048012804801212803e00f803e00f803e010404100ec03b4100e403900c003f13d003a00e803a00e91c4f3010003f00f803b00ec03b00ec03b47010004000c4031011c047011c047011d1c02713c403c00f003c00ac02b00ac02b40009c027009c02700a002800f4040009d0003613bc02a13b44ea139803b00e803a47)
(.leaf 0x9c4fe00d803c13f404100d403200c92c02b00ac02b00ac03100c4033010002740010c043010c043010c043010c043012d2c03400d003400d0026009802613ec4f93f00980260098026009802513e803e00c4f8023008c03b00f003c00f003c00f003c3c00fc02f00f003c00f001200240020064fc03e00f803e00c44f700f84f6011403a4a))))
(.branch (.branch (.branch (.leaf 0xb802e00b802e00b803400e050601010c03400d003400d003400bc043010c02a4300c803e00d003400d003400d003400d0f8503140803413fc4fc13e04f513c80314b00d003400d003400f803e00f804400d5100060060017005003100d050100ec0223b140003600c402f00d002200880220088d803300cc03300cc03000bc03100c403133)
(.leaf 0xb402d00b402d00b402c011402c00b11402f00bc02f143450c00e403a142c50a47010004001000400110044011002f00e9100400100040010004700c003000b802e4700a002800a002800a002800a003601050403e00f8041010404100a802a00a802a41142002f00d403500d402e00b802e00b90403800e003800e0041010404100dc02841)
(.leaf 0xb402d0080020008001400500030004b403500e003200d4035006c013003001e3800a002800a002800a003300c802e0084cc03800f851300d803600d803600a0028410018008003c00f010402b00ac02b00ad04047144403400d003400d003400d003448012003400d003400ac02b00ac02b00ad2003400d003400d003600d8036143c02e45)
(.leaf 0xc403100c403100c403700dc51e00b4dc03100c403100c8032008802200880223200bc02f00bc02f00bc03300cc0290094cc51b144851000f850e1424507141403448011851a00b85181458515145004101051803300cc033146402800a002800a00283500a002800a002800a003500c801c0070d403600d803600d8041010403200e451741))
(.branch (.leaf 0x10004001000400100044011003c00f11052500ec042010803b148c03600a45224200cc52400f003c00d403500d403500d4f002500cc03800e003c00f003c00f003c3c00b802e00b802e00b803300b002c00b0cc02500c4037148403900a051f14740283e00bc02f00bc02f148002800a402900a4f803300cc03600f803100ac02b00ac02b3e)
(.leaf 0x9402500940250118046011803c00f1180440110044010c051014404f010c0435100ec03b00ec52c010c04014ac03c00d5380490124049010c043010c043010c043490100040010004001000400138046011938529013804514a0035010804201080424e00d403500d403500d403500d402a010d0c0410104041010852700ac02b00ac02b44)
(.leaf 0xb453614d453214c452a00e003800e14802d00b402d00b402d00b402d00ac0373714d003d00e00320110044011004401111003200c803200c8021008453300b00313a00800200080020008003a00e802c00b0e80440110044011c03f014804400e40395200e003800f003c14c052d011004701194403c00f852f011004414b8043011c04751)
(.leaf 0xc403100c403100d403500d402a0070d403200c803200c802b00ac02b00f80383e0014008003800114f002f14ec0260098fc03f00fc03f00fc03f009802f00bc02f3f00e803a00e803a008402000800200080e803900e453900d403100c403500d80323900d403500d803600d803600d803600d8d803200c803200c803200ac02b00b002f32))
(.branch (.leaf 0x151802a1514544008401900800100078e803a00e403600d8026009802600980263a00a802a00a802a005c030007002d00b4c003000c003000c001d008002b00480123000b802e00b802e00b803000f854215050002b00dc03800e003800e003800e00383800dc03700f004000e003500d403500d10002614fc53e14f453a00d402a00ac02b3f)
(.leaf 0xc003000c003000c003300d003a00d8e8024009003d00f454d00ec03b00b854c4200f403d00f403d009c02700f403d00ecf403500d4035007001c010804201080424200f402b00ec03b00ec01a006801a0068f40220088022007001b006c01b005801622152003400dc02c00b002c00b002c00b0dc008003800d000403600d803600d003336)
(.leaf 0xc403100c403100c000c00380120004c403100c403100c403100c4031155403b3b00c403100c403100c4023008c02300e4e403b00ec04700ec03e0108042010804247154855000cc037153c54e152c02900a51003600d803600d802b00ac55100f00374400480120048012004803c00f004400f51003700dc02500e403900e403900e403939)
(.leaf 0xf403d00c855e00d803600d803600d8f403b00ec03b00ec03c00f002c008c0233c157004b01100440110042010804201092c0410110044011003500d403500d40354400f855a154c54a1524547150c54014e11c02f00bc02f00bc02e156455715585544700ac02b00c4558006803100c403100c4cc03100c403100cc03100c403100c403133))
(.branch (.leaf 0xb402d010803800cc03300cc03300cd0804501140450114045011404901240494900d403500d403500d402a00b403100c4d403300cc03300cc033158c02f01040414800c003000c056200cc040158404100bd2003a00e803a00e803300cc033006801a3a01000400100040010002f00bc04801212003300cc55f00d803600d003a010c55d4b)
(.leaf 0x15b855b14dc526147050413c04e113754856d15a803500b8568159856515905604b002c01c008002415b0034007c0230070d0018007c01d007c01f009002515ac02b2b0034026009800d0034025006401900acac01f00bc02d005801f15a4036007c02a360048012005802b0048021007c01f009cac02f00bc029159c02a0054020004001e42)
(.leaf 0xe8027009c027009c027009c027009ce8045011402c00d0034006001800380134500d804001000400100039010004001010003800a401f007c0450114040010003c45129c03900d802d008c01300a802000b0f001a004400b002800500c002500a45713b00b4020007402200b803b15c002b0088ec022008802200e003600d8036008c03538)
(.leaf 0x15f8041010404100bc03615f457c15ed2003a00e803a00e8040010004001200484800dc01e00bc02f00bc02f00bc02f00bcdc03200c803200c803200a402900a402732009c02700dc040010003400d003400d10004a012857915d457415cc02900b45724a15e0577119c03700b003815d8043010d1403000c003000c003000c003000d003434)))
(.branch (.branch (.leaf 0xe0029007c01f16180481610042160d38038010c0440110044161404e00e00354e00e0038013804e013804e013804e01393804201080420108029010804201080424200bc02f00bc02f00bc02f00bc03500d4d403300cc03600d4581013004b012c04b4c00d403500d458000d4035013004c0131300410104041010404100a003300cc03341)
(.leaf 0xb0045011404501140450114045011514045011404501140450114048012004548010c043010c04c013004c013004c00e93058b1624043161c04200f058215fc04e500130050014058a010804201080420109400450114045011403600d803600d8036450108042162003c00fc03f00fc03900990803d00f403d00f403600d8036007401d3d)
(.leaf 0xc8034008c023007c02f00e0034007ce003600d804f013c04f013c04f013c04f4f1650593164859100e0043010c043010d4404f013c04f013c04f0144051014405151007401b005801a00e403900e403900e4e403d00f404700b8036013004c013c0484f0120048013004c013004c013004c013130044163c04501140451638045011404548)
(.leaf 0xb059e00ec03600d802c00b002c00991402c00b002c00b003000c0038011402c4500b401f1670034007c02600980260090e001f007c01f007c01f007c01f008c03838166803b00e0598165c596165459016354401f007c59900a003100b0038007c01f38003800f0070022007c01a00a402d0090b403800e003800e001f007c02e00b802e38))
(.branch (.leaf 0xd804f013c5a6011004400d003400d13c02d00b402d00b402d00b4046011804646015405816905a300b45a200fc03c00f16c05b016c05b016c042016c05b01080425b00a402b00e002e01080420108042010908043010c043010c043010403c00f003c4300cc03300d803600c003000c002f00bcd803200c803200c403100ac02b008002032)
(.leaf 0xb402d00b402d00b401400500140050b4043010c043010c043007402900400104300ec03b00ec03800e003800e003800e0ec03800e002d00bc02f00d003400e803a3a00e803a00e803a00e802d00b05aa01151402b00ac02b00ac01301000400100040400108045011403400d003b00ec043010d14038007c01f007c5a7013404d013c04f4f)
(.leaf 0x11004401100440110044011005616d95804f013c04f013c04f0114046014805252013c04f16d00490124049012404901253c04501140450114049012404901240494916c85a8169404216845a0012059f16756c046011804616c45ae16b45ac16ac5a94601180460118046011804601185b016bd1804201080420108042005001400b002c42)
(.leaf 0xb802e0090024009001500540160058b8051014405101545bd16e85b916dc5b56a017405d017405d01745bc01440510145a805d01800600180067019c5bb01440516a01a806a0144051014405101440510145a804f013c04f013c04f013c051013003851013004c017c06016e004401100440111800600180060011c047011c047011c04760))
(.branch (.leaf 0xf003c00e803a008c02c01145c600b11402d00b402d00b402d004c01300b002c2d00d85c400f403d00b05c3170402c0064f403700d803600d803600d803600d803637006801a006801a006802b170802b00c8c80220088022008802f008401a00940252f00b002b0088024009401300b002c004cb002c00b002c00b002c16fc03f00fc0333f)
(.leaf 0x10c04300a802a00bc02f00bc02f00bd0c03c0fb85cd172803c17205c717145c04500e45cc00e403900f403d00f403d00e51403f00fc03f00fc04001005cb010003945011404501140450108040010004001011403000c0030172402d00b402d00b402d4300ac02b010c03600a802a00b402d00b50c0410104041010404100c003000b002c41)
(.leaf 0x5401500b802c005402300b001a0068b80200080032175403800f803e00f003c3e00d403500d4035009402500e003800e0e05d3174804c01305d1011804601180485200f003c01480520114045011404501154803900e403900e403400d003400d0020390118046011804600b402d00b4020008118048173c043010c04300e803a00e803a48)
(.leaf 0x17785dd00d45dc00cc5db00f0032175d0c0400100027009c03900e403900e40394000e403900d403500d403500d403500d4e402a00ec04300e803700dc03700cc0334317685d91760021008403a00e803c00f0f002c00b002c00b001e007801e007401d2c000400a0004001008c023005402e00b8b802a00a803600740210084021008402136))
(.branch (.leaf 0x13c04417980500140023006801a004d4003d00f403d0090050014005001400505001505e400ec03b00ec04c013004c01315005401500540150051014405100e00385400cc5e200e85e100cc03300cc03300cce803300cc03300cc03300cc03300cc01a33007401e008800900cc03300cc03300cccc023008c02300b0022008802200880222c)
(.leaf 0x1540550154055013c04f00f003c00f1540540150054015005400b001a006801354014005201480520148052014805201494805101445eb17a804f179c5e5178c5e05e0140050011405e013804e013804e0139785e900f403d00f45e80148052010c03d52013804e013c04f00f403d00f403d00f53c04f013c04f013c04f013c03600d80364f)
(.leaf 0xc0023008c023008c023008c023008cc002e00b802e00b802e00a402900a40202e00b802c00a002800a002900a4029008cb85f317b004c177c5d6012804a17505d05e00f05f217c45ef17b85ed014804c012154023008c023008c03c00f003c00f003c3c00b802e00e45f000f403d00f403c00f4f403900e403900e40200080023008c02239)
(.leaf 0x6801a006801a007002600ac0240048ac027009c021008401e00b002c00b002c2c004c01317f05fb008c5f9006801a004cb00060008001001002100ac02900b002c2c004002900a401d007c5fa004c013004cb001f007c01f007c01f00b002900700132c00b002c00b002c00b001d00880090024b002217dc02c00b002c00b802e00b802e30)))
(.branch (.branch (.leaf 0x13c04f013c04f013c04f011404501153c0450114045013c04f013c04f014405151014405101440510144604016c04e0115780510144051011405e017805e016c05b5e011404500e803a00b803b00ec03b00ed1403b00fc60118005fd17e05f617d404242010404100d8036006801a006801a00690401917fc03200c85fe00ac022009002532)
(.leaf 0xc002c00b002c183803200b00190064ec02e00b802e00b803b00e002b008802d3b183003400b002c00d860b017405e01797801f007c02300e002e00b802e00b802e3800b002c00e803d00f40441828609014d4c0440110044011004400e803a00e803a4400e8047011c02e00b8053014c053014d4c042016c05b01086071818605180c0455e)
(.leaf 0x1400500140050185803900e405001414005001400500140050014005000dc03750014004c18500450114056015805601597805a017805e017802c00b002c00b002c5e013004c013004c013004a012804a012930050014005400ec053014c053014c0535401440510158056015804c013003d00f558057015c057015c0560158056015805657)
(.leaf 0x15c057015c05700f8057015c03e00f95c61d187004d013404d012c04b012c03a64012c04b012c04b012c04b01400500141400640190064019005a016805a016805a6418686121844610011460f1834608180978619014c0530140050014061718546135e0164618013c04f014c053014c053014d6403600d8036009c04f013c04f013c04f4f))
(.branch (.leaf 0x11804c013004c006801a006801a00693003a0144053014c0531894057015c05757013404d01540550154055015405501555403d00f40560158056188c03d012462256015005401500540150054015003b00ed5004901240490124049014c053014c05353188005b015c61f010804c0130053014d6c0540150054015005b016c05b016c05b5b)
(.leaf 0x14c053014c05300e803a014c053014d4c046011805f017c05f00bc02f00bc02f5f014c053014c053014c053014c04601194c048012004b012c04b012c04b013004c4c012c04b015c057015c057015c057015d5c057015c057015c057015c057015c03e57012c628189c03300cc626189062101757404b012c04b012c046011803e00f80324b)
(.leaf 0x13004c013004c012c63618cc62918799004c013004c013004c18d405d18d00445d01100440110044011004e013804e01393803d0158056015804c013004c01300335618c8631015005418c062d18b062b18a984054015005401500460118046011804654011805401500540150054015005401515005318bc0610184061018462e012004861)
(.leaf 0xf003c015063e18f4044017405d014d74053014c055015403c0154055015405555015405501540540150054014c03b00ed5404f01100500140050014005018ec63953014005001400500140051014463a00e94c053014c053014c05300e803a00e803a530140050014005000f0043010c043010d40637186c5f417385be16cc59b163057a6a))
(.branch (.leaf 0x14c64619146440190064019004b012da8053014c053014c0640190064019004b64012c04b00e003801a406901a406a01a9a80640190064019004b012c04b012c04b6401900640190064018806201a006801a1a0053014c053014c05300f003c0154055550154055015405501540550154055190174053014c053014c0530110050017405d5d)
(.leaf 0x19380540150054015005401500540151a80620188062012405101a806a01840616a01a806a01b464c019c067019c067019db4067019c067019c04e013804e00ec03b67019c067019c0670150054015003b00ed9c053011c04700ec03b012004801200485301500541920647190c06801a06421905a8054015005401500510144051014c05354)
(.leaf 0x13c04f0108042013004c013004c01313c04c013004c013004c013005401500545400c002500a40220180654194c05a016980060011c057015c057014c053014c0536000c8032012c04b012c05a016805a010568651193c06d193464b192804801200486d00e002b008802d194005d018806201898805d017405d017405d00e003b00ec0355d)
(.leaf 0x197803100c465d00f401a005000b0054f403100c403100c4018006003100c4031310068001005001500a401600b802e00b8b865b01486571958655194864918fc63c6d015005419686580148052014805201497c0460118046011803e00f8659015c0575700b402d00b402d00b4057015c057015d5c0580160058016005f017c05f01180465f))
(.branch (.leaf 0xe00220088022008802200880220088e0033199404c0130033199002c198c0204c00a4029007801e00ac02b00ac02c00b0b002a00a802c00b002c00b002c008401a2c00bc02f00bc02f00bc02e007001c0070bc01a006802800a002800a002900b002c2c00b002c00b0660006802d011804201091802c00b002c00b00080084021004c0132c)
(.leaf 0x4001002c00b00c403100c403100c4c402d00bc02f00bc020006801400680152f00b002c00b002c00b002c00b003d00f4f403d00f403d00f403d00f403d00f40293d19a802500a46691998662198465f011d30015008401b004c026006003000640173000b4020007402219a003800ac02200b4ec030199c03b00ec035008401600580163b)
(.leaf 0xb002c00b002c00b002e00b802e00b8b867500e002b008802d00e4039010404141199c03b00ec03500bc02f00bc02f00bcec03c00f003a19cc67119c066e19b466c3d008067200580130058016004401a004c80014005801600580160058016005801616006401a00c803200b003100c403100c4c803119bc031006801a00b402d00b402d31)
(.leaf 0xd803600d803600d867e00ec03d00f4f403800e003800e003800e003800c40313819f004619d066b011c03c00a402d00e13003419ec67a19e467819dc67601300414c00a402900a402900d803600d803600d8d803600d8041010403d00f403d00bc02f4100bc02f00bc02f00bc02f00bc02c00b0bc02200880220088022005000b006801522)))
(.branch (.branch (.leaf 0xf403d00f4024005c017005c017005cf403000c003000c002d00b4046011804646002401700580110118046011804601191868300c06821a0403100dc68000d80364000900240090024009002400c003000c0c003000c003000c003a00e803a00e80393a00cc03300cc03300b002c00b0013004ccc0400100027009c027009c027009c02740)
(.leaf 0xec03b00ec03b00ec03c00f002d00a4f00291a3403e00f802500c803200c80323e00a402900a402900a402900a403500d4d403200c803200c803200c003000c0030321a2868801246861a140451a1067f01112404401100440110044011068900f003c46011004401100440110046011803c00f11803d1a1c024009002d00b402d00b402d3d)
(.leaf 0xa802a1a58022008802d1a5403b00ecec03b00ec03b00bc009002400900240093b00b402d00ec03b00ec03b00ec03b00ecec03b1a4c6921a4003900d868f1a3868c4300ec03b00ec03b00ec03b00ec03b0088ec042010803f00fc02a1a44040010003943010c043010c0400100040010004001010c009005c016005c03900e403900e403939)
(.leaf 0xe003800d803600a402900a402900a4e002d00b403100b002c00b002c00c002931008802e00ec03300cc02300e00340088ec03700dc69b1a6403000e40361a606974900dc03700dc03700a00411a6803f00fd0403f00fc03f00fc03f0014005005c0013f012404901240490124049012403000c12403600d803600d803600d803600d802a36))
(.branch (.leaf 0x1086a600cc03300a401d005802900410802100bc02f00bc02f00bc02f00cc03333012004801200480120053014c053014d4c6a3014804f1a840291a8069f00a40295b1a8804e01380420108042010804201096c05b016c0590164059016405901640595b013c04f013c04f0108042010804201093c029009c03a00e8040010004000e003840)
(.leaf 0xb002c00b002c00e403900e403900e4e403600d803600d803600a002800a00283600c002500886ac1aac6aa1a9c04c1a954c02d008001d008803b00e002b008802d3b00b402d00b402d00b402c00b402d00b4b402d00ec046011802d1aa40371aa003846008c023008c023008c02d00b402d00b4b403700dc03700ec03b00ec03b00ec0383b)
(.leaf 0x4008004400f00c003000c003000c0c003100c403100c403100c403700e00383800e003800e003800d003400d003400d0e003000ac02b00a802a00a802a00a80163000a802a00a802a00a802a00a8043010d0c02d00fc03f01040410104041010403741012004800c003000ec03b00ec0361ac1206af011404500b002c1ab802900fc03f45)
(.leaf 0x1af86b11ab46a41a7869d1a706941a2d6c6bd00d86bc1ae86b81ad003a1acc6b246011803600d803600d803600d803600d91802e00b802e00b86bb00a803200c80343400c003000c003000c003000c002a00a8c003400d003100cc0311ae402600980263f00c403100c403100c403f00fc0260098fc6b71ad80381ad4034005802100a401038))
(.branch (.leaf 0xf003e1b186c5008c023008c023008d5403e00f803e00f803e00f804a012804a4a012804a01280400154055015403c00f15403000c003000c0023008c023008c023300094010004002000a402900a402900a4a4041010403b00ec03b010403b00ec03b4100ec02500d003400d003400d003400d0ec044011004401100440110044011004d4d)
(.leaf 0xb002c00d86ce1b346cb00a46c90149480250040010008c02b00b402d00a40292d00d46cc00f803900e403900e403900e50804200f803e00f803e00f803e00f803e4200e803a00e803a00e803100c402e1b28e803300cc03300cc033008402100840213300a402900a402900a403100c402900a4c4055010c6c71b106c31b086c100d06c055)
(.leaf 0x1100440110044011002500f803e00f91003e1b546d3010c6d11b4003e00f803e5100f803e00f803e00f803e01400501b514403800e003800e0038014405101440515101386d2014005000d003400d003400d140035013804e013804e013804e01380384e010c043010c04300e803a00e804d01353403e00f803e00b402d00f803e00f803e3e)
(.leaf 0x1180460118046011800a00280230085186dd1b6c04601186da011c6d900f003c5501286dc00f403d0118046011804601192803100c403100c403d00f403d00f403d3d010c046011804601180460118046011918046011c04700e802e012004801200555500f403d00ac02b0090023008c023008cf404601180460118053014c0531b5c03e53))
(.branch (.leaf 0xc803200c802f00b002c00b003100c4c86e5010003a00c00301b90030010c0434300c003000c003000d803600d803600d8d802c00b002c00b002c00b002c00a00282c1b8803c1b806de1b606d601086cf1b215402d00b402d00b46e100b0038008c0233800ac03100c402c008000a00500230084c403800e003800e002d01186df011804246)
(.leaf 0x1140451bb803000c06ed00f06e81b9d2c04501140450114021008402100840214500b46ec1bac04600f003c1ba404401112c02d00b402d00b402d00b402d00e803a3a00e8044011002b01106ea00ec02b00ad1004401100440110044011004400ec03b44012c04b011c047011c044011004401112c03800e003800e001f00ec03b00c40313b)
(.leaf 0x15805601580560124049012404901255803900e405201480520148052014805252012004801200460124049012404901252402e00b86f31bc86f1010404101040414700b802e00b802e00b402d00b4041010504001000400100340460118046011804446011c047011c04400b802e00b802e00b91c03f00fc03f00fc03f00fc03f00fc0303f)
(.leaf 0xf803e00f803e00f803100c40310060f804a012803100c403100c4031011c0474a00c404a1bf06fb0110044011004400ad2804a012803100c4044011004401100444a00600060060001011004401100440111106f901240491be06f500c80321bd06f06200f803e00f803000c003000c003000c0f804901540621bdc0391bd8052012004862))))
(.branch (.branch (.branch (.leaf 0x1c187051c1003701207031bf86fd00c528041010403d00f403d00f403400d0034410098030006401700c003000c0030005cc002800a002600a003700dc03700dc037370120048012003a1c0803f00fc7011bfd2803a00e803a00e803000c003000c00303a00fc03f00fc03f00fc03f00fc04a1c0128047011c047011c04700f403d00f803e47)
(.leaf 0xd80421c3803000c470d1c2c70a011d1c03900e403900e403a00c803200840213a00c403100c40311c3000d008401b004d1403700dc03700dc0450114045011402c45011004400ac02b00ac03400d403500d51003500d403500f003c011c047011c04747013404d013404d0118708012803a00e94c04601180460118046014c053014c04453)
(.leaf 0x400100040011c587150058025006c9c0030014001002c01a000400100040011a005000e0038010009c024009c00e00389c7131c3c70901340451c1c6fa1bbc6e6620094029008803b1c4871000c003000a4fc03300fc71100e803a0054021006c0133f0098026009802600e803a00e803a00e8e802c00b002c00a402900a402900a40292c)
(.leaf 0x240090088021008801800740220024880071c740020014001000800500080020f000400f00240030014005000400100043c71b009c01d0068023000c00500080012700080020008002003800e003800e003838719003000d0038009003400d003402525003000c003000e003000100040010028387170088024008401a0068021007003333))
(.branch (.leaf 0x300180078025003c01e006800f001494005001c00500140160014005002400616001400500180050014003000800100041800500140050014005004c01d00b00152c001801f007400c007c012009400c004c940160058011001400500a401e00dc0343700b8028009401b005401c0048015004cb800e0070027007c02b1c7c71e1c7071a2b)
(.leaf 0x4000c00080090024009000800100044000e003800e003800e00080020024014140040010004c01d0078025007801d00709400f004c012000400500340081cac01c1c0054010003800a0004001003001000606001e006001a0040010001c00f00240091e0084728003c7271c987251c907231c88dc010004400600040050024001005000414)
(.leaf 0x1cd801a0050009000c003001c00300147001c00500140050014004000f003c00f1c000c003000c003003400d007402600689800d002401c002c00f003c028007001f280010012000c00b003400a006002200248801b1cc400d1cc072f001072e1cb40192500640010004001000400100040010034640010014005001c001003c017003001617)
(.leaf 0x28001001000b0080020008003900dce402b00b002d005c01200a802a00ac02b2d00c002a00a802400d002900a001b006cd0017005c017008803000c073b009c73a32007402500a001e008c021007401d0074a002f00bc02f00bc02f008402100c802d321ce07291c847201c6002a00900230078dc02b1cdc7351cd00231ccc7321cb072a2b))
(.branch (.leaf 0x640251d1802f00cc022006801a0090cc03000bc03200bc03200b0019009801932008c02300bc7441d0c01a00580151d08f0023009403c008c012004802300ac0203c00c803200c803a00c002b00900240090e80120048015005402b00b474100ac02a2e007802e00b0015005401e007801e0078b802d1cfc73e1cf4020008c03300a003639)
(.leaf 0x900201d3874a1d1474000bc0361cf0f002300bc74d008c017007c74c00800203800c003000e002c007801e007802d00b4e000f1d2c00e006800e002800d008c023270054003000400e006400e009c00e00389c020008c7491d1c03000c402a006801833008c02300a8748005c01700500110044b001a0064019006402c0074024004c0132c)
(.leaf 0x1d5875500e0023008c023008c0210084f0023008c023008c023009402700bc03c3c008c7541d4875100580161d40021006cc800a002800a0028017004802100847532100200080020016008401e00840180060840210060017008c023007800f002800a23007801e007801900c403100c80320064c80090024009002400900a002f00840242f)
(.leaf 0x9c027009c027009c025009402f00e4e401e00d803000c875d1d6001a005c01736009c75c1d6c759007801e00780150038c002600900240090005001401e006801a26008c023008c023008875a00800210090c00220088022005c017005c03000c00173000780210088026007800c001400500149800a004001c007001c009001a006800c24))
(.branch (.leaf 0x840150068017009402d00500140050b400d003401b003401a0054014006c0171b00c40240090024008401e007802600c8c876300cc7621d8002700bc02200940313f00d003c009803f00f003f00e40390098fc026009802600980251d8403600d803a3c00940250094036007403c00d8036008cf003a00e803a00e803a0094027009c75f3a)
(.leaf 0x5c017005c017005c013004800d00345c02a006c01c1db4019005c01d004801534004000d006c01b006c76c1dac01b006cd00100040027009c02900d003400a001b34002c00b0090024009001a006801a006890001002800500280180070027006002527008c0290050014004c0140090768007ca4027008801500540270004002000400127)
(.leaf 0x8c776006c01d009c026007401a0044c0026006003000b402d0084021005c0173000a8029007c0260074028006c0250088a80150070013005c013009803100a802c3100d403000c00301dc801a002c00a0014f003500d403500d803700d803c00dc0233c1dc076e1da87691d9c76600987651d90fc011005001c007c025007c01f005c76f25)
(.leaf 0xd003200d003a00a003300cc03e0131300431df47771dd47741dcc7711d78757431df077a1de001a005402800a8026007cb40240084021007802200880221dec0272d005001400500140050014005002200b4b4021008401b006c01500ac02a00807792b005800e003800100040110044006007c7c0190090022007c017009001f005400b24)))
(.branch (.branch (.leaf 0x1180460118046011802d00b402d00b5180420108042010804200b002c00b002c4201140410104041010403f00fc02d00b51402800b402d00b402d00b402d00b402d2d00b402d00b402900a403100c403800e8e87811df874f1ce47141b8c6bf19f465c6d00ec78000e803300d803300e80351dfd3002400c403d00d002f00d0038007c01f3d)
(.leaf 0x60014005002d012478e1e3478b1e292404901240490124049012404901240304900b002c01140451e30034011803100b5180450114045011403100c403100600184501180460118046011802d011804601091804201080330114045004c0100070022450104041010404101407881e1c0421e194003b00d004501140450114045011402c45)
(.leaf 0x114045011404501140450114045010914042010879501500541e5079200fc79154010804201080420108042010804200a50803500d404e013804e013804f1e4c0364f013c04f013c04f013c04f013c04f00d93c03600d802c00b002200fc03f00fc03f3f00fc03f00fc03f00fc04a012879001292803100c404a012804a012804a012804a4a)
(.leaf 0x104041010404100c003e1e7802f1e75140450114045011403c00f003c00f003c4500e803a00e803a00e8024009002c00b0e8042010802900a403800e003800e00384200c003000c00301e687991e600451e5d3803500d403500d403500d404a013804e4e013804701200480120048012004600bd38043010c043010c02c004c010008801743))
(.branch (.leaf 0x1e987a401147a3010802d01107a21e856c05001400500108053014c7a5013804e5b0154055016c05b016c03500d403500d56c048012002f00bc048012004801200484800e0038010404100a4041010402900a50403b00ec03b00ec03b00ec03b0110044440110044011004401100440110044010d1079f1e7079b1e5878f1e247851e1078354)
(.leaf 0xec0511eb805400ec03b00ec0220089500510144051014405401500540150054541eb07ab0120048012004801200481ea92001a00a402d0090047011c02e011c04747011c04400e0038012004801200480121200480120048012004800fc03f01140454800b402d00e003800e0047011c7a801153004c013004c013004c013004c01300454c)
(.leaf 0x600140050028011c7b61ed07b31ec92002e00b8047011c0471ed402e011004447011c047011c047011c047011c02e00b91c0440110044011002b00e003800e00384400e0042010804200e000e003c01c00890803e00f803e00f803d00f403e012004848011c0471ec07af00ec03b00ec03b00ed50047011c04401100510144051014405151)
(.leaf 0xbc02f00bc023008c023008c023008cbc0401ef47bb1edc7b11eb47a91e9c0565b0100040010004000c803f1ef003f00a504041010403600d803600fc03f00fc03f4100c0030010804200e803a00d47ba1ee53804e013804e013804e013804e01380384e01040410104041010404101047b800a10401c007000f003c00f00a002800a002828))
(.branch (.leaf 0x6001400b402800a402900a47c600a0d002d00b402d00b402d00b803400d00283400b07c400e002800940281f0c03e00e0f802c00b002c00b002800a002800a000f2c006801a00c8032006403200c80250094c87c1009402500a803000c003000c00303b00b402d00cc0331f007bf008c023008cec03b00ec03400cc033000400100040013b)
(.leaf 0xb002c1f3801a006802f00bc7cc00b0cc02a00a87cd009c011004401100440113300cc03300cc033003800e009c027009ccc019006403200c802600b002c00b002c321f287c81f1c7c51f0857300a403b00e10402f00bc02700747c900c401900a402932009402500ac03200c800f000800c0024c803b00ec03b00ec041010403200a402941)
(.leaf 0xe403900e403900f803f00fc0260098fc040010002c00b0023008c02c00b002c40006001400b402801007d4009c02c1f4d0002d00b402d009c027003800f00040062d00c003000c003000c003b00ec03b00ecec041010402c00a002d00b402d00b402d41008802200ac03600d803b00ec7d000fcfc03b00ec03b00ec03b00a402900400103b)
(.leaf 0x30004002000800f004a012803c00c52803100c4018006003000c003000600183100d003400d003400f8049012403000c1240460118046011803f00fc03f00fc03f4600c003000b403100c47da00d003300ccd802b00ac02b00ac02b00d803600d0034361f607d51f4802d00e004501087d11f3d1403e1f5c7d600b003d00f403d00d803640))
(.branch (.leaf 0x1f9802a00a87e51f907e31f880231f84dc0320088022008802900a402900a40293200a802a00a802a009802600d803600d8d801e007802900b402d00d803600dc0373700c402e00b802d00b401500880180060c400d00440220088022006c01e008802222008c023008c024009000600240060034900471f7c7de1f747dc011803a00c00304a)
(.leaf 0x1fb87ed00fc03c00980261fb07eb1fa0fc027009c027009c00e0044027009c0272700d403500d403500d403500d40350070d402600980260098026005402e00b002c2e00887ea00440111fa4006002400600448c016005800e003800e003800e003800e16008c023008c023003800e003800e00388c023008c023008c023007401e007c01f23)
(.leaf 0x8c033006801a006802000800200080cc60c1fd401f1fd00311fcc7f2006001838006c0290040010007c01f007c01f007ca401d007401d007401e00d8029007401d3600c003000c002b00ac02b00ac02b00acc00261fc402c1fc002e001800900340112e009802600980260098026009802c00b0b002c00b002c00b002c00b002c00a802a2c)
(.leaf 0xb402d00b402d00b40261ff80191ff4b401b003001100440170024018006c02222006401e00900150030001003000c005c907fb1fe87f61fbc7e71f807db00e803a4a005001400b402800c402c00e001f007ce003b00ec03b00ec0321fe47f7006801a3b1fe002b00880240094006001800d0044b0027009c027009c01e007801e00b001a2c)))
(.branch (.branch (.leaf 0x7800a001400500880220088022008888022008801c00780160058016006001522007801e007801e006c01b006c01b006c780210084021008402100840210084015210080026009800d0034023008c01e00b4b4024008403500d803600f080100b40233c00d802800d0039008003200c803200c8e401e0078033008002c00ac02b00ac02b33)
(.leaf 0xe803a00f0047011c03a00e803a00e91c02e00b8015005401500b802e00b802e2e00b802e00b802e00b800f0068002006cb802400900240084021008402500c0036360120048014080a00e003800dc03700dd400440110044011003800e003800e0038442020807201801e20140210084804200cb4024009002400900250094025009402525)
(.leaf 0x84021008402100840150054015005484015005401f007c01500980260094025260088022006c01b003800f0068015006c88025009402500940250094025009401925008481200c802f00bc810203880d20311c02e00b802e00b8811008802c00b00183100c403100c403100c403100c402b00acc402f00bc02f00bc02f00bc80f00e803a47)
(.leaf 0x1100440110044010c043010c043010d10017005c017005c017003c002005401b1b007801e007801e007881c00d004401111001b006c01b006c01b007001c007001c1c00ac02b00ac02b00ac03100c4027009cc4027009c02720648172058815205002427009002400900240090818009001a004890020008002400900240090024009002424))
(.branch (.leaf 0xec03b00ec03b00ec04d013404d01353403400d004b012c04b012c04b012c04b4b012c824208c03e00c003e00f803e012558050014005001400500140050012803750012804a012804a00f403d00f4041015958041208481a204c80b202480220007ff50011882000cc81f00ac81e207402b206d1803e00f803e009402b00ac02b00ac02b3e)
(.leaf 0x13404d013482e012c03700dc03e00f93400900380180088037013482d012c04b4d013404d00fc03f00d004b012c04b012d3482b20a482800ec03b209c826012c04b5400ec03b00ec03b011404520a80540151500450114045011404500ec03b00ec03b4500ec044011005200d0034011404d01354804d013404d0134026009802600980264d)
(.leaf 0x12804a013403401240490124049012534047011c04720d4047011c04700f803e490124049012404900f803e00f803e00f92404320cc04320c883120c004601140454a0100044011004401100440110044011110043010c043010c043010c04300f404a4a011804600ec03b00ec03b00ec03b00ed18043010c043010c0430118046011804646)
(.leaf 0x12c83e0148052011c03b00ec03b00ed4804b012c04b012c04b012c04b013804e4e013004c20f083a011c047011c047011d5004c013004c013005420ec04d013004c540150054015004d013404d013404d013550048012004801200480120048011c0474820e0043010c83600ec04020d082f20b15003520dc0490124049012404900e00384d))
(.branch (.leaf 0xf803e00f803e00f8040010004d013534043010c049211404e013804e00fc03f5001240490124049012404901400500141408430124841012c04b012c04b210003e5700cc03300cc03300cc033210804b012d2c03200c803200c803200c003001240494900cc033009801a012c04b012c04b012d2c0550154055015c0570154055015403c57)
(.leaf 0xec03b00ec03b00d403500d403d00bcf484d20e482520887fc1f647cb1ef87a05b213084b2120846010484420fc04620f55c051010803800e003e00f803e00f803e51010484a012002f010404101040410105200410104849010c03e00f8041010402f430100040010004000f803e00f802500950004101040410104041010404100d08474d)
(.leaf 0x11003500f003c00f003c00f003c00f110029005c023004c03b00ec03b00ec03b3b01040410104041011404501048540135400500140050014005000d0037013404d50012c04b012c04b012c041010404101052c03200f485100cc02c00fc03f00fc03f4500d803600e885000fc03f00fc03f00fd1402f00bc02f213c04500e003800b002c45)
(.leaf 0xe803a00e803a00e803a014805200e54803b217485a2158855214c04101180465400f003c00f003c00f004d217085b00ed50051014403c011c047013404d013404d5100ec054015003d00f403b00ec03b008d50047011c859216004e215c03c01080424e010c043010c04300d404e013804b012d3804e013804e013803700dc03700780224e))
(.branch (.leaf 0xb002c007002b00ac03500d403500d4d40350100040009c02700ec03b011404b4b2190863010c043010c043010c04300d53803500d403500d4035013804e00e00384e00e0043010c043010c043010c043010d0c054015005401500542184041010404155015405501540550154041010403800e154043010c043010c043217c03b012c04b52)
(.leaf 0x21b803a00f003c00f0040010004001010003f00fc03f00fc03f00fc03f00bc02f3f007401d00d803600c801f007c01f007cd802900a404021ac03b21a486721988654e010886a00d403500d403500ec03b00ed0802900d403500d403500d403500d403535011802d21a0042011403f0108042010918021008401400700420108042010804242)
(.leaf 0x11404501140450100040010004901252404901240490124042010804200b402949010087400d803e21cc86c2188860012d54039010c043010c043010c043010c04343011087221c0046011086f21b402d00ad2c0440110044011003200c803c01008714b012c04b012c04b012c03800e003800e12c03600d803600d80460118046011804646)
(.leaf 0x120048015887e0140050013404d21f56c056015805601580500140050014005056013404d013404d013405b016c05b014d6c049014405101440510144051014405151014805201480520148052014805201394804e013804f013c87900e003800e003851004002900a402001440510144049012544045011487721d804800f002d00ec03849)))
(.branch (.branch (.leaf 0x11c047011c047011c047011c03900e51c046011804601140450124885220c0455401240490124049012404b012c88401454c053014c053014c0530124049014405153014405122088810140054015005400ed50051014405101440510144051014405051005c01700840130140050014005001414087f21f00540150053010805b21ec87a5b)
(.leaf 0x223888c010803800e002600e003f00fd18046011888d01080420108042010804246010c043010c043010c043010c04201090c04301080420108042010804201080424300fc03f00fc03f00e002900800160098fc03a00e804422240512218880013c0455b00e003800e003800c403100fc88801292803f00fc03f00b88870020008004801f47)
(.leaf 0x4400b005000d00e004401100450115140450114045011402c0114045011004445012404d01340450108042010802900a53403e00f803e00f803e00f803e01080424200fc03f00fc03f00fc04b011404500cd2c03300cc033013089100f004722400334c0004010004001900f003c00f003c00f0f0015006802d00b402d00cc03300cc03333)
(.leaf 0xac02b00ac02b00a802a227804301050c023008c023008c02300a802a006c01a2a010c89c00dc89b226802e00b802e00b90c03300dc03700dc03700dc03700dc0373700f403d00f403d00e803a00f403d00f4f403d00f403d00f403800e0038007c01f3d008802b00ec03b00ec03b00ec03d00f4f403400d0897225889500cc894224c8924d))
(.branch (.leaf 0x10c043010c8a60124044011003000c144049012404901240490124051014404a5100f403d00f403d00f40400104047011d1c8a3228403600d802f00bc02f00bc0294f012804a012804a01288a2012004801212804a01200480120048012004801200484a00ec8a001280380120048012004800bd3c04f013c04f00d804a012804a012804a4f)
(.leaf 0xf003c00f003c00f003c22b803e22b10003c00f003c00f003c00e003800f88ad4001000400100040010003e00f803e00f90003e00f803e00f803e0094025009401f3e22a88a8229c04600b802e011004422954403e00f803e00f803e00f803e00f88a94600f803e00f803e00f803000c003001191804f013c04f00d8043010c043010c0434f)
(.leaf 0x100040010004001008b6010c04301052804a012804a012804a22d4043010c0434a00c0030010c043010c043010c043010d0c05001408b322c403f00fc03f00fc03f580070018003400d01448b201600510145600420108058016005801600580160058580144051014405100d804f013c03600d9448af22ac8a4227c89d2264898223c88b51)
(.leaf 0x1000400100040010003700dc03700dd0003600d803600d805201480520148052520108042010804200e803a00f803e00f9080400100040010004022ec8b9013804e4e01000400100040010003d22e804000b9000400100027009c027010004001000404001348b8013804e00f003c00f003c00f13804d013404d013404d013404d013403c4d))
(.branch (.leaf 0xa002800a002800a002d00c40312318e002c00b002c00b002c00c803200cc8c53800c803200c803200c801f00e003800e0e0041010403000c002900a402000980224100b002c00e08c2010c02c00dc04201090c001001800f004002c00d0043010c0434300f48c022f88bd22f08b722d003f00fd6003b00f003c00f003600e88bf00dc02740)
(.leaf 0x1640590164059016405801608ce01396405801600580160058011c047011c04758013804e0138043010c04d013404d01353803600e88cb232002d231c8c4230c0424800f403d00f403d00bc048232803f00fd20045232402f00bc02c00fc03f00fc03f4500c004200e003800e003800e003800e10803900e403900b003600d803600d803639)
(.leaf 0x1540550154052014805201480520149548d523308c122c088a21e087521788525b23508d201408d1013c04f01248cf23356404f013c04f013c04f013c8d3013004c4f010c04300a802a00a8049012404901252404c013004600cc0500140050014005050010804201080500154055165804f23415403c00f003c00f003c008001d007801e3c)
(.leaf 0x78020008c027017005c017805e01797805e01780450114046011804601180465e01180460118046012804a012804a012928040010c059016405c015405501540555c0140050014003f00fc04501140450115400450114045011404501448d9014805252014405101440510144052014805201494805201488d701480520148052014805055))
(.branch (.leaf 0xd803600c403100d802c00b08e62394e802c00b002c00b002c00b002c00b001c2c00bc02f00bc02f00bc03600d803a00e8e804501148e323888e123808db23688d85e00ec03b00ec03b00fc041010403000c104045011404501140410104043010c04345004c01300a8020017005c017005c0171708df23788dd2370059014005001400505e)
(.leaf 0x23b88ed23b002c00b48eb23a08e7012148040010c043010c03d00f403d00f403d4300f003f00fc03f00fc03f00fc03e00d8fc03800e002d00b403f00fc03f00fc03f3f00e48ea23a40480120043010c03900e54803900e403900e403900e403900f403d3d011404501480390120048012004801214803300a803a00e802c00b004100d803641)
(.leaf 0x8402a007801d01480520104048012148048014005000dc0450114045011404550010c043010c043010c043010c04301717005c01708f3010c043014405101040415c014c053014c05300a802a00a802a00a94c8f1013c05023c004c0124049013c04f5000e0045011403b00d8036013c04f013d3c02100a802a0074049012404c013004c4c)
(.leaf 0xe803a014c053014c8fe23ec04523e94c8fd00e88fc01400500140050014005050013c04f013c04f013c04f013c03900e53c02100840210084050014005001400505000dc037008402100840480120048011520041010404101040410104041011c0474723e08f723d80450114043010c8f523d170047011c047011c047011c04700e404d4d)))))

private def headBlock1 : PackedTable := (.branch (.branch (.branch (.branch (.leaf 0xc403100c403100c401d008c0132418c401a006801a006801a00300250078024252410902240490000b08ff23e48f2013d70022240c021006c03300cc03300cc03333002c018009001b007c01f007c01f007c9002a005c018004c018008c02700780232a004c013008002c008c020005801d00bcbc026009802600980200080020008002026)
(.leaf 0x48012005890e0048021007c01f009cac01c007001c007001e008402b00480122b00d4030007c90c00ac02b00ac02b00acd40240090024009001b008402a00c802632007890a2424908007401e00b003200d8d8021005c01700200180060018006001821005401500540150064025007801f00c8c800d0070025008001c007001c007001c25)
(.leaf 0x68011002c00a001403000940292458ec02d008001d008802e245403800ac0223b00c003800ec03b00d402100580160058ec91300b002c00640192448029007c01f38006801a006801a006402b00c802b00c8c801f007c01f008c038007c02e00ac01d3800b0034244090d242c03800d0034241ce001f00bc02d005801f243c036007c02a36)
(.leaf 0x247891d246c036246891900b49172450f401300a802000b002d007801e00780373700e403900e4039008c01e00cc0282470e40250094025009402500b803600b402a3600bc02f00bc02f12d802f00bc0190064c80180060018008803000d802f00e84a93d246002000580260088029008c022004ca401d007801e00a401d0074017009c01c29))
(.branch (.leaf 0xe092600fc03f00e403900e403100c4fc03800e003800e002f00bc03c00f002e3c00e403900e4924248c922248403600b4f003900e403900e403900e403b00ec03b3b0070017006000d0088022008c023008c8c00a00040010024006009c02700c403c3c00d802800d0920008002f00c80310080e402b00ac02b00ac039009c025008002039)
(.leaf 0xf403d00f403d00f403d00f403d00e0f40500140043010c04300e803a00e803a5000e803a00e803a00e803a012404901252403900e40490124049011c04700e40394900e402d00e892a00e404324a404a01292803a00e803a00e802000e403900e40393a011004401100440110043010c043010d1003900e492700e4039008c02600e40393f)
(.leaf 0x11c047011c04700b8049012404901252493524c493024b404e24b092b24a09255224d09330118046012804a012804a01294804c013004c013004c013004c013404d4d0134932013404601180460118046011948052014805201480520148052013c04d52012804600fc03f0114045011404501152803900e403900e403d00f403d24bc92e50)
(.leaf 0xe4039009c02000e403900e403900e4e493d24f093b016405924e8053014c0535f008c017005c015017c05f014805201497c0520148046011804601180460118046520104041010402d0164059016405901656403a00e8053014c053014c053014c0535300f003c015405524e00500140050011d540500140050014003c00f003c00f003c50))
(.branch (.leaf 0x2518940015c05724f893924dc049011d7c9450108944250c03900c0942012404950011804601180460118046011804201091804201080420108042010804200dc048480140050011c047011004401100400101400200080020008002000e494100b802e3900a802a00a80220088022008803000c0c003f24fc03900e403f0108045011402d45)
(.leaf 0xc003000c0030253894b25289492520c0030253494c005c02d00b402d00b402d30009c02c00b002c00b002c00a802d00a8b402b00bc016005800a001c00400040012f009802600980260098025009402500949801b006c01b006c01b0088022008802222005c017005c017005c019006401900646402400900240090024005c017005c01724)
(.leaf 0x17005c010c043017c05f017c05f017d7c9552550953254895100f003900b402361017005c017405d017405d011004401117404801840610184048012004801640596100c002d005c0170100040010004701011c04001000400100039010004000e40394000e403900e402f00bc02f00bc03000e4e403300cc03300cc03300c003000c003033)
(.leaf 0x118046011895e012804a012804a01292803100c403100c403100c404a012804a4a012404901840610184061018406101218404901240490124049017405f017c05f5f0164055256805e017805e256495801717c055015405500f005e017805e017805e5e016c05b016c05b016c05c012804a0129700460170957017c05f014004a017005c5f))
(.branch (.leaf 0xd803600d803600d803925980200080e402900800200080020008002000800202900c00302590027009c02000bc02f00c0e403000c003000c003900e403900e40393900d802d00ec03b00ec03500d403600d8ec039008003600d8030009c027009c0273900c40312580049257c95d257005f017d840200080020008003000c003000c003939)
(.leaf 0x25b896d25a496500ec963258803f00d93804e0138043010c043010c02a00a802a4e009c027009896c25ac02600fc03f25a8fc02900a402900a403800e003800c401f3800d803600d803600d802a00b00390080e402e00b802e00b802e00e403900e40393900e003800c803200800200080968259ce402e00b803800e003600e403900e403639)
(.leaf 0xe403925d804100e4047011c04725d5800450114045011403b00ec03b008803945011c04a012803100e4051014497401818002e00b8047011c047011c054015003b5425c8971017897000e4052014804c01317805c017005c0170043010c05c01700525c01480520148052014805c017005c010d70052014805201480480120048012004852)
(.leaf 0x17405d017405d25f805925f40520149ac05d017406b01ac052018c063018c0636b015c057015c05700f803900e403900e55c05d017405d01840610180060018006061018c063018c063018c063018c06301498c97925dc97325bc961256c956254094f6100f403d00e403900ec97800fc03900e4fc02f00e803f00fc03f00fc03f00fc03f3f)))
(.branch (.branch (.leaf 0x184061012004800c403100c403100c5840560158056015805601580560180060600180060018006001800610184061018584064260c9820164059016405901800606401900640190064012c04b0190064012d90064019004b012c05901640590164059640160058011c03f0134980018006001819804d0134066019804d0170060018006066)
(.leaf 0x160058016005801600580160058014d60053014c04b012c053016405901000405901640590100040009c02701000400101640450114047011c05e018006001800476001880640190064262804a0128063018d90064019006401900640190064012c04b64018c988261c04a0128056261898501a1a0063018c063018c0610184061018404863)
(.leaf 0x9402500f803e00f803e00f803e00f8f803600d803600d8036008c03b00ec03b3b018406101840610184053014c994017d9004801200480120048012c06101840646426488d6213878218e056f12fc3b409f9b499125e894724d891f244490523bc8e46b264098125fc05225f0060019097b0149ac98f263898d010004f263098b262498468)
(.leaf 0x8002700e403900e403c00f003c00f0f003c00f003c00f003c009c02900b402d3c00b402d00b402d00b400400100080058b4027009c03500d403500d403500d80363600e403900e403900e4039266803a00e8e802e00b80200080020009c027009c0272e00d8036013c998013c99700f803e26593c04f013c04f013c036013c04f013c04f4f))
(.branch (.leaf 0x12804a00d803600c4027009c02e00a12803600d89a526909a1267099b26640545400bc02f00bc02f00e803a00e802f00bce802f268c04500e002f00e804001009a248009003d00f402f0120048012004200bd2003600d802b00e003800e003800e4039390070027008401800e49a0267c99e2674f002e009c03900e403900e403900e403939)
(.leaf 0x26b89ad26b09aa26a49a801289a700c92802d008c0230080017009c023008c01e2d009c027009802700fc03f00fc45b0098fc03e00f803e00f803e00f89ab00f80273e00f803e00f803e00f8001003400a0028f801c009c021008803a00e803a00e803c3c00f003c00f003c008c023009c0270088f003900e403900e403900e4039012804a4a)
(.leaf 0xc4031012804a012803000c003000c1280350120045010c04e26d49b426cc9b04e00e403900e402f00bc02f00bc02f00bce4027009c027009c02200e403900e40393900ec03b00ec03b00ec03b00ec9b201152003b00ec03b00ec03b00bc9b101200484801140450114045011402f00bc02f00bd1403800e003a01180460118046013804e4e)
(.leaf 0x15805601589be26f49b926dc03400d958053014c053014c053014c05301480525326f003d10389bb010004401109ba00d1340130060002001003100c403100f403d3d011c047011c047011c046011804001011c03400d003400d003400d0034013404d4d010c043010c043010c043010c04526e114045011404501140450114045011403e45))
(.branch (.leaf 0x1140450114045010c043010c03600d91403900e403900e403900f403600ec03b3d0120048010003600d8036011404501052003d00f49c327089bf26d805926bc9a65900c003600e803d0120048012005001194004b012c04b012c03a00fc051270404a5301440510144051270000b002c01e00914c053014c053014c053014c053012404953)
(.leaf 0xe803a00e803a00e803a0120053014d4c03a00e89cd00d802a2730045013c9cb4f00e803a00e803a007401d007401d0074e804401100440120048012004801200484800f003c00f003c00f003c00f0040010100040010004000d802a00d803600d80364027209c700d803600d803a00e803e00e534036011c047011c04d013404d013404d4d)
(.leaf 0x13804e011004400d403000c003000c13805501540550154048012004827549d355010c043010c043010c043010c9d4014948043010c043010c04300e403900e403943014805200e4043274801d00940280079480160058016008003500d403500d40353500f403d00d803600d89d0273c9ce27294c02f00e803a00e803a00e803a00e803a3a)
(.leaf 0x104041010004000cc033277804c00cd300200080020008002000f803e00f803e3e00cc03310389dc01149db010404100b11403e00f803e00f8044011004501140454501140450114045011401a002c01500551403600d803600d803d00f403800e00373d00dc03700dc03700dc03700dc05001414003300cc03a00e804c013004e013804e4e))
(.branch (.leaf 0x1440510144051010405a016804101056803000c003000b802800a002800c003030008402300d803600d803a00e803a00e8e8043010c043010c043007402500780234300ec03b00ec03d278803700fc03f2785040080084011004403d00f403d00dc0373d00fc03f00fc03f00fc03f00fc0410105049df27749da011c9d927609d700dc03750)
(.leaf 0xf803e00f803e00c8032012c04b012d2c049012404900c0030012404901240494900c003000f403d00f401d00a001e008cf403000c003000c003000c803200b402d3200d803600d803600d803600d804e013938048012004800c002f013804e01200484e27a0041279c9e627940532790043278d68048010404101040410104041010404148)
(.leaf 0x1089f6012c04b011802500a001e008d3c04f013c04f013c04b012c04b012c04b4f0118046011c047011c047011c047011d1c03e00f803b01009f300d803600d8036400100040010004000b802e00b801500550003e00f803e00f803e00f803e00f80363e00c002700e803d27c09ed27b09eb27a95c049012c04b27bc05727b8049012404957)
(.leaf 0x12c04b012c04b012c05d017405d27f9780450114045017805e007c01900640195e016c05b017405d017405d017405d017574047011c047011c047016805a01680415a012c04b012c04b012c03600d803600d92c9f927c49e927809d627449c927189c55a0118046010c9f827dc9f527d003627c93c03800e003800e003a00e803a00d80363a)))
(.branch (.branch (.leaf 0x8803b00ec03500d403500d403d00bcf403a00e803a00e003e00f803900b402d3e009402500c003000b803900e403900e4e4053014c053014c053013c057014c05357014c053014ca0201500540124049012550053014c053014c053014c053014c05454280004b012c04b27fc9fd01409fc01117805101440510144051014404b012c04b51)
(.leaf 0x12004801200480120048012003e00f92003f00fc03f00fc03f00fc03f00e40393f00f803e00f803e009803d00f403d00f4f8047011c03d00f4a0b005c017005c022470094030008802600e403900e403500d4e4a0901240492810a0328049fb013c04f5e00d802700e8a0800e8a06281404501151402a009c02f281c00a001c001001000b3d)
(.leaf 0x13004c013004c013004c013003300cd300520148052014805200b802e00f403d5200fca142844049283c03d2838a0d01356003d00f403a284ca12014c053012403a5300e803a00e803a00e803a011c047011d1c0470144051014405101440510144048510124a10014405101240490124049012560049016005801600540150054015005158)
(.leaf 0xec03b2878a1a285c0520148a1600f55002500c0026005c03d00f403d2874a1c5300ec03b00ec03b00ec04e013804e00e938053014c053014c053014c053014ca1b53014c053014c053014c053014c05301454ca19286004e013804e013804e013004c540150054015005100ec03b00ec03b00ed5003b013804e013804e013804e01380354e))
(.branch (.leaf 0x12c04b012c04b00f803e00f802500952c03e00f803e00f803e00f803e015c0575700f803e00f803e00f803e00f8054015150a2300f804b28880560158a2128800495f015c057110c0510144051014405101455c03d00f403d00f403d00f403d00940313d017c05f01540550154055015405501557c056015805601580560158056015803f56)
(.leaf 0x28b8a2d28b00440110a2b28a8a2628955c0300088026005c04a012804a01280414a010404100cc03300f403d00f403d00f50403d00f403d009003500d403500d40353d015405501540550154055011c03d00f15404c013004c28a4a2700f803e00f803e57013004c013005700ec05428a004b012d5c04b012c04b012c032012c04b012c04b4b)
(.leaf 0x58016005802200d803600f403d00f4f404f013ca3500f803e28d0a3228c40545400fc03f00b802e00f403d00f403d00f4fc03e00f803e00f803e28cc03900e403952014803900e403900e403900e403900e54803800e0051014405100e003801040415100a402901080420108042010804901252403c00e402f00d8a2f2890a1f2854a0c5f)
(.leaf 0xbc02f00fc045010c043010c043010d1403000e001f007c03000c003000c00303800ac02b00ac02e00ac02b00ac02b00acb800e28ec021008c03200a0028006401932004801200480120060018009c02700389c04828e403928dc03d005c017005c0304c013004c013004c011ca38011c04700b930047011c047011c0470058007002c00b47))
(.branch (.leaf 0x5401500540150058016008401d00388402e00d801d00b402a00a802a00a802a36004801200480240090014005001400509001100580160004001002c00b002c00b16005801600580160058016005801e00507801400500160040019003400d007c0181f00bca4028f002f00c403100c403100c514a3f28f8a3d00b001b006c01b006c01b45)
(.leaf 0x7001c007001c0048012004800e00387000900180160058016006c03400a80273400c0030005c017005c0060038a4c0064c000e003800e003800e00640190064019192928a41010003101200480120a3a28d95002700bc02f00bc01d00b80312924a483600b802e00b802e00b801d00c0028008cc0a47291801d007401d2914a44290ca4236)
(.leaf 0x7001c00ac02b009c01c00480120050aca55008002c2950a53005c017008803044005801600580160058016005801200485803200c803200c80120080023008c0233200ac02b00ac03600ac044011002b00ad1002f00bc02f00bc02f008802000bc02f2f00e003800e003800e002f2940a4e2934e002f00580160058a4f0058016003c00f2f)
(.leaf 0x5802100840080020008002000800208400800200080020008007401d00a802a2a00c803200c803200c801000a40290098c8a5b296402e00b80182960032295c0193200800200080020006801a006802229689401b006c01b006c01b006401900740252500040120004006009c027009c01d00509c01e007801e007801e0058016005800e1e))
(.branch (.leaf 0x7001c009c027009c027009c027009c9c01a006801a006802a00a803300cc0273300a402c00c003000c003000c003000c0c001a006801a006801a00bc01600a0a632f003800e003800e003800e003800e00686801a0068a612980011006ca5f2978a5d320090024008c023007401d00740160058900160058016005800e0038011004401116)
(.leaf 0x29b8a6d008c023007c02f00d401c0070d401f007c01f007c024009002500ac02b2b00b002900a4029005001429b002a00a4b4003000c003000c00300b402d00a80292d0068a6a29a401a2998a6500c0a642988cc0220088022008802e00a002800540162e0094a68009801e0084a67009c00e0048c00250094025009402400c002d009001730)
(.leaf 0xbc02f00bc03f0114043010c043010d1402c1678a7529d002c00bc02f00bc02f4500b003b00c4024008402a00a801e0074ec00100100130004020008002000800202000e0a7229c0a6f29aca5c2958a5229451003000c002c00f003329c4033008c0233c1fe002b00a402900a40060004001000cb002f00bc02f00bc017005c01e00800252f)
(.leaf 0x340210098017005800b003400c006c98a7d00d802f29e4a780ba403f00e403945005c01729f0a7b0084a7a006401d0074b0021008402100840210074025008402125008402100840220088022008802200888802c00b002c00b002c00ac01e00a00122c00bc02f00bc02f008402100c803a00b4e802a009c02f00f4a7700e003800b002c45)))
(.branch (.branch (.leaf 0x2a18a8300800270074017005ca822a04c001b0070029008ca85008c0232a100202f0088022008802c00bc00100040010004bc02200880220088022009c02000ac0232b0004013004c00100a402000a80240084a8004005800e0014001005801600580222200280070004004002ca8000c002229fcc0018003c00b0048012008c025009402225)
(.leaf 0x6c01b006c01b006c01b00a402900a4a402500cc01a0068a8d2a30022004401e33005c017005c017005c017005c017006c6c0190064019008400800a802100840212a007801e00a0028008401a00540150054a0014005001e00b4026005801700a40162d008002b0084021008402100840210084ac03200bc02f0064019005c025008001932)
(.leaf 0xb802e00b802e00b403700ac02b00acdc02000800200080020008002000e40373900ac02c00c002d005c01600580160058c0a932a40a8e2a2c02400a4a8a2a240203300540150060a9200500140050a91002c8c01800600180060023008c01a006801a2300200080020008002000c003401c00707001e007401b006c014004001d006ca8f29)
(.leaf 0xa803400d003400d003400d003400d0d003c00f003c00fc02100e803a00840213f009802600d0a9c009804100f003c00f10402600a802a00fc03e00fc03b00980263f00f003c00f003c008c02b00ac02b00acf003200c803200e802e00c002b00900243a2a6001e0078a9700b4a962a540200080e4025008002b0090014003002400900252b))
(.branch (.leaf 0xac03b00ec03900e402b00ac02b00acec02b00ac03800e003800e003800e00383800e803a00e803a00e802d00b402d00b4e8024009003700dc03700e003800f40373d01040410104041010403600d803600a1040432a84a992a50a882a1ca7e29d8030452a80a9f2a7802616bca9d00fca9b2a690403200d403500d403000c003000c003035)
(.leaf 0xc4aae0090024007801e00c803200c8c802000900240090024009002400900242400fcaac010004000bc02f00bc03100c500033009801a0068026009802600980263300c003000c003000c003c011caaa00b91c03d00f403d00f403d00c403100c40183d009c02700880222aa003a2a94aa42a8d04022008803800e8aa72a9803800880223b)
(.leaf 0x2ad8aa229cca4b28c0a0a27e89c426559003100c00482ad4ab02aacaa9010c03c480114ab400c003000b0ab32ac402d00b51403a00e8021008402c00b002c00b002c3a00b002c00b001c2ac8027009c027009cd00260098026009803400d0034006c01b34005c01700c003000c002d00b402d00b4c003000c00302abcaad005c017008803040)
(.leaf 0xbc02f00bc02f00bc03000c003000c0c0abd2af002b2ae8026008cab92ae002e3f005c017005c0170090024009002e00b8b802e2aec02e0094017005c03000c00303000b802e009401500b802e00b802e00b8b803f00fc03f00fc03f009802600980263f008c023008c023008c023008c03500d4d4018006002e00c403100b802e00b802e31))
(.branch (.leaf 0x2b18ac12b0002f00bc02f00bcabf2af8fc0342b14ac42b0802b00ac02b00ac02b3400ac02b009c02700c003000c003000c0c003000c0ac300b402e00c403100ac02e3100c003000c003000bc02f00bc02f0090c002f00bc03300cc0240090024009002433008801d007401d00a402900a402900a4a403100c4027006402f00bc02f00bc02f31)
(.leaf 0xfc03f00fc03f00fc041010404900cd2404c013004c0130046000400100300174c2b30aca2b2403c00bc03200c801a00692403300cc03300cc03300ccacb01240434900cc03300cc03300cc03200c8043010d0c043011c047011c047011c047011c0474700d003400d0ac800f003c00f003c00f0f003400d003400d003200f003c008c0233c)
(.leaf 0x7401d007401d007402500a403400d0d002100c40342b5402c00b802e00b802e3400d0034006c01b004c01300b002c00b0d003a00e803a00e803a0084021008401a3a00a002800a002800a0022008802800a0a001a00ccad12b40acd00ac04300fc03f4c0048008003401300f803e00c403100c4f802e00b802e00cc03300fcacf2b380404c)
(.leaf 0x9c027009c027009c01e007801e00789c01d00740292b74adb2b5cad62b50ad33a00b003200c802c00900242b700170068c801f007c01a0068006004001000400101f00a002900a4ada00a802a00a80220088d002800a0ad92b6002800a002800980263400a002800a002800a002800a003400d0d003100c403100c4027009c027009c02731))
(.branch (.leaf 0xcc03000c0ae600d003400d003400d0f402500f403d00e802e00b802e00900243d00cc033009c01e00dc03700dc03700dcdc03500d403500d403200bc02f00bc02f352b8802a008001d00f803e00f803900e4f801b0070029008802f008c0232a100202f010804201080420108ae02b7c01a00691004400c003000ac02b009c027009c02744)
(.leaf 0x2bb8ae72b94ae42b8cae12b78ad22b1d30aed2bacae92ba0027009c03500dc037382bb003400b802e00b802e00b802e00b8d002100840210084021008402100bc02f2f00e003800b4aea007801e007801e0078e001e007801e007801e007801300180061e006801a006801a0060018009802600c4c402f00bc02f00bc03100c402c008802231)
(.leaf 0x13c04f013c04f013c040014805200e54804e0138af500d80352bd00532bcc04f53013804e013804e00a402900a402900a538048012005201480520148052014805252009002100e803a00e804f013c04f013d3c05200e8af12bc0039012004801200485200d802a007401d00e803a00e803a00d8e80450114045011402f011c04700c803247)
(.leaf 0x108057016c05b2bf805b016c05b016d6c05b016c05b016c05b016c05b01080425b0170afc013004c015c03d00f403d00f57005c017005c017003900e4039013004c5c00f40560158afa2be40532bdc04e013958029008002a008405600f403d00f403d5601480520148041014caf800f803e00e94c053014c05300e803a00e803a00e803a53))))
(.branch (.branch (.branch (.leaf 0x15405501540550130052014803900e5540540150054015005401640522c140555d014805201480520148044017405d0175740520148b03013c03a0144051012005152013804e00d8036013c04f013c04f013d3c03900e404e2c0404f2c00afd2becaf65c0148052014805200f004700e403600bd48048012004801200480108aff01540505b)
(.leaf 0xec03b015005401500542c3803b00ed50054015003b00ec03b008802200880225400b002c01140450114045013c04f013d3c0450114045011404500c8032012c04b4b012c04b012c04a012801b006c01c00a52c04801200482c24055015405501540555500ec054015003b0150054015005401515005501540550154b070100040011404555)
(.leaf 0x13404d013404d013404d013404d00fd3404c2c5404c013003d00f403d00d802f4e013804e013804e010c043010c04c01313804f013c047010805b2c4cb1201080425b00d4035013804e013804e013804e01393804e2c4403500d403500f003c00f003c4e013804e013804e007001c007003500d53803c00f003c0150b0f0144b0d2c30b0b54)
(.leaf 0xd4b1e012c0452c7403200c803700dd2c03500d403500d403f00fc03f00fc03f3f010004001000400100b1c2c6c03000c12004001000480120048010404101040414800bc02f0058016005803c00f003c00f0f003d00f403d00f403d00f403d2c640464600d003400d003400d0008003c019001cd004d2c5cb162c50b102c28b082c18b045d))
(.branch (.leaf 0xf003c00f003c00fc03f00fc03900e4fc02a2c9403e00f8026008801600940193f00c803200c803200fc03f00fc03f0098fc0480120048013804e013804e01380364e00e8b222c7cb1a0120048012004801212cb2100e40392c80020007003500d40324100e803a00e803a00ec03b010404101050403900e403900e403500d403500d401c39)
(.leaf 0xf003c00e803a00d003400d003900e4f0017005c017008803000d802700e803d3d00cc03300e0043010c04801200482cb1200480120048012004800d803600d801d4800e403900e403900e4b2a009c03c00f10003700dc0370100b2900d0034007801e400100040010004000d003400d003400d10003c2c9c03900e4026008c03c00f00343f)
(.leaf 0x6c01b006c01b0118046011802d00b51804c013004c013003400d004d013404d4d010c043010c043010c03a00e804d01353403a2ccc03900f40480088016007001948006c03400d003400d003400d003400d0d0b3100e402f2cb8b2d2cacb282c98b244e008c02f2cc003a00b401a005801500b8f00230094b2f008c012004802300ac0203c)
(.leaf 0x60018006801a004802c00b002c00b0b001e0078024008801600bc02f00bc02f2f005802b00900170094020008002900d8d8b3b2ce4047011cb382cd4b3400e803a570150b3a0104056014c053014c047011d5c057015c04900f803e00f803e00f803e5700f803e00f803e00f803e00f803e010d0c03400d0b372cd8039012804a012804a4d))
(.branch (.leaf 0x6c01b004c013005c017005c017005c6c03000c003000c002b00b002c004c01730005801600bc02f00bc03600d803600d8d802b2d0cb422d04b4000c00312cfcb3e4400ac02b00ac02b00d803a00e803a0084e8043010c044011003e00f803e00f803e44004c01000440040094025009401e00789402f00bc02f00bc02b00ac02f00bc02f2f)
(.leaf 0x940250094025006c0342d3803400d0d003400d003400d0034000400100080103400d003400d003400d003400d001b006cd00332d2cb4a2d20b462d1403700dc0434300cc03300cc03300cc03300cc0330088cc0130040012001002f00bcb49007801e2f006c01b006c01b006c001000400100046c0302d1c01a006801a007803000c003030)
(.leaf 0x400110048004011404500ec03b00ed1403b00ec02800a003600d803600d80363b00a802a00f803e00f803e00f803e00f8f803800e003800e003800e003800e0b533900cc03300cc03300cc03300cc03900e4e40392d4403b00ec0220088022008801e3b00e403900e4039008002000e403900e4e402900a4b4f2d340420088025007001942)
(.leaf 0x640190064019002c02400900210084900450114045011402c00b002c005c02545012004801200482d70b5a2d64027009d200342d6c03800c403100c803200c80323900e403800e003800e003800e003800e0e4027009c03000c004000b402d00b402d40005001600b402d00b4027009c027009cb4b572d5802c00b002c2d5403e2d50b5245))
(.branch (.leaf 0xb802e00b802e008802200880220088b801a006802d00b403300cc03300c00303300c003000e803a008403100c403100c4e8043010c0430124049011803f00e803a492d88b612d78b5d2d60b502d30b442cf5200400100040010003900e403900e00384000a0b602d7c02b00b002c00b003a00e8e802800bc0260098026009802600980262f)
(.leaf 0xc0b6e00bca792db40322dacb6a00ad1401d00a001e008c03600d803600d80363600a802700bc03d29dcb6c00e002c00b11403000c0038007c01f00c003000c00303800c803200c802b00ac017005c02f00bcc802b00ac02b008c023009402200ac02b2b00acb682d9c017009402e2d98b6500b8e802800b802e00b802e00b802e00b802e2e)
(.leaf 0xa002800a0028009c027009c02800a0a003b00ec03b2dd403e00bc03900e40393e00ec03b00ec03b00ec03b00f803e00f8f803f00fc03f00fc054011c4752dccb725400ec03b009c027009c02200a003100c4ec03100c403100b802e0070021003000c312dc002f00800270074018006002200c4d802900a402900a402f008c02300d802036)
(.leaf 0x8802b00ac02b00ac02b00ac02b2df8ac02800a002800a002800a402900a40292900f803e00f803e00f803e00d00250094f8b7b2de4b782ddc03200c403100b8b763e00c403100c403100600182de803100c4c40220088022008802200b402d00c403131009c02e00b802e00b802e00b802e00b8b802200880220088022008802200b002c2c)))
(.branch (.branch (.leaf 0x1a00680180060013c03600d803600d9a0046011805f2e1405e017005c017005c5f017c05f017c05f010805b016c05b016d7cb832d8cb3c2cc8b232c60b022bc8aef5d2e08b812df0b7400c8b712dbcb692d915004e014c05300e805101440510144051532e00b7f00e0b7d00d003400d00220094f803800e003800e00240090024008402138)
(.leaf 0x13004c2e3805700f003c00f003c00f15c054011803b00ec03e00f8057015c05757014c053014c053014c05601580562e31800580160058016005801600580180060602e28052018cb8901780610184060013da005e017805e017405d0184061018406161018c05d017405a0168b882e1c04f013da005a016805a016805a016805a01a006868)
(.leaf 0x15c05701340500140050019806901a5a40620188062018803700dc03700dc037620174b94017c049011005c017005d01757c0520148052014805e017805e017805e5e018805c0170056019805b016804d013598055015405501540550118046013803d55016805a016805a0168053013004f013d680510144b8f00f803e2e34b8b2e1805c68)
(.leaf 0xe403900e4039008002000800200080e403e00f8043010c03900e403900e4b9d4300e403900e403900e402900a403c00f0f003c00bc03600f4b9b01480522e68b986b01200480120048012004c013804e01393806901a406901a406901a406901a4b996b01ac06b014c053014c053014c053014dac0572e5cb960140050017405d017405d69))
(.branch (.leaf 0x17005c017005c0170043017005c017170ba52e70b952e4c0522e480652e44b906b013004c01300390118ba42e84ba02e797c03a00e80460118ba32e8805501540465f011804601180460118046012804a0129280520148052017c05f015405501540555f014005001180460118047011c047011d4003900e4b9f00b4039010c043010c04343)
(.leaf 0x118bae01180460118046011805f017d7c05a016805a0104046011804601180465a017c05f0154055015405d017404401117c0502eacbaa011c047014005001400506000b402b00a802a0180050014005e01798005e017804e0114046011804601180465e014005001400500140ba8017005d016574052014805201480520120043017005c5c)
(.leaf 0xdc03700dc03700e403900e403900e4e402b00f003700dc02b00ac03700cc02d3c011c047011c04700e4039011c047011d1c02d0068016005405d0174bb30148bb25d00f003c01540550148052014805201495404e013804e013804e004801200540154e2ec0baf2eb40520148052014805001417c02e00ac02a00a80540150054015005454)
(.leaf 0xb403700ac02a00a802b00ac02b00acdc03f01140450114045011404501140454500c0030009cbbc0078bbb00bcbba00b8dc027009c03200ac01800c4031006001832007801e007801e007802e00b80370078dc02c00b002c00b002c00b002c00b802e2e00dc03700dc025009403700dc03700c0dcbb72ed80472ed4bb42ec4bac2ea4ba760))
(.branch (.leaf 0xb402d00c4bc600e003800e003800e0fc03700dc03700dc03f00cc03800e00383f2f10bbe011403900d804100f8bbd2ee51402e2f0cbc22f040202f00bbf00e40393f0094025009402500980260098026009898026009803200ac02c00fc03f00a40293f00c803200c803200a402900a402900a4c801e007801e007801e0054015005402e2e)
(.leaf 0x11404500bc02f00b0027009c027009d14027009c03800fc03f001000800040093f00e40390098bcc00d803600d803600d8e402600980260098026009802c00b002c2c00a802c2f28bc8010c02c00dc04201090c02c00b002c00b001f007c01f00a4bc93800ac02b00ac02b00ac03800e0038007ce0007003c00f003402c00d0043010c04343)
(.leaf 0xc40310060018006002d00b402d00b4c403c00e8030009402300e403900e40393c2f5003a00bcbd22f340390104bcb2f1d20bd300cc03300cc03600d803600c00303600d002d00b402d00b402d00b402d00b4d003d00f403d00f402f2f44bcf2f3803948008402100e803a00b402f00ec0452f41200480120048012004800bc02f00bc02348)
(.leaf 0xe803a00e803a00ac044011002b00ad1004601180460118040010004000d4bdd4600c803200c803b00ec01a005c0140048ec03c00f003c00f003c00f0bdb00f003c3f00cc03300fc03f00e803c00f003c00f0fc043010c043010c04300c403100bc02f43010c043010c043010c0472f60bd701192803700dc03700dc03700f004a00f003c4a))
(.branch (.leaf 0x13004c013004c00f803e011804601193002d005801500b80460118be500c0be44901180480120048012003000c003000c12003000c003000c003000d003400f8049492f88be000e803a00dc03700dc03700dd18043010c0412f8403f00fc03f00fc03f460118046011804600d003400d002d00b51803e010c043010c043010c043010c04343)
(.leaf 0x118046011804c013004f01486f601494806401900642fb4062017405601580566c019006401900640190064019006c2fb1b005f017c05f017c05f014c053014c0535f2fa8be62f8cbdf2f78bdc2f68bd92f59300462fa4be70118046011803301180464c0118046011804601140452fa003000c1240490124049012403b0050014006801449)
(.leaf 0xac02400c803200c803a00e803000c0e804f013c04f013c04f013c04f013c055552fd0bf301180442fc8023008c02f00e97405d01740540150051014405101440515d013404d01180460118046011804601193402d00b402d01180372fc4bf000ec03b4600f403d00f4024009002b00ac02b00acf40240090024009002400ec03b00ec03b3b)
(.leaf 0xe803a00e803a00e803a00e803a00cce803300cc03300cc03300c803200c80323300bcbfc2fecbfa2fe0bf7014c04f2fd95402f00bc0240090024009002400980262f004801200ac02000c403100c403100c4c403100c403100c402400900240068bf931008802200880220088022008802200949402300dc03c00f003900f0023008c0233c)))
(.branch (.branch (.leaf 0x13404d01180460118046011804600f13403c00f003c00f003d01180490124049490118046011802d00ec03c00f003c00f11804001000400100040010003d00f403d4000f003a00f403d00f403d3008bff2ff8f403d00f403d00f403d00f4c0130000243d00f403d00f403d00f403900e403900e4f4023008c023008c023003800e009002424)
(.leaf 0x15805601580560158053014c05308b55cc0d303006c01b0066019806601ac06b6e015806e01b806e01b806e01b806e01b9b806e01580560158056015805601a806a6e3028c09301cc060118c0500f003c00f15003d00f403d00f404d013404d013404d4d0150c08013404d00e403c013404d01195004d013404d00d004d013404d013404d4d)
(.leaf 0xd802d00b402d007403d00f403d00f4f4046305403400d002d00f003c00f4c1446011804600b402d00b402d00b402d00b51803d00f403d00f403d007801400680143d00c003000c003000c0043010c048012120048012004200bc03c010c043011804648010c043010c043010c03400d003400d10c04c010c03e00f803d0158c0f18a803e57)
(.leaf 0xdc03700d003400d003400d8c1e3075180450114045011404500f802c010c04345010c043010c043010c03900e404601191804c013004c306c045011404501140454c011804601180460118046011802d00b51803f00fc02d00b4c193060c1700f403d4600ec03b011404501140460118046011918043010c043010c043010c043011804646))
(.branch (.leaf 0x1500540150c263094023008c03c00e984054015005401500540150054015005757015c057011805e0178c24308c04801218405e017805e0114045015005401500545e01200480184061012002f00bc02f00bd8403600d803600d803600bc02f00bc02f363080c103038c0b3010c032ff4bf52fbdb8c1f3070c1a305803c00f0c133048c114c)
(.leaf 0x940110054015006c01b005800800209403c00e403900e403830b403800e00383c00e003800e003800e002300bcc2c2a68f0023009403c30ac0230048012008c0203c0004001000400800e803700e003800f0f003c00f003c00f0c2930a0c270120c226100f003a012804a0118048013004c0131300460118046011803c011804e01380464e)
(.leaf 0xc003100a801a009c023008802230d8e8022008802200e802d000400a00340053a008c02f00e0031008c017007c0270080e0c3330b8c2a3084bee2facbd52f14bb86e30c8c3130c003d00fc03f00fc03f00fcfc02d00b40340080023007803300a003636009002900ac01a0068011002c00a0014ac0220058c2f006403600a8020007401d36)
(.leaf 0xb803000ac03f00d403500d403500d4fc03130f4c3a30e0c37009002000a4c353f00d403000c0c3c00c003000c003000c0f003600d803600d803700d8c3b00dc0233c00f003c00f003c00f002300f003900e4f003400d003400d002600b003000c8c393f00fc03300f003a009c03100c403100c4fc01e00dc03700dc027009c027009c02737))
(.branch (.leaf 0x124047311803400f00040004008003d2403200d003400f0023008c023008c0233c00acc44010c036310c03d00f403d00f50c02b00ac02b00ac02b00b403501000364000f403d00f403d00e803d00900240090f402d00b40303104c3f00e803a00e803a3f00d003400d003400f0c4000c002d00b4fc03c00f003c00f003c00fc03000c00303f)
(.leaf 0x7c01f00840140068001000400100048402500900210050014007c02400b40222d0060009002c008008803100a802a00a8c4c4b00cc03a0104c493114c4200c40314900d803300a0c4a007001c00bc03500a0d802900a402900a402c00a803300b002a3300e803a00e803a00cc03300f8c48311d2403300cc03300cc03300cc03f012403349)
(.leaf 0x2400b0020001006801a006801a00686801800600180060038010c04700b802e47009c020008802d315003000b0025314ce801f00a402f00dc01e007801e007801e37009403200e803300c402e00b802e00b8e8028009c0223144c4d00cc02f009402433007401d007401d00a8c500050c4f3138b4023008c023008c023007801f005400623)
(.leaf 0x11c047011c047010c043010c043010d1c04b012c04b00c8032012c04b012c04b4b00c8032012c04b317002e00b802e00b92c043010c043010c048012004800bc02f4800a8c5a316402a00a8011004401a0094c402b00ac02b00ac026009802600980262b00b002c00b802500c403100c403100c4c4c570060c560128043010002f00f80344a))
(.branch (.leaf 0x13404d0134c6600d003400d003400d13404501140450114046011804600b402d4600c00463190049318c03a318803400d1240460118046011803b00ec03b011804646012404901240490124049012403a00e9240210084023008c02300d003400d003434011804601180460118046011803b00d118047011cc5f010c043017005c0170c5e5c)
(.leaf 0x12404631b8c6d00fc03f012004801215c0460118057015c057015c057015c05757010c043010c03e00f803e00f803e00f90cc6b31a8c673194c613180c5d010cc5b5c00f003c00f003c011c047011c047011d1c03c00f003c31a402c00b0045011404555012804a0128c680154055015404f013d5403c00f003c00f003c00f0055015405555)
(.leaf 0x9402300c003000c002d00d003400d0d003000c003400d003400d004c013004c4c013004c011804631d0011004402500a93003300cc03300cc03300cc033006801a33012c04b012cc72012c04b012c04b00d12c002006801a005c04b012c04b012c04b4b011c047011c047011c047011c04731c124047011c047011c047011c047012404949)
(.leaf 0x44c7e0068011008c023008c023008c9c015005401500540190038027003800e2700800200080020007801e007801e00788001c007001c00700200080020008002020005c017005c017005c01f007c01f007c7c02000800200080020004401a009402a2a008c023009c02a00b402000800200080b403000c401a0060c7731d8c7531ccc714c)))
(.branch (.branch (.leaf 0xc402d01180460118048012004801212004801200480120c85014805201480455501200480120048014803c3210055015554023008c023008c02301540550154055553208c8031e0c6f31b0c5800ecc5531497003200c803200c802a00d8c8100d802a3800c003000bc03800b001e007802d00b4e002a31fcc7d31f0c7b31e8c7900cc03939)
(.leaf 0x10404101040410104041010402800a10402300ac031008c0520148c8d00f803e520148052012c04b012c03e00f803e00f948057015c057015c03e00f803e00f803e570148052322803900e4c893220c873219540500140050014002e00b802e00b802e5001180460118046011803c00f003c00f11803c00f003c00d003400d0046011804646)
(.leaf 0x17805e0178060015c063018c06301818cc953250c903238c8c012804a01540555a00a002e00b802e00c402800d003400d0d0031324cc92012804a0150c91013404d5400bc02f00bc02f00c403100c403100c4c403e00f803e00f804a012804a00c40314a014c053013404d013404d013404d01354c051014405a323c050014005001400505a)
(.leaf 0x104041010404101040410104c9e32755003f00fc03f00fc03f010c0430150054540148052014805201480500140050010d48047011c047011c047011c047012c04b4b3268c99326004d0134055325cc96322d8c0460118046011804a012804a01200484a00c002a0068018013404d0134043010d34052014804e013804d013404d013404d52))
(.branch (.leaf 0x14005001400500140050014005032994005001400500140050011804601180465000c002a00a00190140050014004200b540047011cca33288ca0010404101040415c00c001e00a0019011c047011c047010d1c043328405c0170034012404d013404d5c014405101440510154055015405501555404d013404d010c043010c04300b402a4d)
(.leaf 0x32b8cad0150cac32accaa32a404401116c043010c043010c04a012804a012804a4a0114045011404500b802b00c003000c1140540150054015005401500540110044540108042011c047011c059016c05b016d6c05b016c05b016c05b014405101440515b00b802b010804201080440110044011110ca732948dd012804a011c047011c04750)
(.leaf 0xf403d00d4035010c043010c043010d0c0500140050014003700dc03700dc0375000bc02f0120048012004a012804a01112804c013004c0138cb3013804e013804e4e00d403500d403500b802e00b801e0070d404d013404d010004b00a802600a402b4d0100379012c052014805232c0b1301394803900e404e013804e013804e013804e4e)
(.leaf 0x160058016005800c8032012c04b012d6004a32f4cbc32ecb130138cba00d40355b00c803d00f403d00f403d00fc03f00fcfc043010c05b016c05b016c05b01540555b0154055016c05b016c05b016c04201096c04e013804e013804e00a802600b802b4e32e0cb70180cb60140cb532d0cb232c58003d00f403d00f402e00b803500d40353d))
(.branch (.leaf 0x13404d01340433318043010c043010d3401300a80220088043010c043010c04343010ccc4330c035012c04b012ccc233016004b012c043010c03d00f403d00f403d4b00f403d00f403d00f403d00f402a00a4f404a012804a012804a012804a330405858012804a012804a0128056015805601595805832fc05800fc03f0158056015805658)
(.leaf 0x3338047011cccc0118020008c02d00e52803700f0048333403100c403100c40314a012004801200480108042012804a012928033008801a009003a00e803a00c80323a3328cc532f8cb932bcca83290c9f32718003100a801a0060cc933200540150cc75c01140450114045011402600a402e00ad14043010c04f10c805c0160058014c0535c)
(.leaf 0x17805e0178045011405e017805e017978060018005601580650194065013004c65012804a012804a012804c013004c01313004c013004c013004c0118046012c04b4c012c04b012c04a012804a012804a01292c03b00ec0540150054012804a0118cd15400cc03300cc03300cc02400900240090cc03b00ec03b00ec03b011c047011c04747)
(.leaf 0x17805e017805e0120048012002f00bd7805901640590164046011805f017c05f5f00c803100cc03300cc05f017c05f017d7c04a012804a012804a006402500c80314a0130cda335805e0158cd33354cd4334d9404c013004c013004a0128cd93360cd75e012804a012804a0128047011c047011d28054015005401500540150054017805e5e))
(.branch (.leaf 0x12c04b012c04b012c019009403100bd2c04a012804a012804a012804a012803e4a3390ce3016ccde017c05f337405f3371840480120048012004a012804a012804a4a3388ce1337c05b0108042016c05b016d840480120048012005b016c05b016c05b5b01800600180ce001840610184061018584047011c047011c02e00b802e00b802e47)
(.leaf 0x18806201880620188062018805401518804a0164059016405933b4cec012c04b61016405901640590164030006403200bd6406133ac05801600580160058016005861018406101840610160058016005801618404b012c06401900640190064012c04b64012c04b019006433a005e017805e01799005e017805e017805e017805e01140455e)
(.leaf 0x11804601180460118020008c03300e51804b33d4cf03394cdb3348cd0333c0566500fc03f33d0cf333c8cf1014405101455c057015c057015c057015c05700f803e57013804e013804a012804a012804a01293804a012804a012804a010804201080424a01080420144051014401900c803100bd44cef33b8cea0184ce90178ce70160ce664)
(.leaf 0x800200080020006c01b00800070034800250094025009403400d003400d00343401540550170cfc012404933dc043010d78cfb012c04b012c05e33e8cf801140455e013004c00ec03b012804a012804a01293004e33e404e00f403d013c04f013c04f4f00b0024004c013013804e013804e01393803d00f4056015805600b002c00b002c56))))
(.branch (.branch (.branch (.leaf 0x8c023008c023008c023009c01400609cd05340403e00f803e00f803e00f803e503410d0300e4d0200e403900e402800a14005001400500140045011404500f403d5000f403d00f403d008802200880220088f403b00ec03b00ec03800e003800e00383b00a0d0033fccfe009802600fc03f00fcfc02800a002800a00200080020008002028)
(.leaf 0x10c043010c03a00dc03700dc03700dd0c03100c403100c403100840210084021313430023008cd0b3428017005c017005cb0023008c023008c0180060018006001823009802600b002c009402500940120048b0013004c013004c0120048012004400113007c01f007c01f007c00a004c00b008080023008c023008c023008c023341c02a2a)
(.leaf 0x90024009002600980260098017005c980240090024009001f007c01f004c0132400d003400d003400d000a004c0110080d003e00f803e00f803d344cd0d3424d084300a8d123444d10343c02a00a802a34390c00b0004001000402000800200080020200044011004401100880220088022008888023008c02e00b802a00a802a00440112e)
(.leaf 0x9802600980260098023008c023008c9803900fcd1d3470d1b00e003800f403d5100c003000c003000e003800e0043010d0c03800e0051014403800e003800e003851002000e002c0070090024009002400909003c3464d14341803c00f00550154055553460028345cd16008c034345403c00f0f003c00f0023008c029008c023008c0233c))
(.branch (.leaf 0xc403100c403100c003000c002a00a8c4023008c023008c00a0028023008c02323007801e00dc03700dc00800200080020dc02f348c032006c01b007c03400d0034340004002002400900a002800a002800a0a002500acd21008002d3480026347c02d38008c023008c023005c017005c017005c8c02900a403800e003800d0034007c01f38)
(.leaf 0x9c027009c027009c027009c01000389c03200c8d2d00cc03300b803400d00343d00f403d00c403100cc03300cc03300ccf4027009c027009c027007c01f007c0132700f403d009cd2a34a002d349003b00ecf403c00f003c00f0012006cd29009c0273c006c01b009c027009c027009c027009c9cd27349802800a002e00a8d25007801e37)
(.leaf 0xc8d3634d403000c002300b4d3334c8e803800e403900e403600d803600d8036390084d3400dc03700c003000c003000c0e802100840210084021008403a00e803a3a006402500c803100bc033008801a0090cc0010004001001800734c403500a802a3900b00260098026009803900e002b00ace402900a402934bc03b34b80270100d2c40)
(.leaf 0xe4d3e00d803600d803600d803600d8e403800e003800e003600d803600d80363834f0d3a00e403500fc03f00fc03c00f0fc021008402100840190064d3b00c402f3200040010004001000403200c80260098c803334e4024009003200c803200bc02f33004801200480120090024009002400909003c00f003c00f002b00ac03200c80323c))
(.branch (.leaf 0x14005001400500114045011404501154003900e403900e403900d003401240494900b402d0118046011803900f4d44350d1803100c403700dc03700bc02f00bc02f3700bc02f00bc02f00bc02d00b402d00b4bcd413468cfd33d8ccb326cc833130c3e650124d4034f4d3834dcd3034acd22347944d3f010003000c002d00b402d00b402d40)
(.leaf 0x6801a006801a0048012004800b002c6802e00b802e00b802e00c803200c802e32353002f352c02600a802a00a80110080e402e00bc02f00bc02f00bc02f00bc02f2f00b802e00b802e00e403900e403900e4e403f00fc047011c047012804a012804a4a00e4d48351c045011403900e403900d14803c00f003c00f004c0130052014805252)
(.leaf 0xc003000c003000c000600140020008c0038355401f007c020008003600d80363800b402d00b402d007801e007801e0078b4d533548d50353404300f0d4a3524d465200900240090024008c023008c023008c9000a008000b002c0240090d51009403232009002400900240090018006001800609003d00f4028353c024009002400b8d4e3d)
(.leaf 0xa002800a00280098026009802e00b8b803500d403500d4035009c027009c02235008403100d8d5c356c02d00fc03f00fcfc03a00e803a00cc024009003600d80363a00e003800e003800e002e00b802e00b8e0017007c027008003200c803200b402d323560d5600dc03400d003900e403900e4f0020008000b002cd5700f003000c00303c))
(.branch (.leaf 0xb402d00b402d00b402d00b401c0050b402500940250094025009c02100840212700a4018359002b00ac02a00a802800a0ac0180060018006002b00ac02b00ac02b2b00a802a00a0028358801c005c00d000cd802800a002800a003600d8036007401d36009cd60357c02f00bc02b00ac02b00acbc027009c027009c0240090024009002427)
(.leaf 0xdc037013004c013004c013004c00cd3004935b4d6c00ac02b00acd6b35a803a4900e003800c403100c803200c803800e0e003100c403100c403200c803200700193200800200080020008003b00ec03b00ecec03a00e8044011004400e803a00e803a4400b4d6800b4d673598d65358cd613579180460118046011803d00f403d009002446)
(.leaf 0x54023006c017005002a00640110044a8d7535b8d693574d5a3564d54351403d5235d004135ccd7200d403a35c404e01313803d00f403700dc041010404101040414100cc03300cc03300c00300124049012524049012404c0130047011c047011c0474c00840210084021008403500d4d7035bd30041010404101040410104041010403741)
(.leaf 0xe003800e00380114045011404501151401c007001e007801e00c4031011004444013804e013804e0138020006c00b006138020008c02d35ecd7a00c0d7935e001a39006402500c802f00cc022006801a0090cc00100040010018d3100d402a00a802a39006001b008001b006c02300c4028008cc4011004401a0094d77006000900200012a)))
(.branch (.branch (.leaf 0xfc03f00fc03f00fc04c013004d01353403400d003400d00340088022008801e34005c01f009c020012803b361003500d52803b00ec03b00ec03b00d403500d40353b00d40353608d81011c03a35f804e35f53803500d403500d402f00bc02f011c0474700bcd8035fc04500bc02f011c047011d20048012004801200480120048011804648)
(.leaf 0x148d8e00f403d00a002800e4d8d362d4803900e403900e403d00f403d00f403d3d0104034363002800a003400d003400910403400d003400d0020008002000800203400f403d00f403d00f403a00e803a00e8f403d00f403d00f403d3624d8700f8d864d00f403d00f8d8800c4020002c0180070f803e00f803e00f803e00f803e00940253e)
(.leaf 0x36580273654d94364c031009c027009cdc03200c8022008802800a002800a002832006c01b00a4029009802600980260098a4023008c023008c023008c02800a00282800b402d00b402d00b403600dc03700dcdc023008c023364402f00e803a00d40353a007c01f007c01f004c0130080020008080d8f362803d3614d83009002000a4d7c52)
(.leaf 0xf003c00f003d00ccd9e366403300bd080240090d9d3670d9b00e003300cc0333d002c00b002c00b0090024009002400909003100c403100c403b00ec03b00880223b00ec03b366803200f403d00f403d00f4f403b00ec03b00ec03200c803200c80323b00c0d9800ec03b00ec02f00bc02f00bd08042010802900a403e00f803e00f803e42))
(.branch (.leaf 0xf403d00f403d00f403800e003800e0f4017007c0200080da53684da000f003c3e0094025369003d368c03800e003800e0f800c003000c003003800e0038007c01f3800f403c368803b00f803e00f803b00ecf80120048012004803b00ec03b00ec03b3b00e003800e002f00bc03600d803600d8e003600d803600d8036003c027006800e36)
(.leaf 0x1000400100040010004b012c04b012d2c03e00f80400100040003c00e006800e400130dac016405336acdaa015804901256404c013004c013004c013004e013804e4e013404d013404d013404d013403400d134027009c040010004001000400100da95001000400100040010003f00fc05001414003d00f403f00fc03f00f403d00f403d3f)
(.leaf 0xd80360104041010402800a002800a10402800a002800a0028009402500f803e3e0104db436cc03b00ec03b00ec03b00ed040410104041010400f003c02800a00284100e403900e403900ec03b00ec03b00ecec04736c4db00100daf36b8dad36a0da75900d403500d4035009c027009c027009cd4027009c027009c027009c027005402727)
(.leaf 0x36f8db23698d9f365cd9200fc05501556402e00d803f36f4dbb00bcdb736d8db54100fc03f00fc03900c403136f0027009cfc004003401d007401d009c027009c0272700d803600d803636e8027003801a0039040350104db936e003500d403500cc033410048012004801200f803e00f803e00f8f803400d003400d003400d003500d403535))
(.branch (.leaf 0xec03b00ec03b00c4031010404101050403c00f003c00f003c00f0dc500c80323c00e002d371003700dc03700dc03700dce002d00b402d00b403700dc03700dc03737013c04f013c04f013cdc23704dc0009d44051014405100f403d00e003800e00385100e003800e003400d003400d003400d0e001f007c02b00ac02b009c027009c0272b)
(.leaf 0x8c02300b8dce008c041010404101050402e00b802e00b803c00f003c008c0233c00ec03b00ec03b00ec006001c0120060ec02b00ac02c00b002c00b002c00b00272c00b002c00b002c00b003300cc03e00f8f803e00d00420108044011004400ac02b4400f403d3720dc70104041010404101052803d00f403d00f404a012804a012804a4a)
(.leaf 0x11c052015405501540550154055015554dd53748dd13728dc90110dc6013cdc35100c803200c8032008c03600e0dd4008ce002a00a8dd3007401d00c403100c403136007403600c0030001000400100040010d8017009c0200080020008002d00cc0393900c0dd0006801800a0dcf3734dcc372d04023008c023008c02300ac03100a002931)
(.leaf 0x1840610184061012004801200480121840520148052014805c017005c017005c5c014805201480520148052016005801616003f00fc05801600580160058015c0575800fc03f00fc03f00fc02f00bc02f00bcfc0480120048012004800dc03700dc02f48376006201a805e0140050014005f017da8055015406101840620188062018806262))
(.branch (.leaf 0x16405b01640590164059016404a01296c043010c05c017005c008c03800c40235c016cde4013c04f013c049012406101858405b016c05b378c042010804901240495b016c05b016c05b0108042010804201096c0483784de00178dde3774ddc376c03f610120048012004801840610184061018584061377c048012005e017805e017805e61)
(.leaf 0x13004c013004c0130015007002300853005237b4dec00fc044011004a012804a5501480520148052013404d013404d01354805537ac03d103803f00fc03f00fc03f55013804e00f003c00c0030012404901253804a012804a012804a012804a014cde953014c053014c053014c015007001a008d4c055016805a0168de73798de53788dda61)
(.leaf 0x124049013004c013004c013004601193003200c0049012404900dc04c012c04b4c01080420108042010803c00f0055015554df337a0dd9375c0493758dbf3640d766a37c8df037b8dea00f003c0154055015554047011c04e37c40460118046010802d4e00d403500d4035008c023008c023008cd4042010804201080420130def00cc0384c)
(.leaf 0x10c043010c043012804a0128040010128020009001f00a005501540550154dfd5501540550154055015401000400100061540460118046011804637ecdf900d00344d01180460118046011804d013404137e93403400d003400d0034006c01b006c01b34010404100d003400d003400d003400d10404901240490124df7011804600cc0334c)))
(.branch (.branch (.leaf 0x15c057015c0570140050014005001415c020009001f00a405a016805a011c0415a0154055015405500f003c00f003c00f154047011c047011c04700c003000f0e03490124e0200c003000c003000c003800e12404601180460118017005c017005c0174601080423800dff37f8dfc37e0df637d5540420108042010803100c403100c403142)
(.leaf 0xe003800e003800d803600d8024008ce002300bc74d00c4023005c01f009c02038008002300b403300e403000c402a0068e4054382ce073818e05011c04738100465a015005401500543828059382404638216804101040410104041014c053014c05353016805a016805a0168046011804601196802d00b402d00b402d00a002800a00282d)
(.leaf 0x8002400a002900e0e163854e14384d4403800e003800e003800e0043010c04343011c047011c047011c01d004400c00191c05101440510144051012c04b012c0325100e003800e003800e003200c803200ace0e1100f403e00e402300f0e1000e00383e00f003c00f003c008c02300f003c00f0f003c00f003c00f003c00e003800e00383c)
(.leaf 0xc80320104e1e010404101040410105040410104041010402800a002800a00284100d804001000403870e1a00f4e1938610c0240090024009002400f003c00f0e1b3c00a002800a002800a001200480120048a002b00ac03d1038028007401f00300063d00e003800e403900e4024009002a00a8e403c00f003c008c023010c043010c04343))
(.branch (.leaf 0x28020008c01900e803a00e8023008ce803c00f003c00f003c00e403900e40393c00e40393890024008c04b012ce2338892c03900e403900e4019006401900640193900c8032012c04b012c045011404501152c0450114045011404500b40400118046463880e1d385ce12383c0240080e0e38354403600d8e1f010404f013c04f00d80364f)
(.leaf 0xe003800e003800dc03700dc027009ce003538b4e2c0098e2b00e403900e40393c00d403500d403500f003c00f003300ccf003300cc03300cc02000800200080020330098026009802600c403100c402e00b8c402c38a4e28389c03a00f003c38980484800b004101040450114045011403e00f91403f00fc03f00fc03400d003400f403d3f)
(.leaf 0x68016004401100fc03f00fc03f00fcfc03c00f003c00b802e00bc02f00bc02f3c00440200090024009003800e003800e0e0e3338c4e300134e2f38b805538a8e255600ec03b00ec02400c803b38c8040011d1c03b00ec03b00ec03b009c02700e803a3b008001f00a00290158056015805601595804c0130047011c04d013404d013404d4d)
(.leaf 0x68011004402000f803e00f803b00ecf802f00bc02f00bc03f00fc03f00fc03f3f00fc03f00fc03f00fce3c010c03400d10c03600d803600d803600f003c00c00303c00bc02f00bc024008c03e00f803e010d0c03c3844e3938e0e3700fce3638d40385200fc03f011c04700e403900e404a0129280393520050011403900e403f00fc03f52))
(.branch (.leaf 0xe403900b802e00bc02f00bc02f00bce40200080024009003500d403500d40353500d003400d003400d403500fc03f00fcfc03e00f803e00f803e00ec03b00ec03b3e0120e42012c04b012c006001c01300652c0480120048012002f00bc0480120048483900e3f38f803f00fc03f00fc03f00fd200480120048012003400d003e00f803e48)
(.leaf 0xc003100680190114e4e393402c00b11402e00b802f00bc02f00e003800e00383800e003800e00383930006001c0190064e003600d803600d803600d8036007401d36012c041010404100c803200f8e4a00ed2c03e00f803e00bce490018007004c0193e00e803a00e803a00e803a00f803e00f8f802f391ce46391403e00f8e440120e434b)
(.leaf 0x5801000a4010007001c007001c00d4d40240090024006401b008402a39540263200ac03200ac02b00a801000a40280098c801e00840270098016005401e00a4024293948e50393ce4b3920e4138f4e3b38e948024007c02800a402300d8e5100d80233800c003000bc03800b002d00b402d00b4e0027009c027009c020008002d00cc03939)
(.leaf 0x3800f0070016008801600680290090a403200b002c006403800a401f007c01f38002c00b00700200090e5c007c0230070ac018007c01d007c01f009002500ac02b2b007ce5a00a802d005801f00e001f3964e001f00a0013003c02100b802f00780202f003c00f002c0080018011004402900a8a8e5700c001f00bce560068011002c00535))
(.branch (.leaf 0x3998e623980e5e0080e5d396ce583950e4e6500d802d008c013004ce64008002c3900d803400e402000bc02e00c80310080e4001000400100040010084e63007801d2a006c0200078013004c011004402a00a8a802900580260088e61005c02300880132900200080048018007c02200a401d004ca4026008802400780180050014397c02829)
(.leaf 0xac02b00a802a00ac02d00d404000d90002b00e802c00a803800bc03d00900243d39b002b009001a005402800a8026007cb402400840210078022008802200b40272d0094034009c02900b4026009803200fcfc01e00d803000c8e69009001a005c01737009c02600c0037007801e00780150038dc75600c8038008c023008c02300840213c)
(.leaf 0x90020003000c00300170064008002090001003c01a006801a005c01900640191a0048012005401500540120064019006464014006c013003001e005400f006c0171e00d003200d003a00a003300cc03e39c90402e00ac02b00ac03300cc03f01040334139c0e6d00c402a00c477339ace6a39a100e6f39b803600f403d00a4031009002440)
(.leaf 0x10008000ce7e0010002003001b00606c00200040020020001000400c00680171a005c015005000b0054016001000100205c02900940100054019006401900640192900b4e7a39e4e7839dce7639d401a39d0e8033009c027009c021009803a00900233a0010001000c01a00800240064021005c9001a00b402400b800f00a002500800252e)))
(.branch (.branch (.leaf 0x940250094025009401f009002d0088b40193a1401e0048012007801e007801e1e007001e007801e007801e007801e00787802c3a0c03300a0033004400b00280053600bc020008002000a802a00d80310074d8e8139fc01a39f4e7c0080020007401a290080025008c023003400d00400113a009800e0098019003400d003400d000c00326)
(.leaf 0x280010030007005c01d004001100747401e00680110044015002c0150090011243a30e71399c037394ce343884e0c38056803b00f403a3a2ce843a08e7b00d4e73413a280270088e8900cc02f0094e860078cc02400900240090024009002800a0021280054015007401d3a2002300500213a1cb4023008c023008c02a009402500940252a)
(.leaf 0x7001c007001c0070006007c00600447c01c005c0060058019006001200540011c0064019006401900640040014013006464e930040e920048e91006001800600181a0048006003400f003000c003000c003048015003c00c0008003000c003000c00315006001800600180060001002000f006868e8f3a38028009c02300b001d009c02d2d)
(.leaf 0x3a78e9d3a70e9b00f403b010404500e9280250094025009402500f803400980263e0060022008801b006c01b006c0180060880180060018006001c0070027009c02d2d00c403100c40310120048012804100f12803900e403f3a6402f00bc02f00bc02f47011c04000fc03e00ec03b00ec03b00ed1c0260060018007c018006ce973a58e9526))
(.branch (.leaf 0x5c0173a98017005c01b006c01b006c6c01b00080190028017005c017005c0171b3a9002500a4027008802600980263a88f8025009402500a0ea30064019006402328008802500780220088001000400100049402600980260098026009403c3a840313e00c403100c403100c402500cc03900f8f8e9f0110e9a3a60e943a4003c00ac03e4a)
(.leaf 0xd003400d003400d003d00d8eae00d50c043010c043010c043010003e00f802b43008802200eceac00ec03100e4eab0088ec03a00e802600c403a00e803a00e803a3a0048eaa00a8022009c03400ec0220088ec013004c013004c013004c02b00940122b0080ea8006c01e005c01b007801b3a9ca001900a0022007001e007801e007801e28)
(.leaf 0xc803200c803200ac02c00b40440109100420108042010804400ac02b00ac02b443ad00413acc03e00d003500d403500d53402f00bc047011c04101040410104041470070010004801800d00383ac804301013404001000400134034005400f00300024d009c0353ac003400e0eaf3ab4ea93a950c03900e403900e403400d003400e804040)
(.leaf 0xd803600d803600b802e00b80443af91c0440110044011004400d803600d8047473af0eb800e003f010403e00f803e00f938010006c0120060ebb3ae4044011c0464e00ec03c00c8eba012c012001800d003d2c043010c043010c047011c04700b80464700ec03000c0049010c040013803c00d5380433adceb600b00420108042010804244))
(.branch (.leaf 0xdc03700f004000e003500d403500d50002600d403e00e403500d403500d40353e00a402900e8ec400ec02c00e8ec300c90403a00b803900e403700dc03700dc0373a00d002e010403300f402e00b802e00b904ec100f403800c803200f003c00f003c3d00c803200c8032008402100e802100c4e804401100443afc042001c01b007c01c47)
(.leaf 0x1140450114045011403f00fc03f00fd1403d00f403d00f403400e80433b3403f4b3b3004b0110044010c042010804201092c0410100044011003500d403500d40354400ac02b00aceca00f8040010004001011002c00b002c00b0041011004400ac02b4400dc03a3b20ec600b80373b14ec23b011c02e00b802e00b803000f803700e0ec740)
(.leaf 0xa802a00a802a00a802a00a8ed63b510c027009ced50100035010804200d4033420004001004400d00fc0400100040010100043010403300cc03301000400100040433b48ed000e0ece00f8ecb00bc02b00ad380420108042010803500d403500d4ed14e013004c013004c013804c013004c01313804201080420108ecf00fc04900f803049)
(.leaf 0x11004401100440110041012002f00bd2003000d40383b7402600e803f00980263f00dcedc00e803800d403300a402b00e0e803400cc03300cc03500d403500d40353500ac02b00bceda00ac03a00e003801011003500d403500d403700e804400ac02b44011ced8011404000e4007006c01c00553c047011c047011c047011c047011c04f4f))
(.branch (.leaf 0x114045011404500d803700ec02200891403800e003800f005100e0ee501100365100cc0330118047011c02b00ac02b00ad1c03400d804200a402900e003800e00384200e4ee23b4cec93af40423ad4eb13a813c0383b84ede00bc0383b6ced900e0ed74f0108042010804200e8ee03b7c03700e520045011c047010403b0018013005000147)
(.leaf 0x3bb8eeb3ba003200c8ee63b9003800e14403300cc03300cc0320110eed0110eec4b01200480120048012003a00cc03e00f920037012c03400d003400c803200c80324b011403b00f403e00b002c3ba8ee900b91401f007c01f007c01f00e804401140454500a4042010802900d8045011404501151403c3b9c03300b003900e403900e403945)
(.leaf 0x9403700f803600d8032007401d007cf803200f003c0108ef500d003a00e803a45011403900b402f00bc02f00bc02f00bd1403a00e803a00e803a00b002c00b002c3a012804b0144ef200bc02f00bc02f00bd4404c012003800e003800e003800e00384c00e803a00e803a00e80313bc003200c12403000c0030012403000b802e00b802e49)
(.leaf 0x3bf8ef93bcc03800e0ef100f804201515004a01280453bf402c00b003200e8efb4a00dc03700dc03700dc03700dc02c3bf0e402c00b002c00e403600480180060013390114045011404500d803600d803d3be91403100c4031009002400900240090024313be002c3bdcef63bd0045011404500b11403900f003600d8023008c03900e40393c))))
(.branch (.branch (.branch (.leaf 0xc803700f402500c003000c003000c0f402700a003500bc03b00e00333c1403d423c1002f00b002900a402d00b402d00b50803700dc03700dc03a00e804200d40354200b002900d4f0200ccf0000b002800a0ec03b00ec03b00ec03b3c0402600980313b00d403500d403500d403500d80360074d803700dc03700dc03700b002d00a402937)
(.leaf 0xe403900e403900b802e00b802e011d1c0450114045011404501140430118043460110f0c00bc02f00bc023008001400292002f0120048012004001000400100040483c2803900bc03f00ec046011804601191803600dc0373c24040010004001000404000a402900a403700f003c00f003c00f0f003f00ec0323c1c03a00c402d3c18f0342)
(.leaf 0x1200480120048011c047011c05501555403c0154055014c047011c047011c04755013cf143c480390120047012c04a00e54803f00fc03f00fc0343c4c047011c0474d013404d013404d0134043011c047011d3404401100440110f11010003e00e4039520110044014805200e404a012804a0129480393c3c05200e40493c38f0d00c003052)
(.leaf 0xf803e00f803e00f803000c003000c0f80480120048012004800e803a012c0464b010c0400120056012001e0080019007558f1b3c54f10011803c008002900e0039550050014008801f01000400100f1a3c6154040010004200a40293c6403801200484a012804a012804a012804001000400101280480120f173c5804700fc040012c04b55))
(.branch (.leaf 0xe403900e402800e803a00e803a00e8e803500d4035007401c00e403a00d80363a00e4021008402e008002f00bc02f00bce402f00bc02f00bc02f00c002800cc0303300c403100c4f220124f210120f1e3c755803100c403100c402f00bc02f00cc03b3b00d8f20010403700f003a00d803600d90401700580210090f1f00c003000d40353e)
(.leaf 0xec03b00ec03b00ec04000e404400f11003900e403900e403900e003800bc03839008002000d4f2c00d8f2b3ca8f283c990c03900e403900e402300b802000740163900bc02f00bc02f00bc029010803c00dd080433ca403300ccd880090024009002443010c02a00a802a00cc03300cc03300cd0c02400f403d00f4f2700e803900d40353d)
(.leaf 0x3cd8038009403b00c003000c003000c0ec03a00e803a00e8032009c03800dc01f3a3cd002a00b802e3ccc0343cc80210084f803b00f802800f403a00e803a00e803a3e006c01b00b4034008003100c403100c4d0021006c020009002f0024001000c0012f00d003400d404200f0f3000f0f2f3cb91002f00bc02f00ec03c00f003c00f00233c)
(.leaf 0x640160004001010404101040413cf90402b00ac02b00ac02b010404100fc03f4100fc03f00fc03f00b403200c8f3c01191803900e403900e4039000800c003c00f39010402f00bc02f00fc03f00fc03f00fd04026009802600980260080020008002026007c01f007c01f007c01a006801a00687cf3700c0f3500c8f313cb4f2500d8f2444))
(.branch (.leaf 0x9c027009c027009c027009c02700f4f403f00fc03f00fc03f012c03200fc0424b00e8f443d0803d00bc03700f403b00bd2001900500010004f43010003c00ec03b48010004001000400100048012004101052003b00ec03b00ec02400a402900f403d3d00d0f403cfcf3d3cec01e008001d00911803400dc03700e003700dc03e00dc03a3e)
(.leaf 0x3d38039012804f0114048012004801213c04501140450110048012004801200484800f404201100333d30f453d04f3a3ce52c01e0078f4b00d4f4900d4f483d180464b00bc02f00bc02f00d4f4a00d401e0078dc03500d403500d403500d403700dc0323700d403500d403500d403500d403200d0d403500d403500d40353d1c03f00fc03f3f)
(.leaf 0xd003400d003400d003e3d5803700dcf803700dc03700dc037007801e007801e37011004401100443d50045010c03300cd3003300cc03300cc033011404c013004c4c00dc03700dc0313d4803a00e803a00e9040410104041010403600d803600fcf51410100040010003000c0005001400500050003800e003e0094025011cf4f01180434f)
(.leaf 0x3d78ee33a34df43508c342e98b842addb8f5d3d34f383c8cf1c3c2cf083bfceef563d700493d680393d640373d60f533d413c03300cc033008002d3d6c03700b402e4600c403100c403100c404600f003c00b518049010c04300f404d013404d013404d4d00b802e00b803100f003500d403500d4f0f573d5403300cc033011404501140454c))
(.branch (.leaf 0xd0f663d9402b00f003c389803b00ecf803400d003400d001f007c03800e00383800f803e009802600ac02b00ac02b00acf803000c003000f0f63011c047011c047490124049012403000c003000e003800e12402b00e804401100440110044011004444011004400f403d00f40440110044011110049012404901100440110044011004049)
(.leaf 0x140050014004f013c04f013c04f013d4003e3db40450114045011404500b002c4c0110044011004400cc033013004c01313003300e8f6b00cc04c00d8f6a3da40384c00ec037008802200cc03300cc03300ccec02d00b402d00b402d00ac02b00ac02b2d00ac02b00ac02b00ac03b00ec04401111004e013804e012cf673d90f623d84f604e)
(.leaf 0x148f76014805200f003c00f003900e54803c00f003c00f0052014805201480525200cc03300cc03300cc03900e403900e4e404000f0f733dbcf6e3db0052014805252008c023008403a00e403900e4f723dc14003900e403900e403900d80453dc403745011404500b002c00b003700dc03700dd1403900e403900e40390140050014005050)
(.leaf 0x3df80463df0f7a011c03c3de40460119500500140050014005401500543df403a54012404901240490124049012404900f924046011804601180280104f7b01000404600e803a00e803a00e802200500110054e8043010c043010c03d00f403d0090024433de0f77013004c306c04601180333dd54803c011c047011c0480120048012004848)))
(.branch (.branch (.leaf 0x13004c013004b012c0500140050014140047011c047011c0440110047011c0474701080483e100490124049012404901252402f00bc02f00bc04901240490124049490124f820124049012404901240490125300490124049012404c013004c01240494c011c047011c047011c03b00ec0500141400500140050014005000f803e00f803c50)
(.leaf 0x8c02300b403300e403c00c8038008cf0f8d3e30f8b3e180513e14f833e04f8055008c021008403a014c053014c053014d4c053014c053014c03d00f4053014c05353014cf8a00f4f893e20f87014003a00e95405301540550154055015405501540555501040410104041012c04b012c03200c92c03700dc0500140050014c053013004c53)
(.leaf 0xa802a00a802a00a802800a002800a0a8f953e4803f00dc03c00f0f913e40f8f3f0070013005c0130060f943e4c02a00b0c40120048012004c014008001a009800d26008c01a005001e00b401800c402800a0c403500c003000f001a004400b00280053c008c023008c023008c03200c803200c8c802300d803800c4023009c027009c02738)
(.leaf 0xc4031011c4e3010c040010004001011c03700dc03700dc03700e803a00e803a3a00d003400d003400d003300cc03300ccd0f9b3e6803c0130043137cf993e60f974c00d803600d803600d403500d403500d4d802f00bc02f00bc024009002400900242f00c003000c003000c002a00a802a00a8c002300c4023008c0231d5803200e00233c))
(.branch (.leaf 0xfc03f00fc02600c0047011c04700f51cfa53e8c05101440510144053014c0535300e8053014c05300e00313e9003801214c02d00b402d00b402d012804a012804a4a012004800e003800e003800e003800e120059016405c017005f017cfa13e800465f0118046017c05f017c02d00b402d00b57c02d00b402d00bc03c00c803200c80323c)
(.leaf 0x600180060018006003000c003000c0c00473eb403c3eb0fab00f8faa3ea0fa74900fc03f00fc03f00f003c00f003c00f0fc03c00f003c00c403100c403300cc0333c00e003800e003800e003e00f803e00f8f803100c402700bcfa9011004401240494900bc02f00bc02f00bc02f00bc0160058bc0460118049012404900c003000e003849)
(.leaf 0x1900640190064019004b012c04b012d9003b00ec03b00ec03b0168061014cfb5610124049012804a01280560158056015958053014c0530124049013404d013404d53013404d013403c00e004d013404d012934fb13eb8fa63e88f9f00f003d3e78f9d5f012804a012804a012804a012804a3ec12804a012804a012804a01280463ebc0314a)
(.leaf 0x1540550154055015405701640613ef9b80610184fbd3ef0055015405501540556e018406101900640190064019006b01adac06b01ac06b3eec055015405501540556e01b806e01b806e015405501540550155b8055014cfb93ee00480120fb63ed0fb364014c04a01240550154050010403c00f1540500140050012c063018c0643edc04b64))
(.branch (.leaf 0xd003400d003400b402d00c003000c0d003000c0049012404900c4fc500c00304900540150054015005403000c003000c0c002200e8fc300e803a010404100c00304100ec03b00dc03700e803a00e803a00e8ecd963f04043010c04300dc03700dc03043006401900640190044011006801a006868fbf3ee8fb23e70f963e38f7f3dd0f686e)
(.leaf 0xf403d010cfce00f403d00f403d00f52404401100443f34044011004400f403d49012404901240490124049012404601192404101040410104041010404100f403d4100d003400d003400d002f3f28fc900c51c02f00bc02f00bc02f011c04700e803a4700b802e00b802e00b803100c403100c4c404001000453f1c8493f18fc400c0fc249)
(.leaf 0x3f5804900f4fd50134050014004a3f515804001000400100040010005601580565600e003800e003800e003800e00240090e003100c403100c4031007801e007801e31012804a012804a012803a00e804101313004c011cfd100cc033011c047011c0474c011c047011c047007001c007001c00711c04000f003e3620fcf3f3003e3f2c03149)
(.leaf 0x9c027009c015006401900c803200c8c802e00b802e00b803a00e803a00840213a00f803e00f803e00dc0370100040010100001002800d001400a00c802d00c0019323f68fd8013804e0138fd73f4cfd200f95801a005c01a005c03600e4fd900f003c3c00a402900a402900a403c00f003c00f0f0042010804201080400100040010004042))
(.branch (.leaf 0x3f9803d3f9403900e40373f90fe300dd1c0360110044011002b00ac02b00ac02b4400f403d00f403d00e403900e403900e4f4026009803f00fc03f011c04700f803e4700ec03b00ec03b00ec03700dc03700dcec02f00dcfe13f74040007803600c0fdc4000c0fe03f7cfde009402500940250094e8022008802200880210084021008402122)
(.leaf 0x14c05300e803a00e803a00e803a00e94c050014cfed3fb00503fa80373fa002558014c0530120c8f0150054015005401415005801600583fac03f00fc03f00fc03f580154055015405500f003c00f003b00ed5403700940373fa403800f803700dc0373e00dc03700dc03700dc03700dc01e0078dc027009c027009c027009c02600c001e30)
(.leaf 0x14c053014c0400100040010004001014c0583fd4056015803700dc050013004c580150054015803d01580560158056015958055015405501540543fcc0523fc8ff0620150054015004901240490188062012588ff10104041010404101040410104053530148052014805200e803a014c053014d4c0533fbc0560158056011c047010404156)
(.leaf 0xb402d00b402d00b402d00b40240090b403200b4030006402c00b002c00b002c3200b402d00b402d00b402d00b4027009cb4ffb3fd8ff43fb805001400503f9cfe262010004000dc0270100ffa3fe00593fdd6403200c803200c803200f403d00f4ff93d009002400900240090027009c02700989c041010404101040410100040010404141)))
(.branch (.branch (.leaf 0x6801a007900600cc03600bc0360074d8016008002a00bc02f00a001e00580162f4010030007002f009802500a002900a0c002b00ac0250094025009402500880222b009c02600c0759007801e007801e0054c100100c80323ffcffe3ff403a0118046460099000009c02700c003000c003000c0d003400d001b006c027009c027009c02734)
(.leaf 0x12404901240490104041014c053014d4c053014c053014c053014c055015405555403100b017c05f0148052014803900e58805501540550154049012404901240626201880620188062017c05f017c05f017d880490124049012403e00f803e00c80304900fc03f010c043402001e401d005400d14045011404500e402c00b003a00e803a45)
(.leaf 0x185016016805a017805e01780450115840610184061018405a016805a016805a61013805d017405d017405d017405d01757405f017c05f017c05f017d013012c04b5f00c8032012c04b012c04b012c04b012d2c046011805f017c05f10a8046014d0115f014c053014c03a00e8049012404901254d00f4038055403500a00fc03f00fc03f62)
(.leaf 0xc403c407901c406d012404100940098802500d002900b4026009803000c901d3f00fc03300f003a009c02f008802500c4fc75600c8038008c023008c021008403a3c4069019405d0154050057018806201898802d00c0019006403e00f80410104041410104048012004800f9018015c057015d5c03e00f804b012c04b005802f00ac02d4b))
(.branch (.leaf 0x1500500140050409802b007002f00998805e017806201880620188062018806262015805a016805a016805a016805a01696804e013804e408c046017c05d015005461013004c01400500140050018406101858405401500540150058016005800fc03f5801540550154041010405a016805a01696805a01680500140050007803600c80375a)
(.leaf 0x40b902b4091022015d021408005b01698805d40b4057015c057015c05701500545d017405d013d02c014c053014c053014d7403a00e803a00e803a00e803a00ac02b3a0150054015102a40a10274094050013988054015005401500540150054015102954015005401500540150022008802200895003d00f403d00ec03b0150054015005454)
(.leaf 0x17c05f017c05f0118046017c05f017d7c05b016c05b0108042016c05b016c05b5b0108042016c05b016c03600d803600d96c05001400500140050015c057015c05757018406101840610184061018406101458404f40c406801780510144051014405168013c04f013c04f0150054015005401515004f013c04f013c04f00f803e00f80364f)
(.leaf 0xf80550154055015c057015c057015d5c05740f4059016405b016c05b016c05b5b01440510144051016405901640590165640360078036007405a016805a016805a5a40e903901040410104041013404d015d600580160058016003f00fc0580160058580160058016005800dc03700dc03700dd6005840dc05f017c05b40d903501080425f))
(.branch (.leaf 0x13c04f013c04f00dc037014005001414006801a006801a006801a0068018806268013c04f013c04f013c05b016c05b016d6c05b016c05b016c05b010804201080425b013c04f013d042410401e00c003200dd4004a012804a0108042010804200d802d4a012804a01400500140050014005001414103f40f903c40ed03840d0057018503361)
(.leaf 0x15c057015d04e018c0650194065019594026009802600cc057015c057015c057570194065019504c412c01a006801e00bd9404c013004c013004c0130063018c0636300980260098033018c063018c063018d8c0574125048411d046411405b016d04468015c057015c057012804a012804a01295c04c013004c013004f013c04f013c04f4f)
(.leaf 0x14105640bd01f3ff0fdb3f40fc80125a004c0141055414904a410d04040c903068012005201700610185054414c048012184041010405a016805a016805a01400505a01400500140050014002f00bc02f00bd40058414505001600580160058413d04d65012804a012804a00dc031012804a01292804a012803700dc0580160058016005858)
(.leaf 0x1640590164059016405801600580161640580160058015c05700fc03300f003a580120048018406101840610184057015d8405301000480120048015005401500545401500540150054015105a015105941615c05501540550154055015c03e00f803e570150054015005401500540150054010150047011c047011c047011c047011c03f47))
(.branch (.leaf 0x1980660198066019806c01b006c01b1b006c01b006c01b006c015d06501650646c00fc03f00f803e00f8059016405901656405901640590164059015c057418c06b6b00ec03b015005401500610184061018584026009803000c80584185060417d05e59015c057015c057015c0590164059016564040010005901640590164059016405959)
(.leaf 0x15c057012c04b00fc03f00fc03f00fd5c0580160058016043041b506801a10676e015c057015d06c41ad06a41a4068013db806801a006801a006801a0068013c04f68013c04f013c04f00e803a00e803a00e93c06d01b406d01b406d01b806e01b806e6e01540550148052014806801a006801a1a006801a006801a006800fc03300e802768)
(.leaf 0x41d90750160058016005801600580161b8066019806601980660198066013404d66015406e01b9074019406501940650195b806e01b806e01b8065019406501940656e01b806e01b806e01b807101c406b41c9c40520148052014805200fc03f00fc03f5201600580160058016003f00fc03f00fd6006541bc04c013003f00fc03f00fc03f65)
(.leaf 0x14c053014c05300e803a011804601194c050014005001400500160058016005858013006441f005741ecce8017805e017990064019004b012c05b016c05b016c05b64007801e0098026013c04f013c04f013d3d07941c106e4199062417505c416c0637141e107740e807101b907301ac06b41c5c40610184057015c0660198066019806666)))
(.branch (.branch (.leaf 0xd508600d403500d4035421404100cd040180068019006403500d403500d40353500b402d006801a006803200c803200c8c90830158056015907f014005041f907d6401600580160058012804a420908142018c03100c403100c4031016c05b016c05b5b017005c017005c017005c017005c012970063018c063018c063012804a012804a63)
(.leaf 0xb802e00b802e00c003000c003000c0c003000c003000c00250094025007800c3000c80320080020008002000800200080c800f0064019005c02c00b002c00b002c2c00b002c00b002c00b402d00c003000c0c003000c003000c003000c1089007801e30003000c00940250094017005c017005c9403100c404a0128046011804601180464a)
(.leaf 0xc403100cc03300cc03300cc0240090cc03000c003000c0030010404101040414101040410104041010402800a002d00b505093424108c422d08a4221087012c04b5000dd092424403b0140050014003700dd4002d00b402d00b4022008802200880222d00bc02f00bc02f00bc02f00c003000c0c0037423d08e00c003000cd08d009002437)
(.leaf 0x1400500140045011401300600170039400400100040010003e00f803e427509b400064024427001a0068017005c017005c900180060018006001a006801a006801a1a006801a006801500540130078018005c7909900d509800c509700c1096010509541006401e006401700d803600d803000c0d803500d403500d401e007801e007801e35))
(.branch (.leaf 0xe003800c002d00e90a6429403325411403a00e803a00d8036011404501140454501040410104041010403300cc03300cd0402600c0032428d0a0427c045011404550428803300f003a00bc022009403100c4fc034428402600fc03c00fc03900e40263f00d003c0098026009802600980260098f003d00f403d00f403d0114045011404545)
(.leaf 0xa002800a002800d003400d003400d0d003e00f803e00f803e00f803e00f403d3e00c003000c003000c0002005c0120020c003b00ec03b42ac02b00ac03a00e803a440110044011004400ac02b00ac02b00ad1003c42a403f00fc03f00b004101040414100f003c00f003c007001c00d403500d4f10a7429004a012509e4269094012c04950)
(.leaf 0xd003400d003400d003400d00340074d004842d50b300c4031013403442c804a4d0120048012004842d0040010004001012804a012804a00f803e010004001000404a01040410104c8f006c01b006c01b006d0402c00b00200080020012804a012804a4a00d004942c10ac00e90aa010404801212402842bc03400d10ae00dd0ad00d40353e)
(.leaf 0xfc03f00fc03f00fc03f00fc0260098fc04601180460118043010c043010c0434600b802e42f00440110044011003d00f51c047011c047011c044011004401100444700e803a00fd0ba42e403600d803642dd080400100040010003100c403100b402d4000b402d00b50b80108042010802900a50802d00b402d00b4020008003900e403939))
(.branch (.leaf 0x13404d013404d013400d003400d00693403d00f403d00e803a00e90c543110c23f00e803a00e803a00e802e00b802e00b8e802e00b802e00990c3003400d006c01a3f00fc03f00fc03f00fc03f00fc03300ccfc03100c50c100fc03f00fc03f00fc03c3f00c403100c403100fc03f00fc03f00fcfc03f00fc03f42fd0be42f403d00f403d47)
(.leaf 0xf003c00f003c00e803a00e802d0084f003100c403100c403100d403000c003c3c00c003000c003000c002500d002700a4d10cb43290c9431804c43010bb42d90b14d009803000c803f009803700dc03200dcfc027009c027009c03c00c803800980263c00ec03b00ec03b432004d431c03400d13402c00b00450114043010c043010c04345)
(.leaf 0x9402500b402d00cc03300cc03300cccc03300cc03300cc03300cc03700dc03737435004601580460118053014c05301197c059434c05d0148052014805201180465f017c05f017c05f017405d017405d01757c02d00b50d143410cf00b402d00b402d44009402d005001400f803e00f80440111100440110044011003c00f003c00f003c44)
(.leaf 0xb002c00b002c005c01300b002c00b0b003143750dc436d0d8014005001300575700c003000b402d00c403100c403100c4c403100c403f00fc04a012804a00c40314a009c03100c403100ed0da436403c00f0fc03b00ec03b00ec03b00ec03f00fc03f3f00fc03f00fc03f00fc03b00ec03c00f0fc04601190d7435803700dc03700b402d46))
(.branch (.leaf 0xd003400bc02f00b802e00b802e00b8d002e00b802e00b802e00b802e005401a2e00b402d00b402d00b4047011c047011d1c03100c4043010c043010c043011404545013004c013004c00d003400d003400d13003f00fc03f00fc03a00e803a43850e04900c003d01240490124021005401a00512403a437c02d00b402d010c043010c04343)
(.leaf 0xd10ee00b802e00b803600d803800e0e003400d003400d002e00b802e00b802e3400e003800e001f007c03500d403700dce003500d403543ac02a00a802a00a802a43010c043010c04300a802a00a802900a50d0e9439d0e600f802e00b90e5439082a4700d003543a003c00f003c00e003800e0f003500d403500d403b00ec03c00f003c3c)
(.leaf 0x1640590164059016402700880150055650f543d50f400e003800e004843cc05151011404500f803e00fc03f00fc03f00fd1403f00fc02900a403800e003800e00383f012004801200480120047011c0510145450f143a90e343890de43550d243390cd5f014d0f000e803a00e803243bd0ed43b14c04a012803a00e803a00e803a00e803a4a)
(.leaf 0xd403500d403500c803200c80370094dc03500d403500d4035009002d00b402d35012804a012804a012804a013804e0139380400100040010004001580560158056560164054011c04743e802500d002700b5640400100042010804201090f943e10f75901080420108042010804e013804e01393804e013804e013804e011004401100444e)))))

private def headBlock2 : PackedTable := (.branch (.branch (.branch (.branch (.leaf 0x14805201480520148052014803c00f14803e00f803e00f803e00f803e014405151016ce00010804200c403100c403100c56c03000c003000c003000e9103440803d4600bc02f00c403100c402d00b402d00b4c402d00e5101010804200f403d00f403d46011804600e00380108042010804201091803e43fc02d00b402d43f90fd01390fc56)
(.leaf 0x15c057015c057015c048012110e01095c02900a40420108042010804201080424244311050118046011510444010fb43d96c042010910b442403800e0047011d10655010804201080420150054015003c4429540550154055015405501540550154053550148052442110701500540150054015150020008002900a40520148052014805252)
(.leaf 0xc4031011804a012804a01280460119291150129114012804a012804a012804a4e013804e010403501040410104041010538047011c047011c04a012804a012804a4a4449111012c04b444002500d002900b56404a012c04b012c03e00f803e00c80324b013004c013004c013004c01300590165640410104041010402f00bc02f009c02741)
(.leaf 0xd803600d803600d803300cc03300c0d803000c003000c003000d403500d40353500d003a011003e00f803400d003400d110030446c02d00d0030011c047011c0424700c003000c0030004c01300b002c00b0c0031446403700f11174459113012910f59446003000c003c0068011002c00a0014f002f00d403200d403000c0030008802435))
(.branch (.leaf 0xc403100c403100c403100f803e00f8f803e00f80480120048012004800bc02f480120048012112400fc01d003800e0029200480120048012003f00fc03f00fc03f48010004000f51220120048012004801213c04f013c04f012c04b012c04b012c04b4f00f003c00f003c00f003c00f0023008cf003f00fc03f00fc03f00d403500d40353f)
(.leaf 0xc803200c803200c912e44b512c00c92c03100c403100c40310114045011404545012804a012804a012804a012804801212804b012c04b012c04b012004801200484b010c043010c043010c03400d003400a90c04901240490124049009402700a402d4944a11230100040448512000d511f44793c03100c51274499125012804501000404a)
(.leaf 0x44d9135013404d013513444c861301359804201080420108042010804200d00344200d003400d0034009802600d003400d0d00420108059016405b0198066016913366013404d013403400d004d013404d01353403d00f51310158056013004c013004c56006c034006c01b0158056015805601595803600d803600d803644bc045010d12b4b)
(.leaf 0x10c043010c043010c04344f804244f138043010c043010c043013804e012d13d4e010404101040410104042010804201090803500d403500d4035007001c007001c3500d403500d403500d4035012c04b012d2c03500d404e0139139012004801200484e013804e013804e00d403500d403500d53804801200480120048007c01f007c01f48))
(.branch (.leaf 0x15c057015c057015c057015c04801215c05c451514144dd13044a9129447511c6645111432d3514200ec03b00ec04c013130045011404501140410104041010404145010404100b002c00e003800e003800e10402c00b002c00b001b006c02a00a802c2c450113f00f113944ed13a44e003500d53804c013004c0130025009803e00f80344c)
(.leaf 0xe803a011804600f403d453803400c11803e00f803600d8036004c011007001f3e00d4035453114b4529149012c04b01052c03500d403500d403500d403500ec78e490120048012004800bc02f00bc02f00bd2003800e003900e403900e403900e40393900e403900e403900e4039010004001010004a012804a451c04e00d002700a402d57)
(.leaf 0x6002600c402a00c403100c403100c4c403100c403100c4031007002d00b402d3100d403500d403500d403c00f003e00f8f9153451911a44350f243310a8421107a71454914f45340514520051014404901255d151454002d00b403400d003400b402d4300dc04300f402a00f803e00f803e00f90c03000c003000c002d00b402d00b402d30)
(.leaf 0xc4031012804a01280460118046011928046011804600dc03700dc037012404949457115b4565158455c031455915500d178045011404501140450114045015005454017915a1a6404a00c402d011804600c17803f00fc03800e004901240490124049490124049011404501140450114045011524043010c043010c03100c403100c403143))
(.branch (.leaf 0x14c053014c053014c03100c403100c54c03a00e803a00e803000c003000980263a013804e013804e459004e013804e0139380110044011004404e013804e013804e4e013404d0134dab4589160012915f457934020009802600a8049012404901251614900d403500d403500d401b006c01b006cd403800e004a012804a00d403500c40314a)
(.leaf 0x148052012c04b013004c013004c01314804c013004c013004a012804a00c40314c011c047011c047011c047011c03000c11c049012404901240490118046011804649011804601180460118c1b0160058016160058016116945a1166010c043010d16558008002600a801e014805201480520149480520148052014c03a014d16700e803a53)
(.leaf 0x1500540150054015004a018c063018d8c04545d517200f003445c516b45a91635800d00420109174010003300cc03e45cd2404901240490124049012404901000404900a002800a002800a003000c00300098c004601180460118023008c023008c0234600e517045bd16e45b4049012404945b14803900e403900e404e0138052014805252)
(.leaf 0x15c057011917e00e4039014805201197c0590164059016405f017c05f017c05f5f013004c013004c00cc03300cc03300cd3003c00f003c00b402d011404501140454500b002d01140450114017005c017005d1403100c4048012004800fd17901211784800fc03f00fc03f00fc04801200480121200480120048012004800d0034011c04748)))
(.branch (.branch (.leaf 0x12c04b012004800f003c00f003c00f12c04c013004c013004c013004c01311854c010c043010c043010c049012404900f524018009802a00b003c00f003c00f003c3c012c04b012c04b00dc0504608049012540050014005001400500124049012404950460117f45f404c012517c45ec03000c17c04c015005401500540150054011804654)
(.leaf 0x10804201080420108042010804201050804101040420108042013004c013004c4c012c04b012c04b4630055462caba00fd6004b012c04b012c048012004801200484b00f003c0154055015405801600580161611894619184460d18145e9177016805a634621187013004c013004c013004c01313004b012c03200c803200c804b012c04b4b)
(.leaf 0x114045011402c00b004501140450115140450114045010d19500b002c00b002c4500800200080013004c013004c013004c8004b012d193464843800f1190463d18e4c0080026009800d012c04b012c04b012d2c04b464403200c803200c804801200484b012c04b012c04b0064019006401900652c03c00f00460118046011804600f003c46)
(.leaf 0xfc03f00e003800dc03700dc03700dcfc03300cc03300cc027009c027009c027330110044011119c4669199465118d00fd6003600d8043466c043010c04300a802d450114045011404500e803a00e803a00e91403400d003400d003a00e804601180464600f803e00f803900e405246611974659480520148052014805200ec03b00f003c52))
(.branch (.leaf 0xc003000c11a600f003a00e802c00b0f002c00b002c00b002c00b002c004c0132c007401d00b002c46911a3010803c00f10801e007801e007803600d8036007401d3600d803600d803600d802900a402900a4d91a1468002900a402900a402900b802e3f00c403100c4031007801e00dc03700dcdd19f4678027009c027009c027009c0273f)
(.leaf 0x18008005000500d803600d802a00a8d91ad46b003f46a91a9469d1a546880344500cc03300cc03300ac02b00ac0210084cd1ab00d401d0074017005002d00b402d3600a402900a402900bc02f00d803600d8d8045011404500d802c00b002d00b402d4500b402d00b402d00b403146a002c00b0e003200c803800e003800b002c00b002c38)
(.leaf 0x114045011404500c003000c001c005d140490124049011803846d51b446cd1b04900980260098026009802f00e803a00e8e803f00fc03f00fc03f16bc046010c0434600c003000c002046c80150070013004cdc02e00b802e00b802d00dd1b100ac02b3700140050048012004802b00ac02b00acac03300cc03300bd1af00c003000c002f36)
(.leaf 0x46f91ba46e51b700c403100c403c00d114042010803d00f51bd46f11bb00c0030440108042010c043010c00f0044012004d0c044011004400ac02b00c003000c003044009c027009c027009c03000c003000c0c00410104041010403600d803a00e803a41011003146e002b00ac02b00c003400fd1003100c403100c402b00ac02b00ac02b31))
(.branch (.leaf 0x12c04b47191c537e8038471004a010d38040010004e01380400100040009c0274e00d403500d4035007001c007001c0070d4042010804d013404d004001500600034d012804a012803e00d003400d003400d12803400d003400d003100c403500d40353500bd1c000e003100c403700dc03700dce803a00e803a00e803800e003800e00383a)
(.leaf 0x88022008802200b402d00c403100c4c402e00e803a00e8022008803b00ec03b3b00d403500c803200c403100c403100c4d40190064026009801c007001c007001c26000c01100040150098026009802600989801f007c02200880220088026009802626009c027009c027009c027009c02800a0a0042471d1c347091c100f803e00f803e4e)
(.leaf 0x6401900c803200c803000c003000c0c801e00991d500480120054015009c01227006801a006801a0048012004801200486802100840220088022008c023008c01523474802d00b401d007402e00b91d1011d1c03600d80220088026009802600980263600a802a00a802a00a803a00e803a00e8e91cf47391cd47311cb4728026009d1c93b)
(.leaf 0xd4035477802f477401c004c017004cd403400d003400d002f00bc02f00bc02f3400a802a00a91dc00c0030476c03200c8c802a00a802a00a802a00a803000c00303000c003000c003000c002e00b802e00b8c002b47640390b140430100040010004043000c001005400900ac02b00ac02b00acac02a00a802a00a802a475d1d6009d1d432))
(.branch (.leaf 0x68011002c00a0014037009002e00c0dd1e547211bf46d91ae467518a45d915d633e4803f47911e1477d1da47611d347411c01e00d91e339a4024006801700680173700ad1e200bc026009402800a002900a0c00220088022008802200c0028007801c301d580324780023008c023008402130d8f001f007c02100b4018002800b002800a2d)
(.leaf 0x9802600980260080020008002200249801a006801a006801a007001c00640191c0094025009c025009402547b11eb47a8c402500940250094025005c017006401925009002400a802a00a802200280090024a8027009c0270088022008802200c4031310074028006c02500e403900e803a00e8e802b0100e6e00d803d00a4031009002440)
(.leaf 0xc803200c8032006401900640190064c802800a002800a00280094025009402528009402500a402900a403400d003a00e8e91f347c91f147b51e947a11e700bc03154013004c013004c015004800f003c00f15003c00f003300cc03b00ec03b00ec03b3c00a002947c11ef47b80220088022007ca4026009802600980120048026009802626)
(.leaf 0x980260098026007c01f007c01200489802900a402900a4029007401d007401d29009402500c91fc00c803600d803300ccd803547ec026009803000c0030005c0193500d403500d403500bc02f00bc02f00bcd403300cc03347e51f700c803247d91f54b00cc03301251f800f803e00f803e00f92c03e00f803e00f8040010004b012c04b4b)))
(.branch (.branch (.leaf 0x7c02000e003700dc041012004801212003500d403500ac02b00ac02b00ac02b3500ac02b00ac02800ac02b00ac0284810ac028009120300a0028004c0130078016280090024009002400a002800a002800a0a0025006520148011ff00a51fe00940282a00640190064019008c023008c00c00648c02a00a802a00a801e007802900a40292a)
(.leaf 0x1500540150054013804e013803500d550041010404101040410104045013520d5a016805a016805a0168041010404101056803100a804201080420108042013404d4d01140454829208481520247f51fa01454404a0128050482402f00bc02f012004750010804201080420108042010802900a50801d00a001b008920700bc02f00bd20648)
(.leaf 0xfd2164855214014402a00a401f0065600490124049012403f014005801600585800fc03f00fc03f01200480120056015958018007c010007c049012405101440515100fd212484404f013c04f013c04f013d44051014404f013c051014405101440515100e003800e0038013c04f013c04f013d3c04f013c054483c04e483804b01080425a)
(.leaf 0x110044011004401200480120048012120047011c047011c0470104041013804e4e012804a012803b00ec03f00fc03f00fd28047012804a0114045012404901240494a014405101440510144051486804f013d4403b00ec0510145219013c04f013c04f5101440510144051010c043010c02a00a94403b00ec03b00ec03b0108042010804242))
(.branch (.leaf 0x48992240108042011c047011d22348894403800e0039489404d013404d013404d51013804e013804e0144051014403800e14404d013404d013403c00f003c00f003c4d012c04b012c04b012c045013404201093404b012c04b012c04b010804201080424b00ec03b0111220487121b4861217484d60047011d21f0120047011d21e487403f4e)
(.leaf 0x16405901640590164059016c05b016d6c0590164059016405900a402900a402959013c04f013d22c0158056015804b012d5804f013c04f013c04f013c05201480525201400500140050014122a0131228012d60051016122901440510140050014005058016005801600580144051014405101456004c013004c013004c012c04b012c04b4c)
(.leaf 0x13404d013404d0134054015005401515005201480520148052010c043010c04352011523448c122d00fc03f012922b012d6c03748cc04d48c404f013c04f013c04f4f00dc03700d803648c804d013c04f013d3c03400d003400d0034013004d013404d4d00dc03700dc03700a802a00a801e0078dc04f013c04f013c04248bd22e01080425b)
(.leaf 0x154055011804600cc03300cc03300cd54045011523d48ec04c013004c00cc0334c01140450114045011004448f0047011d1c04201080420108042004c013004c00142010804201080420114045011403300cd140450114045011404500e0038010923951011004401100440110051014405100e144047011c047011c047013404d48dc05c5c))
(.branch (.leaf 0x13c0450114045011404a012804a01293c03600cc03a0105245010c03700bc02a4900e803a00e803a00cc03300f924449092403300cc03300cc03300cc03f490c0334100e403900e403900e4028010403300cd04049011c03c00d003c0010001002000f494901235489d221013d210483120b47d17004f48fc04248f8045011523a48e12365c)
(.leaf 0xfc03f00fc03f00fc027009c027009cfc04b012c04b012c039011d24d014924c5200e40390148052014804f013c04f013d4803b00ec03b00ec03b003400d00380263b0124052492804001000460118046011948048012003900e404001000400100040480124049012403000c00450151248014550022008803b00ec03b0144051014405151)
(.leaf 0x11c047011c047011c03900e403900e51c0591e780450114045011404501140455900f925400fc03f00fc04f013c04f013d5803e00f803e00f8056015805600f403d5600fc03f0101252493924b00fc04549256004001000514944051494124f00fc03f58015405501540550100040012c04b012d5403f00fc05801600580104041010404158)
(.leaf 0x12804a00c525e01180460118049012528025009402500940180060018008002025010c04301180460118046011804601191803000c003000c0020008002f00bc02f3000e4039011004401100140098027004d1003f00fc03f00fc03f0124049013c04f4f00e525831ac047011c047011c047011d480390148052014803c00f003c00f003c52))
(.branch (.leaf 0x10c043010c04300cc03300cc03300cd0c0080020010007403a00e803a00d80363a499126001612560114047495404f013d64026007401a0044044498d26100fc03f4600e4046498803900e403900e403900e51802d00b402d00b403900e403900e40393900e403900e403900e403f00fc03f00fcfc047497d25d4970039496d25a496525752)
(.leaf 0x1100440110044011004d013404d01353404601180460118046008c031008401d4600fc04449b004700e803a010926b49a53c03d00f403d00f4047011c047011c047470120048012126a00e804a012804a00e53c008002001000580400100044013c03c4f010804849a0044499802300c401b008520043499c03e00f80400100040010004043)
(.leaf 0x17c05f017c05f017c057015c057015d7c04d013404601180550154055015405555011804649d005f017c05649cd27200f17c03b00ec054015005f017c05f017c05f5f015805601580560158052014805201495805201480520148052014c053014d2715501540550154055015404d013404d0135540490124049012526f013526e013004c4d)
(.leaf 0x13c04f013c04f013c05749f805501555c04d013404d013404d015405501540555501540550154055015527c015005401515405501540550154055015405501500545501600580160058016003000c003000c16127949e127601540580160058015c0575f013004c013004c013004c016805a01516805401500510144046011805101452775f)))
(.branch (.branch (.leaf 0xf803e00f804800f003c4a1805501555402800a002800a0028010d285013804e4e010c043010c043010c03200c804b4a112c04b012c04b012c04b00f403d00f403d4b4a092814a0127a49d4053014c04901257c055015405501540550154058016005858012804a012804a0124049012404901252804d013404d013527f49f527b012404958)
(.leaf 0x44011007401e00c403100c403100c4c528d011928b011804600f003c00f003c4a012804a012804a01180474a30046011928047011c047011c0470118046011804647011c047010c0430118046011804601191c026008c03c00f003c010c043010c04343010c043010c043010c043010c04300f10d2874a0d27049b5265494d24749180435f)
(.leaf 0xc003001240490124048012004801212404d013405101440510124049012404651011804601180460118018001800d003d1803700dc0424a4c046010d2924a4529050010804201080420108042011804601191804f013c049012404900dc03700dc0374f00dc03700dc03700dc03700dc050010140040010004b012d28f00dc03700dc0374b)
(.leaf 0xdc03700dc03700ec03b00ec03b00ecec03e00f803e00f803e010404101040414100f003c00f003c00f0023008c023008cf003200c802a00a803200c803200c803232008402100bc02f00fc03f00fc03f00fcfc03f00fc03f00fc03f00fc041010404141005402800a80264a600494a5d2964a554403c00f004801200480124049012404949))
(.branch (.leaf 0x13804e013004c013004c013004c01313803f00fc0534a9404e013804e00f003c53014c053014c053014c053014c03a00e94c03300cc03300cc03300cc03300b402d33009c027009c027009d2a2011c04501151c02e00b802e00b802e007c01f007801e2e4a8129c4a6d29a4a652944a3928a4a25440474a7c03b00ec03b010529e010529d47)
(.leaf 0xd003400d003400d003400d004a012928047011c047011c04700f003c01352ad55013404d013404d0134055015405501395404d01340480120048003801200640214d005402800a801f012004801200414aa92c04401100450114045012c04b012c0474b01392a84a98a1700e803a00e803a00e94c04e4a9c04c013003300cc04c013004c4e)
(.leaf 0x1180460118046017005c017005c01717003a00e8053014c05300a802a00a802a5301012b44ac52ab4aa52a400bd2a300f560040010004001012b3010804201092b24400f003c00f003c00f0042010804401091002900a402900a4029008c023008c0122901092b001612a5011d2ae4ab004a01296004201080420108042010804201092af4a)
(.leaf 0x104041012d0ab0110044011002b00ad2c05101440514af40520148052010004052014405101440510144051014404001014404e4aec047011c047011c04701140454e01312ba011c047011c047011c047011d3003400d003400d0047011c047011c04747015005401500544ae00554ad8043010d7005501552b7017005c015405501540555c))
(.branch (.leaf 0xc003000e003800e0047011c047011d1c03000c003b00ec03b011804601180464600fc03f4b112c300e805601680464b096803f00fc03f00fc040010004001000404000e803a00f804400ec03b00ec02200a91003e00f803e00f803e010804201080424201112c001112bc4ae404300dc03100a97004401112bf4af80400100052014805252)
(.leaf 0xd0034011804600f003c00f003c00f11803d00f403d00f403d009802600c003f3f00c402c00b12cc4b252c84b1804601191c03100c403100c403500d403500c12cb3c00d803600d803600d803700d92ca00f0f0023008c03c00f003c00f003c00f003c3c0114045011404500d003400d002d00b51403000c003000c003000f12c7011c04747)
(.leaf 0x16405901640534b58053014c053010164022008802200b4053014c053014c05353014c053013404d011c05d4b512d301457405c017005c017005c012c05101480525c014805201480520148047011c047011d4803a00e803e00f803301052d14b3803a4c00cc03300f804c4b40043010c043010d30049011d2cf00f003300cc033006801a49)
(.leaf 0x1640590164059016405901640560159640560158056015805601500540150054564b712d501592d24b352c54b052b54a857d2db014d2da4b6405401500544b612d75f0158053014c053014c053014c053014d58053014c053338004d013405001400505301400500140050012804a012803700dd40046011804601180460118046015005f5f))
(.branch (.leaf 0x1800600180060018806201880620189880620188062018803100c403100c40316200fc03f011c047011c05d017405d017574060018005901640590164059016405960012405401500540150054015005401515005401500540150043010c043010c043540154055015405601580560158056015958056015805601592df0158056015805659)
(.leaf 0xe803a00e803a00d403500d403a009ce803000c003000c003000c12ed00cd2ec3e00c003000c003000c001f007c0200080c003a00e803a00e803a00f803e00f80353e0124049012404900fd2ea0124141018180043010c045011404500d003400d0034454ba12e34b8804901252e14b812de0175892e74b9804a012804e4b952e4017405d62)
(.leaf 0xf003c00f003c00c403100c403100c4f12f54bc92f14bc12ef4bb8049013004c5600f403d4bd12f3013004c013004c01315803d00f403d00f403d00f4041010404141012404901240490158056015803d00f558047011c047011c03d00f403d00f403d4700dc01e00b803000f803e00f803000c0f803000c0049011403a00e803a00e803a49)
(.leaf 0xf003c00f003c0124049012403f00fd2403700840210084053014c053014c05353013404d013404d0134050014005001414004d013404d013404d014c053014c053534be80414be52f84bdc04300bc03100a91c04401100440110047011c047011c0474701000400100040010c043010c043010d0c043010c043010c042010804200e802943))))
(.branch (.branch (.branch (.leaf 0x15805601580450114045013004c01315804c01300540150054015005400ec03b54011c047011c047011c0474c113034c098003000c003000c0030011c04701800606001800600180047015c025009402400b980055015405501140450114045011404555017805e017805e018006001800600181812ff4bf805300f803e01512fd014005054)
(.leaf 0x15d30e015130c4c2c04901240454c295c0534c3403e00940540150054015005454014c053014c053009402500f403d00f54c03b00ec03b00ec025009402500940253b013004c013004c013004c013004901253004501140450114045012c04b012c04b4b012d3084c1d3060124049012404901255804b012c04b012c03d00f403d014405151)
(.leaf 0x78021009c026005801500793160090a4010004002100a4022004c02100a0019294c500371c853134c4802a00900230078dc02b00700261cd00230088025007c01e2b003801c009c01f00ac02200480270098ac0270088024008401a00680210070033334c4130f4c253054c053004bf0053014d8001e009002e00c0057015c057015c05757)
(.leaf 0x2800a002800a00680204c780160058bc0220088022009402f000400100280082f00b403900b4034008002300cc0284c70e401f007c025003000c00b803600b402a36008801630bc01c006531a12b80200074d801b006c01c00a4022008c02300d802036005c017005c02200c003000d802700e8e803c00a402d00e002000d003800d53173c))
(.branch (.leaf 0x4c9803d4c940333a1003300e932339cd04031007801c0068022008802200c803b3b009c020008803700c002c00940294c90e802500c803a00cc03100b802e00b80243a006801a006801a006801c007002600d4d402400800384c853204c7402f4c6d3193c008002300b403300c003100a801a0060cc023008d31f1d1003a0068016005402e3c)
(.leaf 0xf003c00f132e00f003c010c043010d0c03300cc03300cc040010004000c80324000f403d00f403d00f403300d403500d4f4024009002a00a802a00f403d00f403d3d00f403d00f403d00f403d00f532a4ca4fc03d00f403d00f403d00fc03f00fc03f3f009802600980260098027009c027009c9d3274c893184c553114bed2f64bad2e962)
(.leaf 0x150054015003b00ec047011c047011d5003e00f803e00f803e013404d013404d4d014805230293344ccd3314cc132c4cad4804b012c04b012c03400d003d00f403d4b00f402900c402400f803e4cc803d00f4f8024009003d00f403d00f403d00f403d3d011c0470120047011c04e013804e01393803d00f403d00ad32f4cb403d00f403d43)
(.leaf 0x4cf804e4ce804900f533900f933601355804a014133d4cf004a012804a012804a56014005001400500140050014405101454405101440564cec0510144051012804a5601580560158056014c053014c05101455804e013804a0128043010c043010c0434e0104041010404101040414ce133700f9500410104041010404100f003c00f003c41))
(.branch (.leaf 0x18c06301580560158056015805601598c0560158056015804a012804a012804a56011404501140450114045011403100c5140574d0c057015c057015c057015c0575700c403100c4031015c057015c057015d5c03d00a402400900590164059015004059015005401500540150054015004b012d5004b012c04b012c04b012c04b00c80324b)
(.leaf 0xf403d4d3934d00fc03200c803200c8fc02e00b802e00b8026009802600980262e00980260098026006c01b00d003400d0d0043010c03f4d2c03d00f403d00f403d4300f403d00f403d00ac02b00ac022006cf4043010c0460124049012404900c0031494d213444d093414d0004d013404b0d418d3474d1804a4d1405d017405d017405d63)
(.leaf 0xa8029007c026006401d00a001b0094a93554d4134c4d2804f016c05b016c05b5b012804a4d5004601180464d4d3524d455004a012804a0128046011804601180464a01180460118046011803b00ec04c013130054015005400ec03b012c04b012c04b54012004801200480120044011004401112003d00c4024009134f012c04d013404d4d)
(.leaf 0x184061012004800f403300cc03300cd84048012004801200650194065019535d65018806201880620188049012404901258804c013004c013004c013005d017405d5d01100440110044011004b012c04401112c03d00cc044011004400f403d00f403d4400f403d00f403d00f403300cc03300ccf403300cc03300cc033009003400c003d3d))
(.branch (.leaf 0x1640590164059016405901640400101640620188062017d3654d913620180060630180060013804e013804e013804e013980047011c0600181363018c063018c0636301800600180060011c047011c047011d80054015004e013804e01800600180060604d8135f4d7935c4d6c0444d693594d61940600180060018004e0184061018406161)
(.leaf 0x12804a012803400c404a00d536e01393803400d003300cc033013804e013804e4e013804e013804e013804d013404e0139380664dad36a0135369018c063018c06366013404d013404d01940650194065019594065019406501940650194065013004c650184061018c063018c063018c063018d8c05d01740594d9c0620188062018806262)
(.leaf 0xac02b0090024009003300cc03400d0d003f00fd3754dd137300ac040010c0364300e803a00c403100fc03f00fc03f00fcfc03900e403900e403900e403a00e803a3a00e803d009002400e803a00e803400d0f53714db13684d9936100dc02f00c53576600a403100900244dc004d013536f4db53803400d003400d003400d003000f40333d)
(.leaf 0xe937e0090024010c043010c03200f50c02e009002e00c003000f402d00900243d00f003c00f003c00d403500d803600d8f0024009002400900244decd8b00e937a3d00c803200c803200c803c00f003a00e8f003000f53790090024009002400900243d00b402d0090024009002400900240090b403400d003400d003400f402b00ac02b3d)))
(.branch (.branch (.leaf 0xe8024009002401800600180056015980056015806001800600180060011c0476000f403d0158056015805001400500141593834e093814dfd37d4df13784ddc03f5201480520148052011c047011c047011d48047011c02e00b802b00ac02b00ac02b4700ac02b00ac02b00a802a00a802d4e00f003c00f003c00f003c00d403500d40233c)
(.leaf 0xfc03f00fc03f00fc024009003200f4fc03d00f403d00f404b012c04b4e3538c64012c04b013804e0138024009002400f5380550154055015538b4e280640190064640064019006401c012c04b012c04b012d2c04b012c0580160058016005800fc03f58014c05301b006c01b006c01b0053014db00604e1c0564e18062018805f015804c62)
(.leaf 0x4e58064019005d01a00674e540560159a00610184061018404c0130065019406565019c067019c067019c056015805601599d3934e493904e393894e213854e113766c0104041010404100f403d00f403d00f50403f4e44043010c03d00f403d00f403d4300cc03300f803e010c043010c043010d0c03d00f403d00f403d012538f011404549)
(.leaf 0xf403d00f403d01a806a01a80510145a804701800600180064019006401900646401840610184061018406101840614e718404a012804a00c803d01840610184061614e69398017405d2bf802b010003600f5bc061018405d017406f01bd39901580566f00f403d00f403d00f40560158056015958056019c067019c067019c067019c06767))
(.branch (.leaf 0x16805a016805a016805a019006401919006801a00684e953a4017405d017405d6800d403500e803201a006801a004f013da006801a006801a004f013c04f013c04f68017405d017405d0174064019006401919005e017805e017805e017805e017005c5e017005c017005c012c04b012c043010d70051014539f4e78064019006401900646a)
(.leaf 0x1100440110044012c04b012c06201898806601993ad01a006801a006801a13ac680198066019806601a006801a006801a1a006801a006801a0068007401d00c003268013804e013804e0138067019c067019d9c067019c0674da93a900ac04300b002a6701940650194065013004c013004c01319405a016805a4e9c064019406c01b006c6c)
(.leaf 0x17005c0174044011006801a006801a1a13b54ec13a24e853a04e7539b01580566f017005c4ed13b34ec93b1042404401117405c017005c017005c017005c015c0575c015c057015c04f013c04f013c04f013d5c057015c05d017405d00e804300b002a5d017405d01740440110044011004401117404f4ebc98a4eb93ab4ea93a84e993a36c)
(.leaf 0x15405501b806e4ef806e01cc07301cdcc0550154055015404c013004c01180465501900590164059016405901640590165913bb4ca12dd4a212414799154415cfc0724ee93b64e5d3944dc93564d2533f4cd5c805d017405c017005d017c0674ee53b7720194065019406501940724ee00640191c8059016407201c807201c807201c005972))
(.branch (.leaf 0x1a4070018c063018c063018c063018dc0060017405d017406501953c54f013bd73016005801c407101c53c44f0d3c24f05c407101c407101c407101a006801a006871019006401900640190052014805201499005c017005c017005c017005c01ac06b6b01ac06b01ac06b01ac06b01ac06b0149ac06b01ac06b01ac06b01693bf019406573)
(.leaf 0x4f393cd01080420108042010803a4f310801c0098026009804201080420108042420108042010804200a40290108042010908027009c03f00fc03f00fc03f00fc03f3f013004c013004c01313ca4f1c063018dc004c013006501940650194065015d3c968013c04f013c0684f2006801a006801a1a003300cc033009406801a006801a006868)
(.leaf 0x4801a004802b00f403d00f403d00f4f402b005002d00b402d00c403100c4031314f513d300f53d24f413cf013805801616002b00ac02b00ac03900e403900e40393900e403900e4039008402b00e803a00e8e803d00f403d4f4402b00ac03e00f803e3e00c803200c8032009002400900240090c801b006801c00ac053014c93a014c05353)
(.leaf 0x9802600980260104041010403300cd0404c013004c0130046011804600b402d4c00cc03300f803e00f804401113dc4f6d1003a00e803a00bc02f00bc02f00f003c3c00f003c00f003c00f003d00f403d00f4f403d4f653d800f53d701000404f580314000f403d00f403d00ac02400f403d00f4f403200c802b00ac03d00f403d00f403d3d))
(.branch (.leaf 0x9c027009c027009c02b00ac02b0098ac03d4f9404e01393e44f8c04100d80364e00f403d00f403d00f403d013804e01393804e013804e013803a00e803a00840214e00ac02b00ac02b00ac03200c802c00b0c803a00e803a00cc0334f853e04f753da4c00f803e00f803e00f803300cc03300ccf803300cd3df4f78033012404900f003c4c)
(.leaf 0x4fb93ed4fb13eb01093e94fa00404f9d0c03100c4027009c027009c027009002431006c01c00ac026009c027009c0220088ac02b00ac02b00ac02a00a802a00ac02b2b010c043010c04300f403d4fa802400910c03d00f403d00f403d006c01b006c01b3d010804201080420108042010802b00ad0803e00f803e00f803e00f803e010004040)
(.leaf 0xcc03e013004900e8047011c0520139480404fd40334fd003d00fd3f34fc53f05200f403d00f403d00cc03300cc03300ccf402b00ac02b00ac02b00ac02b00980262b00fc03f00fc03f00fd3f2011804901253003000c004900cc033013004c013004c4c00f003c00f003300cc03e00f804a01292804a012804a00c40310148052014805252)
(.leaf 0x1040410104041010401f005401700710404b012c04a012804a011004401100444b0108048012004800e00384ff003800e144023008c023008c0230144051014405151011c047011c047011c04701240494fe924049012404901240490108042010804249008801d0094028013804e013804e0139393f74fd805d015c0574fbd3e64f893d55d)))
(.branch (.branch (.leaf 0xe802a010c0430104055501804e00f95c055015405501540550154055015d40557015c057015c057015c04d013404d01355c05a016805a016805a00f8057500c0565a015c057015c057015c056015805601595d4014ff40474fed3f900d003200d003a51500004101040414ffc04b4ff804400f52c03500d403500d403500d4041010404141)
(.leaf 0xe803a00e803a012c04b012c04b012d2c047011c047011c03a00e803a00e803a4700f803e00f803e00f8042010803d00f508041010403a00e803a00fc03f00fc03f41013004c0130044011003400c803400a13003400d00490124049011404501140334900d803300e8035502004f501d40450096804c013004c013004c0150051012804a54)
(.leaf 0x505804c01240490124053014c04050554c04801200480120048012004c013004c4c01000400100040010004401100440111100440110044011004400e803a00e802e4400e803a00e803a00e803a00e803a0094e806401900640191411014c053018c0636c014c05301b006c01a805f017c05f017db140f0144049503803a00e803a00e803a51)
(.leaf 0x11c047011c047011c03d0128056015958056015805600f403d00f403d011c03956507141b5049410503403d503140b5029b0041010403a00e803a00e803a00e803a4100f941a00f803e5065418505d414504d5c03300cc03e00f803e00f803e00f803e3e00f803e013004c0130057015c057015d5c03e00f803e00d003e008403a00b80213e))
(.branch (.leaf 0x12404901240450114045011402c00b124041010404100f003c00f003c00ec03b4100ed424508d422508403400c803a00a15003b00ec03b00ec03b00ec054015005454009401e009c02400f803e00f8050014140050014005201480520148052014805252014805201480520120048012002f00bd4804c013004c013004c011c047507d41e56)
(.leaf 0xec03b010c043010c043010d42e011514043010c043010c043011404501140454550b142b50a942700e9426012c04b012d400450114045011404201080440110044450094022009c024010805000dc03700dd4003700dc03700dc03001054290109428490104041010404101040130078017002104048012004801200480124049012404949)
(.leaf 0x114045011404500d002c0114045011514045011405e017805e00b002c00b002c5e00d003400d003400d003200c803200c8d002c00b002c00b002c006c02100d00343450c803e015c047011c047011d43150bd5c01e0088027009003a00e803a00e803a3a00fc03f00fc03f00fc03f00fc04150c1040410104041010404100ec03b00ec03b41)
(.leaf 0x13404d013404d00d003400d003400d13403400d003400d0041010404101040414100d803600d803600d802100c403100c4d803a00e803a00e803a0148052014805252013004c013004c013001b008403400b1300520148052013004c013004c013004c5250e14370114045015405550d943550d17804c013003600d8045011404501140454c))
(.branch (.leaf 0x12804a012804a012c04b012c04b012d2c0420108042010803f00fc04401114454400c803200c803200c802100600190064c80420108042010804200e803a00e803a42510944050f803450f403a50f143b50e96c04d013c04f013c0420109441013c05b5b00b002c00b002c00b004f013c04f013d3c05b50fc04d013404d013404d013404d5b)
(.leaf 0x51380610150054015004b513404501158405f017c05f017c0610184061018406161017805e017805e017802c00b002c00b17944b512544350e543350b542501654205e012804a012804a011c047011c03c51292803e00f803e00f803e00e803a00e803a3e5121447012d44600e803a00e804251114c046014c04f013c04f013c04f012804a53)
(.leaf 0x15c057015c057015c057015d456019998057015c057015c057015c0570160058580160058016003f00fc04d013404d013560057514d44f013c03a0104053014c053620155452013c04f013c04f013c04f514588055015403c00f004f013c04f013c04f55013c04f018406101840610184061514188049012404901240490124049018806262)
(.leaf 0x12c04b012c0410104041010404130052d45d515144c50754094fe00654f2d3c673517004d013404d0134057516145751559803e516d45a516403d00f404901240494900f803e00f803e00f003c00f0042010908042010804200f403100c403100c40314200a402900a402900d003400d003200c8d0057015c053014c053016c057015c0575b))
(.branch (.leaf 0x15405501540550154055013004c01315404d01354655190055015405501540555c013404d013404d017005c017005c017170058016005801600580160058015405558013004c013004c01300420108042010930032010404351854600104047014405151010c043010c04300f403d00f403d00f50c04201080420108042010804200a802942)
(.leaf 0x1400500140050014002000a402900d54005601580560158056015946d01040415600c803200c803200c80410104041010504043010d46b51a5466013404d01314635c0104041010404100f803e00f803e51a92c03e00f803e00f803e012c04b012c04b4b51a1467015c057013404d013403400d15c04b0154055015403c00f0055015405555)
(.leaf 0x1040410104041010403f51d805751d55c0520148052014805200f803e00f803e52015c057015c057015c057015d47401555c057015c057015c0570154055015405557519003f51c94710148052014805201496003f00fc03f00fc0520148052014805252014805201480520148052014803900e548052014805201480520140050014005052)
(.leaf 0x16c05b016c05b016c05551f805501556c0550154055015405500a402900a40295501040410104041010402000a403500990405a016947b51e80590169479010c04366016805a016805a016805a0168066019998063018c063018c0590164059016405963016805a016805a0168043010c043010d6801c007002600c947751cd470014146f58)))
(.branch (.branch (.leaf 0x164059016404b012c041010403200c964050014005001400505215484013d4835b014005001400500140050016c05b016d6c03f00fc0580160432013c04f013c04f58010804201080420108027009c027009d0802a00a802a00a802a016c05b016c05b5b010804201080420108058016005801616147f0154042010804f010547d016805a5b)
(.leaf 0xf003c00f003c00f003c011404501151400f007800f00840460118046011804646011804601180460118046013404d01353548b522148051f147851b946c518945f6652294890104c8f00e4048012004801213804e013804e013804e013804e01140454e0114045011404500dc03700dc03700dd1405901654875218042010948201094815b)
(.leaf 0xdc04b012c04b012c04b012c03200c92c03a00e803a00e803a0104041010404141014c053014c04b5250041010404201094c043010c043010c03200c803200c8032430109492524148f523948d0160058016160048524403d00f403d00f403d00f403d56015805600f403d0090024009002400915802c00b002400900550154055015405555)
(.leaf 0xcc03300cc03300cc033010c049010d2402f00bc02f00bc02f00bc02f00c0032320048012005949c0048025526c027009cac01c007001c007002b00ac02b00480122b007c01f007c01f007c027009c027009c9c03600d802c00b002c000c008000c01236013004c013004c01300415261495524d6004c0130050525c03700f5496010404150))
(.branch (.leaf 0x5298018529400f00694a4528d4a200a0a001600580160058016008002800a0028280054015006801a0004001000400100046801a006801a006801a008801f00600182200600180060018006001a005001d00447401100440110044011008c025007000c2500cc03301314a0007d49d526803300cd3149f011cc4600d002f527802f006801a49)
(.leaf 0x1800a0048012004801d007c01d00747d4ad52b14a100d404400ec03b00d40354c007002b007001e00cc03300cc03300cccc01c009803200d403400c94ab52a94a73a006c02100d003400b0027009c027009cd001952a54a800b8021008402100840213a006801a006801a009400c008401200309403200c803200c803a008402100c40313a)
(.leaf 0x980260090024009003300cc03300cccc03300cd4b552cd4b252c54b052bc01f3800cc033006801a0060018006002052d0cc016005801600580160048012004801216006801a006801a0048012004c013004c6800d000c003002801a006801a006801a1a007c01f00e003800e002e00b802b00ace003400d0034006c01b0058016004c01334)
(.leaf 0x800200080020008002f00bc02b00acbc02000800160058016005801600600182000694bc00914bb00c003652e94b952e12001a006801a006800b002c016004c0131a009002400900240058016009002400909001600580240090024009c027009c0272700bc02f00bc02f00bc021008403a00e8e802f00bc04801200480014007000c00448))
(.branch (.leaf 0x840210084021008402400b802e00b8b8014005002d00b402d00a802a00a802a2d00914c4530802000c803200c801c0070c801e007801e00780190064026007d4c329007401d007401d0074021008402900a4a402b00ac02b00ac021008402100600182b00894c0009402000d94bf52f801d0074d801a006801a006801a006801a00480121a)
(.leaf 0xcc033006801a006802c00b00125338cc012004801200480120048012007801e1e007801e007801853314cb00694ca0054a002800a002800a001d0074027009c02728008402100840210084013006801a006884012004801200480120054015005401515007c01f532000c00314c700d94c600a8d801a0068025009400a002800a002800a25)
(.leaf 0xb003200b002c001000100200030068c802000a4029535402400a801f00640223400a002800d0031009c02800a00110044d002500954d300ac02b001c00300100162b0080020008002000ac02b00ac02b00acac02e00b802e00b802e00dc03700dc02b3700b54d000d0034008c01e533d4cd5324d802d00b403000c003400d003400d003434)
(.leaf 0x8d4de53754dc008c027009c027009ce002800a002800a002900a802f00bc0162f00c003000e002c00b402d00b402d00b4e00010004001001d4db00b402e00b402d3100c403100c403100c402e00b802d00a4c4020008c02d00cc039006801a006801a3953614d153154c152f403352dc03c52d92001c00994d753594d4007801e00794d237))
(.branch (.leaf 0xc003000c04de53994e5009002e00c12402e00c002b00fc02300d403100a00283f0094025009002e00b802200840210084b803300f14e3538803300cd4e0537d4da4000d003400d0034009c02c00c003201010001e00dd4e100dc027009c027009c0273700ad1e200bc02600b402d00b402d00b4c001a006801a006801a008802400a002929)
(.leaf 0x5c01b006c01b006c02553b94ed0098d00250094021008402100a4025009402529009402500940250094025009402600d0d002500c14eb0074008003c02100840213000bc02f0088022008801900b0013004cbc01a006801a006801a00d803e00c40313e527c04700f003400f00040004008000d2402b311004300d803d00f403d00f403d43)
(.leaf 0xd803300a00330068011002c00a0014d8026006801b00a40200090020007401a2953d14f339e0024006801a00ac01a0078e801f007c01f0080014008402d00980272d53c8027009c027008402653c4024008ce80260098026009802600c003000cc01a3300ac02b0090024009002f00e8027009ce94ef53b003400e803300cd4ea39c94e949)
(.leaf 0x7401d007401d007401d009400c00309402e0088022008c025009402500940252e00880220088022008802c00b002c00b0b0025007801e007800c006401900640192500a0027008802d31354fa53e40250090cc01a006801b006c03300b4021006801a33008002400bc02a008002500940250094bd4f753d94f553c14e8539c03300cc03349))))
(.branch (.branch (.branch (.leaf 0x9c027009c01e007801e007801e00789c018006001800600070031505003c007200040010002c011005c02000800200080800220088021008401f007c01f007c01f220060009002c001008401d007c01f5408b401f007c02c00b401b00b402d00b402d2d006d50053fd4fe009801500540150088b801b006c01b006c01b006c01b006c01f1f)
(.leaf 0xa40290094024006001c00bc01900a0bc018002c008000402800a001800880292900c402400ec022008802f00bc02f00bcec02400c4024542d50a006801a006801a3d00900240090024009003b00f403b00bcf402f009002400c003400c402f006c01b3454215065411503315150153f54fc314ce80190064019006400e003801c007150727)
(.leaf 0xc401854584e3010d51300bd51254451401800600180060038545551400a802a43007c01f00b802e00b802a010c04301090c0420100043010c03f000400100600114301000400100040010003d0100027009d0003600d803600d803600d803600f80323e00d002f00bc02800a002800a002800a0d150f543801e007001a008802200c950d3b)
(.leaf 0xa002800a002800a003b00ec03b00ecec03c00f003c00f003c010404100ec03b41011c047010551c545d510543150953ed1d51b00d151a00e0040546551800a802a4300b803600d803600e403900e403900e4e402e00b802e00b803800e003800e003838010004001000400100032010c043010d0c025009403e00f803e006801a006801a3e))
(.branch (.leaf 0xd403500d403500d401a006801a0068d402b00ac02b009c026009802654955243f00980260098026009803c00f003e00f8f952300bd52200f003c004801000080193f00bc03f00fc03f00f403d00f403d00f4fc02f00bc02f00bc03c00f003c00f003c3c00f803e00f9520012951f54780453bd12803100c403100c401c007003100c403131)
(.leaf 0xd003400d003400d152e54b552c54a91002b00d520300a002800a002800a00283500880220088022008803600d803600d8d8043010d52b00a802a011004401100444400dc03700a802a004401100440110044dc03300cc03300cc03300ac02b00d40353501000400101528012c041549c03200c92c03400d003400d003c00f003c00c40313c)
(.leaf 0xd403500cc03300cc041013153654d13004900f553500c003000d003400d00284900f803e00f803e006801a006801a0068f803000c153300ad53100c403100c40313800c003000c00300080020008002a54c8e003800e003800e0038007c01f007c01f38000400f006801700d003400d003400d0d152f00d1529549952100d004701000404b)
(.leaf 0xc803200c953e00c803200c802900a4c803200c803200c802900a40290040010320008006006c00700d003400d003400d0d0043010c02a00a802a009c027009c02743009c027009d53a54e403200c803200b0e4027009c027009c020008003900e4039390008006006c01100c803200d403500d4d553754c151d53e14e453654ae526548c66))
(.branch (.leaf 0xcc03300cc03300cc03300cc02800a0cc03200c803500d403500bc02f00c80323500cc03300cc03300cc03700dc03700bcdc026009801f007c021008402100840212600d403500d403500ac02b00ac01d0074d403300cc03300cc03300d0038550553b43006d54054fd53d00bc02f010d53c00a90c02800a002800a0023008c03200c803232)
(.leaf 0xe003800e003800e003800e003855390003600d80400100040001401b00640194000cc03300d803600d8014006c0130030d802f00bc047011c0470104043010c04347552802f551002d550c03300cc03300cd0403800e00355524034552154655140284100bc02f00bc02f00ac02b00ac02b00acbc03400d003400d0034551c04100c403141)
(.leaf 0xc803200c803200c802f00dc03700dcdc02a00a8043010c043555555401100445001140450114045011404d013403700dd34050014005001400500140050012804a5000dd552554004b553c040010004001013403700dc03700dd5510134047011c0474d00d803600d803600d8036011c047011d1c047011c04b012c04b012c04b012c04b4b)
(.leaf 0xa402900a402900b402d00e003800e0e0025009403500d4038557555c00c00303800e003800e001f007c01f007c01f007ce00080018012004801200c003000c00303000940250094025009401e007801e0078940260098026009802600b002c00b00282c006801a00ac01a55615575559553553540042010804200d403500d403500d403542))
(.branch (.leaf 0xa002800a00285598014006c00c0078a0023008c023008c01e007801e00140052300b002c00b402d00b402c559156200b0e402c00b002c00b002c558c03900d402b3900b002c00b002c00b003800e003800e0e002c00b002c00b002c00a802a00a802a2c00b802e00b802e00b8023008c0260098b8021557c03a557803200f955b00b155a3e)
(.leaf 0xdc03700dc03700ac02b00ac0220088dc03600d803300cc03300cc03300cc0333601080420108042010803b00ec03d00f50804655ad5695581559553154b550804950011d56a00ac02b008801e007801e007920048012003400d002b00ac02b00ac02b48007801e007801e00b5568559d5655584e403000c003600d803600c003000c003036)
(.leaf 0xf003c00f003c00c403100c402255d8f00220088022005c0170004001001800122006c01b006c01b006c02a00a803500d4d403500d403500c0030009802600980263500ac02b009802600e403900ec03b00ecec03700dc03000c003400d003455c55704100a40290104041010403e00f803e00f90403200c803200c803200a002800a002832)
(.leaf 0x3c028009402000f803e00f803e00f8f8056014803e00f957d012557c00e803a5600f803e00f803e00f803e00f803a00e8f803300c804b012c04b00d803600d80364b55e957355c803855bc03b00e556e55b50803355e403255dc022007957500cd5743c009557800e003800c803200c803200c8e002500940250094025009403300cc03333)))
(.branch (.branch (.leaf 0x15c057561803e00f8042010804200f95c057015c057015c0250094025009402557015c057014d58400f8052014805201495c04401100560158056015805600f403d5601480520148052014802d00e80240091495815600057015d57f014c053014c05357013004c0114045015805601580560159580560158056015803d00f4056015805656)
(.leaf 0x118046016c05b017c05f017c05f56397c05f017c05f017c05f005001400500145f01580560158056014c053014c053014d5805f0180060562c0500140050016c05b6000f403d00f403d00dc0370140050014140041010405a016805a016958956215875a016805a0104041010403e00f803e00f968056015805601580560158042011404556)
(.leaf 0x1b006c01b006c01b006c01b006c014db005601580560149595014c053014c03e560148052014805200e803a00e803a00e948055015405500f003c013005501540555500d803300d404c01480565648053012558040010004b012c03d00b403a00cc0244b0131590563558c010558a56155835609800460118046563c05f016405701500465f)
(.leaf 0x13004c013004c010159e016005901656403f00fc0580160058016005800fc03f5801640590164059016405901640595671640500140056015805600cc01a009c02756011004401100440110049012404901252405d01740560158056566559801640596c0120048018406101840610184061018584053014c06401900640190066565c0536c))
(.branch (.leaf 0xfc03f00fc03f0160058016005801616005801600585694026009803f00fc03f580160058016005800fc03f00fc03f00fd60014008402d009804901240490124049490124049014c053014c053014c053014d4c027009c03300cc033013c04f013c04f4f013c04f013c04f013c04e013804e01393c065567c059567559b016159a56595946c)
(.leaf 0x1040410104041010403a0090033009104053014c053012c04b012c04b011804653017c05f56b005256ac040010004001017c0140084026009c0520148052014805252014805201495aa00e403900e402d00b54802000800200080020008003900e40393901000400100040010003f00fc0580161615a7569805501555a4568c04956895a158)
(.leaf 0x1100440110044013004c013004c01313003300cc03300cc01a006801a006801a3301040410104041010403400e004a0129295b35681593564557e013004c55ed56c6c014405156c95b156bd5ae56b55a956a17c051014405101440510144051010c04351014005001495b001400500140050014148047011c047011c047011c050014005050)
(.leaf 0xf803a56f95bc56ed5b901055b500f53c03e56f403900e403d00f403d00f445b4500fc03f00fc03f011404501140450115140200090020006803900e403900d80363900e403900e55ba013c04f013c04901253c043010c043010c02a00a8043010c0434301115b800d803600d803600ec03b00ed3004456dc04556d804000d003400d00344c))
(.branch (.leaf 0xe003800e0038008802200880220088e00400100040571403d00f403d009002443010c043010c04300dc03700f403d00f50c027009c0400100040010004000e00384000b802e00d95c200a8042010802a00a90c043010c043010c043010c04300a802a43013004c013004c013004c01300520149480520148052014805200e803a00e803a52)
(.leaf 0xf8038573803800f403d010404c0131300120048017005c03800e003800e00383857315cb00f55c957195c4570d5c157014803700dc03700dc03c00f0047011c04747013004c013004c013004c013004c57293003a00e803a00e803a008402100840213a57215c700ac02b00ac02b010004001011003b00ec03b00ec02b00ac044011003844)
(.leaf 0x10804201080420108042010803c011d1d5d5574404757415cf00f803e00f803e510090020007401a5750050574d5d200f54404a012804a012804a0070015007c01a4a00dc03700dc03700dc051014405101454403d00f403d00f403d00f403d00f40343d00f404e013804e013804e013804e01393803e00f803e00f803900e4051014405151)
(.leaf 0x8802200880220088028009801d0068a001a006802f0074028009801b00680292f00900240090024009002d00e803500cce95db5764042575c04b012c04b012c04b5b016005801355da0108041011404f01696c05b016c05b016c04d013404d01080425b015d5d8015c057012c04b012c04b012d5c05001400500140057015c057015c05757))
(.branch (.leaf 0xbc02f00bd5e6579404257915e357892003a00e803e00f803e00f803e00940253e011c047011c0470120048012004801212002900a402900a4029008802200880222900cc03300cc03300cc03300cc03300b0cc02f00bc02f00bc02f00cc03300cc0333300d003400d0035578003000d95df00ccd801c007001c007001e007801e00580101e)
(.leaf 0xdc03700dc03700dc03700dc0260098dc03300cc033009c01f008802200880223300d001f57b001b006c01e007801e0078d001f007c01f007c017005c017005c0171f007801b0088022008803400d003400d0d002f00bc03000c0030005c015005001b3057a003a00ec03b00ec03b00ec03b011d1c0160010001002003300cc03300cc03333)
(.leaf 0xdc03700dc03700dc03d00f403d00f4f403d00f403d57d403d00fc03f00fc0263f003c00a002c00100f403d00f403d00f4f402600980260098026007801e00880222600a402900a402957c803857c404601191801f007c03800e003800e003800e00383800e003800e003800e0017005401b002ce003700dc03757bd5ee57b55eb00d15ea37)
(.leaf 0x30017000401a00c403100c403100c4c55fd57e95f357c15e9579d5e157795dd4957f15fb00e803000c003000c003000c124049012403f00fc03f00fc03f00fc03f4900fc03f00fc03f00b002c00b002c00b0fc02e57e4042010804100f15f857d95f44200b802e00b802e0108042010804201090803c00f003c00f003c00dc03700dd5f73d)))
(.branch (.branch (.leaf 0xb002c00cc03300a802a00a802a00a8cc00f003c02800a0028009402500940252800c003000c003000c002500f803e00f8f803000c003000c0030009801b006c029305808036580003157fc02b00ac02b00ad10038580403c00f003500d403500d40353d00f403d00ac02b00f003c00f003c00f0f401e0078022008803400d0034011004444)
(.leaf 0x10002006c01800c403100c403700dcdc03700dc03700dc01e007803400d00343700d003400d003400f803e00f80250094f8047011c047011c047011c047013404d4d0128043010c03100c403e00f803e00d128044582403e5821605012560401316034c00f403d00f403d00f003c00f003c00f0f402c00a560700a8035007560600bc01c35)
(.leaf 0xd4036585961500cd614584c02f00bcd803600d803600d802f00bc02f00bc02f36006c01b006c01b006801a00cc03300cccc02f00bc02f00bc02f009c027009c0272f00a40290098026009802f00bc02f00bcbc02f00b161100c8032009801a006c0293200b002c00b002c00c803200c803200c8c803200c960f583960d00d403500c80323e)
(.leaf 0x4c02600b002c00b003500d403500d4d403500d403500d403500c803200c80323500d961c586d61a585d612584160c582d3402d39e8033009001a006802b006801e3a006801a006801a007001c009803200d4d403400c961900e803300cd4ea39c961849006c02100d002c009401e00880270090d149f011cc4600d003c0010001002000349))
(.branch (.leaf 0xac02b00ac02b00ac026009802c00b0b003600d803500d403500c803258956234200fc03f00fc03f00fc03f00fd62401090803f00fc03f00fc03f010804201080424200cc03300f403d00f403d00f403d00a4f4040016004b00fd62100fd620587d61e58003400d004001100fc03f00fc03f00fcfc03f00fc03f009802600ac02b00ac02b3f)
(.leaf 0xbc02f00bc02f00bc02f00bc02c00b4bc042010804200e0038008002000940234200e003800e003800e001b006801b00a4e003558ad62900c802658a003600b1627360034010004402658a803500d403500d4d403100c403100c403100d403500d40353500ac02b008c02300c803200c803200c8c80260098026009802600c003000c003030)
(.leaf 0x17805e01896360194065019406501959405801600580160058016005e017805e5e58d161d58295fe57715d657355bf01316c05258cc05558c962d58b1626010d6225801480520148052015c057015c03e00f95c03c58c563058bc03c00f003c010962e4200a002800a0028009402500940250094a0026009802c00b002f00bc02f00bc02f2f)
(.leaf 0x1b006c01b006c0190064019004b012db0065019406501940640190064014c0536500c002c0094029018c06358f006201298c046011805f017c05f017c05f017c05f5f58e8059015163958e0061015c05001419405601580560158056015805a01680535a011c047013c04f01700550118053017d7c04c013004d0135637017c053013004c65))
(.branch (.leaf 0x17005c017005c01700640190062018991645590c0560158067590964101880626c01880620188062018806259100610185880620188061018406101200480120048620184065019406501940650194065019594067018406101840610184061017805e67017805e017964058fc02500c803300c5b005e017805e017805e017806c01b006c6c)
(.leaf 0x12804a012804a00e403e014804100e5480570140050014003e014c053014c0535701540550154049593004000ec03d00cd6c05001400500140050592d64a016c05b5b0160058012803f00fc03f00fc03f00fd6002900a403000c0030016c05b016c05b5b015d648591963e58f406001800600159b005a016805a016804b012c05a017164764)
(.leaf 0x595965559500600180060018005a016998053014c053014c053014c06101840616100bc038007c01f01980660198060018198060018004d594c060018006001800606000d003400d003400bc02f00bc03400d0d006a594405f017cce8010003b00e80336a01a806a01a806a01a406901a40690161a8059593c05401a4062017964e59356496c)
(.leaf 0x16c05b016c05b0144051014405401516c02400ec03d00bc06a01a806d01b406d6d59700560158062018c063596c04d01358c06101840610184061018406101400506101200480184061018404a012804a012984047011c0600181659018406101840616101800600181658017405d017405d01758004101040410104041010405a016805a5a))
(.branch (.leaf 0xb402d00b402d00b404001000400101016655990056015005601b566359800616f013004c013004c00cc03d013004c01313005001400500140052014805201480525201b406d01b406d01b40565989661015dbc06d01b406d01b406d01b406f01bc06f6f01bc06f01bc0560158057015c057015dbc057016d65f5978066009003100900346d)
(.leaf 0xf803e00f803e012804a012804a59b93804a012804a012804a013804e013804e4e59b005901640590164059016404001018c0560158056015804a0128063018c0636301500540150054012804a012804a01295003d00f403d00f403d009002400f40343d010804201080420108047011c04700f51c03d00f403d00f403d00f403d599c04747)
(.leaf 0xec03b00ec03b0150054015005401515006201880620148052014805200ec03b62015967401800600180061018405a01758404c0130047011c047011c060018006060011c04701800600180060018006001818167159c1666597565a595d65201440516f015004e01400500124050014003d00f55004a59bd66d59ac04b59a804759a566863)
(.leaf 0x12804a012804a012804a018c063018d8c063018c0630148059016405901640596301640590184061018402400ec0220089840560158056015803b00ec054015005456015005459e9676012804a012804a01299167959e16770150054015006201880626401900640190064012c04b0190064019190064019004b012c04b012c04b012c04b64)))
(.branch (.branch (.leaf 0x5a18061377d6855a100560159683014984060511c04b012c04801840610184061610100040010004001000400164059016564019006401900c8059016405901580565900f403d01580560158052014805201495968159f167b015005459d406059cc06064016168059fd67e59f4056015805601598c04a012805e33a004a012804a012804a5e)
(.leaf 0xc803200c803200c402400ec0220088ec03000c003000c003000c803200c80323200ec03b00ec03b00ec024009002900a4ec03b00ec03b00ec03b00bc02f00d00343b00ec03d5a2968900ec04b012d6885a1d8402e00b8040010003b00ec03b00ec03b400088022008803b00dc03700dc03100c4ec03d00f403d00f403d012c04b012c04b4b)
(.leaf 0x2400b00380090064019006403200bcc8031009003b008802f00b802e00b802e3b010c043011c04701240490124049012524045011404201096935a400445a3568c4500d003400d003400ad6925a440220088d802b00ac02b00ac02b00d803600bc02f36007001c00d403500d401800600180060d40225a3c03300cc03300c168e00c80323b)
(.leaf 0x8c023008c023008c02700b402f4a74f003100c403100c403100d403b5a7403c43010c04300dc03700dc03c00f003c00f10d69b5a616950124049010003d00e80334900bc03200a402900a969a5a6403600b50c02a00a802a00a802a00d803600bc02f3600c0030010c043010c02d00b402d00b50c02200896975a5802f00bc03d00f403d3d))
(.branch (.leaf 0xcc03300cc03300fc03f012404c5a993003300cc03300cc033009c027009c027330124049012403c00cc03300cc01a00692402b00ac02b00ac02b00f0043010c0434300f403d00f402a00a802a00a96a200fcfc02a00a802a00a802a00c003000c00303000f403d011404501156a04b1969e00f11c027009c03000c00305a7d2c7011c04747)
(.leaf 0x100040013804e0100040010004001013803f010002f00f803400c4029007801a405ab16aa00f803e00cc0415aa56a300e93003a5aac03100c403700dc03700dc0373a00e003800b402d00c403100c403100c4e003a00e803a00e801b007003400d00343a00cc0335aa16a75a9402b5a9003d00f530001003c00d002003e00f803e00c40313e)
(.leaf 0xbc02f0120048012003100a401c0069200440110044011004400e403900e56b54400d803600d803600d803600d803f00fcfc0405acc047011d6b1011d6b05ab803d4e010004000e56b20100040010004001010c03700dc03700dc043010c04300f803e4300d403500d403500d402900cc03300ccd404b012c03b5abd1c500c403101280434e)
(.leaf 0x12804a00d003400dc037012804a01292804a012804a5af403400d003400d16bc4d012804a013004c013004c013004c01313003800e003800e00380108042013404d4d5ae80435ae004700f803e00f803e00f928047011c047011c045011404501296b94a00e003800e003800e003100c403100c4e0042010803100c4047011c047011c04747))
(.branch (.leaf 0x198061018405a016805a016805a0169996c55b116b45ab56a15a716945a2d68264018c063018c063012804e018404b01698d6c35afd6be5aec03b00f96b701296b650012804a012804a5b080505b0004a012940049012404901256c10060018006c0184d013404d013404d013404d013403f00fd3404201080420108042012804a012804a4a)
(.leaf 0xec0335b3802f00a003f00fc03f00fd04041010404101040250094025009402541012804a012804a012804a0128050014140053014c05601596cb0158056015803e56009c02f00a001e0158056015805601595806801a006801a006801a00685b240647001a006801a006801a00575b20063015dc007001c007001c007001c0070018c06370)
(.leaf 0xf403d0100027009c012004800f003d016d55b50057015c057014c053014d6d35900bc028007802400d803600d803600d8d803e00f803e00f803400d003400d00343e014c053014c053014c0480120059016564ceb01556d1012804a01040415b416cf6101440510144051012804a012804a01294403100c403100c403100c4031012804a4a)
(.leaf 0x480120048012004802800a002800a0a003e00f803e00f803e00dc03700dc0373e00b00335b716db00d40355b696d85b5d0003300cc03300cc02800a002800a00283300a002800a002800a002800a802a00a8a802800a002800a0028007001e00996d930009802600980260098026009802900c0c0022008803b00c40310100040010004040))
(.branch (.leaf 0x104041012804a012804d013404d01353404a01296e50100040010004001000404a012804a012804a009c027009c02700fd280445b8d6e25b856dd5b596d25b356cc610110044010404101040410104041010510033010003e00d00410104041010404141010404101040415b8003e5b7803700d904041010404100f403e009d6df00a002841)
(.leaf 0x15c06d01b406d01b407001c007001c1c006d01b406d01b406d01b406e01b806e6e01b806e01b806e01b806e01b80550155b807201c807201c807201c807201c80597201040515ba96e95b456e801016e70135600580160051110c051014405101440515800f403d01000270144051014404a01294404a012804a012804a012804a01000404a)
(.leaf 0x16c05b016c05b016c03f00fc03f00fd6d6f55bd16f35bc807001c007001c007072016805a016805a01c807201c807201c9c807201c807201c8059016407201c80727201c80720164059016805a016805a0169c805a016805a016805a016806e01b806e6e01a806a01a806a01a806f01bc06f01bdbd6ef01c006d01b406d5bb96ed5bb006a72)
(.leaf 0xc403101000400100040010004101050403300bc03e00d16fd5bf16fb011c0384c011c047011c047011c04c013004c01313004c013004c011804600b402700a40404c011c047011c047011c04a012804a0129280500140047011c04201080420108042500104041016805a5be005b5bdc04201096c057015c057015c057015c057010805b5b))))
(.branch (.branch (.branch (.leaf 0x10c043010c03100c403100c403100c50d7055c100475c0d702010404101040414a00fc03f00fc03f01240490124049012524047012804a012804a012804a012804a4a011c047011c047011c047012804a01292803a00c403100c403100c403100600183a010404a5c0003100c403800e003800e12804a012804a012802d00b402d00b402d4a)
(.leaf 0x9802600a40300194065019404c01319570d5bf96fa5be56f65bc56f05bad6e6720150d025c3170901257075c197015bfd5003800e003800e003a012570b011d70a4a010804200c003000c0047011c047011d1c03d00f403d00f403d012804a01280314a014005001400500140050014004a5c214004a012804a012804a00b402200500184a)
(.leaf 0x10002f00f8034013804e013804a01293804a013004c01300500140050014005050012804a015804c0148052014804a0129580580160058016005801617135c4971165016005801600580160058016005b016d6c05b016c05b0108042012804a01880626201880625c400585c3c01c007801a0091940620188062018803f00fc03f00fc03f62)
(.leaf 0x7c01f00c002200d003500d971e00d50c043010c03700a802a010003e00f802b43008802200ec03a00ec03100d803b0088ec02b0094026009c0220098026009971b3e00980260098026009802500f003e00c4f97195b19672594163b58d55b454e145e73010c03d00f00375c6170e5b916ca5b1dc97175c596e85c5571400ec03d00e803365))
(.branch (.leaf 0x7001e004800b00d00385c9972400e52804001000405c94034005400f00300024a010c043012803400d003400d003400d12803200c803200d002f00bc043010c02a43009c0355c8803400e171f5c7402b5c710c03900d003400d003400d003400e97214000ec03b00e802e010172000ec027009d00027009c027010004000f403d00f403d40)
(.leaf 0xbc02f00a801e007804200dd72e5cb54002a00a8043010c03d013405000dc0375000dc04d012c04b5cb002700e003801013403600d803600e003800e003800e0040405ca80415c9c03e00d002e00d402e00b12802f00bd729011c04100e403a01057284700bc02f00c403900dc037011002f00e91003e00f803401040280088024004c01141)
(.leaf 0xa402500a0025009400f00380180060a4023008c01e00a002e00c4026009802631009802600d402e00b802e00b802e00b8d403700c403300a402900800280088022375cc973000cc02800f8037011403e5cbd4003000cc03a00dc030009802c00b57313a00c003000b8021008403700c003000b8dc01c006c012002c03300e4021008402c39)
(.leaf 0x7402b0070024009802300c573e0088ec023008c02d009802600cc03b00880223b00d0032009803000a402500b573c00c8f802900a402c00d803700f803700d80353e00a002c00ac0130078026008573a5cd4d402e00a40275ce401500617385cdd73631008801f008c0230004019005400200088c023008c023008c0230094018007801e25))
(.branch (.leaf 0x780290068027013c04f013c0475d193c04c013004c013004c0060018006402e4c006402700bc02a5d1003500b002700b4d403000c003000c003000c802900a4029325d0974000d403f010573f5cf573b5cd13801e006c012002d7413ae4044011c0464e00ec03c00c8047012c012000c00d003d2c043011004400ac03300e804200e002c44)
(.leaf 0x13574e00f803e5d3403800e003800e13404d013404d013403e00f803e00f803e4d00940250094025009c027009c027009c9c04a5d2d74a5d2574700c8034009d74560012804a012804a00b802e00fc03800e12804b012c04b012c047011c047011c0474b0180060018006001800600181748013d8004f013c04f013c04f0060018006401d4f)
(.leaf 0x13804e013804e01380400101756016564040010004001000400164059016405959016405901640590164053014c053014d6401e00a401a00b8049012404901240494901440510144051014405101440495d494404a012804a012804a0038019009c0174a00c4031012804a0129750012804d01353403f00fc03f00fc03f012804a012804a4a)
(.leaf 0x12c04b012c04b012c04b012d75e01353404b012c04b012c04b013404d013404d4d0134042012804a5d7005b016d75b01096c04a012804a012805b016c05b016c05b5b011c047011c047011c042010804201091c043010c043010c043013004c013004c4c010004b5d617545d4c0385d4574f011d640400100040010004001000405d5d75559))
(.branch (.leaf 0x5d997655d917635d887935d8004b5d7d40029006802700b803400d003400d00343400c403100c403100e003800e003800e0e003400d003400d003800e003800e00383800e003800e0038014005001400500141400500140050014004a012803700dd7615000dc03700dc03700dc00500180060078dc04f013c04f013c04f00e003800e00384f)
(.leaf 0x9c02c00e976e5db403a00d4027009cf003300d003400d003300f003400c00303c00880220088022008802d00c40310098c4017006c0235dac027009002200800242b0048013006576a004800f007800a0024ac012007401200ac028004400f003c00f2b006c0230091768009003600dc03600f4f4027009c027009c02b007002e00c403031)
(.leaf 0x100040010004000e003800e003800e10003800e003800e004a012804a012804a4a00d402c009c024012804a012804a01292804c013004c013004c013004c0131773590158056010003d5dc8059016405901656401a006801a0068024009002400900242401580560158056015804901240490125580365dbd76c5da57675d7575a5d6574c60)
(.leaf 0x1540550154055011405e5df80455df57805e017805e017805e011404501140455e011404501140450114013004c01c0099140560158056015977b010804201080425601580560158056013c04f013c04f013d5804e013804e013804e016405901640595901580560158054015003200d002700b95804a01017775dd977501317745dc405759)))
(.branch (.branch (.leaf 0x19c067019c067019c067019c0645e199c06401900640190064018c063018c0636458457845e0d7815dfc0545df005b010978035009c02400b403800e003800e00383800cc03300cc03300d40425e0804e01393804e013804e013804e004c013009802c4e013804e016178001440510144051014560057015c057015c0510144051014405157)
(.leaf 0x15005401500540150047011c047011d5004b012c04b012c04b013c04f013c04f4f012978c5e2d78a0144051014405101455804e013804e013804c013004c013004c4e01440510144051011c047011c047011d44056015805601580520148052014805256012c05901857885e1d7855de97795de19c06201880620188062019005b016c05b64)
(.leaf 0x12c04b012c04b5e597955e517935e498004b012c04b012c04b012c047011c0474b010004001540590164060018006001818003800e004d01340510144051014405151014405101440510144047011c047011d44047011c047011c04700d002700c401b47010c043010c043010d79001780565e3d78047011c047011c0470160058016005858)
(.leaf 0x5e7979d017c0555e70048012004801217c0460118046011804b012c04b012c04b4b017405d017405d017c05f017c05f017d7c02000c802b00bc0460118046011804646019979a012d79701140455e4404b5e39980545e65798012804e013804e013804e54015005401500540150054015005401295005401500540150031011804600c403154))
(.branch (.leaf 0x11004401397a6013804f0158056015958020007c02b009004e013804e013804e4e01580565e900525e8c052014805201495803d00f403d00f40520148052014805252008001f00ac0240148052014805201494804701380495e8403501600585e8006161008003200ac02d00d003400d003400d0d0058016005801600580120048012004858)
(.leaf 0x8002b00bc02d00e403900e403900e4e40410104041010403900e403900e40394101500545eb17ab5ea80525ea17a75e955802000c802f00b404c013004c013004c4c013804e013804e00d404e012004801213805001400500140050014805200e57a95200c803200c803200c8022008801a0070c8051014405101440510110044013c04f51)
(.leaf 0x1040410104041010c043010c043010d0c047011c047011c047017c05f017c05f5f017c05f017c05f017c059016405901657c05901640590164059017c05f017c05f5f017c05f017c05f017c02500b801d00a97d7b10148052014805200d002700d402e5200c802b00bc02d014805201480520149480415ebd7ae011c04b0190064015003b64)
(.leaf 0x13c04f013c04f011c047011c047011d3c04101040410104041009402e00a802d41013c04f013c04f013804e5ef17bb01697004e013804e013804e016805a017005c5c017005c01717ba017002500b801d00b57001c007002a00a004f013c04f013c04f4f013804e5ee17b7011d7b65ed57b45ecd7c03600d803600d80410104041010404141))
(.branch (.leaf 0x5f1979b5e357895dc17435ccd72b5c8d9d7c55f017bd5ee57b25ec17ad5e8979f6401257c45f08047016005801617c1011d80047011c047011c053014d7c3018005c60014c053014c053014c017006402a00554c05c017005c0170057015c057015c0575c01440510144051014405100fc047011d44047011c04f5efc04101057be00e402e4f)
(.leaf 0x1180460118046011804e013804e01393803e00f803e00f803e00d803600d80363e5f317cb5f2405c5f2006001800600181bc062017005c017005c017005c017005c6201717ca01b806e018406101840610185bc06e01b806f015806c01b006c01b006c6f016006b0154055017005c017005c0171ac02400d803700d8047011c047011c04747)
(.leaf 0x1a406901a406901a4027009801e0079a40595f5404e013805001417d4568404e59013c04f013c04f013804e013804e01393c04a012804a012804a013c04f013c04f4f009003600d803d0160058016005801616004e013804e0138041012804600dc0284e5f40035012c04b012c04b5f3804a01293803b00ec03b00ec040010004c01317cf4e)
(.leaf 0x11004401100440110063018c063018d8c063018c06301297dd018c063013804e6300d803500d403300dc03700dc03700dcdd7db5f597d35f4803f012d7d1016805a6901400505f6861c5f5c062016805a0169a404e013804e013804b01617d95f6006262016005801600580160062018806201898806201880620188062007801e007803262))
(.branch (.leaf 0x13804e013804e01380420108042010938067019c05a016805a013004c013004c67013004e5f917e0017c05d01757df018d9404c017c0645f8c06501897e1017c05f65019006401900640190064018804b5f899003200c803200c8032006802d00c803232013004c013004c013001a007002d00b53003600d403500c405f017c05f017c05f5f)
(.leaf 0x13804e013804e017405d017405d01757405d017405d5fb405c013c04f013c04f650194065019405c017005c017005c01719404f013c04f013c04f01a006801a00686801a006801a006801a004f013c04f013da006501940650194065007401d00a4023655fa0062018804f013c05c017004e5f9da003500d403300c406801a0068018935d68)
(.leaf 0x13c04f5fd97f35fc57e95f997e55f79a0043010c043010c042016d7f55fd004e5b016c05b016c05b016c01d007402300d96c05201480520148052013804e013804e5201380465fc80550154055015405501555404601180460118055015405501540555501997f05fbd7ee013d7ec5fac04f5fa9a00660198066019803f00fc058016005866)
(.leaf 0x5ff804e013c04f013c04f013c04f5ff58c0500140050014003f00fc03f00fc03f50018c04a012804a5ff004a012804a01298c01d007401d007404a012804a012804a4a01880625fe80535fe401b008c024009d8805201480520148041010404101040415200ac01c00b8031016805a016805a01696804d013404d012804a0100047011c0474d)))
(.branch (.branch (.leaf 0x1580546018041009802600f003f00f15804901240490124041010404101040414900f403d00f403d00b002c00b002c00b0f402c00b002c00b0024009180300a403838007c01f007c01f007c024002c011002c9000e00400150040043010c043010c0434300d803c00ac035016405901640590165640590164059016405d01380605ffd7fb63)
(.leaf 0x11c047011c047011c03e00f803e00f91c02e00b802e00b802e00b802e00d402535009c01c009c027009d6a26030017602cc002900a402900a4029005801600580162900580160058016005800d003c015000c58027009c027009c027602401c00b803131009c02700ac02b009801800600150070ad8076015804600803d0108042010804256)
(.leaf 0xa002800a002800a001f007c02a00a8a802a00a802a00a802a006c01b006c01b2a008c023008c023008c00e0038017005c8c024009c03800e0038010004001000404000fc041604980e603401b008c02760291c00e004002400400266045810603c03b47009c027009c027009c03200c803200c8c802e00b802e00b802e003400f000c0012e)
(.leaf 0xf003c00f003c00f0047011c047011d1c03c00f003c00f003c015405501540555500f003c00f003c00f004101040410105040400100049606d8140109813602004256606981900b18180105817605802860550404001000400100027009c027009c0274000b4027009c027009c027009c027009cb402c00b002c00b0027009c02c00b002c2c))
(.branch (.leaf 0xc4031609982500e003f00fc03f00fcfc03300cc02c00d801f007c01f007c01f36008c023008c02300e003800e003800e0e002900a402f00bc027006c024009c03131608982100a802a00a8027009c03100c4f002d00b402d00b403c00f003c00f003c3c00e003800e0038008c023008c023008ce003d00f4043010c034607d81e00f002855)
(.leaf 0x8c023008c023008c017005c017005c8c0410104041010402b010182d60ad829410058016007c01f60b002b00ac02b00acac01f007c01f007c02b00ac02b00ac02b2b00d50ee009d82a008802c00b002c00b0d400100380010024027009c027009c0272700c8022008802e60a000c005000d0048ec0010038001000c03b00ec03b00ec03b3b)
(.leaf 0x94025009583600ec03b00ec03b00ecf80250094025009403e00f803e00f803e3e00b402d00b402d00ac02b60d003f00e4fc02b00ac02b00ac02b0030014004800f2b60c983000ac02b00ac044011002b60bd1003600d803660c403700dc03700dc037410104041010404100d403500d403500d50403200c803200c803800e003800e003838)
(.leaf 0xd803600d803600d802a00a802a00a8d8037009c01e005802800a002800a00283700d803600d803600cc03300cc03300ccd8043010c043010c043010004001000404300bc02f00bc02f00bc03600d803600d8d983960d583360b98276091823608181d5500d983800e983700d003400d003400d0f803c00f003c00f003d00f403d00f403d3d))
(.branch (.leaf 0xf403d00f4041015984600cc03300c55803500d403500d403500ec03b00ec03b3b611183a607180160017f85fdd7dc5f35bc049012404d610c031610583c010183b4d610803a011004400d003400d003400d11003800f403c00f003a00e803a00e803a3d009584060f983d00f403900e403900e4f4001004400e001183f00d403500cc03136)
(.leaf 0xc803200c803200cc03300cc03300cccc02e00b802e00b802e003800b00900182e0100040010184c013984b369c03d612558043010c043010c04b012c04b012c04b4b00f403d010184a0150049012404901255805001400500140056015805601580565600e003800e003800e004d013404d0135340270090022008004a012804a012804a4a)
(.leaf 0x90024009002400e803a00e803a00e8e8028009d8556151852614184e011c0474700a002800a0028007001d00a402300d8d804101040410104037009c02c007985341005801600580160058001000400100105802800a002800a002800a003200c98513600d803600d803600d803200c803200c8d984f00cc03300c803200f403900a802a3d)
(.leaf 0x8802400d403500d403a00e96de6178f802800a002800a002800e803a00e803a3a00f003200c403100c4043010c043010d0c03600d803600d803600c403100c403136616803d615984d61218470100041010559859616185700ec03800e003800e00384000d0034010002700d003400d003400d10003300f003100c4022008802200880223c))
(.branch (.leaf 0xa402b0094025009402500940250094ac01900b401c007002f00bc02f00bc02f2f00b802e00b802e00b002c00b002c00b0b802e00b802e00b802c00b002c00b18633a00e803a00e803a00e800100080010004e802b00ac02b00a002c618403300cc0333300a802a00a802a00a803200c803200c8c802b00ac02b00ac02b009802600980262b)
(.leaf 0xf003c00f003c00d403500d403500d4f003600d803600d803600f003c00f003c3c00d803600d803600d801e00800160060d80270090022009003f61ac03e00f803e4800f803e00f803e00f8048012004801212003100c404a387803100c403100c58694a00c403100c403100c401e008001b0058c4029619d8666195864618802f00e58603a)
(.leaf 0x119876011404500dc03761d52fd012d400410104041010403b00ec03b00ec03b4100900240090024009004d013404d01353403700f803e0095873014805001400505200e403900e403900e404520a987261c54003b00ec03b00ec03b014005001400505001400500140050014003700dc03700dd4004d00f004b61bd86e00d586d00bc02f4d)
(.leaf 0xe403900e403900e587c61f987c012d3003300cc04c61f403c012404901240494c013004c013004c012804a012804a01293003300cc03300cc033012c04b012c04b4b012c04b00f803261e9879013805201494800f006c01c0068022008802200880222200d403500d403500d4048012004801212187761d187061b186a61a185f617585c52)))
(.branch (.branch (.leaf 0xdc04500e003800e0024003c01f003d1403800e003800e003800a002800a002838010404162100436208040010803862054404101040410104042010988300d40354201080420108042010800f003c003004508050014005000dc0370144051014405151009802600980260098022008802200889804e013803f00fc03f00e403900e40394e)
(.leaf 0xe803a00e803a00ec03b00ec03b00eced88d622c0430108042016405901640595900900220080024006c023623002700cccc017005c017005c017009002400900242400f803e00f803e00e403900e403900e4f988962200416214041010588061fd87b560158056012c03d010404101040410105580270088020009003d621d886010403e45)
(.leaf 0xf003c014003700dc03700dc03700dd4003400d1895010803f00fc03f00fc03f460118046011804600a402900a402900a51989300b001e009d89200a8027624403c3c00d803600d8036009802600980260098d801f007c01f007c02d00b402d00b402d2d009c027009c027009c02c00b002c00b0b0031623c035009c027005c01b00700233b)
(.leaf 0x1080420108042010803f00fc03f00fd0804400f003c00f003c00f003c00f003c4400f003c00f003c00cc03300cc03300ccf004001000400100040010004001040414100dc0376269897625803300cc03300cd40012003c00a002402800d589962600414100fc03f00fc03f00fc005001401e0050fc03f00fc03f00fc03f00d803600d80363f))
(.branch (.leaf 0x110044011004401100440110044629950043010c043010c0430150054015005454011404d013404d013404d013404d01353404101040410104041010c043010c04343628989e627403a00e8040010004001011000f007800a00258a10104041628189f4200f003c00f003c00f001200280080020f0041010404000a001600fc03f00fc03f41)
(.leaf 0x12c04b00e403900ac02b62b804401112c02b00ac02b00ac02b004801300ac01e2b011004f62b18ab62a58a4010404100f174042010804201080440110044011004444014005001416640174057014405162a97405101440510144051004801d00480125162a18a7016805801618a5013404d013568011003c00f003c0440110044011004444)
(.leaf 0x62d803300b98b300b002c62c98b100fd1403a00e803a00e803a00e803a62d58b44500e4039011402c005804200e045600e51403900e403900e403900dc03700dc0373900e803a00e803a0114045011404501151401e007801e007801e0108042010804242011404501158b000f403f00fc03f00fd140010004010003402c00b002c00b002c2c)
(.leaf 0x62f803c62f403862f002b00ac02b00ad5405501540550154041010404101040415500f003c00f003c00e003800e003800e0f000e0074021008402f00bc02f00bc02f2f62e98b762bd8ad628d89c626d89462417403200c803200c803a00e804311258b94300d403500d402b62e002b00ac02b00acd4008002001100440210084021008402121))
(.branch (.leaf 0xdc03700dc03700dc0420108042010908040010803800e00380118046011804646012004801200480120017006c02300ad2004101040410104041013803f630c0454e00d403500d403500d40450114045011514044012004801018c1013c053014d8bf5500e8040630003b00ec03600d803600d90003300f003100c403b00ec03b00ec03b3c)
(.leaf 0x8402100d803a00d003400d003400d0e801b008c02400c402400d803700d803d3d00c8034009d8cc007001e006c012002cd4019009c02f00c803500b0027009002d3500b002c632804500fcabf6320030631d1401e007801e007803200c98c9009c02740010004001000400100001000401300350003000c003000c003000ac02b00ac02b30)
(.leaf 0x190064019006001800600180060018190047012d8d501598d40164059016405959012c04b012c04b0158056015805601595805801600580160043010c043010c04358012404d63498c262ed88e6229878616d7403663458ce63358cb63198c563100454e009c02c00e803c00c58d000d4027009cf002e00b802e009d8cf0010001002c0033a)
(.leaf 0xcc033006801a017005c017005c01717005c017005c017005b016c05b016c05b5c00ec03b00ec03b00ec03300cc03300cced8db01980660198065636806601880626e0164059016405901640590194065019594065019406a01a806a018c063018c06e6e01500540150054015005f018c06301618c067019005f018d8d7018c063018c06367))
(.branch (.leaf 0x17c05f63998e5014c053014c053014d7c05f017c05f017c05f017c05f017c0465f01180460118046013404d013404d01353404d013404d013404d0194065019406565013004c0130065638806201880560181940650194065013004c013004c013004c6501598e0637d8de010c03300cc03300cd700560158056015805c017005c017005c5c)
(.leaf 0x1200480120048012004e013804e01393804e013804e013804e0114045015c0575700d802b00f4035016405901640590165640590164059016405e017805e017805e5e63a98e963a18e763918e3638404c63759405d017c05f017405d017405d017405d5f017405d017405d013804e013804e013974047011c047011c0600180060018006060)
(.leaf 0x12c04b012c04b012c0520148039009d4804a012804a012804a011804600c40314a01180460118050014002700b003a00f140056015805601458f3010c043010c04359016405963c98f10104041010404163c16405201480520148040010004001000405200d003400d0034013404d013404d013534041010404101040410090024009001f41)
(.leaf 0x13404d013404d013404d01352fd63f94005001400500140050012804a012804a50012804a012804a00dc03700dc03700dd2803600b001d009c04d013404d013404d4d00ec03b010c050014004f013c04f013d4003700dc03700dc037016405901640595963e18ed63b18eb63718d963618d60165b804b63dd8f601198f563d18ef01398ee59)))))

private def headBlock3 : PackedTable := (.branch (.branch (.branch (.branch (.leaf 0x13404b012990600d003400d003400d13400e003800e002801b006c01b006c01b1b00d003400d003400d003c00f003c00f0f00460118046011804600d404743e005959012990263fd8fd63f18fb01198fa017d7c04a0129901640003800e003800e0038510144051014405101440450114038007d440450114045011403800e003800e003845)
(.leaf 0x9c02700bc040010003c00f003c00f10003a00e803a00e803a007402600a00273a0160058016190c016c0546428059010178045015c05d017804a012804a00c590b5e00b002c00b002c00b001d007401d0074b005e017805e017805e012c04b01140455e012c04b012c04b012d908012c04a01293403400d003400d00340100040641d9054d)
(.leaf 0xbc02f00bc02f0104041645802c00a10404101040410104041000400e000400f4100a002800a002800a002e00b802e00b8b804001000400100040004c02100480224000f003c00f0c6b012c055644803c30895404f013c04f013c04f009002400900244f010191001040410104042010803d00f508023003800a00280400100040010004040)
(.leaf 0x9c01f009000e013c04f013c04f013d3c03100c4044011004a012804a012804a4a64702bf6469919644d911643c03c64395403a00e803a00e8036646c04501140454500d803600d803600d8045011404500b11403a00e803a00e8044011004401100444400a1918645c04101053db6455914011d1c04001000400100040010004000b001640))
(.branch (.leaf 0xc00306499925010d924648c03e00e124023008c023008c0450114045012404949012404901240490108042010804201092403800e003800e0038010404101040414100f803e00f803e00f8027009c027009cf80400100040010004000f405601300475600f403d00f403d00f401d0098028008cf404f013c04f013d91f0124049647804c4f)
(.leaf 0xf003c00fc03f00fc03f00cc02800a0fc03600fc03f00fd92d0110041012c0424b00ac02b00ac02b00ac03e00f803e00f8f80500140050014004b012c04b012c04b5000ec03b00ec03b00ec02b00ac02b00aced92900f405600f4059649d92264859205900e403964a0037009002700a802a5879000400100040010003700dc03700dc03740)
(.leaf 0x10004001019366131935612d934010d58015002c0150044040010004001000404000f403d00f403d00f404e013804e01393803d00f403d00f403d010c043010c04343010c03c64c803364c403c00f003c00f10c0400100040010003200c803200c803240005400b005402400a002800a002800a0a192f64b805a64b0051014404900f192b5a)
(.leaf 0x3400d0068018013004c013004c01313005064f4043010d93a64e593864dd93356013193c64ec033010c043010c043010d3003800e003800e004201080420108042420108042010804200fc03f00fc03f00fd0803a2ca4047010004000e003800e00384700cc03300cc03300cc01d00a0027008ccc042010804201080420104041011c04747))
(.branch (.leaf 0x13c04f01140450114045011404501153c03600d803600d8036010994500fc03f4201080420108042010802900cc03e4b090803300cd94300cd20300e403865080434300f403d00f403d00c803200c803200c8f403900e403900e4039010c043010c0434301080420108042010803f00fc04c65013c04c013004c64fc04f013c04f013c04f4f)
(.leaf 0xe803000c0021007c01800ac02300c4e994d64f993064a991d643590964119035f653002b633994b6529947651994465053c02700b003a5db803100e8035009c0273c00c8034009c035007001e006c012002cd4049012584f00f19490098028009c0234900f003c00f003c00f003c00f003a6520f003a00e803a00e803a005c017000400a3a)
(.leaf 0x40010004009005c017007400e00848401c655401b004800b0068011002c00a1e0020001000400c0014005004c00c007879953653c04000fc02f00b8037010803d426549951654002c008c02800ac026009cb001b00840170020014003c015005002121008802200a801e005401500540150054a8019002800500500190074028005400f28)
(.leaf 0x13004c013004c013804c011404001013804100b003f010004500fc04900f80304900f403d00f403200d003a010d95c00fd2c044012c044011004300a4042010403f4b00a801e00580180044018009801e008ca800b001c010007c0206565958007595723002800a00580230084001000400100548c0140080014006c007002801a003c01d20))
(.branch (.leaf 0x9c027010004000d5966010803500cd0801e007803700dc03700f402900a404242659195e00e00486574033656d95a65593802f00a59636589961007196000d595f4e00a4029010803800cc02900a802a00a90801c00700260098021009801c007001f26007c01f007c01f007c017001801600647c0200080020008002000ac02b00c403131)
(.leaf 0x6c01b006c01265b801b006c01b006c7c008007c0060018015007401300380071f00ac02b00bc04400ac03a00e003801011196b65a8029009802d007c02b007c0262f00bc02900a4029004c01300a402b00b0bd969007401a006801d007401d009c00e2900980290088022008402600980260098a402800a0024008401f00a802a659c04343)
(.leaf 0xb403e00f8031009402a00cc03100d4f803000d403800f402665d597300980263f0058016005d97400b802c009802b00acbc016005c01700bc02f00a401600580162f00e003000a403f009801400b40230084fc0190091971008801f008801d005801b2c007401d008402c008c02600800200080b001f007c0220088022007c01f65bc01f22)
(.leaf 0xe003800e003c65f8038011c04400d94404401100440110044014403800e003851009002400d403900f597c00e003c00d51003100e003600e003800f403e01100444400e197a65e197665c997065b596c65a120038010402c00a003a011d97900dc03948011004201080420108041012002f00bd20007006c01c005403f65dc03e00fc0373f)))
(.branch (.branch (.leaf 0xfc03f00b802600d004d011c047011d3404401100440110052010003e00e40395200d99840114036660c046660803000c120020008002c00a002e00b802e00b8047470060018008003000c40480118046011920044012002f00bc02f008c020005000a486600045011403265fc04200e003800e14403300cc03300cc032011004b011004b4b)
(.leaf 0x1200480120048012003a00e998e01192c02f00bc02f00bc02f00c8048012198d4b00e803a00e803a00e8032012c04b012d2d98b0108046660403965f597b6595954526629985011803c00b002c010c039011549989661d98600e4048011c04b01280395200fc040010002700d8047662004f012d3c049012c04b012c04b00c4031012804a4b)
(.leaf 0x8002000d403900d8042010c03d00e90c03000c003000ed995664d991010198f4b008c020005801d00f999400ec03f00c11803e0094032009403d00f404600f40304600c003000c003e012599200c803600d92403800c803200c80450110037010402b4500d9990010403700f003a00d803600d9040170038021009003e009402500d40353e)
(.leaf 0xe003800f802500940476678046010d3d99d00e404a013c0450120048011c0364f011404501140440110048012004801212003d010999b011003300cc02a008c01e48008c020007402400bc030666804200bd2004101140480120048002c01000480014800ec02f00f803500c9998665c03900d91003400d0035010803b00f003c3cbc03944))
(.branch (.leaf 0x500010004001669804400f003900d51004300b802e0110044011004401100444400ec046011803900e403900e403700dd18037011c04500b802e00dc03700dc0374701199a201199a000e403c0130041667d48023005801d009003900e40396684050520140050014005001400500140050014948049010c04300f404d010804100d00344d)
(.leaf 0xa802a00cc03e010c031008802100690c03c00f19ad66ad9aa00cc02f00b99a855008c023008c02300cc03966b002f00bd2003b00ec03b00f8048002800a008c0214800f003e015403c00ac02b00f004400e55404b012c04b66a4049011003d00f403d53012c04b012c04b012c04b012c05301194c02b00ac02e00b99a766959a4011004347)
(.leaf 0xe403c01199b601259b366bc03300c53003200f99b501219b400ec03300cc03d4c0124048012c048012c04500c803f00c92c033011404c011403d00c803300cc0324c00c403400e403400d003c01299b266c12802800ed9b100e403e00c403100f003c4100e0038010402800dc03700dc03700dd0403900e4037008002000b402d00bc03c3c)
(.leaf 0x10003f01259be00dc03700dc02e009d2403700e803b00fc037009401e007801e3f66f19bb66e403c00f003c00f003a00e95403c00f003c00f003c00f804001200555500f003a00f19ba00bc02f012003a00d12c03700dc03700c804a012804b012c0324b00e003800e804600c40230090023008d1803d00e405166dd9ae668d99c666599655))
(.branch (.leaf 0xdd9c6670d9c266fc03d00cc03000c13c03300dc04801319c500dc04867100364f00f803e00d8037013c042010804201093c03600ec04f011403800e003800e00384f0110049012003f00f80410104042010524018008c026008d9c1670004900c80324900bc03e0120044011803e012404901252402d00b40460118046011002d00e803a46)
(.leaf 0x12403d00c403100c403300cc03300cd2403e67340490124049012404900c003049011c03000c003000c003000c003000c11c04e013804e013c050013c055672c03c550140050013004b00dc03c00f003c00f14003e6724040010804600fc03f012c05858010c03400d59c800c803000d802b00b934029009803400d0034013403d00d00344d)
(.leaf 0xd402800d403500d402800a002800a0d59d5675004900c0030674d9d267459d04900f403d00f403d010003a00e803a00e900027009c027009c03d00f403d00f402b3d008802200ec03b00ec042010803a00e90803a00e803600d80210070017005c0233a00d80360100040010002d00b40460119199cf00cc03800e003800f803e00f803e49)
(.leaf 0xed9de00c002c00b00180060025006d1404500c003000c4018005002d00b40174567719d967599ce67300330090023007954048013804b0138049012404900ed9db4e00ec03b00ec03b00ec02400900306768f403000c003000c003000c003000f403a3d0060026007802300d803700f8c6367612403a00e803a008402101059d700a002841))
(.branch (.leaf 0xb803500b003000b19e667959e2677d2802b00ac02b00b002d00e403300fc0263f00f003300b40376790031012804101052803b678c03300cc03000b002c005c0174600f803e00b4046008002000e403900b51802c00c002d008c01b00e403f67840373f00fc03f00e59e0009802a00a802a00d4fc03900e403900e802100e803a00840213a)
(.leaf 0x1240490124046011c04a011c047011d2804801219ed011003200ac02b00900244c00bc02f00bc02f013004c013004c0125319eb011003d00cc02e010404300fc0384600f403a00e803700ec03b00ed9ea01011802d00b402d00b402d00b402d00ec04646010c04200e003f00d99e800d003e00ed0c03600d803b00ec035010403200a402941)
(.leaf 0x1200480120048012004801219f601212004801200480120048012004800c40314867d004e01100440108012009c01d00915804801200440110056015803d00f403d56013004b012c044013c04e013803d00f53c03d00f403d67c4053015803d00f403d560090024009002400c803200c8035012d2c03d013404967bd9ee007801600600114d)
(.leaf 0x13804400f003c00f004c013004c01313804c013004c013004c67f59fc012c04b59012c04b012c04b012c0590164059016564040010005901640590164059015c04059010c043011002b00ac04f013c04f013d3c044014c045010d9f967dd9f500f403d5600e003801459f8012c04b012c04b012d4402e011c047011c04b012c04b012c04b4b)))
(.branch (.branch (.leaf 0x10803400d003400d003400d003400d10803a00f805300e8029009002800cc0305300cc03300cc03300cc04f015c04a01295c0470110044011004c0130058016804c5a68099ec01299e9679d9dd67299c766f565a0167e99f367c99f0010804a00f403d590110044010c0430111a0067fd9fe67ed64044011004400f0046004802a007402446)
(.leaf 0xf403d00f803e009403a00e803a00e8f803d00e4025009402500c003200840213d00b403400b002500dc02e00a003400c0dc03300cc03300cc03300d4035682c04e4e00cc03300cc03300cc02800dc03a00fcfc04d012da096818041013004c6815a045a00d003a682004500f803700ec04000f514042681c03400d0020008403900cc03942)
(.leaf 0xb402d00b4046011804000f803b00b518046011da1500dc03700dc0370109a1447011c04700b802e00b802e00b802e00b91c042010804201080420004014002c01a4200a0028010404101040410105a1200f90403d00f403d00f403d00f402900b002c3d00f803e00e803d009403900e403900e4f803900e403900e40390050021002c00b39)
(.leaf 0x131a1e687404000e803f687003d686d4c03300cc03300cc02700fc03f0100040400100040010004001000400100027009d00044011003d00f403d012005301000405300f003c00f0023008c03300f003c00f0f001d006801c00cc03900f5a1900e80303d009c02700c80320090014008401a002cc8033685c03d6858028684da116841a0f47))
(.branch (.leaf 0xd802300ac02b00f003b00ec023008cf1a2500f802900b803200c803200c80324200fc03f00d004200a402800b0036010509a2300d402e00e1a220094025009402538002c007001000100c403700e00240090e0025007c01f007c024009002800cc033336881a1f6869a18683803300cc03368354c03800e003800e402d00e804600fc04046)
(.leaf 0xec03b00ec04200f803300ec03b00f90804501140450114045011404500bda2d4501140450114043010c043010c043010d1401d007403600d803600cda2b01280454a00f403d00f403d00f403d00f403d00ccf4045011403300cc03300cc03300cc0454568a003400cc0346899a2400e403600cd0803900f9a2700f0026009802900a803f3f)
(.leaf 0x13c04f00d803600d8043010c04301193c03e00f9a3500fda33010403000a40294c0111a34011004000fc03f00fc03f00fd30044013004c013004c011404501140454c005001400b402d00b4041010404101050403b00ec03b00ec04100fc03600cc0334100e003868c1a2f68b804368b1a2a010d2803800e003800e003b00ec03b00f003c3c)
(.leaf 0x68f9a3a68d9a3268c402a009002300793c01a008401c00cda3d00e403900e5a3b3b00e403900e5a3c00e401d006800f0068ec03900e403900d803b00ec03b00d80363b00e403900e403900e402c00b003600e0e404800e403900e5a39010da3701280364f00ada38010c0410104043010c043010d0c02b00ac02b00ac02b00ac02b00a804141))
(.branch (.leaf 0xec03b00ec03b00ec03300d404569191403a00e803a00e803a00dc04300ada454401100440110044011001b00d003400d11003c00f003c00c0042009c022009001a4200f804b690804c0128047011c04700f54da41013003d00f404e01380530124049530124049012404901240490124048012124041010003b011804c012003e00dc0374c)
(.leaf 0x128040010004001000400100027009d280480134047011c047011c04701040414d693003900eda4b0125a4700f9a44690d4c03200c803200c8027009c03500d40404000e1a4a0121a4900dc03700dc03700dd40038010804200ec022008803b00ec03b4200dda48012404700dc03700dc03700dd40049012404901240500140050014005050)
(.leaf 0x18c063017c05f0128057019406b6959c0057015c057015c05701c007001c007070018c063018c063018c061018406101858da53680d9b8663194e63e58d361157c76f0151a526935a4068fda296885a0c682969a5169400560134048693805100e00385600ec03500dc03700c003700dc0240090ec03100d5a4f00ec032009002e00b80324a)
(.leaf 0x1000400100040010003d00fc03f00fd01a5d012da5b0121a5a012004a69653514d00d003400d003400d004000d9a5c64153404d013404d013404d00d003400d00344d009802600f803f01200480120048012120048012004801200410104041010404148013404d013404d0134048012004801213405801600580160058015c06e695da5570))
(.branch (.leaf 0x6999a64014005601580560158056015958026009803e699403700dc037010c0505000fc02f00bc03b0048009000400e0034fc04300e803100c402f00bd17900f003c4801480520148052014804f013da62697d4803800e00386985a6000bc02f00bc04848007401d007400e00f003c00f003c00f0f00420108042010802a00a802a00a802a42)
(.leaf 0x11003b00ac04069b9a6b014da6a69a15003d00f403d00f403d00f5a6d00f40545400e803a00f004969b003b00ec03b00ed240490124049012403000c003000c003049015005401500540150053014c053014d50042010804869a4049012404901240495000880220084017014005001400500141400490124049012404900ac025009802749)
(.leaf 0x1040410104041010402b0094027008904040010004e69d5a70011c04a012804a5969d004c69cda720140050012804a69c5640400100040010004b012c04b012c04b4b01580560164040015805601580560159640400100040010003d00f403d00f403d40012804a012804a012800e003801c00712804a012804a012804a00dc03700dc03d4a)
(.leaf 0x13404d0135a7e013404d013404d0135400500140050014004d013404d013404d5000fc03f00fc03f00fc05401500540151500420108042010804201000400100040420151a7a012804a69e004769dc04b012d60058016005801600480135a7900f803e58013404d013404d0134042010804201093402c00b004500f803e0110044011004445)))
(.branch (.branch (.leaf 0x15c057015c0570164059016405901656404f013c04f013c04f00ac02500940254f6a10e076a0c0540150025009802700895c0190064019008c054015005401500545401400500140050013c04f013c04f013d4004801200480120048012c04b012c04b4b015da800135a7f013404b69f405469f15c046011804c00cc04d013404d013404d4d)
(.leaf 0x7002700d4031007001f00940190084d403300a8024008c01e00d9a8d00ada8c3d009c02700b003a00f003100d4027009cf001b008c024009c031009003600dc03d3d6a29a8169eda7669bda67698da5e6961c0057015da896a21a85012da82012c0555901040410104041015c057015c057015d5c057015da87016404101040410115a8659)
(.leaf 0x18c063018c0636a580276a5403600cd8c03c009402500b8063018c063018c06363006c01b006c02900ac02700cc040009d01a93011003500fc04100ec03e00e00374e007801b004800b012ceb9011004701193803a00e403300a003e00dc04500f805050011c0416a4003e00d002e6a3c02e00b13401c0078012002c03400e0eb2010c0394d)
(.leaf 0x10c043010c043010c01c007001b00d10c06e0195a9d0178057015c057015c0576e01880620188062017805e017805e017989a9b6a69a9900f003e015405501540555700f803e00f803e015c057015c057015d5c03c009402e00c404e00f003c013004c4e013004c013004c00f003c00f003c00f13005d017405d017405d0180060018006060))
(.branch (.leaf 0x12c04b011004301000400101aa66a952c0400100040010004000d403500d40354000d403500d403500d403700dc03700dcdc03c01080426a8daa16a819056a7c8534d00d403500d403500ac02b00cc0336a88d403300cc03300cc033002801000400103301200480120048012004d013404d01353404a012804a012804a013404d013404d4d)
(.leaf 0x13404d013404d013404e013804e013938057015c057015c057015c04d013404d57014405101440510144027010003600f14405101440510144051013804e013804e510139aaa6a9daa46a79a9c10c1a986a5db804e013804e013804d00d404e0139aa94e013804e01280356aa003400d403500d53801b000c01c007001c007001c007001c1c)
(.leaf 0x1500540150054015c057015c057015d5c05401500540150054013c04f568404e54019c067019c0676ad006801a004f013da002b009c0270088064019006401a1ab36801a006801a006801a003500d403500d5a004400ec02b00fdab16ab80516ab5aac65013805e6ac005e01780575015aaf01699405e017805e01780650194065019406565)
(.leaf 0xac0250090025013804e013804e013939abd6af1abb013404d013404d0151aba59015c057015c03e0114045011404501155c02b009c02200d804d013404d013404d4d013804e0138035013404d013404d0135380540150054015005401640590164059596ae1ab701500540114027010003300f16405901640590164053014c053014c05359))
(.branch (.leaf 0x11c047011c047015805601500546b195c057015c057015c057006c00c005801657015c05701580560158056015805601595c05601580560158056014005001400505600f803e00f803e00f803e00f9ac2015d5c03e00f803e00f803e013004c013004c4c01500546b0004e6afc04e013804e01395c057015c057015c047011c04700f803e57)
(.leaf 0x19406501940656b39acd6b300590165c80650194065019406801a006801a00686801a006801a006801a006f01bc06f01bdbc06f01bc06f01bc06f01bc06501c8059720164059011c0406b29abe6ae5ab66ad5a004d00f9ac96b21ac76b15ac46b0dac15700f003c00f003c01200480120048012120048012004801200450114045011404548)
(.leaf 0xfc03f00fc03f00ec03b00ec03b00ecfc0450114045011403400d003400d003445624c02c0075ad40078047011c047011d1c0080008002002401e007801e007801e1e00ec03b00ec03b00ec03400d003400d0ec0596b45acb6ac9aab6a51a926a45a8e72013404d6b4005d015c0590195acf0165c805b016c05b016c057015c057015c0575b)
(.leaf 0x12c04b012c04b00f803e00f803e00f92c0440110044011004900e1add0111adc4900c403100c403100c403400d003400d0d0042010804201080420080028006c01e426b69ad96b61ad6011c03400d1ad56b4d3401e007801b006c04d013404d013404d4d012c03500c801900d003400d003400d12c026009803e6b5c03e00f803e00f803e3f))
(.branch (.leaf 0x11003b010003f01080426b99ae50105340420108042010804200800280078017420104041010404101040476b91ae201053404801200480120048011c04d0135ae34d013404d013404d013404a012804a0129340480120048012004801040410104041480115144014003801080386b8003500d54003300cc0336b7c03200d403500d40354b)
(.leaf 0x111aee013404100f003c6bb403c0145680440110044011005a016805a016805a5a00f003c00f003c00f001900740220070f00540150054015004e013803500d5aeb54007801e007801e007801c007001c00707803e00f803e00f803e01040450135ae95001340500104041010403e00f803e00f940050011804b012c04b008001b007801750)
(.leaf 0xac02b00ac02b00ac01900640190064ac0190064019006401900d803600d80363600f803e00f803e00f800100040010024f803b00ec03b00ec03b01100440110044446bc9af06b9dae16b79adb014004d013569af101180440110052014805201480525200e803d00b402d0100040010004001010004b6bbdaec0139aea6ba004b01080425a)
(.leaf 0x1500540150054015003e6bf9afc6be551afd00bc041010404100f403d00f403d4800e803a00e803a0120048012004801212003600edafb6be803f00ec03b00ec03b4b0030016004800e010c043010c043010d0c04b012c04b012c042010804201080424b00cc03300cc03b6be00290109af401111003400d002600940326bddaf600c9af53e))))
(.branch (.branch (.branch (.leaf 0x16005801600580160058015005401516006d01b405c017005c010c043010c0436d017005c017005c01700540165b040101700400100040010004000fc03f00fc03f4001500546c09b0000ec03b00ac02900a55003400ec029008803b00edb0100f00373c00ec03b00ec03b00ec02200880100024ec03f010804200ec03b00ec03b00ec03b42)
(.leaf 0x15c057015c05700d003400d003400d15c05a016805a016805a012c04b012c04b5a012c04b012c0456c30045011404501152c02c009402500a0045011404501140454500f803e6c280576c25b076c19b05010db402500940250094057015c057015c05757015c057015c057013004c01300456c215c04501140450114045003000c009402545)
(.leaf 0x1600580160058013404d013404d01356004d013404d0135b150198060013403d66016c05b016c05b016c05b016c04d0199980566c4c0450114045011404501140455700b002500a0019015c057015c057015d5c045011404501140450104041015c05757015db106c3c03e4c3005a016805a6c3968057015c057015c04c013004c013004c57)
(.leaf 0xac02b00ac02b00ac02a00a802a00a8ac044011004401100440114045011404545015c057015c057015c044011004401115c05c01700586c6c05a016805a016805a5c01600580160058016005a01680416c696802b00ac02b00ac02b00a802a00980262b00c403400d8022015004f014005001415004d0161b176c580566c51b126c45b0d66))
(.branch (.leaf 0x8802600a9b2600ac02b00ac02b00ace003800e003800e001f007c01f007c01f3800c403100c403100c402800a002800a0c403146e003b00f8031012804a012804a4a6c89b216c71b190165b186c2db030151b40440110044011002b00ec02b00ac02b4400b00366c800456c780450175b1d01117404101040410104041010404100a1b1f41)
(.leaf 0x165b2e0198063018c063018c063018d98027009001b006c04d013404d01980666601580560158056015803400d003400d1580420108042010804200cc03600c402f42010c043010c043010c047011db2a6ca5240490124049012404900f403d00f403d4900c003000c003000c003e00f803e00f8f9b2700d003400c402f00b40316c9403038)
(.leaf 0x18c063018c05c6cd804f013c04f013d8c03000bc02f00c404f013c04f013c04f4f01a005b016c05b019806601980660199a003100d003b0088063018c063018c063630184ddf012804a012804a015db32013584057015c057015c05700cc03600c4034570135b30015da870165b2f6cb404d6cb19804501140450114057015c057015c05757)
(.leaf 0x6cf9b3d6cf1b3a6ce5b3801840636cdd9404201080420108045011404501140454501140450114045013004c013004c0131300420109b3b016c05b016c05b016c05b5b01080420108042013c04f013c04f013d3c0650194065017805e017805e017805e6501880620188062018803600c402f00d188052014806101840610184061018406161))
(.branch (.leaf 0x12804a018c0636d18058016005801618c061018406101840540150054015005461017005c017005c0170022008803b00e970057016db430179b426d0405e017805e5f016405901640590114045011404501156405e017805e0178054015005401500545e017c05f017c05f017c05e017805e01797db3f6cd5b346ccdb31010db2b6ca1b2468)
(.leaf 0x6d380586d35b4b017805401480520149980410104041010403f00fc03f00fc03f410160058015005401500540151b4c019998062018806201880620198066019806666016805a017805e017805e017805e0179780520148052014805201480526d25b48650140050014005001400540150054015150054015005401500540194065019406565)
(.leaf 0x6d59b526d45b4f0149b4a6d1c0586d15980616d540616d50057016c05b016c05b61018406101840570120048012004801218406101840610184053014c05300f9b536100f803e00f803e00f802f00bc02f00bcf805b016c05b016c058016005801600585b0160058016005801600586d400580161600580160058016005800bc02900ec02258)
(.leaf 0xb002a00a402d018c063018c063018d8c05f017db5d017db5c00e803a008802f5f017c05f017c05f0118046011804601197c02c00a802900c405f017c05f017c05f5f015005b016c056010806501940656d6994065019406501940650154055015405565014c053014c05801b006c6d600550155b00620188062018806200fc03f00fc03f62))
(.branch (.leaf 0x13804e013804e01380540150054015151b65016db6440dc05e6d8db616d81b5e63010804201080420164059016405901656405b016c055015405d017405d017405d5d0171b62017003b010c045011404501157002c00a403100b405c017005c017005c5c011404501140450114051014405b016d6c05c01700636d7c063018c063018c06363)
(.leaf 0x16c05b0138050014c0536db806c6db5b003a00e803a00e803a015005401500545401b006c01b006c01b006601980660199b1b6b014c05f017c05f017c05f017c0466c0198066019806601b006c01b006c01b1b0053014c053014c04e6da5b686d9c05454013804e013804e013804601180460119380460118046011804600e803a00bc03146)
(.leaf 0x8803b00cc037013804e013804e01393804e013804e013803b00ec03b00ec03b4e017005c017005c017005b6dd1b736dc9a405b016c05b016c05b016c05b019c0676701a406901a406901a406901a40690171a406901a406901a406901400506dc406769014005001400500140067019c067019d9db6f6db1b6a6d99b5b6d64055014d4446c)
(.leaf 0x10c043010c0430151b7e6dedb786dd5a403d00f4056015803f6df406501940656501500540150054015006001800606df18006001800600180060011c047011c0476001940656de9b790150022008803a00ed9402200ec02a00dc05e017805e017805e5e017805e017805e00ec054015005401517805c015004e6dddb76017005c017005c5c)))
(.branch (.branch (.leaf 0x13004c013004c019406501940650195940650194065019405b016c05b016c05b65015c0570110035013004c013004c01315c0596e0c05801600580161b82012db815b016405b01080420108042010804201096c058016005801600580110044011004458012c04b012c04b012c043010c043010d2c0540151b7f6dc1b576d11b406c8daff6d)
(.leaf 0x16c05b016c05b6e380656e3406f6e31bc02b00ac02b00ac058016005801600585801940650194065019406f01bc06f01bdbc06f01bc06f01bc06f015805601bc06f6f017005b016c05d6e2805d017405c6e257404000f803e011005d017405d017405d5d017005c017005c017005b016c05b016d71b876e19b8501600586e10057019c06767)
(.leaf 0x16405b6e59b9401b006c01b006a01c1c805b016c05b016c05901b1b95014c03e6c01b006c01b006c01b002700a404000e9b00716e4c0726e4806c01b006c014c05372016407201c807201c807201c807201c9c805901640590164056015805601580565901c0070016c05b6e4005d017405d6e3dc0043010c043010c0420108042010804243)
(.leaf 0x144051014405101c807201c807201a5c805c017005c017005c010404100cc0385c010c043010c043010c05c017005c01717007201c9b9b01bc06f01bc06f01700437501d407501d407501bc06f015805600f5d406901a405b6e64043010c043010c04369016c05b016c05b013c04f013c04f013d6c03400d403600d4043010c043010c04343))
(.branch (.leaf 0xa802a00a803001a006801a006801a1a00626e95ba40188062018806201880626201880620188062012404901240490125880490124049012406201880620188062626e89b9c6e69b980171b9701c1b916e2dd40736e1806a6e8405c0171b9d01d40757501a9ba06e7c069017005c017005c6e79c806a01a806a01a8051014405101440516a)
(.leaf 0x6eb9bad016805a016805a01680576ead9c05b017005c017005c017005c017005c5c00d00360110035017c0606eb006701399c06001800600180060013804e013804e6000f803e00f803e00f804a012804a01292805401500540150054017005c6ea5ba66801400506ea1ba74e9005f016c05b014da00500140050014006801a006801a006868)
(.leaf 0xd803600d8036009002400900240090d803400d003400d1bb5006c013007401d340004001000800200a402900a402900a4a5bb36ec80396ec4050013c04f013c04f50007401d006c01b013804e012804a01293804c012804a012804a012804a012804a4c00e403900c5bb000d8045011403700dd1403100c403100c401e007801e007801e31)
(.leaf 0xb002c00b002c00b003100c403100c4c5bbd6eedbba6ee003000c1add00d1bb65400ec03b00c403100980336ef003f00ecfc03300cc03300cc03300d003400d0034340150054015005400ec03b00ec03b00ed5003b00ec04200c803400d1bb900d00344200a402900a402900a400d008800b0024a403400d00376edc024008c02800a002837))
(.branch (.leaf 0x108042010804201080206f1801b6f15080190074028008801c007801e007801e28007801e007801e00780190064019006479bc36f0004f6ef9bb4013c04f013404d546f0803900e4039008803400d5aa56f04e803a00e803a00e803400d003400d00343a00dc03700dc03700dc02800a002800a0dc03500d003400d004501140450115bbf45)
(.leaf 0xc003000c003001140450114045011515bcd6f31bca013804d0135bc80111bc75400f003c00f003c00d003400c403100c4f003e6f2c049011403700dc03700dc0344900f803e00f803e00e803a00e803a00e8f80410125bc9012403000d4049012404954015005401500540124049012404901255004d013404d013404d007c01f00880344d)
(.leaf 0xb002c00b003800e003800e003800e0e00426f5403b00d003400e403900e403942010804201080420104041010404101050803f00fc03f00fc03f00ec03b012002f4800bc02f00bc02f00bc03e00f803e00f8f9bd16f3c04500b0030013004c013004c4c01000406f40039010c043010c043010d0c0200080020008003900e403900e403939)
(.leaf 0x13004c0131bde6f7001f00c002200d139bdd01100440110044011004401100444e013804e013804e010804201080420109380450114045011404501140450115bdb4501140450114045011401a006801a007114051014403800e1bd9013804e013804e5100c003000c0030009002400900240090c003800e004d0135bd76f59bd46f4c03e4d))
(.branch (.leaf 0xc803200c804b0120048012004801212c03e00f803e00f80430111be56f91be24a00d403500d403500d403100c403100c4d403100c403100c403100c40316f8c04a4a00600180060018006003d00f403d00f4f404601180460118046006c01100600194600e803a00e803a00e803a00e80386f80e803800e003800e00380084021008402138)
(.leaf 0xf803e00f803e00f80326fb9bec60f10c03200c803200c803200a802a010dbed43010c043010c043010c03700dc03700dd0c02300d403500d4035010c043010c043430135bea6fa1be66f85bdf6f69bd86f4944043010c043010c043010dbe901280474a010c043010c043010c01b004401900610dbe769680410104041010404101040414b)
(.leaf 0xe4034008403400d003400d003a010101bf56fadbce6f100666ebdbaa6e8db88756fd002b6fcc03f6fc9bf06fbc05001414402200ec03a00ec03100d003600ec0223b009c04000d803c007001e006c012002d01bf1011c0510144051007c030008803451003c011007801e0124049011c047011d240410104041010404100f803e00f803e41)
(.leaf 0xec03b00ec03b00ec03100c403100c4ec054015005401500420108050016c05b5b6ff1346012805a00f803e00f803e00f98c04a013405d018c0610184056015805663015c057015c057015c057015c04a01295c02c00b402d0095bf901200400101bf848010804201080420108048012004801212003e00f803e00f803e007002900c40253e)))
(.branch (.branch (.leaf 0x13804e013804e013802900c402500613802b008c03500d403500d403500d40353500fc03f00fdc04010dc03010004001010c03f00fc03f00fc043010c043010c0434300fc03f00fc03f00fc040010004001010003f012804a00c5c0100dc037700003b4a00a402900a402900c403100c403100c4c403700dc03700dc03700ec03b00ec03b3b)
(.leaf 0xf803e00f803e00f80347039c0d011d3402800a00410104028013404d013404d4d00f803e00c1c0c00c003100c403100c4f8002006c00f005403000c003000c0030307029bfe6ff5bfb6fe802700d5bf700d18c03570240357021c077019c057009bff4e00d003400d003400c403100c403100c4d003500d403500d4043010c043010c04343)
(.leaf 0x7059c150119c1400c8032704c04201091803800e003800d403900e5c03010004040010004000f003c00f003c00f003c00f10003800e003800e003300cc03300cc0333800c803200c803200c802500540190078c802c00b402d00c404b7045c10012403f4b00d403500d403500d4047011c047011d1c047011c047011c0470124049012404949)
(.leaf 0x13804e013804e00f803e00f803e00f93803e00d80367075c1c706dc1a706402e4700e003800e003200c803200c803200c8e003a00e803a00e803a00f003c00f003c3c00f003c00f003c00f002500500190078f003900e403900e403900ec03b00ec03b3b00e403900e403900e4039011dc1800b91c02e00b802e00b802e00b402d00b402d2e))
(.branch (.leaf 0x110044011004401100460118046011918046011804601180460148052012005d5d64940436494043709003c00f003c00f124043010c043010c02d00b402d00b402d4300f003c00f004c0131c22015404b012d5404b012c04b012c04b01540550154055557081c1e705dc120140038010dc0f01295c03e015c057707c03e00f803e00f803e57)
(.leaf 0x12804a012804a00f003c00f003c00f128031010803970b403100c403100c40314200d803600d803600d003b00a402900a4ec03970ac04e70a80520148052011005a5a0080020008002000c403100c403100c4c404e013804e0138052014805201480525270a00580160046011804b012dc2770997405a016805a016805d017405d017405d5d)
(.leaf 0x15805601580560158040010004001015802c00b402500c404b012c04b0109c3555010804201080420108055015405501555405f017c05f011803500d403500d40355f012403800d1c3270b9c2c70a5c25708d7403e00f803e70c403170c004101040414a00cc03300cc03300d403500d403500d4d403100c403d00ddc2f011804601180464a)
(.leaf 0x13004c013004c70f8046011804601193001c007001c00a4046011804601180464670f1c3670d0035011804a012804a01297c046011804601180460119c3b70e405859016005801600580160040010005970e96405901640590164059015c057015c057590124056015803d70e00560159c370101580240090024009002d00b402d00b402d2d))
(.branch (.leaf 0x13804e013804e012804a012804a012939c45011404e012c04e013804e013804e5201480520148052011404500e403900e549c437108050710404f013c04f0115c405d013804e013804e013c04f013c04f013d3c0420108042010803600d803600d803642014005001400500140050017405d01757403300cc03300cc033007001c008001c33)
(.leaf 0x10c03900e403800e003a713803400e50c03700dc03700dc03700d003400d00343700e002f00f803e0120042010804201092003400d0034712c031008c02900e0034380044016001801900c003000c003000c0c004b012c04b012c04b011804601180464b7121c47711804e711004e013805b70fd7402d00b402500c404a013804e013804e4e)
(.leaf 0xd403500d403500d4042010804201090804201080420108042013004c013004c4c013004c013004c013003300cc03300cd31c5301380490124044011004401100444e013004c013004c013004c010c043010d30044011004401100410104041714404f53014c053014c053014c04f013c04f013d4c04001000400100040002001d006c01c40)
(.leaf 0x7c020008002a016805a016805a71796805a016805a016805a007c01f00b40385a00e9c5c0135c59713dc4d00e1c4c71294c03600d9c5b0124049011c047011cd5b4f00d4049013804e716804f013003600d93c04e013804e013804e013004c013004c4e7161c54714804c0110044011004071414c03500d403500d403300d5c577159c554c))
(.branch (.leaf 0x7c020008003800e003800e003800e0e1c657191c637189c5f0140050013804e6a013c04f013c04f014405101440510145440510144051014403800e003800e00385100e003800e0038017405d017405d017d7c06a01a806a01a805e0179c6171800516a011404501140450114048012004801212005101440510144051007c01f00b402851)
(.leaf 0x11c047011c04771b8046011003900814805201480520148052013c04f01140465200e5c6c71adc6a013002300a402100d14803900e403900e404f013c04f013c04f4f007c02000a80380148052014805200e54804a013004c013004c013004c013004c4c0119c6800e1c6700e005101440510171700460118046011803800e003800e003846)
(.leaf 0x1800604b9dc7671c9c7171b5c697199a80490115c7500f003800e1c7400c1c73490114045011404500c003000c003000c11403800e003800e00380060018006001838006c01b006c01b006c02e00b802e00c0c003f00fc03f00fc03f01400500140050500141c70011dc6f00e4040011c05200e54801f008002a00e0042010804200e003842)
(.leaf 0x60e003d00f5c7e013c04f013c04501153c03d00f403d00f4044011004401100444471f005501540550124038013404d71e96c04e013804e013804e016dc7b01300525b016c05b016c05b016c04c013004c01316dc79012004800c1c78010c043010c043490124049012404900f80480120048012124017001801b006c03000c003000c003030)))
(.branch (.branch (.leaf 0x721804200d003400c403100c403100c51c03b00ec03b00ec047010402e00b802e4700e003800e003800c403100c403100c4e003e00f803e00f804a012804a012804a4a01040410104034720802900e002100d1080420108042010803a00e803a00e803a4200e403900e403900e5c80014804c00cd4803900e403900e403900fc03f0135a5c4d)
(.leaf 0x164059016407201c806f01bc06f01bdc80637235c8c018c069722dc8a01400406d0100027009c02701b406d01b406d01b5b406d01b406d01b4063018c063018c0636d01400500140050014006901a406901a5a406801a006801a006801400500140050687221c7d71ddc5d7125c3d70cdc21702da8049721dc857211c837205c7f015405555)
(.leaf 0x1980660198066019802700d403400e19806b01ac06b01ac06b01ac06b7255c946c01ac06b01ac06b01ac06a01a806c01b1b006a01a806a01a806a016c05b016c05b6a01b406d72480607241c8f72380590165c80540150054015006c01b1c9101b005a6c01b006c01b006c01b003b00ec02e0101b003400d003400e807201c807201c807272)
(.leaf 0x12404901240490124063018c06301798dc9d726c050013403401540550154055660198066727005a013804e013804e01399805f017c05f017c04d013404d013404d5f013805001400500140050014005001414005b7265c98013404d019806601980666600d003400e8040016c05b016c05b016d6c0640190064012c04d013404d013404d64))
(.branch (.leaf 0x1980660198066019803400d003400d19803500d403500d403500e403400840343901240467291ca37289ca0727dc9e016d9803100c403100c40580160058016005858017c05f017c05f011803e015c057015d7c057015c057015c053014c05300f9ca15700f803e00f803e00f8017005002600b4f8053014c053014c053017405d01740445d)
(.leaf 0x19806601980660134057015c057015d98057015c057015c05700e4034008403457015c05e72b004572ac0450114045011578052014804500b00520148052014805252006c03400d00250114045011404501151405a72a404472a00530199ca70135ca66670a0057015c057015c057015c057015d7405a016805a016805a016805a01200485a)
(.leaf 0x1840610184061018405201480520149840520148052014805201ac06b01ac06b6b01ac06b01ac06b01ac05801600580149ac0660198066019805801600580161cb36601040410104041010404d0135cb201056804d013404d013404d016805a015c03e5a014dcb0015005b013406672bdcae72b598053014c053014c0420108042010804253)
(.leaf 0x13404d013404d0124049012404901253403500d403570ac03972f403800d404a4a01000400100040010003d0108042010909cbb72d1cb172a9ca57269c977259c9372019406572e9cb901a006872ddcb672d5ac06501940650194065019406501480646501a806a01ac06b015c057015c03e72e1ac03900e403900e403900cc03300cc03339))
(.branch (.leaf 0x12804a012804a012803b00ec03b00ed280497315cc47301cbf012404700d403562012404901240490124049016005800fd60062730c049730804d0135cc1013804e6201880620188062017005c017005c017188043010c043010c03c00f003c00f003c43013404d013404d01340170098018006d34035007002e007004a012804a00d00344a)
(.leaf 0x1480520148052014805200e40520149480510144051014405101440517335ccc5101440510144051014403500d403500d54404d013404d013404d013404d01340394d7329cc9013804e732004a731c82701515003c00f003c00f004e013804e013804e4e00e403900e403900d403500d403500d4e402000b8015007c04e013804e013804e4e)
(.leaf 0x13404d013404d013404d013404d01293404a735403500d405c017005c017005c5c012804a012804a00c403100c403100c52805c017005c0170056734dcd200f9cd15c015805601580560158051015c057015d5c03e00f8057015c05700d403500d40355700d003400d003400d0024006c01800a8d0047011c047011c047011c047733c05252)
(.leaf 0x13404d013404d01340440110044011134044011003700dc037010803f00b1cdd4400d003400d003400d002a00a802a00a8d1cdb735c04a7359cd473400607339ccb6000f403d736977b0140050736404b736158052014805201480560158056015805656013804e013804e013803200c803200c93804b012c04b012c04b00d003400d00344b))
(.branch (.leaf 0x6001d008803101240490124049012525ce573900587388067017805e017805e67007002e00c001c013004c013004c013130035010c043010c04c013004c0131ce34c00e003800e003800e004b012c04b012d2c04e013804e0138067019c067019c0676701240487381cde0128027010003400e13403800e003800e004601180460135cdf4d)
(.leaf 0xec03b0150054015004d013404d013551ced73b1ceb73a805000dc05001400506301400500140050016005801600580161600580160058016004a012804a012804a58016c05b016c05b012804a012805d018d8c0180074022006c0560158056012804a56013404073a0049739c018006001800a9340400100040010003100c403100c403140)
(.leaf 0x7801d004401101640590164059016565cf5014005073c4040013dcef73b9ce9630165cf473cdcf20100050014005001416404f013c04f013c03600d803600d80364f00d803600d8036013c04f013c04f013d3c04f013c04f013c04c013004c013004c4f014005001400500140050014004773c14004d013404d013404d010404101040414d)
(.leaf 0x13004c013004c0130011009002a0081300400101cfd73f00400119cfb73e80505001000400100040012804a012804a01292804a012804a0128040010004001000404a0118046011804601180450114045011518045011404501140450118046011804646013c04f013c04f013c04f013c04f01313c0590165cf7017004300a802a00a802a5c))))
(.branch (.branch (.branch (.leaf 0x108042010804200f403d00f403d00f50805601580560159c03741404974100305601240490124049012401100a802000752404901240490124049011c04700b80174900f403d00f403d017005c017005201497004f013c04f013c04f7405d000131cff4f012c04f013c01d00d803600d803600d93c03600d803600d8036013004c013004c4c)
(.leaf 0x50001001800800ec03b00ec03b00ecedcc200ec03700dc02b00ac02b00ac02b4300b402d00b402d00b403200c803200c8c804a742dd0873d9ce67385cdc7319cbe670120048012004800e5d0a74240386ead2803a00e803a00e803a011c047012403e49011c047011c047011c018006002a00c51dd077419d037409cfe73e5cf8010c0435c)
(.leaf 0xd803600d803600f003c00f003c00f0f003400d003400d003000c1d1500e40404000c003000c003000c0001002800c0020c003e00f803e00f803000c003000c00303e003801b006001700c003000c00227448e803a00e803a00e803a000400a003800c3a00e802d011804101040400100040010118035743dd0e00ac02b00b402d00b402d43)
(.leaf 0xbc02f00bc02f009402500940250094bc02d747403900e4020008002000800203a00cc03300cc03300e803a00e803a00e8e800e006c018005003100c403100c40313101240490124049012403a00e803a00e92403000c003000c003000c403100c40313100c5d187459d14744dd117441d0d00e11803500d4030745c03000c003000c00303c))
(.branch (.leaf 0xd803c00a9d26010dd257491d213e752803300cc03300cc03e00f803e00f803e3e00c4018011c04a010c047011c047011d2803400d003400d0034009002400c9d233b00c402400ec022748802f00bc02f00bcec00100040010004016005801600580161600dc03700dc03700dc03300cc0334314e8037747dd1e7470039010dd1b746803149)
(.leaf 0x74b9d2d00d002b00d003400d003400d12004601180460118047011c047011c047470120048012004800ac02b00ac02b00ad2003a00e803a00e803e00f803e00f803e3e012002f00d403500d402f00bc02f00bd2002f00bc02f00bc02f00d0038010c0434300d003400d003400d001c00640200040d003500d403500d403500d404000d003840)
(.leaf 0x80020008002000800140050013006480038007c03c00f1d350138047011c04751011804601180460144051014405101454403500d403500d403500e403900e40393974c803b01080420108042010804201090803300f803c00f003500d403500d40353e74c1d2f0115d2c011dd2b74a804974a524046011804601180410104041010404146)
(.leaf 0x74f9d3d00a801c008002b00add3c00bcbc023008c023008c02600980260098026260098026009802600a802a00a802a00a8a802b00ac02b00ac02b00b002c00b002c2c0118046012dd3a74d97e700e003874d14804f013c04f013c03f74e5d3800e5d37520110044011004401100520148052014948044011004401100440080020008002044))
(.branch (.leaf 0xe803a00e803a009802600980260098e802e00b802e00b802e00f803e00e004b4b0099d44750dd427504035750002000a8fc03100c403100c403500d403500d40353500c803200c803200f803e00f803e00f8f80050020019000403f00fc03f00fc03f3f00e403900e403900d803600d803600d8e401d007401d007401d00a802a00a802a2a)
(.leaf 0xf403d00f403d00f400c00380120004f5d4d00d1d4c752c02c00ac02b7529d49360020019003400100d803600d803600d8d8022008802a0078016005801600580162a00640190064019006401d00ac0160058ac025009402500940250098026009802626009c027009c027009c019006401900649dd4700a803100c40310070020004001e3a)
(.leaf 0x7559d3b74cdd3174a1ae3749dd20746549d55754404400b9d4e7521d467515d3f4b00e403900e003800cc03300cdd547548e402e00b802e00b802e00b802e754c0363600b802e00b802e00b803400d003400d0d003400d003400d003400c803200d803636754002f00bc02f00f403d753c03b011d1c02a00b402f00bc02f00bc02f00bc02f2f)
(.leaf 0x79d5e00840210084016008c023008c8c0200080020008001d007401d007401d2000a401b00a402900ac02900a402900a4ac02900a402900a4029756d9156181d5a35006c01b006c01b006c01d007401d0074740260098026009802600d403500d40353500f403d00f403d00f403e00f803e00f8f9d577431cbc7225bf66e01af36b49a8b75))
(.branch (.leaf 0xa402900a402900a402d00b402d00b4b40427594052013804e014805201480525b0074024008c023016c05b016c05b016d6c050758d92800fdd62757dd5d7571d5958016004c01000400100040010004001016002c00b002d00b402d00a9d6100a9d602d00580160058016005802a00a802a00a8a8024009002400900240078026003800d26)
(.leaf 0xe403900e4033008002a00a802a00a8e403400d003400d00340010004002001d3400e803a00e803a00dc03700dc03700dce803700dc03700dc03775ac04200d9d694f00dc03700dc03700dc04d013404275a93c04401100440110044013c04f013c04f4f007401d007401d0074004001000700207403600d803600d804f00b0029759cfab4f)
(.leaf 0xb002800a002800a002c00b002c00b0b1d7575c5d7075b5d6c75a1d6601540555b007401d007401d75d002e75cc02a75c8b8027009c027009c0270010007002001d2700880220088022008802d00b402d00b4b4023008c023008c023005801600580162300b402d00b402d0084021009802c0074b401f0088026006c03675bdd6e00d803639)
(.leaf 0x13804e013804e0150054011804675f95004601180460118046005c017005c0134600cc03300cc03300cc04c013004b012d31d7b6cf403300cc03300c403175e802f4c008c024009003c00ec03b00ec03b00ecf003900e403900e403900bc02f00bc02f3900bc02f00bc02f00bc02c00b002c00b0bc02f00bc02f00bc02f00b002c00b1d772f)))
(.branch (.branch (.leaf 0x14c0537619d847609d817601d76759178053014c053014c0580161d85014805258014805201480520148021008402c005148045760c054013c046011804601180465e011404501140450124049014405e01157802e00d402b00b80460118046011804646011804601180460118051014405101454404901240490115d7f75f5d7c75e5d7854)
(.leaf 0x1540550155d8e014c053014c053014d5403f00fc03f00fc05501540550155d8d55011c047011c047011c023008c02300551c043010c04d762c043762927e01540555c010c0430150058017005c017005c01717004c013004c013004c016805a016805a5a010c043762005500f0053014c053014d5405501540550154053014c053014c05355)
(.leaf 0x12404901200510118046011804601194403f00fc03f00fc03f01200487655d9452012c04b012c04a012004c013004c01313004b012c04b012c04b764dd92010c04352011404501140450114052014805201494804e013804e013804e00fc03f00fc03f4e764004d0155d8f00fc0467631d89014d7004b013804e0138049012404901240494e)
(.leaf 0x16805a016805a016804f013c04f013d6802e00d402b00b004e0151d9d013c04f5c76700540140050014004f013c04f013d70055017005c0170055015405501540555c766805101440400118046011804601195403c00f003c00f003c00f003d0149d995501540550154055015403c00f003c00f15404b012c04b012c04b013dd97013c04651))
(.branch (.leaf 0xec03b7699da50150051014403b768d5003b00ec03b00ec03a00e803a00e803a3b00e1da40144051014c053014c053014d4c05001400500140051014405101440515100b802e00b802e00b8017005c0090024b8046011805d5e7405d009c02e00a80235f014c053014c053014c053014dda0014158053014c053014c0530158056015805656)
(.leaf 0x1640590164059012804a012804a0129640490124049012404976b404676b00374b01200480120046011804b012c04b012d2c0490124049012404900dc03700dc037490124049012404976a804b76a4056011d8003c00f003c00f003c01000460121d99550144051014405101440580160058018180049012403b769c053014dda27685d9f5f)
(.leaf 0x14c04901240490124049012404901254c03a00e403300a003e00dc04500f9db55000bc02f00a801e007804200dddb476c94002a00a8043010c03d76cc05000dc0375000b002c0100045011403700dc03700dd14037013404b012c040009c03800e00404d76c1dab76a1d9e766dd987659d91013d80049014c05376bc03700dc04676b987159)
(.leaf 0xf403d00f404b76f8053015805600fd58012009c02a0074056015805601580565676f004a0128043010c0430125dba76e56004d015805676ec0440110044011004456013004c013004c00f403d00f403d00f53004d013404d013404d00ac02800a80214d0124049012405876e005501540550155600110044017006c03f00fc03f00fc03f3f))
(.branch (.leaf 0x174049012404001100490124049012574049012c04b7714053014c053014c0535a01080420109dc4010c043010c043010d6805a016805a0168041010404101040415a00b803500b802c0111dc2770404f76fd700440110044011004401540590165d6a5901540557700045010c02b00a0026008570012009c01d009005c017005c017005c5c)
(.leaf 0x12c04b0159dce6a816fb012803477315804e013804e013804200d403500a5dcd4e00580160058016005801900640240090900210084021008402100cc03300cc0333300f403d77280434bf1dc9012c04b00f55803d00f403d00f4048012004801200484800f403d7720040010004b012c04b012d58024009002400900560158056015805656)
(.leaf 0x11004401100440110048014c04001014c04e013804e013804e00f403d00f403d4e0118046013004c77500440110048512930046011c04700dc04201080420108042477749dc6770ddbd76dc04e76d804400f575dd1773ddcb015805c771c04901240495d0121dd000f403d010c043010c043010d2803d00f404a00c403d00f403d00f403d4a)
(.leaf 0x12804a01295a7018c063018c063018d8c05a016805a01680560159ddd01000405a015c057015c057015c0550154059014564048776c051012804a01400500140050510120051014405101440510144051014544043010c0480104041012c04b012c04b4b00f803e00f803e00f80467761dd677554c04c013004c013004c0111dd700f803e53))
(.branch (.leaf 0x10805b016c0510164059016405901656c0597794066016005801600580160058660164059016405901600580160058016164050778dde277856d1016405901640596301400500140050017805e0160058016178058016005801600550154055015405558006c01f00d002a01540550154063016d8dddf7778057015c04d013404d013404d63)
(.leaf 0x10804201080420108042010804201313002e00ac02e00b1ded0134059016405959011c047011ddec0118052014805201494803600d803600d803600d804f013c0414f0165dea77a404e013405177a1de46e259c0590164059016405c017005c017005c5c019c067019c0670164059016405901659c053779c059779805c007002700c401c66)
(.leaf 0x14c053014c053013404d013404d01354c02200880220088022015005401100445401100440110044011004f013c03600d53c04e77cc04a5d2804a012804a012804a4e012804b012c04b012804a012804a01292c02100a801a008c0400100040010004040011c047011c047011c040010004001011ddef77b9deb778004d77700577769dd967)
(.leaf 0x77f804d013404d77f404c77f1ae30129540400100040010004c013004c013004c4c0044011004c021013404d013404d01353405101440510144051015405501540555577e9df877d004077c8047011ddf101055003b00ec03b00ec0460119df9012803f4a01180460118046011804a012804a012928047011c04077dc03b00eddf677d403b54)))
(.branch (.branch (.leaf 0xdc03700dc03700c403100c403100c4dc032781404b012c049012404901240494b008c023008c0230088022008802200888de037809e0100d9e00010c04350b9dff55013804b00ec03b00fc03f00fc03f00fd3803f00fc0450108045011404501000274500d803600d803600b802e00b802e00b8d80250094025009403300cc03300cc03333)
(.leaf 0xf80527839e0c782de09014105300e55c0520148052783405001400500140050520148052014805201400500140050014148027005801d00380500140050014005050010c043010c043012804a015c05778295c057015c057015c0570030020008001e570148052014805201480400100040010148037781c03000c002b781804c01040414c)
(.leaf 0xe003800e003800e004e013804e013938057015c057015c0570048012004801657012c04b012de14784804c013804e0139640400100040010004001000510145e135901640590164059016405201480520149640510144051014404c013004c013004c51013004c013004c0130045011542878413c04f013c04f013c04f012c04b012c04b4f)
(.leaf 0x164059012804a0180060018006001818001600800190098057015c057015c0575701100440111e1c7865e157845e0f00f970040786c0460118046011804500b5e1a480118046011804601180460120046011920027009c027009c027005801600580162701180460119e18014005c015c05778597004601180460118046011804600e1e174e))
(.branch (.leaf 0x154055015405501540550155e2601757405501540550154055011004401100445501580560158056015804401100440111580440110044011005601580560158056560148047788804b012c04b012c04b012d48050014005100e004b012c04b012c04b51012c04b012c04b012c049012404901252de1f0164059015de1e005c019009402c60)
(.leaf 0x10c043010c0430111e2e78b403e00f93403e00f803e00f803e010804d01200484d00fc03f00fc03f00fc017006402c00b8fc05a016805a017804a012804a01080465e012004878a9e240121e2378840587881800480120048012004578a5e28789de255d01140450114045011404f013c04800bd3c048012004801200480058016009002448)
(.leaf 0xd402b00b802c00c003578d80495ae52403900e403900e403900d003400e9e354000ec03b00e802e78d00400100040010100002000800200200400100040010004040011003478c9e30012804a012804a01292c027010003678c404b012c04b012c04b4b00d003400d003400f003c00f003c00f0f003400d003400d003f00fc03f00fc03f3f)
(.leaf 0xe003800f003c74d404e013804e01394403500d403500d4035010404101040414100dc037011403e78f00470105e3900f94002d00a0028006c04200dc05078ede3a5000dc04d012c04b5dd8040010004001013403700dc03700dc0370014005004c00c37007001e006c012002c03400e004300e50de3778cde2f78b1e2b7875e087811dfb60))
(.branch (.leaf 0xb4028006c01e013404d013404d01293404c013004c0130041010404101040414c013404d013404d0168049012404100a16804e013804e013804e015405501540555501340417909e417901e3f012c03f78f96802d00a001b007805a016805a016805a5a016805a016805a01540550154055015568055015405501540510144051014405155)
(.leaf 0x12804a012804a0158056015804801215804f013c055015405d015805601580565d45f40440110044011003300c402500c530047011c04700f9e4b00f005501540495500ac024006401a00f003c00f003c00f0f1e49791de467914058708805579100555a01140450114049792003c00f003c00f13c04f013c04f013c04f006c01a00a00264f)
(.leaf 0x1600580160058013404a7959e54794d8c03400d003400d003401600597955ae3630134063018c063018c063018c063018d8c05d017405d017405d015c057015c0575d015c057015c057015c044011004401295c0487945e500181e4e015804b7935e4c61012c04b012c04b012804a012804a01292c04a793c06101840610184061018406161)
(.leaf 0x16805a016805a016805a016805d79797405d017405d017405d016805a016805a5d7971e575e01e52017de4a790d2c278f594065796c057015c0577969e590151e5865016805a012c04b015c057015c057015d68057015c057015c0570148052012c03257014405101440510144054015005401515004e013804e013804e00ec03b00ec03b4e))
(.branch (.leaf 0x11c047011c04701240490124049012525e657991e620160058011c0410134034660190064019806600d4035013804e0139980526130061798c05d018406101840616401900640190064017405d017405d01759004d013404d01340580160058016005858798005a797c05a0168058018406101858405901640590164041016805a016805a5a)
(.leaf 0xd003400d00340134049012404901253403900e403900e403900c803e009402b3e00d1e6c011804d00d0050014005001414003400d003400d1e6b00c403700f9e6a42008c023008c023008c02400900240090900420108042010804200e403900e403942013404d013404d013404d0134043010d35e6700e00340134049012c064019006464)
(.leaf 0x13404d013404d010c043010c043010d34058016005801440540150054015005458012004b0114044011c04779d004000d52c0460118046011804600c803e00ac0284679c8050012c04179c1e6f00f803e79b968041010404101040410105e71013520d5a01040410104041010404501140450115140420108042010804200d003400d003442)
(.leaf 0x1600580160058016002900a402900796003400d003400d003479f5e7c79ec04964012c04b012c04b012c0640190064019190064019006401900640108042016c05b640164059016405901640490124049012565e7979e1e760144057015c057015c0576d01a806a01a806a01b406d01b406d01b5b404079dc057015c0420108042010804257)))
(.branch (.branch (.leaf 0x16c05b016de860160058016003f00996c057015c0577a14042010804200a40295700a402900a40290104041010404101050405069f804d013404d0110049012404f50013c04f013de820169e817a0107e79fd68041010404101040400100055015405555016805a016805a01680490124049012568049012404901240490140050014005050)
(.leaf 0x1000400100040010003700dde8e00e9100440110044011004400d803600d803644010004001000400100047011c047011d1c0412edc03a01040410104041010404141007c028009802800b802e00b802e00b8b804101040410104041010c03900a802b437a21e7a79d5e7379b5e6979a1e667985b405b7a1de847a0c04d012de7e018806464)
(.leaf 0x11404501140450101e96012c04201096005801600580160058004c010004001058015805601580450104051013d9247a515804201080420105e930104041010404142007c01d003c02801040410104041010505e910149e907a31e8b01040417a2805454012c04b012c04b013004b012c04b012d300410104041010402f00bc02f7a3de8d47)
(.leaf 0x13c04f013c04f013c03600d803600d93de9d01380520149e99011c04d00f80345a013804e013804e01500547a71e9b7a696805401500540150054015405501540555501540550154055015405a016947401556805501540550154055013804e013804e5501480520148052013804e013804e0139480457a5c04201080420144051014405158))
(.branch (.leaf 0x19dea6016805a013804e01380497a959c067019c067019c05a016805a016805a6701240490124049012403500d403500d52405b016c04200d405b016c05b016c05b5b017405d017405d0174058011004401117405801600580160058013c04f013c04f58013c04f013c04f013c04100bc02800b53c05101440510144051013c04f013de9f51)
(.leaf 0x10404100cc03200a802a7ab8038010d0c0160058016005801600e003800e00383800fc03600d803600d803600d803600d8fc047011c047011c02a010c0380105eab4700bc02f00bc02f00bc0230098016007cbc047011c047011c047012804a013404d4d013404d013404d013404100bc02d00d535ea70185ea4016dea30161ea2013dea167)
(.leaf 0x121eb601200487ad4041010403700dd3c04f013c04f013c03300dc04801200484f00d004100d403701200480120048012121eb37ac9eb07ab00417aa9ea9014c05158015404e013804e013804e012804a01295404a012804a0129c727ac404f013004858016005801600580160023005801f005561eaf7ab404f01440510144051014405151)
(.leaf 0xd004100dc02801900640190064012d900580160058016005201480520148052580191ebc7aedeba0131eb90141eb80185a40520194065019406501940650194065650194065019406500e003800e003800e194034010403500a003300cc03300cc0334101a406901a406901a406901a40660135a4050014005001400500184061018406161))
(.branch (.leaf 0x7b18067019c067019c067019c067019d9c06501940650194067019c067019c0676701840610184061017405d017405d7b118405d017405d017405d007c02000e00355d0198066019806601980657b08063018dcc07301cc07301cc073018c063018c063737b000527afc0677af8064019006401919c064019005201480520148052014805264)
(.leaf 0x7b39eb4017dea87a81e9e7a61e957a49cdecd7b25ec77b140667b0dec17af5eb77300e00510144051010decc7b2c05223654804e013804e013804e007c03800d402f4e013804e00d40387b28052014805201494803800e003800e003700dc03700dc0373801a806a019005101a40697b200500141a806901a406901a4069007c02000d402f69)
(.leaf 0xd0034010403e7b5802800a002800a10403100c403100c402800a002800a0028310104041010402800bc02f00bc02f00bd0402f00bc02f00bc02800a002800a00282f00dc03700dc03700dc03800e003800e0e0043010c04300f9ed1010c03d7565ed04300f803e00f803e00d403500d403500d4f803e00f803e00f803e00e003800e00383e)
(.leaf 0x12c04b012c04b00bc02f00bc02f00bd2c02e00b802e00b802e00bc0310101edd4000e403900e403900e4027009c027009ce4047011c047011c04700f003601040414700e403900e403900e403a00e803a00e8e80287b640387b55ed47b4c041010c0434300a00367b6004100f803e00d1ed700a1040400100040010003e00f803e00f803e40))
(.branch (.leaf 0x190064187005a0169ee67b9406401999805a016805a016805a019006401900646401900640190064019003e00f804100a1900660199ee3018c05a013c0500140050730198066019806601980667b8807301c1cc07301cc07301cc07300d003400f803173010403900e8041016805a016805a016968056012dedf00bc02f7b79edc0101edb56)
(.leaf 0x13c04f013c04f013c0520148052014948059016405901640590164059016404f597bb1eeb01a006801a006801a006801a1a004f013c04f013c05c017005c017005c5c017005c017005c010c043010c043010d71ee97ba1ee77b91ee10151ee07b69ed273015c057015c05701c007001c007001c1c007001c007001c0057015c057015c05770)
(.leaf 0x195ef601a006801a006601ac0610149ac04100e8041010406901a406901a40696901b006c01ac06b01ac05a016805a0169b00450105ef301040417bc40417bc007373010c0430135ef2011c047011c047011d3403700dc03700dc042010804201080424201040410134043010c049012404901253404b012c04b012c04b013deef7bb9eed68)
(.leaf 0x194065019406501940657bf9efd0195940650194065019404c013804e013804e65013804e013804e013803c00d8033010539efb7be9ef901ac0610184061017def873019406501940650184061018406101859407301cc05a010405a016805a016805a73016805a016805a01ac06b01ac06b01adac05f017c05f017c05f00f003600cc0335f))))
(.branch (.branch (.branch (.leaf 0x1b006c01b006c01b0053014c053014db00600180060019406501e407901bc06f79018806201880620188060018006001818804f013c04f013c04f00bc02f00bc0444f7c080680195eff7bf0041013403e00d1cc03900e80410105f017c0006801a00686e01b806e01b806e01b803600cc0330105b804b012c06401900640190064019006464)
(.leaf 0x18806a01a806a01a806c01b006c01b1b005201adf0d7c2df097c2006101840687001ac06b01ac06b01a40697c300690141ac06901a406901a40690080039008003669017805e017805e017805e7c2806801a1a005e017805e017805e01a006801a00686801a406901c007001c007001c007001c1c006c01b006c01b006c01b1f0701b00536c)
(.leaf 0x1800600180060018005b016c05b016d8005b016c05b016c05b014c053014c0535b7c51f13012002f0120048012004801218405b016c05b016c06101840610184061610184061018406100bc02f00bc02f00bd8404801200480121f1101a1f107c3c06c6c013c04f013c04f013c066019806601999806801a006801a006800b802f00f804068)
(.leaf 0x1a406901a405b016c06901a406901a5a406801d9f1d7c7005d01a006801a005b7600dc03700bc03a01d807601d807601d9d807601d807601d805b01d0074016c0447601740600180060018402f00bc02f011d8406001b006c01b006c01b006c01b006c6c7c61f157c49f0e7c180627c140607c11e4060018006001800600181f177c5805360))
(.branch (.leaf 0x1c807201c807201c806801a006801a1c9f257b3de897975e3877c1dd376c5d87790185f247c8df197c0def77bd5ef47ba9e406101840610184060018006001800606101840617c89f217c7c0697c79f1b7c69d8061018406101840590164059018c063637c8006b0184061016405901640590165ac0520148052014806b01ac06b01ac06b6b)
(.leaf 0x1a006801a006801a006801e40797cb9e407901e407901e40790180060018006079019806601f807e01fc037012c04b0101fc07901e407d01f407d01f407d01f407d7d0108037014003701f407d01f407d01f5f406801a006801a806a01a806a01a9f297201a006801a1f2801c8037013404b012dc80650194065019407201c807201c807272)
(.leaf 0x114045011404501c807201c805963f9c807201c807201c807701dc07701dc0777702080820208082020807f7cd007c01f20807c01f0063018c05001f007c01f007c7c7cc805c017405d017405d017405d0175a006801a006801a005c017005c017005c6801a5f307cb1f2b7ca805901a806a7c9dfc06901a406601a1f2f7cb407901e40667f)
(.leaf 0x1b406d01d005b019c067019c067019dd0064015c0610184061018406101a406969017005c7cf1f3b01bdf387cd5f3301760804200dc04d00dc07501d407501d40757501d406c01b006801580607ce806f7ce5d40600180060018006001bc06f01bc06f6f01bc06f01bc06f01bc05601580560159bc05e0179f377cd807701a406901a406977))
(.branch (.leaf 0x1180467d180460118046011804601191802d00b402d00b404601180460118046460118046011804600bc02a00f9f44010d1802b00ac02b00ac02b010c043010c043437d09f417cfc067019c067019c067019dd0037014004d00dc06901a406901a40696901a406901a4069016c05b016df4001b1b0053014c053014c053014c05301b006c6c)
(.leaf 0x5802f005801600c403100c403100c4c402f00f403d7d340410105f4c7d2df4a57005801600bc02a00f803e00f803e00f8f804101040410104041010404100d80284100bc02f00bc02f00bc0420108042010908057015c057015df49015c057015c0575700400100040029015c057015c057015d5df477d1405200e4039017005c017005c5c)
(.leaf 0x1140450114045011403700dc03700dd1404a012804a012804a0040005006c0104a013404d013404d01000400100040010134048012004801200484f85f5301000414800cc03300cc03300cc040010004001010003f01040417d456160104041010404141005802f005801601040410104041010504044011004400c5f4f00d403500d403544)
(.leaf 0x1040410105f5e014805201480527d754804101040410104052014805201480525200f803e00f803e00f801f00740150050f802f7d6c03b011402f00e803a00e803a4500d803600d803600c003000c003000c0d803e00f803e00f803e00bc02a007801e3e01080377d61f557bc9f540185f527d4184016005802900a9f570141f5600dc03750))
(.branch (.leaf 0xac02b00ac02b00a002800a002800a0ac02e00b802e00b802e00bc02f00bc02f2f01040410104041010401f0074014008105f637d880420109f61011003500adf60460118046011804600b402d01180460119180460118046011802f00bc02f00bc02f46010804201080420108044011004401111002f00bc02f00bc02f00a802a00a802a2f)
(.leaf 0x110044011004100dc03700dc02f7d81100410104043010df6d22fd0f97dac056567db00500128044011004d013404d01354000e007001c009004d00dc03700dc0374d013804e013804e0138017009001600bd380517da5f647d7df5c7d69f597d39f48617da1f67316802f7d980477d9404601191c03500d403500d402900ac02b00ac02b35)
(.leaf 0xe403900e403901140450114045011514045013c04f5f540480120048010402f4f01180460118046013004c013004c01313002900b0029009c05500f003c00f003c55012c04b012c04b012c04d013404d011935f717da805c01400507d0df3e7cf5f31827dc1f6f7db8061016c05b016c05b016d8403e012c04b012c04b0158056014804456)
(.leaf 0x141f7e01380537df5f7c0179f7a7de5780570150058015403500d404e013804e5800ac03e009402c011c047011c04501151c05901640597dec051014804201080425b016405901640590164059016c05b01456c042010805b016c05b016805a016805a5b7de1f767dd5f74012c04b012df7301495403900e5f7701140450114045011404545)))
(.branch (.branch (.leaf 0xf803e00f803e00f802500940250094f9f85018c057015c057019c067019c0677000c8032009402501c007001b806e01b9c00640190057015c05700f803e00f803e6400f804f0154055013404d012c03e00f95404274c00410105f81010df806125dac500114045011404500f803e00f803e00f914050014005001400500120048012004850)
(.leaf 0x1080370135ef201080420108042010935f8d016df8c7e2df890121f8800f9f875b01080420108042014005001400500141400420108042010803800e00380108042420131f8a0140050013404d013404d01354004c013004c01300500140050014005050015c057015c057015c044011004401215c03e00f803e00f803e00c803200c80323e)
(.leaf 0x108042010804201080540150054015150054015005401500540158056015805656013004c013004c0130029006402200753004b012c04b012c04b7e4d20d7e480545a0104041013804e013805a016805a01696804101040410104041012c04b00f403d4b466df907e3df8e01a1f867e11f8300f9c002b009402c00b003700dc03700dc03737)
(.leaf 0x118046015003b00ec03b00ec03b00ed5002c00b004501140450118046013004d4d013404d013404d013404d01340490125340490124049012404900a40190074026497e69f9900fc03f013c04f013c04f013d3c0450114045011404001000400100040450100040010004000fc03f00fc03f00fd0003f00fc03f569df977e580560159f9558))
(.branch (.leaf 0x7e99fa47e85f9b7e6005d01400507e517403e009402c00b1fa5012c04b012c04b5b016c05b016c05b016c019008801d00996c04b012c04b012c043010dfa37e89c104b010c043010c043010c045011404500fd1403f00fc03f00fc03f011c047011c047470125fa07e7c03b7e79f9d7e7003600f950046011804601180480120048012004848)
(.leaf 0x17c05f01a805100e003800e003800e1a803a7eb403e00f803e01580506b10050560094025009402500d403500d403500d4d5fab01240497ea804901240490124049500140050014005000e803a00e803a00e94003800e002400c00490124049012404949016405901640597ea001f00e003600958803800e0024007c0620188062018806262)
(.leaf 0x7ed9fb5013804e013c04f013c0467ed15c04a012804a0128057014c053014c05357014c053014c053013804e013804e01394c043010c043010c043012004801200364800f803e00f803e00f803e011804600f919fb17ec1faf0144038011404500e00386a01440510144051014c053014c053014d4c038009001f00c0053014c053017c05f5f)
(.leaf 0x13404d013404d01340660198066019999fbd019406501300490160058016005865018c063018c0630128063018c0637ef18c063018c063018c063013404d013404d630160058013c04f018801f00e002500e18803700dc0450140057015c057015c057570139fb87eddfb301a9fb27eb9fac7ea5a804b012c04b012c03a00d4040010803e4b))
(.branch (.leaf 0x17405d017405d017406a01a806a01a9a805c017005c017005c014804000e40385c016c05b01a1fc47f09fbe7eec053014da00590165fc3014c053014c053014c053590164059016405900e803a00e803a00e964053014c053014c053014c0537f05fc066014c053014c053014c065019406501959406501940650194065013404d7efc06666)
(.leaf 0x13404d7f39ad07f3005b7f25fc60145a805b016c05b016c05b016c05b0109fcd5b00e003800e003800e003600d803600d8e1fcb7f2805b016c05b016c05b016c05b5f00a403800a801f017c05f017c05f017d7c046014805201480520148052014805252016c05b016c05b016dfc8017005d7f1da805b016c05b016c05b017005c017005c5c)
(.leaf 0x13c04f013c04f013c045011404501153c045011404501140450104041010403d457f51fcf7f15fba7ee5fa77e45f827dfdc00427f4dfd000e00510144051014405151010804201080427f49fd100d402d7f351804001000400100040011804601180464601180460118046011804101040410105180410104041010404d013404d013404d4d)
(.leaf 0x1640590164050014005001400500141640510144051014405100a0028007c015510144051014405101440600171fdc01658005c017005c017005c016405901640595c01440510144051013404d014005001194402c00d802c0114047011c0410119fd94701180460118046011802800a002e007d18045011404b012c04b0154055015405555))
(.branch (.leaf 0x1580560158056015801300a402400915805a7f95fe47f6dfda7f61fd77f5805860016805a01040360114045011404501156804501140450115fe37f89fde7f74059600108042010804201080420108042013d3dfe17f800597f7c040016c05b016c05b5b013c04f013c04f0164059016405901656401d007c02e009c0590164059016405959)
(.leaf 0x1ac06b017805e017804e013804e0139ac04e019c067019c067019c067019c06767017405d017805e0178047011c047011d780457fadfe90158056015005401500545c010c04301080560108042016c05b7fa96c05b016c05b016c05b016405901640595b0171fe8010c04301580567f9c05601597005c017005c0170059016405901640595c)
(.leaf 0x14c053014c053014c022008802200b54c02c00d802c00b805f0118046011805c5f017dff401640590118046011804601197c05f01640590165ff3010005901640595f00b402d00b402d00b4027009c027009cb4053014c0450114045017805e017805e5e017805e017805e0179ff07fbdfee0175ac05e017805e017805e01a806a01a806a6a)
(.leaf 0x1140450114045011402c00b002c00b11403d013004c013004c013004c013004c4c017405d017405d0175ffc7fec0547fe97c05d017405d017405d013c04f013c04f5d013c04f01140450114024006802d00b53c05401500547fe5ff8014c053014c0465f01500540150054017c05f017c05f017d7c02b00ac01d008805c017005c014dff75c)))
(.branch (.branch (.leaf 0x12a006017005c017005c017005c01717004a012804a012805101440510144051510188062018a004013c06201880620189a005b016c068800c05f017c05f017c05f6801a006801a0068016405901640590165a20017ff9ffd7fd9ff57fc9ff17fb5fec6b0158052800004900ec04501140457ffd58052014805201480490124049012404952)
(.leaf 0xec03b013c04f013c04f013c04f013d3c04f013c04f013c04f004c013004c0134f010404100f803e01140450114045011514057015c057015c057013804f011c03657011804680280418024059010200801296804c013005a771002800a002800a00285a00c003000c003000a002800a002800a0c0040010004001000400124049012404949)
(.leaf 0xcc03300cc03300cc03300d003400d8d8023008e015804c70200dc03700dc0373c00580160058016006802080500160058bc02f00bc02f00bc02f000400100280082f00a402500f002300ac02b00ac02b00acf003f00fc03f00fc03900e403900e40393f0114045804200d011600c73ea00b801d7005001400500140054803e00e00ec03b54)
(.leaf 0x7a01e007201d005601c00b0029008cb00250088026008c003000c01c007001c26007801e007c01000600210054015005484027009c02700a401f008001000400102900bc02f00a801e0108037014201a806140037806404b012d72c009c03800e00404d00dc03700d0036011c04d011c04700d13403200cc033805c0330014005004c00c36))
(.branch (.leaf 0x7c03800da02600ae0250096022807cf801c0070025007003800e0024007c03038007401d007a02400da02300c80250094f801e00a40100078025005800c003000c2900f80310094025009403500d403500d4f801a808401c00660200014005004c01e2c006801a009002200b002c00b002c004cb00190064019006400d0078010007801e1e)
(.leaf 0x5c023008c02300f003c00f003c00f0f003200c803200c802f00bc02f00bc02f3200e003800e0038006001800600180060e001a006801a0068017005c017005c0171a001400a0038005005801600580160058580210084023005801f008402100840212380a0037809e01b805803900dc037012140020007801e00bc026007801e008801f2f)
(.leaf 0xcc03300cc03300cc04c013004c01313004300dc03780d403700f004080d20304300a802a00a802a00a002800a002800a0a801e00dc03700ca03380c801e80c401e3700dc03700dc037007801e007801e0078dc01c007001c007001c009001a006801624005801600580160058017005c017005c5e02f80ba02d80b202b80a802300880223c)
(.leaf 0x6801a006801a006801c007001c00707001e007801e80f401e00a002880f203b410014005002001a005c017005c017005c6801a006801a006801a00a002800a00282801040410104041010402a00a802a00a90403400c803400ea03900ac03380e20374c0014005002000f00a002800a002800a0a001a006801a006801a00f803e00f803e3e))
(.branch (.leaf 0x940250094025009402d00b402d00b4b402500940250094025007001c007001c2500d803600d803600d801e007801e0078d8026007801e810c0290090024009002429007801e007801e0058016005801600587802d00e8024810604080fc01e007801e3a00cc03300cc03300bc02f00bc02f00bccc0240090024009001a006801a006801a24)
(.leaf 0x5c017005c017007801e007801e007878023008c023005e04d0038009002c00529007801e007801e00a402900a402900a4a4025812c03a00ce04a00b802e00b802e3a00a002800a002800c803200c803200c8c80010004001000403100c403100c40313100a0027008a04800cc02f81180240078cc01d007401d007402a008c01600860472d)
(.leaf 0x9003100f605600e003800e003800e0f403100c403100c403400d003400d003434009c020008a0338152052814204e8130e803000c003000c00300058016005a05330005801600580160058022008802200888802200880220088022006801c00b20512c00840210084021008402b00ac02b00acac025813c01e00780160064019006401925)
(.leaf 0xb402b00b802d00cc03300a801a0068cc035817402d00c403200c403100c40313500c403200c803200b802e00c402d00b4ca05b80da029804805080460058009fe66b816a05781560498116044810a03e80e932059007801e0078022008802200ca0583b00a4029009402400bc02f00bc02f00bcbc03b00ec03b00ec03b00bc02f00bc02f3b))
(.branch (.leaf 0x9c035010003400e2066819402b00fd1001f007c030008803400d4036011003544008802200ec03a819003100d803b0088ec02f00a4026818c02000cc031009802a34008802600d002c00b002200800200080d003300a8024008c01e818606000ada8c3d007402600a0027008c02c007402700b4b4027009c02c817d76e00c605e009c0273c)
(.leaf 0x9002400a003300b802e00b80240090ce06d010606c81a803400b803500b802c4d00bc02f5ca4047010403900e804101051c01c0078012002c03400e0eb25c9206b4d009c027009c03900d403200b002c00b0e606981a002500a001e006c03200d002f3b00a40290078028006c01900c803000c8c803b00940260094025009402500940253b)
(.leaf 0x84021008402100a400100040010004a403200c802600980260098034009c01b3400c80190064019003800e003800d0098c8029009401b0088022008801b00240092900a002c00ac013007802600840315cd4d607181c206f00a40290080028008802237007801e007801e007c01f007c03400dcdc02a00c4027009400c001801e007801e31)
(.leaf 0x2c00b004207e0090013003000b002c900140050014005000f003c015005801b1b003c026009802500940250094025009498025009401d0084021008c02381ec03131008c023008c023008c03000c401f007cc607981d402600c2074007402d5cf00323e007c01f81e002181de07600a402700a8d001f007c01f007c01f007c01f006c02323)))
(.branch (.branch (.leaf 0xd403300a002600fc01c0048003003cfc0260088035009002800a2085821208341009802600fc03f00fc04100fc03300cd0403300cc02800a002800a002800d00353500d403800d403500cc01c00480030034e001d820401c81fe07d008e07c5cf80223b002800c0018005008002000820800088ac02b00ac02b00ac02b00a001200880222b)
(.leaf 0xf00410104042011002b00ac02b00ad1003a00e803a00e803a010803c00d803642007c03800cc03300cc02a00a802c00b0e208b822a089008801c0070020007001e3500d402d00b402d00b402900a002800a0d401c008002000cc01d007401d00b002c33007002c00b001c007001d009802700b4b401c007001c00700260098036821c0333f)
(.leaf 0x14005004c00b0108042010804201090a095824208c8222086820a07a81ce0724e007801b004800b8250eb9011004701193803b00f2093824a0910048003003400f47008c023008c02300c803200c803200c8c802a00a8043010c047011c04700b804647011804400e4044011c04700f0043010d1c043011208f00ac03300ea08e823402c44)
(.leaf 0x108042010804200d403582780350139380200080020008002000d403500d403535010402c00fc0403b3c03f012403e00c12404b012c04b012c03700dc045826e0994b826803d00e003200c803c00f003c00f0f403200c803200c803a00e803a00e803a3a01100440112098825c01e007801f00791c03600d803600d8047011c047011c04747))
(.branch (.leaf 0xbc02f00bc02f00bc03900e403900e4e40440110044011004400e803800e1aa644011c04f011404000e401e007801e00793c02a00a802a00a802a00a802a828e0a243010004001000400100042010804201090a0a1010403300cc033010004001000404300cc03300cc033010c043010c043010d0e09f8274038012c044011004401100444e)
(.leaf 0xe003800e003800e002c00b002c00b0e003400d003400d003482b402f008c0383c00900240090024009002300b803c008cf003882ac7dc00dc038829a0a50fea0a44f00e20aa00b002600ea0a90120037829d2002f00b803900a002c00b002c00b002c390114047011c04182a0006004c01400151c03b00ec03b00ec02e00b802e00b802e3b)
(.leaf 0xcc0330118047338002b00ac02b00ad1c02b00ac02b00ac02b00ac02b82d60b43d007801e007801e007803d00f403d00f4f403600d803600d803600e403900e40393982ca0b182b20a0827209681ba06781894003900e403900e403700dc03700dc0373900dc04500f805001120b082be0ae00d540045013404100d0042007801f007801e4d)
(.leaf 0xa802a00a802a008c023008c023008ca802f00bc02f00bc02f008402100840212f00e003800e003c01460bc82de0b609114401f007c02c82ee0ba82e003800cc01f38009c027009c02700d803600d803600d8d803600d803600d801d00ac03600da0b93600b402d00b402d00b400100040010010b403600d803600d803600b402d00b402d36))
(.branch (.leaf 0x1140450114045011c047011c047011d1e0c5831003382fc02500c403100e60be4500f003c00f003c00ec03900e403300bcf003800e20c383060c000dd8dd00880224500de0c200b004500d403500d403500d51403700dc03700dc02c00b002c00b002c3700d803600d803600e403900e403900e4e403300cc03300cc03300d803600d803636)
(.leaf 0x1500540150054013804e013804e01395003b00ec03b83360cc013c04f00f20cb5100e940f014404b012c04b012c04b012d4404b012c04b012c04f013c04f013c04f4f00f003c00f003c00f003c00f003c83291003a00e803a00e803a011004401100444483220c7831803700de0bd013403800e14403300cc03300cc04b012c04b012c04b4b)
(.leaf 0xd802f00e804200a402200c002a83590803000c003000c003000b002c00b002c30835003900da0d3834a0d183380443e79500460118046011803900e403900e40394600cc03300cc03300ec03b00ec03b00ecec01700300100024047011c047011c0474701260d001520cf013804801200480121500510144051014403b00ec03b00ec03b51)
(.leaf 0xc003c012403d008003900e402f00bd24027009c027009c02700a802a00a802a2a008c02300b60dc00e803e00a60db8368f803100c403100c403c00f003c00f003c3c00a402900a402900a403900e403900e4e403c00aa0d9008e0d800d003400d00343c00f003c00f003c005801600580160058f000c0004001001c0160058016005801616))
(.branch (.leaf 0x12c04b012c04b0144051014405101454404c013004c013003800e003800e00384c009801e007801f0080020008002000809802600c60e300d20e2746a0e000ca0de4900d003400d003400e803a00e803a00e8e802c00b002c00b002c00b002c009e0e12c008802200880220088001000400800088803000c0030837c03000b802e00b802e49)
(.leaf 0xec03b00ec03b00d003400d003400d0ec03800e003800e003883b404200d802c4500b402d00b402d00b4045011404501151402f00bc02f00bc02f009802600980262f00fc03b00dc03d75b403700dc04683a91803f00fc03f00fc03f0104041010404141012804583a20e5007e0e483760d783555004a012e0e7839802f00bc02f00bc02f51)
(.leaf 0xa402900a60f600f003c00f003c00f0f002900a402900a403700dc03700dc0373700d403500d403500d402b008c02683d0d402600980260098026006c01b006c01b26009801e008801f25a803700d20f200a8e403900e403900e403900d003400d00343900bc02f00bc02f00a802a00a802a00a8bc03d00f403d00f403f00fc03f00fc03f3f)
(.leaf 0x13c04f013c04f013c0100040014006d3e0fd83f20fb83e806183e60eb83a60c96100dc04500f805001400500140050014140046012404d00d004f013c04f013c04f4f01200480120048012c04b012c04b012d2c0480120048012004f013c04f013c04f4f83e20f383c60f083be0ee00f003b83b11403600dc03783dc03600d803001020f540)))))

private def headBlock4 : PackedTable := (.branch (.branch (.branch (.branch (.leaf 0x9002400cc025016805a016805a016968057015c057015c057015c057015c041578410056840c0540108042010804201096805a016805a0168056015805601580565a01580560158056015005401500540151580428404046639610000e803900cc0284f0108042010804200f803e00f803e00f90802800dc03300a004f013c04f013e0ff4f)
(.leaf 0x16c05b016c05b016c013004c02c00a56c046011804601180460108042010804246016c05b016c05b015e10c842c04184296c04801200480120048016805a016805a5a016805a016805a016802800a002800a16803700dc03700dc037004c01300b002c37842005a016a107771005b016c05b01096c050014005001400490124049012404950)
(.leaf 0x15005401500540150054015211684557c05401500540150054017c05f017c05f5f017c05f017c05f017c046017c05f017d7c0450116113844a10d015805684261065e00a003700a001e017805e017805e01797805e017805e8444042016a110843e10e5e017805e017805e0114045011404501157805a0168046011802d012404901240495a)
(.leaf 0x16c05b016c05b0110044011004401116c0410104041010404100a002800a00284100dc03700dc03700dc02c00b002c00b0dc05a016805a016805a016805a016a11b5a015c057015c057015c018006003100c55c04b018c0638464644012c041846005464009402500dc02d0190064019006401919003700dc03700dc0370150054015005454))
(.branch (.leaf 0x14c053014c053016805a01440510145680440110044011004f013c04f01061254f010404101040410104024009002400a10404a012a123848611c015c069846a1176901140450114045012804a012a122018d8c04a012804a012804a017c05f017c05f5f848005d017611f0160058847803f84758c063018c063018c05c017005c017005c63)
(.leaf 0x1100440110044011005d017405d01757405a016805a016805a013612d015803e5a01580560158056015803e00f803e00f958057015c057015c057010804201080425701640590166129016402500c403700e56405001400500166129016405901640595900f80280094027016405901640590165640560158056849e1260d9404d013404d5a)
(.leaf 0x17405d017405d017405d017405d84d97405401500540150054016805a016805a5a012004d017101684d212e84b212b84a9c2133019613284c4063017612f017405d7000a0025009c02701940650194065019594057015c057015c06801a006801a00686801a006801a006801a807084c00570129c007001c007001c0070012804a012804a70)
(.leaf 0x170066019806684fa13d84f005000dda4050014005001400500198066019806666019806601a406901a402a007801e0079a406901a406901a40690140050014005069010c04384e9eeb017005984e405d01757403900e403900e405c017005c017005c5c013404d013404d013405d017405d01757405d017405d017405d009403100f80395d))
(.branch (.leaf 0xf403d00f403d00f405c017005c017170043017214585100590164059013404d5c017005c017005c017005c017005c010d70012004802a00ac043010c043010c043438508057013403e8504053014c05201757404d013404d0134057015c057015c05757004801200a802a00dc03700dc03700dcdc05c84fc050014213b0176138017613769)
(.leaf 0x12c04b012c04b012c0540150054015150045853614c852c0440112147851a14363015c057015c057013c04f013c04f013d5c04f013c04f013c04a012804a012804a4f018c063018c0630158056015a14a85218c0560158056015805600c4024852403d5600900240090024009003d00f403d00f4f403d00f403d00f403d0060025009401d3d)
(.leaf 0x120048012004801400490120037007940044011003800e003800e003800e00384400e803a00e803a00fc03f00fc03f00fcfc03800e003c00f0051013804e013804e51854a14e850213584a212484521058409c0055015405501540550156151854005456015405501540550154047011c047011d5405401500540150054015804b853c05456)
(.leaf 0x108042010c04900f403d00f403d00f52404101040410104041010404100f615d4100f403d00f403d00f402400900240090f403d00f403d00f403d00bc047856c03a4700b802e00b802e00b8047011c047011d1c053014c053014c053013404d013404d53856215501140450116154012c03f010544048855e15600e003a00e803a00e803a50))
(.branch (.leaf 0x1040410104041010402300900280095061654342164858803e0142161015803e56008401f003001e0110044011004401111003200c803200c803a011e16300b802e47011c047011c047011c012004801400311c0460118046011802e00b802e00b802e460140050014005001400560158056015958030010803e00fa15f8578d8b857215a53)
(.leaf 0x15804201080420108042010804201095803b69d005085b404185b216a85a616750014005001400500140050014003e00954003f85ac03c009802f00bc02f00bc02f48003c012005400f0120048012003c00f12002f00bc02f00bc02f011004401100444401100440110044011002e011e16801051c03b00ec03b00ec03b0104041010404141)
(.leaf 0x85da16f016a16e859a160856403e01416a1757d78052012c03c010a17385ca170550138053015003b015404185d00410105540410104041010404100e003800e00384100f403d00f403d00f40550154055015554042010803c00a617100f003c00f003c4200580160058016006c01b006c01b006c6c041010404101040410114045014005050)
(.leaf 0x17005c017005c0118046014405f85f97c051014405101440510118046011804651011a17c011402d0124049014c05e01157802d00b402d00b40450114045011404545016c05b0150054016c05b016c05b016d6c046011804601180460100040012c0494b013c04f013c04f85e004f013c04f013d3c01e008801a00b404f013c04f013c04f4f)))
(.branch (.branch (.leaf 0x118043010802d00980370bf803300dd1803800e003800e003800e4039008218539008802200880220088015006401a00508803400c003300e8037009a18300b40373a00a802c00a802a008401e007801e0078b001c007801b004800b00cc021008402c33009403100dc03e00e402800dc03300a0fa17f85f617b013c045011404685e80485f)
(.leaf 0xdc03700dc03700ac02b008c023008cdc03800e0023008c01b006c01b006c01b380060022007c0110098026009802600989a18b862a189861e186861218200a21814c00dc03e00f803e00fc03f00fc03f00fcfc03f00fc03f00fc03f00fc03f012c04b4b007802200b401d00cd2c2862004b013130042010804201080420054019005000742)
(.leaf 0x10404101040410104041010404100fd04043010c043010c043006c01b006c01b43865003c00f003c00f004a012804a864d28022007c011002403c00f003c00f003c3c012804a012804a012803100c403100c52803b00ec03b00ec03b00ec03b86440414100ec03b00ec03b00ec02a00a802a00a8ee18f009a18e008a18d00e003800e1bbc38)
(.leaf 0x104041010404100bc02f00bc02f00bd0402200880220088026009802600980262600e003800e003800e0048012004801212219b00d219a866402d8654051864a1905100e1e77010c04300c003e00d003400d13403200c804b00c8046011804601180464b011404501000408662197865802a0eed1403b00ec03b00ec03b00ec03b00ec04141))
(.branch (.leaf 0xc002600b002d869802e00b802e00b8dc03000c003000c003700dc03700dc0373700cc0390084021869002900a8033007ce40100040010001402c00b002c00b002c2c00d21a2011804d00d005001421a100bd4002900a402900a40420108042010804242868003900e8028867a19d00bc03500d52003c00f0033867c0400100040010004041)
(.leaf 0xd803600d8036611803b86b803886b5080220088022008802200e003800e003838010804201080420108008001400400110803900e403900e403900d803600d803639012c04b012c04b012c051014405101454404b0138047011c04700a402a00cc01a4e01080420108042010803800e003800e108033012004101000420108042869e1a548)
(.leaf 0x10c043010c0430090024009002400910c014005401200a803000c003000c00303086d21b286c21af86b004b86ae1aa86a54403900e803a00e8033007e1b300dc0373a006801a006801a006803700dc03700dcdc03700cc02b86c403300cc03300cc0333700b402d00b402d00a802a00a802a00a8b403300cc03000c003600d803600d803636)
(.leaf 0xe803a00e803a00e403900e403900e4e803600d803600d8036010e1bd86f21bb46010c043010c043010c046011804601011803700dc03700dc037010404101040414101040410104041010402d00b402d00b504044011004486e404f010c02a010c0435c00500150048019013c05c017004f013d70043010e1b700be1b600e403900d804545))
(.branch (.leaf 0xb002c00b0029871803300ce1c501656402a00a802a00a803000c003000c00303000cc03300cc03300cc03000c003100c4cc0400100040010004001000400118c894600f21c287021bf86f804701121ba86e17003900e43f2870403600d803600a802a3900bc02f00bc02f009c027009c027009cbc02a00d003b00e803700c002400bd6a23b)
(.leaf 0x188062018804900ec050014005001418805001400500140050014005001880626201240600180060018006001800600181821cb870e1b586a21a3867218c86021795f01580560158056872a1c987221c787116c05b016c05b016c05b00a8033007c01a5b014c05301000400100048012004801214c059016405801600580100040010004059)
(.leaf 0x16c05001400500140058016005b016d6c0628754060014e1d3874a1cf873a1cd6901880620188062012404901321d401818806201880620188062018805401800606200c002600b002d014c053014c053014d4c050014005a874406901661d0016806269016805a016805a016805a0168050014168067019c067019c0670124049012404967)
(.leaf 0x877a1dd017805e013403900cc02800f97c02600b002d00dc04a012804a012804a4a017c05e017805e017805e017805e01797c05c017805c0170053014005001400505e0154055015405501561da87661d701697c058016005801600580164059016405959016005801600580160058016005887617c05201480520148052017c05f017c05f5f))
(.branch (.leaf 0x1b006c01b006c01a806a01a806a01a9b0060018006001800600180060018006363017005c017005c0170050014005001417005b016c05b016c061878c05c01721e0690184061878a1e1018405d017405d0171a40610184061018406901a406901a40696901a40690188062018806201880620189a405c017005c017005c00d003000cc03a5c)
(.leaf 0x15405501540550154062018806201898805887b406301500560158056015805665017805e017805e017805e01780650195961eb87a406087a21e6019e1e501400506c012004887a8060017805e017805e01798004801200480120047011c047011405e5e012006001800600180060018006001818006a01b21e701a8053014c053014c0536c)
(.leaf 0x14805201480520148044011004401114a1f58732177854e0fe82ce05c7f55f728287d21ee87b21e4877c05887721db8759b21f3015805601580560158056015a1f06201580560158056015a1f287c5da0789560056015805601580560154055014c03a56016005801600580160053014c053014d6004901240490124049014c05301561ef62)
(.leaf 0x1400500140050014405101461fe01a5a406201880620188062019805c87f406266017005c017005c0170062018806201898805c018c059015c03e00e0050014005063015805601680650180060018005601599404b013e1f90150054012004801200485401121f8013404101500540150054015150044011004401100500140050012a1f752)))
(.branch (.branch (.leaf 0x15405501540550154060018006001358004b016c05b016c05b016c05b016c05b5b015405588122030182202016005801618c03c00f003c00f0050014005001400505001400500140050016805a016805a01696804a012804a018c04d01600580160058630160058019c0600180060018006001819e1ff87f21fb016c05b014a1fa015005469)
(.leaf 0x1900640190064019005a016805a01699005a883405d0115a7e882e20a882620167016805a015405e017805e01780578831780420108042010804200f803e00f803e42015405501540550154058016005801616004b012c04b012c04b014c053014c0535388222060164055011c04a015c05b88158c059016405901640590164059014620760)
(.leaf 0x1ac06b0194065019406501940650195ac0650194065019406201880620188062650188062018806201880628850070884dc00620188062018806201c007001c00707001a006801a006801a002b00e403900cda006801a006801a0068015c057015c05768019c067019c0678840063019006601359c03e00dc03600f8063018c063018c06363)
(.leaf 0x16c05b017a21e887221801a62128845c002500b403400c805e0178060018221d6801a006801a0066019806601980660199a0066886e21901a405a016805a016805a690198066019a21a013004c01940650195980660198066019806501940650194065660194065019406501a406901a406901a5a405d01ae217885a2150198066019806670))
(.branch (.leaf 0x1000500140052012405a0188057889988054015006001680480120061889405c6100e003801440510144051014405101454405b015c04d0150054015004d00ec03b5b01640590164059016404d013405488897c0540152221010e220017c05f017c05f5f017005c017004e00a802a00a802a00a97001b006c01b008803400d003400d003434)
(.leaf 0xf403d010804d015804500f803d00f558055015622d88ac058019622a01500546d01540550154055017c05f017e22c01617c045016005801600580160058016005858008c03500c402201600580160058016160054015006688a40660198066019004d6d015c06d01b406d01b406d01b406d01b5b40660190058889e224015e223887e20f70)
(.leaf 0xcc03300cc03300cc02500cc03800e0e00640190064019005e017805e017805e6401b806e01ba234018c063018806288cdb806d01b406d01b406d01b406d017005c6d01880620188062018803200cc03800c98804f88c404e88bc058015406388b80546d00f003e00e00370148052014a23001517405d017405d017405d016804401500545d)
(.leaf 0x88f964388ee23688d4050013404400f5b803b00f803800dc064019006488f406164019006401900640190058011623c01799003f00fc03f00fc03f017805e017805e5e015e23a88e6238019006401900640191a8057015c057015c065019406501940656501a806a01a806a012c06401900640191a806401900640190051014405100e223764))
(.branch (.leaf 0x1cc07301cc07301cc05a016805a0169cc05b016c05f017c05f882e24501a806a7101b806e01b806e01b807101c407101c5c4065890c05a016805a016805a01980676701940650194065015005401500540151940678904067019e240013804400d403f6a01a8067019c067019c067019c067019da802800a004100d40650194065019406565)
(.leaf 0x17405d017405d0174026008802400ad74048013c041012c04b0118853010624d4f0104041010404100c4044011004b013d3c050892c0540158045016805a01600585a00a004100d403801400500140050014140058016007101c40718926246019406573016805a01c624801ce247016c05b016dcc07101c407101c407301cc07301cc07373)
(.leaf 0x895a254894e24e016a24c892a2448909cc058016005201480510150054015225558014c053014c053014c04b012c04b012d4c04d01500540150041010404101040415401080420108042894a251893c05801399c04e013804e013804e013804e013805252016a250017405d017405d017405d01759c02000ac0260070067019c067019c06767)
(.leaf 0x16005801600580160066019806601999806601980660198066015805601580566601580560158056015803500cc02800995a25b896406101922580190064019006465016992c89680640190064019006401919004b012c04b012c06401900640190064640194065019406501200480178061018594026009803600fc0640190064019006464))
(.branch (.leaf 0xd403500d403500d4067019c067019d9e265016805a016805a016805a016805a65017405d017405d01940650194065019594026009803600cc05801600580160058580160058016005801c6262897e25e8975c40688986260013c03f016005801600586800fc03400d002601a006801a006801a1a006801a006801a003f00fc03f00fc03f68)
(.leaf 0x13006501940650194065019406501959403600d803600d8036017405d017405d5d016805a016805a89b0056015805601717001d00d803600cc05a016805a016805a5a89aa266016a264898c04e01100350105c405c017005c89a404e013a2674e5405d67013804e013804e0188062018806289a1880620188062018806200a802a00a802a62)
(.leaf 0xb403400d003400d803600d803600d8d802800a002800a002800b402d00b402d2d00cc03300cc03300cc03800e003800e0e003f00fc04100fe27300fcd8400fc03f4400c803200c80320110044011004401111004101040410104041013c06889c626d6889c226f0194065019404c011226e7979940640190064013804f013c04f013c04f64)
(.leaf 0x11c047011c047012c04b012c04b012d2c04901240490124046011804600e227d4900bc02f00be27c89ec01c007001c0070e803a00e803a00e803300cc03300cc0333a0050014005000600e403900e403900e4e627989dc048012004800fe27600fe27548009803689e003300dc03700dc03700dcfc03500cc02800fc01c0048003003400f3f)))
(.branch (.branch (.leaf 0xac02b00ac02b00d003400d003400d0d002713f803678c404b012c04b012c04b4b00e403900c003f8a10040010004001011c047011c047011c03b00ec03b00ec03b478a0a2818a0227f013404d013404d01353403300cc03300cc03600b002d00b402d3600b802e89f12ba00c403a00d403100c51c03300cc03300cc0410104041010404141)
(.leaf 0x13404d013404d0134040010004001013402f00bc02f8a34047010404101040414701000400100040011c047011c047011d1c0410104041010404100b802e00b802e4100b802e00b802e00b803400e004301010e2898a2228389fa27a89d227289ae25c7101040410104041012404901240490125240448a1e28678c004a00d628501000404b)
(.leaf 0x7001e006c012002c04e01100470119380430104044011002b00cc04200e002c448a5003b00fa29300dc042010804201090803300f80324bdc03500d403500d40353e007001c008001e00e003800e003800e0e003700dc04500fa2918a3a28c8a2c03e50007001c008001c0ed80378a4228f78e940043010c043010c043013405000dc02b50)
(.leaf 0xcc03300cc033013004c013004c01313003d00f403d00f403d00e803a8a7404b4b00e803a00e803a00e8043010c043010d0c044011229b0110035012c04b012c04b4b0110044011004400f403d00f403b5d6d1c0393710045012e2998a5e29600fc04152013c04f013c04f00fdd3901100398a614802000800200080020001c007004c01920))
(.branch (.leaf 0xec03b00ec03b013804e013804e01393804e013804e013804e013804e8a9405050013804e013804e0138050014005001414003100b403700e003800e003800f1d8151012e2a201100478a8404b012c04b012d3804901240490124040010004e00f00354e0118046011804600d403500d403500d51803500fc04200d629f013804e012229e4e)
(.leaf 0x14406a0194065019405c017005e0179a80678ab405f8ab22a08a7229a8a562926701380520148065013c04f013c05e01799404e8aae2a88a9c04e8a9a2a48a8c042548aa80540138046013804e013804e01395004d013404d013404d013404d01462a951014405101440510144043010c043010d4404e013804e013803800e003800e00384e)
(.leaf 0xfc03f00dc037011402900ac03300b11404e00f004e013804e013804e013804e4e015c057015c057015c05a016805a01696805a016805a016805a010804201080425a01b006c01b006c01b22b201ba2b001a1d005b016c0748ac4067019c05b016c05b7401d007401d0074019c067019c067019dd004f01a006801a006801a006801a006868)
(.leaf 0xf0041010403f010804400ac02b00ad122bd8af22ba8ae405e8ad9b678ad62b46500e804200e002c016c05b016c05b015d6c057015c057015c057015c057015e2bb5d013004c013004c013005d017405d0175740650170059015404e013804e013804e650114045011404500d40358ae22b7010d3803500d403500d4035013804e013804e4e))
(.branch (.leaf 0x8b1a2c50108042010803b00ec03a00e9140450114045011403c0104041010404245011002b00ac01600b002c00b002c00b11003000c003700dc03700b002c19dc02e3700e403900e402c00b22c28b000448afd10020008001e008801c00a802a00aa2c13700a802a00a802a00a802d00b403400dcdc01c0048003003400f00fc03500d402f3f)
(.leaf 0x17005c017005c015405501540558b397005501540550154055004c012008c02355013a2cc01100448b2c051014405101454404e013804e0138044011004401100444e01140450114045013804e013804e01393804e013804e013804e8b24041011002b4e00800200078022007002a00a802a010d0c0480121ac8011404501162c78b122c348)
(.leaf 0x16c05b016c05b01c407101c407101c5c407101d007401d007401d007401d00747401d007401d0074019406501940650195d00718b4c0728b4805901da2d1017406e7601c407101c407101c807201c807201c9c807201c807201c8059016405901640597201d807601d807601d805d017405d0175d8045011005501562cf0155e9a015404e5c)
(.leaf 0x16c05b016c05b0118046011805f017d7c05e01d80768b762dc017805e8b6c0747600ac02c00b404201d807601d807601d9d807601d807601d805d017405d017405d76017805e017805e017807201c807201c9c806e8b640738b622d48b422cd8b280447601a807301cc07301cc07301cc07301cdce2d78b5a2d501c407101c407101c407174))
(.branch (.leaf 0xd403500d403500d401b0054015000cd4045011404e013804e00c401e00780224e00d403500d403500d4044011004401111004b01422e3012c04e012c04500f003c5001400500140050012804a012804a0129400540150054015004b012c04b012c04b5401100440114045013805e017805e01797805b8b7c05f017c05f010c041011002b5f)
(.leaf 0x13804e013804e013803500d403500d53805401500540150054010c043013804e5401362ec00d62eb01162e600f22e56c7938047011c047011c03500d403500d403547010c04d8ba804e012c04b8ba62e88b9d3804b012c04b012c04e013804e013804e4e012c04b012c04b012c04e013804e01393803e00d403500d403500d403500d40353e)
(.leaf 0x17005c017005c017005f017c05f017d7c05f017c05f017c05f011804601180465f013804e013804e0138066019806601999806601980660198066010c05c017213c698bca2ed8b922e2011a2e18b822de01d1d8063016005800fc03c00f22f101522ee6300f803e013404d8bc004b012c0418bbd380460118046011803400d003400d003446)
(.leaf 0x7a662fe8bf404e8bf22fb8be405c8be1a404e013804e01380500140050014005050013c05401500540150054015005401515004e013804e013804e0104044011002b4e013804e013804e013805a01680508be96803700dc03700dc037013804e013804e4e01580560158056015804e013804e01395805c017005c017005c8bde2f68bd62f469))))
(.branch (.branch (.branch (.leaf 0x8c022ae8a2a25788fe23288a220e8801da2ff8bce2da8b222be01b22b38abc05e76)
.empty
.empty
.empty)
.empty
.empty
.empty)
.empty
.empty
.empty)
.empty
.empty)

private def headRows : PackedTable := (.branch (.branch headBlock0
headBlock1
headBlock2
headBlock3)
(.branch headBlock4
.empty
.empty
.empty)
.empty
.empty)

def headTable : Table where
  root := fun d => match d with | 0 => 0 | 1 => 2451 | 2 => 3935 | 3 => 5052 | 4 => 5914 | 5 => 6740 | 6 => 7512 | 7 => 7974 | 8 => 8694 | 9 => 8961 | _ => 0
  row := fun n => PackedTable.get (n - 256) 134 21778071482940061661655974875633165533184 6 headRows
  top := 130
  width := 14
  modulus := 16384

end A323831Verify

namespace A323831Verify

private def tailBlock0 : PackedTable := (.branch (.branch (.branch (.branch (.leaf 0x200480800a01804009010018240400910502402808012204400500701401c04807104028038818a00e0280380701201c0380701214020030070120180400600e024240380900802805007012028404500a00e0260380401401c04c070a00e01c0380401201c0380701212)
(.leaf 0x2005809010020040870120202c0480801602c0400901002c040580700a01c0380700a01403807070100240300901021603008012120180480700e0180300700e0182404805010020058090100204245808012020048050100240408409012020040050100240400801012)
(.leaf 0x18458060120184540600c228240200600a01002006006014020300600e0200300900c020030090900c0180308980e0180300611212024030070120240300700c024240300901200c03806012024038480a01201c0400a01201c040090a00a21e434860102140408381016)
(.leaf 0x2204c0980d0260440991e01a2604c0680d02604c0980d01a04c4c0380d2380440980d02646c8d0980d01a04c0880d01a034098111301a03c0880701603407811016220480980d01a01c0901301a0344c0680d00e0340880d01a034088881622e040059112200480810616))
(.branch (.leaf 0x224980592524602c0280d01a220140480901201402809012024240380901a0240392401a014048680901202404806012024048060901a0440580f0160440580f016220140880b01a02c9080b01a02c440880502202c0681102202c068891f01e0440880923a03c8c81113)
(.leaf 0x25c0240280501602402805016160240480301202404809006024240500b00a0280280a016028028580d0220340880b01a4ac06811110160140580d02202c0580d0222201404809012014948072500242402009012018048040120180484803012024038090060240480909)
(.leaf 0x120140680d0120240680d0121a0340580d00a02c0680b26a02c340680d0020340380d01a03403869330164a80492724402c058111126402c9801125e0349680b258220340480926203402809012024340480801202404808012024008480b01602c0280b01602c028050b)
(.leaf 0x1a00c0480901e0340480901e1e0340680301202c0680d01202c340780f01e0240180f01e03c048780901a0240493b0124e80480d0d01a0280380801a0280380801a1a01c0180d00e0340380d00e034340480d2700340480b26e02c9b06805012024048050120240480909))
(.branch (.leaf 0x1201c0380701200c0380700e12014018070120240280300e02424049442845000793f27c03c9e8780901e0340480901203ca18090f00e0340680d01a01c0680d01a1a0340480d01a5040480b01a034340680701a0300680701a030068680e01e0240480e01e024070090f)
(.leaf 0x220140580c0160440580c01622034a680d2980440681301a5284c0980d02604c0980d01a04c098980d0160440680d01652c0680d110220440880b0160440880b016220440880b01a01c08811016034440780901e5200894527803c9c8880928e0240480901a024049460d)
(.leaf 0xe0240580700e0240580700a1602c058110160340580b2aa034440880b00a044068110160440688953022034a8950022034a700f132a40340681100e0440680d0222202c0581101602c0280b02202c440681302204c0681302201c098980d0220340880d29e0340880d11)
(.leaf 0x200400801004004008012bc04004008010040040080100200808ae0052b6014ad00700a02c028580100e01c0080100201c038010700a014058070020140280b00e160140480300e0140480300e01c240580b2b055c0580b022558058880f0160340880f0160140681111))
(.branch (.leaf 0x1202cb30072ca5900296200a16004008030060140080100600c140080200600c0080200600c010180900201405805012014b18050b0120240280100a0240480500a12004b0807002004008052c00041c0080100201400805002004028280500e0040080500a01c0080507)
(.leaf 0x1e03c0881102a03c0796e0222a03c0880901e03c0781101e03c440680d0120340480d012034048680f01e5ac0880b01e03c0880b1101a02c0880b01a02c068110162203c0a80f02203c0796901e03c540880902205407811022054078a80b0140280596701457c0515d0b)
(.leaf 0xe0240380b00e024068070161a0140280b00a0140280b00a0142c0097401202402805012024028480500a0140100500a014028020500e02c0080901a01c0580901a1a03c0897101e5b40796c2d403c540781101e5c00781101e024b78a815022054078150220540780915)
(.leaf 0x2fc02406807012024068070121a034048070120340680900e024340280900a0140297c012014028480100a0100280500a01002805052f401cbc80500e0140280500e0e0140280200a01402805004014140280300a0140280300a014028280b0125dcbb0092ea024b98090d)))
(.branch (.branch (.leaf 0x1202c0698601c5ec0597801a1c614c19823005fc0397d00e00c340380901a02400807012610048680900e0240680d01201c0480d0d00601c028050060040380500a0e014028090120140280101260424048090060140280901200c028480500c01c0300500c01c0080607)
(.leaf 0x2202c0898e31a0440898a0262a04c0981101e04c0981102a03c54068130260340698c026034068980d3160340680f01a0340680f130260340980d02603c0681301a2605407813012044c480f026044540481501e0540781501e054078a9872e45a0ac95401e5249a12015)
(.leaf 0x200300800e0140400600e014200300880c02403006011018048480300c0180300800c018030080800c00c048c981001864809190120240480600c0240480601201824030060060186440600c018040400801001404008010014040050800a020030080060140400601010)
(.leaf 0x1c0500700a01c0380a00e01c28674cd01001c028ca994020038480619c3360300600c020040060800a0200280500a0200100500a100140400580a01404005804014200480800c024664cc197018658480601201804006012018040060900c024048060120180480601212))
(.branch (.leaf 0x80400800a0180400800a01820018030080080280300601002828d200c346030021a2342028060800c01c0400500a0180380800a100080200400800802004008010100100500a0180380500a0180383803004340020060060100200606008010020028080100200400508)
(.leaf 0x140280500401402805004014140300601035a0280600c020028400500a0180400500a018030080800e0180280800e0180280800c10008020d500800c6a40400800c100200180801002001805010020200400100c0200400800c02004040100080280500c34e0280500c10)
(.leaf 0x146d80500a3586acd41a634a206d4d99b1360028d780c35c02840da00401002802008008020050500801002004008002020040080801802004008018020021b201018020040070080200400800e020200801001403008010014010060800401202405004012024050040a)
(.leaf 0xc0100400201001802008010100280400c37a040de00a37603040060080180200600801803004060040100200400801002004008080180300200a0146e80600a014180040600c0180180600c018018300800e0200400800e370040090900e0200400500e01c0400500e10))
(.branch (.leaf 0x180180300c0180180300c018180300380901800806007012030300700e0207100700e02070c070a010020050070100200500a00e140280380800802870807010028280200700e0200380700e0200384004008380028040080106fc040600800c0180300800c030030060c)
(.leaf 0x180180600c0180300600c018187340600801802806008018028300600b00c0300600c016018060600d01a0380400801a034040080e01c0380400e0100380700801c1c0400701001c7240701001c020400601001402806010014028060800c010020e380c010020061c60c)
(.leaf 0x875802008008020021d50081000c0200400800c0080400801010010080080200200201001002040040020140280600801402806063a4744071ca390714e080e37c280300600c0100200600c018020300700e3a0038e7008398038e5870080180200700839e0200400e0e)
(.leaf 0x8010020040080100200100808008030080140300300801403030020040040100500400801005051db00c760061d70187500300a0c3b4018040080187640300801018030060080100300080c0100203004008018018060080180180606002008010030020080180200606))
(.branch (.leaf 0x20240380d00e0240380d00e1a02cf28103a66e4081b733e67850069e4018028069e101477005068043c6018031e20080100300606008010020040080040200400808010020020080100200200801010061e0014020041de3ba020040600801077c02008014020020040a)
(.leaf 0x240480700c024048070060182402c0600c3da02c0600c0187a8340400801402804008014004f6050060080280400800c010f58080a0140200080600802804006008140240380d00e7a4048073d001c340380b00a01c0380b00a01c058580d016004048073ce02c048070d)
(.leaf 0x3ec0400300e322040fa1f3020200400500a01c0280800a0147d4400700e0100380700e01c020070701000803c0500a02003c0500a1001c028070040180380500e0181c0380700c0180180700e018030380600c3e00300900c018048060900c0187bc0700c0180300900e12)
(.leaf 0x147f8051fd0140280500e3f81c0180500a0140180100a014028280500e0140380500e014008070700c0100380700c018020071fb0e01c038070020100380700e0101c7e40300a0147e00500a0140282804008008020050080100100405006010028020060100280200a0a)))
(.branch (.branch (.leaf 0x18039032023fe030fd1f73e4200280701002002902810406040400500e4080300700a01c030070700e01c0200680e01c0380400d0e0140280700a0200280500e02020028052010140280500e40002838070080160240700800402c04870080100200700e0100200400e0e)
(.leaf 0x41c031068060108300500600c18020010020100040400200402020030040140200300400202804050060180080300800c018030080c004010020044140100200400808008010020040080100200400c0c0920802403808012028038080a00e0280500700e0240500a00e14)
(.leaf 0x148590a8080140190980c424180080200200800800804004010100500600c8500500600c004050500a00c0180500a00c018050010a0060100100400600c02004006080180100242200908002004020200300200c0080300200c0200104001004008010060040080100606)
(.leaf 0x188780900601c8700700c01c240200521d0100200700a014020380500a00e0280500a00e00805050060140180500a0140180500a0a4340180200443202803004008140180200401401003004008028280400600401004006004010030400b01685c0520f0160310580c0c))
(.branch (.leaf 0x148980400a01c028050080141c0280500901402805002012028280500601401912006018028030600a0080280500a0080280500a0a01c0380622201c03806012024240300601201c0300601200c03848060060180300300c018030030600c01602c0300601802c058060c)
(.leaf 0x100500a00e0280500a00e028280300400e0240380600e45a038480900c0240180601201804806090124560480622801887c0621b1200c0280522a00c01805229014140100500a0140100500a014004280500700a0280500a00e0140505227018894062234420311001212)
(.leaf 0x100200700a0100200700c0141c8d4050020140180300a014018280300300c01803006006018030301201c0480a23301c02809231144640380600e0240380600e024240300600c0240300600c018048480a01201c0391822f45c038070a012018030090120180300900e12)
(.leaf 0xc0180300600c018030060020c0380700a0108f40700a014020380700801c0280500801c02805070070040180400700e01804007080140191d00200c0280300600c140080280600c0080280600c01818052380148dc0500a0188d8070700600c01803006018018030060c))
(.branch (.leaf 0x48c0180400600c9140400400c10018030060060040300600c00c180200600c0180300400c018030300c4860280500c01c028050040e010030050080100080600a010180280300400802003004008020292000847c028040084788ec040700800c0091f8040100180100608)
(.leaf 0x2a03c0780f01e0540780f01e2a934082344580410c20940e7c4500624c48e9112100c4820291c8724b0140200400e492010040080e0140280424a0040280500801c1c0280500e0100280500e010008380300a00c0100500600c011240500a00c02802001014018050040a)
(.leaf 0x1e03c0680b01e03c0680b00a1e0440580b01603c0580b016954440780f01e0240280f01e03c048780b0160440800b01602c0880b110160240780f01a02c0480f01e1e03c0680901e03c0680901e0343c07811022054078114a0045278a80f0220440881301e0440881313)
(.leaf 0x1802c0600d01a0300580c01a1a03d2e80d4b49480780f01a044440580b01697005a5b01602c078780901203c0480901203c048030f01203007809014024078090141e96405a584ae9580594b4a894c440580f02202c0280b01e0440588811016044088110160140881111))
(.branch (.leaf 0x1601c048074cc01d3280700e1601c0280500a02c0280500a02c2c0380501200c0380700a00c0384a6300e0340380f4c40353000f0f0160240780b01202c0480f0161e01d30809016024058090160242c0580b0160140580801602c028580b01601c0380b01602c0380b0b)
(.leaf 0x4dc02c0580900e02c0580b0121602c0580b01402c0180b0160282c0680c00e0300680c00e03003868070169ac0680700e02c068070d01602c0280b01602c058050161603d3480f01a04c0781301a04c4c0680f01a0340681301e034068980701a0340680700e034068070d)
(.leaf 0x1e03c0480d02603c0780d0262604c0781501e0240980f4ea03c540a80f0120540a81501e0540a8aa7301a9c009a6701a0353200d1301602c0380b00e02d390074e21602c058050160140580b0160142c0400b0160180580801602c0305a6f01a0353680f4d89a93400d13)
(.leaf 0x1e04d3f00f4f803d3b80f4ec2a9f40680f01e04c0681301e03c4c0681301a0340380d026034068981501e04d3d81501e9e00980f1501a03c07a7a01a03c078094f22604c0980d01a04c0980d01a01c4c0680d02604c0680d01a04c098980d02604c0680f01a04c0680f13)))
(.branch (.branch (.leaf 0x1202c0180f0160240580f0161e00c0480800e0200180901002024038050060140480700a014048480d50602d4100350003c0580b0f01202c0480d01203c0580901a1e01c02807016a040280701602c2c0380700e0100380700e010038380300e01c0380700e01c0380707)
(.leaf 0x51ca3145a8a012a2004a860161e01d4680900600c0380701200c240380700e01c0380700201c038380f01203c0580f0060240780b0f01202404809012024018090121202c0380700e02d4480700e00c2c0300700601c0380600601c038380f01603c0580901ea1c058090f)
(.leaf 0x1602c0280b00e02c05805016160340780d0120340780d012a543c0780901e03c0480f01203c078780f00602c0580f01e02c0580f0f01aa4805a8f01e0254280f5081e01c03a9100aa400480700e014240280700e01c0280700e004038380700e0080380400e0080380407)
(.leaf 0x160454f0110160140880f5382202d4e80f01a02c0780f00a0343c0780e01e0240780301c03c048780b01602c0781101602c0580f1153402d4c80b01602c05805016160240480900a00404809012014240380b0120140380b0020240285a9701e02c05a96016a500580f0f))
(.branch (.leaf 0x16a980380501601c0580700a1602c0380701602c0380100e02c2c0200300801402003008014028280100600c0280500600c02805050060255100300200d5080700612008018030060080180700600c1c0180100e01c0180300e01c018380d53e03d4d80d022a600580911)
(.leaf 0x12ab95680755802c0180d00e1a01c0480501601c0080900a02c2c0380701201c03803012004038480900600c0180900600c018090955401554805006014020050060a00c018030060040180300600c0c0180300600c0180300200c018180754e02d5280954802c03aa30b)
(.leaf 0x56c0240580901e00c04ab40121e02c0780b01200c05ab50160243c0580901603c0480b01203c048780b00a01c03ab30160140380b0b01602c0280701602c0280700a160340580d0160255880b016024340180b0120340480b012034048680c01aabd5580c550034048090d)
(.leaf 0x20030060060200400600c020200500801057a0580a010020af0580800e0280380800e028040070a0100200500b00a0200400a2bb160200580b00a02c0400b01602c2c0300700d01a0380600e01a034395c013560a8149a7f4e897d2f0aab701e0340580901eac80680b0f))
(.branch (.leaf 0x200280700e0200400500e58c200280801002001005010020040400500c0200300800a018040080800658603009012584030092c0120180380800a01804007010014200400300c0200396080c020038400201002003c0501002003c050800c020030060060180400600c10)
(.leaf 0x1803007004014030062ce0141c030070020140280600e01402838092cc01cb24062c4018afc060900a018030032cb594030060060c0140280200a00c0280200a00c140300500800c0180600800c018316400c0200300600c58eb14060800c01803003004018030060060c)
(.leaf 0x2002807010028040070105ac280380a00e0280200701401c050516a00e0140380600e014b3c060800a01402969ad10140280500c100180200600601802169006008180300400c00c0180600800c018300600c0140400500c014b40050800a0200300200a0140400600a10)
(.leaf 0x280496f0105aa05166abe5742c0416e8160200400a2db014040580a01001c0416e00a020038080a00e01c0380a00e01c0380a00e14020b680b2d80200416b8140202c0380a01001c038082d9020038500a00e0280380701401c038070a00e0280400700e0280400a00e14))
(.branch (.leaf 0x180297301002003172010020240400800e018b940801201c030480700a0200380700a020038070800e0180180801201c03008012120200500501402c041710145c22c0500501401c0480a01401c048500b0100260400501602004c080b2df572945271ee3cc63cc411816)
(.leaf 0x2005808010020040080100202c050060120240500a012024bb4500901202405006012024049760a0140240480401202804809012140240480900c0200480901202024048092e902c030092e75c60585808014020050082e802c0400a0b00e0280400801401c0400801414)
(.leaf 0x1c0380a00e0100380701401c280317aaf25e0049770145d60486009018028048090125e8050090c0120240600901202404979812180240300900c0240480601202424050070120260500700f024bc4500980d01e03c0681301a03c078981202c040090125de0400901216)
(.leaf 0x240540780f0120480a80f01e2a0440980902405408813024bf4540980f02a0440481301e054088a8185f6048068165ec050092ea18028be807014028be00700e028280280700c0140297c808018028380400a01402007008014020070700e01c0480701401c048072f714))))
(.branch (.branch (.branch (.leaf 0x1e04c0680d01a04c0680d01a260540881560a02d810115fc044540880b01e03d8200b01e0440788b0301a03c0581101a03c058111101a0340480d01e0340680901a1e02407b0160005407813026bfc540780d02604c0780d01e04c0989813026034088130260340781113)
(.leaf 0x160400880d016c3806b0c01a22028070100140380530d014038400500a0080280500a014028050500b01e03406b0b01603c0680d0f01602c0380d01602c0380d0161a04d8480d610c1c068070220344c0380b01602c0380701602c058580b0160440580b2480440380b11)
(.leaf 0x12024048070120240480700e12c540480700ec500480700e02c2c0480900a02c04809012014058580501602405805016024058090b0140340380c00e0280680c00e1a03c0980d02603407b1101ac404c0680701a03c0980d01a03c098980d01a0340381301a0340681313)
(.leaf 0x160140780f01602c0780f0161e03c0780d00a03c0780f63a03c3c0680d0060340480d01a0340486b1b01ac3c05b0a02603408813136340358b81362c03d8980d6242603c0580b63203c0380b63002c3c0580901602c0580901602c018580b00a0140380b0160140280b0b))
(.branch (.leaf 0x1a0340680b00a0340680d0161a0380980b01ec940732301e0484d9200e0180380700e018038090900e0100380700601c0200700e0e01e01c0880d02203c0880d6442202c0780b02201c0580f016044440580f64003c0580b63e02d8f0780901602c0580901602c0580b0b)
(.leaf 0x1e0340780d01e0340180f01a1e0240780d01a0340480f01a0343c0780b01e03d9600b01a03d958780f01203c0680f01203c0680f0f01e0240480901203c048090121e0380880b0160380880b02002c440780501602c0780f01602c078780f01e0140580d01e03c0580d0f)
(.leaf 0x2202c09b36022cc5930116422602d9a80b01a02d9a00b016cc83c068090160240680501202c048680b01203407809016035998090f0160240480301202c048090121601c0380901a024038070120343405b3065aca806b29650045938880b65e03c0580b01603d9700b0f)
(.leaf 0x220440780b0220440780b00e2203c07b3d02603c0781302603c4c0881301a04c0881302203409898130240480a8110240480a8111501a04407b3a0260340880f6702603c0681301e03c06b3901e03c4c098110220340681302203406898130260340780702604c0680f13))
(.branch (.leaf 0x1201c0480d01201c0080901a1ad140880f680cf00880f67604455a20110260480481302204da10980f02204c0980f012045a18131301e0340780f02603c0680f02626031a081202004806012024040480900c01803009012018030060900f02604d9f80f67c04c0481113)
(.leaf 0x60240480301200c048090061201c0480900e0040480701201c240380b00a01c0380b00ad30058580100a004038050020140080507026035a53480260340981301a260440680d0260440680701ad244c0980d01a0340781301a0340689809016d1c04809016034048070d)
(.leaf 0x200c0180300200c018030020601c0480100601c0380900601c2405b540180180600b016019a90600701601c028076a602c038050b0120140180300602401803006120180335101800403006010030300100200400801002010008010434f00ed3803b4d01201c068070d)
(.leaf 0x200c00801002004018010020600401801006004018010060040c0200200a00c0200200a00c0202b5b00201c0580501601dad0050b01202c028050160240580500a1602c0580500201c0580b00a01c2c01b5801200401b5700ed58018480300600c0380300e00c0180707))
(.branch (.leaf 0x22d9808813022045b20110222e0440881302e0440b811026d945c0b81102204409817022044088b8130160440b8110260440b81117016031b100d6c2031aa80c6a01a0200400a0140200400a002028280580b6c0025aeb5c00ed640285b5f002015af00700201c0280307)
(.leaf 0x2e0440881102e045b70110162e0440881101604408811016044440881102604408811022db0088981102602c0881102204c08811130260440681201c04406b6a01c260380900e00e0300701201c03048088116d004407811022044078a80f01e0540780f01e03c0a80f15)
(.leaf 0x1a025bb374016dcc04b720161e024058096ea0240580f0120243c0480500802404805008024018480700e0340380700e034038070d0065d00680b00e01c0680b00e1a0240480301603c0480901603c3c098156e0045b58116d2d9c088b811026045b781102604405b6d17)
(.leaf 0xe02c0380700edf8058076fa160040380500e01c0380500e01c1c0180700e01c0080300e01c0383b7b01ede40480a01803c0480a0f014de80300a0140280600601418018030060180180300100c030300480901e02c048096f003c058780900e01c0380d01201c0380d0d)))
(.branch (.branch (.leaf 0xe0140380500e0140080700a0e0140280500a01c0280500a01c1c0380701602c0380700602dc20580b0160140380701602c028070b010018048080100180480301012e0404b8001202c0480f01202c3c0780901202c0780f012024058780901203c04809012034078090f)
(.leaf 0x120540981501e0540981501e2a03408813012034068110260344dc63716c6d2da301166ec71830b80f01a03dc58106f8035bb80f10714e21c2b83704025bf80900a1e0240580f01200c0480b7120243c0480901603c0780901202c078780370e01c0280300601dc300507)
(.leaf 0x1c0300600c01c0100600c0181c04c0681372ae4c098137240545c0981702604409b94026054088b81402805409817028054098171701e0540a80f01e0540a80f0262a0540881301604dc881102604c540581502204c07b90022e38078a8150120440881571e0440881515)
(.leaf 0x240380700e73c0380900e01c240400601202404006012024040480700e010039ce00e01c0380909010024030080100240300800c120200280800801c0400501001c200300900e0240200601201c04849cc0100120380701002003807083970140300800e01c0280601010))
(.branch (.leaf 0x2202c0880b02202c0880b016220480900e028e94083a401ce8c500701201804807012018048070901201c0480800c0240380800c1201c0440701401c0380880e028280240801102405008011024e84500a01202003804014024040070a00e012e7c0801201ce75cdb9a12)
(.leaf 0x8008030060080080300600c0c0180600c01c0300600c01c03038050063400280800a01402808083ab74c0400800a744e81cc81014024ea8088100220480a3a80202803809012020039d4808024040480700e01c0300900e01c030090901101603dd381102202c0781111)
(.leaf 0x1e02404809012024048090121e0300300c01c0400600c01ced4400500c0140280200a0180280506008010028033b30100200500c0c0100200300c0100200300c01818ec4083b0018ebdd73ad018030480700c0240300600e0180480609006014028050060140280500a0a)
(.leaf 0x100200400601002004006010100300701277a0300600e778030480600c01c0480600c01c030090900c01801806012018030060121202003006012020030063ba020240300900c018038060120180384803010770030063b601e030060800f01203406bb70120240680d0f))
(.branch (.leaf 0x78cf0c093c0018efc073be01824f140300801401805006010f10280400801402004001010028040500401402804008008028050080a01c0280500a01cf08033c10141c0100500600802802006008028280500a0100100500a014020050500601202c0600601202c060060c)
(.leaf 0x10018060040100200300c010180380500e79a041e600e796038400700a01c0280700a01c03805070080140280500a0140280500a0a0180380400e01cf280700e01c1c0080600c0180200600c0180203009010024054090100240540a0a81278e028063bb772049da3b212)
(.leaf 0x200480b0100200480b3d60202c0400b01002004808016020048580b010020029ea3d3020040080b010020028080100200280801010014040080120200400801202024028053d10180280500a79e028380600a0100200600a7a0020040700801403804008010028040080e)
(.leaf 0x28040080107bc04008010014280380a00e01c0380a00e01c038500800d01cf700880d01c049ed0901001c0300801001c030093db120140280800e01c0280501001c20f640680d0220180680d01a044440680d01a01c0680d01a0340386810020049eb810020049ea81016))
(.branch (.leaf 0x14038053e6014f940500a01c1c0380700c0180380700c01801038060080180380600c01803806073e301c0280700c01c029f100c0e01c0300400e01c0380600801c1c020070080080200400e010020380680f0200280500d01e028050800c0180280600a0180300500c0c)
(.leaf 0x8018030060080040300600c0c010050060140180200a00c018280300200c0180200600401803030070040140380800e01403808087d4fa0083df7baf61e901079c2c0480881001a028093e9020034480680d0220440580d01a0440588810020f9c083e4014f84083e010)
(.leaf 0x7ec0200400a7eafd0040080141c0380700a0100380100e014020380400e0100200600e010020060700a0100380400e0140380400e0e004018023f2004fc40400400c10018030040080180300400800418020040080100300400801003030067de01805006014019f73ed0a)
(.leaf 0x100380400a7fc0380400a0181c0180400600c0180400600c03030073fc018020053fb7f2020050700c01477c0300c014028030060c0040200500801c020053fa01c1c0200400400400c0400800800c20030060040180600600c01806063f7010fcc073f001cfb00400c0e)))
(.branch (.branch (.leaf 0x1a04c0680d00e0360300d01a260340381301e04c0681301e04c4c0b81301604408817026044088b80d806049f5bc9020f200b3ac1601f0080700c01eff407bf80181e03a0080e012ffc0580401c024380480901300004803012024058580500a0140580500a014058010b)
(.leaf 0x100500a00e01c0500a00e01c28040080160280480801081a050580b0160140400801602c040080b01502e0440981102e04409811170260440b81181502008c050222e0440a80f0260440a80f027024540780d01e03c0980f01a03c078980b01a0340681301a03406c0713)
(.leaf 0x240180780c0180480780c018240400601000c0380800c020038400700e0280480a00e01c050090a01702c04609c0c02c0440b40b1702404a090160240480a00b81c2c0380a41101c0380a00a820038500700e0200380700e020020070801401c0380701081e0380701014)
(.leaf 0x83c0200600c83a0380600c01c1c028050080180380500a010030380400a0140200400a014020070741b0240200841802105e0b00e12834030060100180400600c832200400700e0200400200e01c040400800e0140380701001c028070800e01c0200700e01c0200700c0e))
(.branch (.leaf 0x1e03c0480901e03c0480901e1e030070100250940600e020048480600c0180400600c018040090900c8460321100c01803008421100140300600c0140100600c018180300800c0200300800c008040400800a02003808010014042100800e01c0380200a01c0380700a0e)
(.leaf 0x180380542e018038050040181c0300500a0140300500a01401030060100200480642c01cb14090900c0210ac0742a01804007010100200400500e0200400800a01c200400500a0140400500a014028400780e8500400780e027098080980f01a03c07c2701a0200780f0f)
(.leaf 0x250da190100240480a0100242c0400943501c0400a4330280385008434020050080140200200a0a012028050070120100500a00e140240300901001804806010018240500981302c05009812026058580743085b0a61200e83f070080980c01d0bc0600c0180380800c10)
(.leaf 0x100180643e0100180100c010180080100600c0080100600c004180500a0040200400a008020040543b00e0300343901801c0600d0d018018050080100300343a010180180200a00801003004014010280380900e01c03c3800e01c068680300600c0480300600c0480309))
(.branch (.leaf 0x180180400c0180180400c0021800c0200500c0140180400c014180400400911002443009108050500800802002008008020050040a0020100200401001002004010100100200100800802004008008122000a87e0200543d018020040600a008010050020140100200a0a)
(.leaf 0x1b13a2680d8820340643c01c1c0240580900c0240580b0120182c0644c8920280600888c03222860040080080344b00312801006060040080100400400801004004080100200200400802004004008122400800d11c0600800c004060600c00c02803001018018050060c)
(.leaf 0x180322b00c0180480600c01824028050070140280500700c028280800e0280380800e01c050070a0080180200600c0180200600c0c8a4020030068a00300400600c18028030060180200500600d144300600800c0180300c010018030600a0140100300a014010030060a)
(.leaf 0x180300300a0140300600a014180400700e8ba0400700e029170500700e0280400700e028020080a00e01c0380701401c0380700e140140200500a0100280500a010140380680b0100200700d016020380a01402003804014028040070a00e8af1540400e8a80480700e14))
(.branch (.leaf 0x1e02c05c6601e03c0580b01e1e02c0280b01602c0280b01602c2e3200e8c203a2f45b01d16a2c8a00c8c602a310100180300500c100180300500c0180300200a018180300300c00c0300300c00c0103006008014022300088be028040600a00c0280500c00c0280500c0c)
(.leaf 0x20040070100200500800e020280500700e0280500700e02804050070080200500800e0211b0080a01201c0500400e0240380a00e140291a80a00e8ca04a2c00e8a628030070118d20300400e8ce040440600e01c0400600e8d0040030800c01c0300400c0180380400c0e)
(.leaf 0x46a0300200e0100200600e0101c050080120291d40800c0251c0523a01401c0480981401c04a390a01202803a3981002405007014140200400a00e0200400a00e010291c40880d0260200981101a04c4c0680d0260340980d01a04c06898128de0380846e0251b40701014)
(.leaf 0x200280800a0180280800a0182001c020090140240380901402428060088f80123d80c010020040600200c0200400200c020040080800802001008008020010080101002a3c80e8f00300500e8ee04040040080100200400e010020040700a0140400600a0140400500c10)))
(.branch (.branch (.leaf 0x18020030060140200300690c180180300a014004030060140282a4200a9020300300a8fd1f4050800800c01241804904018020080800c0180400600c01804006002100180400800401803008004018200848001402a3f810018028050800a0140280800a0080280501010)
(.leaf 0x91c0400580a01b23005806014212340580b00e0100680b01601c340380d00e01c0380101a01c038680a0200280700c01402a4580c100100200500401c0200400a01c1c03a4480c0140380800c014018400500a0180280500491003005060060140280280400c028028040a)
(.leaf 0x2204c0881702204c0b01102e2f254094768d604a27c37863054580749491f22a4380e90a0423d08493018028050109220180500a10018028054920080300500a020200280601001402806010014010400400c0100180600801001a480600c01003003001018020060060c)
(.leaf 0x1e0440580f02203c0880b01e2203c078110160140780f02202c440780f01e0240680f01e024068780d01a04c0800d01a0340980d1301a02c0881101e03405811022220224c80d01e0340780d01e0343c06c9801e0240680b01a03c048780d01602c0580d01600c0580b0d))
(.branch (.leaf 0x1a0340681101a0340380d0222203808010014040074a5014040400800a00802808010014028080800f0260340881301e04c068111394403407ca19400364ec9c936260340881101a01c06811022034440881101e0340881101e0340388c9f01a0340681101a03406c9e11)
(.leaf 0x132b80680d01a0340680d01a1a02c0580b00e02c0400b01601c2c0680d0120240680d01a024068680c01c0380680f9560380700f0f00a0280500c00e0280500c00e180465480f9460464d01401e04c500801101f2a0084a602203e520980d02329c0780d02204c0780813)
(.leaf 0x1e03c0780f01203c0780f01e1e0240580b0160240480b0160242c068090160265a009964024048680b00e02403cb300e0240380d0d01a01c0380901a01c0380900e1a02c0380b00a01c0580700a01c2e5800901e02407caf01f2b4078980d01a04c0680d01a0340980d13)
(.leaf 0xe01c0680d00e01c0380d00e1a03c0600901c03c0600901c0243c0480b9780340480901b2ec048680b01601c0580b0160340380b0d01a02c068030160340580d0161a03e5c81101e05407cb801f2dc540781101e03c0781502203c078a80f01203c0a81101e03c0a81115))
(.branch (.leaf 0x200300800c0200300800c00c2003c0880d01e02c0781198a02c440780901a0140680f012034068780c986040060100180300800c100180300300c01803006006018193040780f97c0465ecba96c03c566000d01a02c0480d97e034058680d01a0340580d00a0340680b0d)
(.leaf 0x2a04c0480f99c0540980f9982a0500700e0253340700e024050500701402803807014028038070a012028050070090240500a00e1402a0440980f0133280881301e2a0240781102204407811022044466400f9840565a81201f2c4078a80f0220326380d01f318064c411)
(.leaf 0x9ac03c0a81302a03c0a0150262a0540a81301e0240acd502603c540880f0220540781101e054078a81301e0566981301f3400a8111501e04408cd201e044088099a22a04c0a80f01e04c0a80f01e024540780f0260540780f01e04c0a8a80f02a0540781101e0540781115)
(.leaf 0x1201c02807016024038079bc1601c058070160040380b00e02c2c07cdc01736c02cda9b202c078880b01a02c0580b0220340580b110120240480f5020240480d01e1e014048090120240480901202424058050160440680b016044068881102735c07cd402333c07ccb15))
(.branch (.leaf 0xe01c0380700e01c0280700e0e03404ce501203672009012014340280301202402803002024048480701200c0480900e00c048090902202c0880d01738a7080d016220140580b0160440580b016044440580b00a0440680b01604406888050160200500a00a02c0400a0b)
(.leaf 0x1602c0680f01602c068059dc1e0240480901603c0480901202c3e7600c0100300400c010030040700e0100200400801c020040080e9d404673ce601738c05ce001a2201e7480900a014038099d0014240380900e01c0380900201c038480900601c0480701200c0380709)
(.leaf 0x1202c0580901202c0180b012173d40880d01b3d006cf201a044440680d00e0340580d01a01c06868110220440581102204405cf31101e0240780f01603c0480f01e1e0440280d01a0440880d01a0444407cf001b3ac088119be0466e8880e0173bc05ced01802c0880b11)
(.leaf 0x1f3f808cf901e04e7b00f0162603409cfd022034040130233e84c06cfc9f603c0681102201c078881101e0440581100a03c0880b1102202c0580b02202c0280b016220340680b0220440680d016044467c00d9ee0340780d01e020068780b01a02c04803016034058090d))))
(.branch (.branch (.branch (.leaf 0x8018030070080180300500e0e00401d0500a01c01805a0801c1c018030060140180300600c02828050060140080300a00c028030500a02e8100500201680809a001600c0280500a00c0280900a014240280101202402805012024028480500a0140080300a0140280305)
(.leaf 0xe0240680b00401c0480da1c1a014028070160140280500e02c2c0400801402004008005430040500401401002004008028020040a00f42806d0701741806807a061b4268400900e0340380d01201c340380701a02c0080700e034058680d01201c0680d0120040380d0d)
(.leaf 0xe02c0280600e02c0280b00c1603806d15a2003a8580d0160383805d14a240268880d00a02c048680900e01c0680900344c0380d0d00601c0180700400c038070040e02c0280901202c018090020242c0580500a0140580500a0140585d0f01b4340400d01a038040050e)
(.leaf 0xa3c044078110160468c80f022234740580d0160440280ba3602c440581101a02c0280ba38034058880d01602c0880b01a02c0880b1101a01c04809a340340380901a1a034068070120340680701201c340680b01e03405d18016034058780501a02e8b80b01a02c0580b0d))
(.branch (.leaf 0x2c0400a81002c042930140202c03c09d2501e0540781301e054540781502a03c0781501e054078a8120200480a00a024042918141402004805012024040090120242403c0752101e0400780e01a03c400380b0160340380b01002c0686d1f02b45a7fcf19b1326564aa15)
(.leaf 0x180380900e02403007012024240229680e02804a9580e0294a450070100240300752c020048060900c0180480600c0180480600c12024020070120214a807012020240180901202003009012020030480701201c0300400e024038060901402004a938160280400952416)
(.leaf 0x294d80853301d4b80801201c280380700e0154d69a00e01c028380600c0100380500c010038050700c0180280300a0180280300a0ca640380900e01c03a98d2f01c240380700e0100180700e01c020380900c0240480801201804a980900a020040080060140400801010)
(.leaf 0x180300653ea780300600c01c240380500e0100380553d010018380700a01c0200400e014020040700c01c0300900c01c0329d80c12018048070060180300900e018240300700e00c0300600ea72030380700c0080300600ea70030060700c00402003007018020030070c))
(.branch (.leaf 0x200580b0150280400b0150282c042a281402c04808543a82048580801602404008012a88048080b0160200500801002c04008010160240280801202c04808012a842c0400b01002802808016020050580b01002002809016020040090b53f020030080120200329d01212)
(.leaf 0x1602952c0854002d4de94522160255280b01002551ea300a0202c0580a01002d52405014020058580b01402005808014021520080b01002c048050100200580901016)
.empty
.empty)
.empty)
.empty
.empty
.empty)
.empty)

private def tailRows : PackedTable := tailBlock0

def tailTable : Table where
  root := fun d => match d with | 0 => 736 | 1 => 764 | 2 => 909 | 3 => 918 | 4 => 1028 | 5 => 1044 | 6 => 1174 | 7 => 1175 | 8 => 1312 | 9 => 1356 | _ => 0
  row := fun n => PackedTable.get (n - 256) 107 162259276829213363391578010288128 4 tailRows
  top := 24
  width := 11
  modulus := 2048

end A323831Verify

namespace A323831Verify

open A323831Bridge OMA.S_oeis_a323831 OMA.R_oeis_a323831_R1

def HeadChecks : Prop :=
  ∀ digit : Nat, digit < 10 → digit ≠ 0 →
    checkRoot headTable true 25 (-4) digit = true

def TailChecks : Prop :=
  ∀ digit : Nat, digit < 10 →
    checkRoot tailTable false 6 1 digit = true

abbrev headPotential := potential headTable
abbrev tailPotential := potential tailTable

theorem headPrefixCertificate (checks : HeadChecks) :
    PrefixCertificate true 25 (-4) headPotential :=
  certificate_of_roots (fun d bound nonzero => checks d bound (nonzero rfl))

theorem tailPrefixCertificate (checks : TailChecks) :
    PrefixCertificate false 6 1 tailPotential :=
  certificate_of_roots (fun d bound _ => checks d bound)

theorem headRange (w : List Nat) :
    -129 ≤ headPotential w ∧ headPotential w ≤ 1 := by
  have q := query_append_le headTable [] w
  change queryCode headTable w ≤ 130 at q
  unfold headPotential potential
  omega

theorem tailRange (w : List Nat) :
    -23 ≤ tailPotential w ∧ tailPotential w ≤ 1 := by
  have q := query_append_le tailTable [] w
  change queryCode tailTable w ≤ 24 at q
  unfold tailPotential potential
  omega

theorem verifiedBounds (head : HeadChecks) (tail : TailChecks) :
    (∀ n, ∃ k, T^[k] n < 10^15) ∧ (∀ n, ∃ B, ∀ i, T^[i] n ≤ B) ∧ H2 := by
  apply prefix_certificates_sound (M := 129) (by decide) _ _
    (headPrefixCertificate head) (tailPrefixCertificate tail)
  · intro x _
    have := headRange x
    omega
  · intro x _
    have := tailRange x
    omega

end A323831Verify

open A323831Verify

namespace A323831Verify.Replays

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Tail0Proof : PLift (checkBatch tailTable false 6 1 0 3 [] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel⟩

private theorem Tail0 : checkBatch tailTable false 6 1 0 3 [] = true := Tail0Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Tail1Proof : PLift (checkBatch tailTable false 6 1 1 3 [] = true) := ⟨by
    decide +kernel⟩

private theorem Tail1 : checkBatch tailTable false 6 1 1 3 [] = true := Tail1Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Tail2Proof : PLift (checkBatch tailTable false 6 1 2 3 [] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Tail2 : checkBatch tailTable false 6 1 2 3 [] = true := Tail2Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Tail3Proof : PLift (checkBatch tailTable false 6 1 3 3 [] = true) := ⟨by
    decide +kernel⟩

private theorem Tail3 : checkBatch tailTable false 6 1 3 3 [] = true := Tail3Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Tail4Proof : PLift (checkBatch tailTable false 6 1 4 3 [] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Tail4 : checkBatch tailTable false 6 1 4 3 [] = true := Tail4Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Tail5Proof : PLift (checkBatch tailTable false 6 1 5 3 [] = true) := ⟨by
    decide +kernel⟩

private theorem Tail5 : checkBatch tailTable false 6 1 5 3 [] = true := Tail5Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Tail6Proof : PLift (checkBatch tailTable false 6 1 6 3 [] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Tail6 : checkBatch tailTable false 6 1 6 3 [] = true := Tail6Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Tail7Proof : PLift (checkBatch tailTable false 6 1 7 3 [] = true) := ⟨by
    decide +kernel⟩

private theorem Tail7 : checkBatch tailTable false 6 1 7 3 [] = true := Tail7Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Tail8Proof : PLift (checkBatch tailTable false 6 1 8 3 [] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Tail8 : checkBatch tailTable false 6 1 8 3 [] = true := Tail8Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Tail9Proof : PLift (checkBatch tailTable false 6 1 9 3 [] = true) := ⟨by
    decide +kernel⟩

private theorem Tail9 : checkBatch tailTable false 6 1 9 3 [] = true := Tail9Proof.down

theorem tailChecks : TailChecks := by
  intro d bound
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkRoot_of_batch (by decide : 3 ≤ 7) Tail0
  · exact checkRoot_of_batch (by decide : 3 ≤ 7) Tail1
  · exact checkRoot_of_batch (by decide : 3 ≤ 7) Tail2
  · exact checkRoot_of_batch (by decide : 3 ≤ 7) Tail3
  · exact checkRoot_of_batch (by decide : 3 ≤ 7) Tail4
  · exact checkRoot_of_batch (by decide : 3 ≤ 7) Tail5
  · exact checkRoot_of_batch (by decide : 3 ≤ 7) Tail6
  · exact checkRoot_of_batch (by decide : 3 ≤ 7) Tail7
  · exact checkRoot_of_batch (by decide : 3 ≤ 7) Tail8
  · exact checkRoot_of_batch (by decide : 3 ≤ 7) Tail9

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head10Proof : PLift (checkBatch headTable true 25 (-4) 1 2 [0] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head10 : checkBatch headTable true 25 (-4) 1 2 [0] = true := Head10Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head11Proof : PLift (checkBatch headTable true 25 (-4) 1 2 [1] = true) := ⟨by
    decide +kernel⟩

private theorem Head11 : checkBatch headTable true 25 (-4) 1 2 [1] = true := Head11Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head12Proof : PLift (checkBatch headTable true 25 (-4) 1 2 [2] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head12 : checkBatch headTable true 25 (-4) 1 2 [2] = true := Head12Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head13Proof : PLift (checkBatch headTable true 25 (-4) 1 2 [3] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head13 : checkBatch headTable true 25 (-4) 1 2 [3] = true := Head13Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head14Proof : PLift (checkBatch headTable true 25 (-4) 1 2 [4] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel⟩

private theorem Head14 : checkBatch headTable true 25 (-4) 1 2 [4] = true := Head14Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head15Proof : PLift (checkBatch headTable true 25 (-4) 1 2 [5] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head15 : checkBatch headTable true 25 (-4) 1 2 [5] = true := Head15Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head16Proof : PLift (checkBatch headTable true 25 (-4) 1 2 [6] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel⟩

private theorem Head16 : checkBatch headTable true 25 (-4) 1 2 [6] = true := Head16Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head17Proof : PLift (checkBatch headTable true 25 (-4) 1 2 [7] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel⟩

private theorem Head17 : checkBatch headTable true 25 (-4) 1 2 [7] = true := Head17Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head18Proof : PLift (checkBatch headTable true 25 (-4) 1 2 [8] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel⟩

private theorem Head18 : checkBatch headTable true 25 (-4) 1 2 [8] = true := Head18Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head19Proof : PLift (checkBatch headTable true 25 (-4) 1 2 [9] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel⟩

private theorem Head19 : checkBatch headTable true 25 (-4) 1 2 [9] = true := Head19Proof.down

theorem Head1 : checkBatch headTable true 25 (-4) 1 3 [] = true := by
  apply checkBatch_of_next
  intro d bound
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Head10
  · exact Head11
  · exact Head12
  · exact Head13
  · exact Head14
  · exact Head15
  · exact Head16
  · exact Head17
  · exact Head18
  · exact Head19

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head20Proof : PLift (checkBatch headTable true 25 (-4) 2 2 [0] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel⟩

private theorem Head20 : checkBatch headTable true 25 (-4) 2 2 [0] = true := Head20Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head21Proof : PLift (checkBatch headTable true 25 (-4) 2 2 [1] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head21 : checkBatch headTable true 25 (-4) 2 2 [1] = true := Head21Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head22Proof : PLift (checkBatch headTable true 25 (-4) 2 2 [2] = true) := ⟨by
    decide +kernel⟩

private theorem Head22 : checkBatch headTable true 25 (-4) 2 2 [2] = true := Head22Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head23Proof : PLift (checkBatch headTable true 25 (-4) 2 2 [3] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head23 : checkBatch headTable true 25 (-4) 2 2 [3] = true := Head23Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head24Proof : PLift (checkBatch headTable true 25 (-4) 2 2 [4] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel⟩

private theorem Head24 : checkBatch headTable true 25 (-4) 2 2 [4] = true := Head24Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head25Proof : PLift (checkBatch headTable true 25 (-4) 2 2 [5] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head25 : checkBatch headTable true 25 (-4) 2 2 [5] = true := Head25Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head26Proof : PLift (checkBatch headTable true 25 (-4) 2 2 [6] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel⟩

private theorem Head26 : checkBatch headTable true 25 (-4) 2 2 [6] = true := Head26Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head27Proof : PLift (checkBatch headTable true 25 (-4) 2 2 [7] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel⟩

private theorem Head27 : checkBatch headTable true 25 (-4) 2 2 [7] = true := Head27Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head28Proof : PLift (checkBatch headTable true 25 (-4) 2 2 [8] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head28 : checkBatch headTable true 25 (-4) 2 2 [8] = true := Head28Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head29Proof : PLift (checkBatch headTable true 25 (-4) 2 2 [9] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head29 : checkBatch headTable true 25 (-4) 2 2 [9] = true := Head29Proof.down

theorem Head2 : checkBatch headTable true 25 (-4) 2 3 [] = true := by
  apply checkBatch_of_next
  intro d bound
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Head20
  · exact Head21
  · exact Head22
  · exact Head23
  · exact Head24
  · exact Head25
  · exact Head26
  · exact Head27
  · exact Head28
  · exact Head29

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head30Proof : PLift (checkBatch headTable true 25 (-4) 3 2 [0] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head30 : checkBatch headTable true 25 (-4) 3 2 [0] = true := Head30Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head31Proof : PLift (checkBatch headTable true 25 (-4) 3 2 [1] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel⟩

private theorem Head31 : checkBatch headTable true 25 (-4) 3 2 [1] = true := Head31Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head32Proof : PLift (checkBatch headTable true 25 (-4) 3 2 [2] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel⟩

private theorem Head32 : checkBatch headTable true 25 (-4) 3 2 [2] = true := Head32Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head33Proof : PLift (checkBatch headTable true 25 (-4) 3 2 [3] = true) := ⟨by
    decide +kernel⟩

private theorem Head33 : checkBatch headTable true 25 (-4) 3 2 [3] = true := Head33Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head34Proof : PLift (checkBatch headTable true 25 (-4) 3 2 [4] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head34 : checkBatch headTable true 25 (-4) 3 2 [4] = true := Head34Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head35Proof : PLift (checkBatch headTable true 25 (-4) 3 2 [5] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head35 : checkBatch headTable true 25 (-4) 3 2 [5] = true := Head35Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head36Proof : PLift (checkBatch headTable true 25 (-4) 3 2 [6] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head36 : checkBatch headTable true 25 (-4) 3 2 [6] = true := Head36Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head37Proof : PLift (checkBatch headTable true 25 (-4) 3 2 [7] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head37 : checkBatch headTable true 25 (-4) 3 2 [7] = true := Head37Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head38Proof : PLift (checkBatch headTable true 25 (-4) 3 2 [8] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head38 : checkBatch headTable true 25 (-4) 3 2 [8] = true := Head38Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head39Proof : PLift (checkBatch headTable true 25 (-4) 3 2 [9] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel⟩

private theorem Head39 : checkBatch headTable true 25 (-4) 3 2 [9] = true := Head39Proof.down

theorem Head3 : checkBatch headTable true 25 (-4) 3 3 [] = true := by
  apply checkBatch_of_next
  intro d bound
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Head30
  · exact Head31
  · exact Head32
  · exact Head33
  · exact Head34
  · exact Head35
  · exact Head36
  · exact Head37
  · exact Head38
  · exact Head39

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head40Proof : PLift (checkBatch headTable true 25 (-4) 4 2 [0] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel⟩

private theorem Head40 : checkBatch headTable true 25 (-4) 4 2 [0] = true := Head40Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head41Proof : PLift (checkBatch headTable true 25 (-4) 4 2 [1] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel⟩

private theorem Head41 : checkBatch headTable true 25 (-4) 4 2 [1] = true := Head41Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head42Proof : PLift (checkBatch headTable true 25 (-4) 4 2 [2] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel⟩

private theorem Head42 : checkBatch headTable true 25 (-4) 4 2 [2] = true := Head42Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head43Proof : PLift (checkBatch headTable true 25 (-4) 4 2 [3] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel⟩

private theorem Head43 : checkBatch headTable true 25 (-4) 4 2 [3] = true := Head43Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head44Proof : PLift (checkBatch headTable true 25 (-4) 4 2 [4] = true) := ⟨by
    decide +kernel⟩

private theorem Head44 : checkBatch headTable true 25 (-4) 4 2 [4] = true := Head44Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head45Proof : PLift (checkBatch headTable true 25 (-4) 4 2 [5] = true) := ⟨by
    decide +kernel⟩

private theorem Head45 : checkBatch headTable true 25 (-4) 4 2 [5] = true := Head45Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head46Proof : PLift (checkBatch headTable true 25 (-4) 4 2 [6] = true) := ⟨by
    decide +kernel⟩

private theorem Head46 : checkBatch headTable true 25 (-4) 4 2 [6] = true := Head46Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head47Proof : PLift (checkBatch headTable true 25 (-4) 4 2 [7] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head47 : checkBatch headTable true 25 (-4) 4 2 [7] = true := Head47Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head48Proof : PLift (checkBatch headTable true 25 (-4) 4 2 [8] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head48 : checkBatch headTable true 25 (-4) 4 2 [8] = true := Head48Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head49Proof : PLift (checkBatch headTable true 25 (-4) 4 2 [9] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel⟩

private theorem Head49 : checkBatch headTable true 25 (-4) 4 2 [9] = true := Head49Proof.down

theorem Head4 : checkBatch headTable true 25 (-4) 4 3 [] = true := by
  apply checkBatch_of_next
  intro d bound
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Head40
  · exact Head41
  · exact Head42
  · exact Head43
  · exact Head44
  · exact Head45
  · exact Head46
  · exact Head47
  · exact Head48
  · exact Head49

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head50Proof : PLift (checkBatch headTable true 25 (-4) 5 2 [0] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head50 : checkBatch headTable true 25 (-4) 5 2 [0] = true := Head50Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head51Proof : PLift (checkBatch headTable true 25 (-4) 5 2 [1] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel⟩

private theorem Head51 : checkBatch headTable true 25 (-4) 5 2 [1] = true := Head51Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head52Proof : PLift (checkBatch headTable true 25 (-4) 5 2 [2] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel⟩

private theorem Head52 : checkBatch headTable true 25 (-4) 5 2 [2] = true := Head52Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head53Proof : PLift (checkBatch headTable true 25 (-4) 5 2 [3] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head53 : checkBatch headTable true 25 (-4) 5 2 [3] = true := Head53Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head54Proof : PLift (checkBatch headTable true 25 (-4) 5 2 [4] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head54 : checkBatch headTable true 25 (-4) 5 2 [4] = true := Head54Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head55Proof : PLift (checkBatch headTable true 25 (-4) 5 2 [5] = true) := ⟨by
    decide +kernel⟩

private theorem Head55 : checkBatch headTable true 25 (-4) 5 2 [5] = true := Head55Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head56Proof : PLift (checkBatch headTable true 25 (-4) 5 2 [6] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head56 : checkBatch headTable true 25 (-4) 5 2 [6] = true := Head56Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head57Proof : PLift (checkBatch headTable true 25 (-4) 5 2 [7] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head57 : checkBatch headTable true 25 (-4) 5 2 [7] = true := Head57Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head58Proof : PLift (checkBatch headTable true 25 (-4) 5 2 [8] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head58 : checkBatch headTable true 25 (-4) 5 2 [8] = true := Head58Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head59Proof : PLift (checkBatch headTable true 25 (-4) 5 2 [9] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head59 : checkBatch headTable true 25 (-4) 5 2 [9] = true := Head59Proof.down

theorem Head5 : checkBatch headTable true 25 (-4) 5 3 [] = true := by
  apply checkBatch_of_next
  intro d bound
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Head50
  · exact Head51
  · exact Head52
  · exact Head53
  · exact Head54
  · exact Head55
  · exact Head56
  · exact Head57
  · exact Head58
  · exact Head59

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head60Proof : PLift (checkBatch headTable true 25 (-4) 6 2 [0] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head60 : checkBatch headTable true 25 (-4) 6 2 [0] = true := Head60Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head61Proof : PLift (checkBatch headTable true 25 (-4) 6 2 [1] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head61 : checkBatch headTable true 25 (-4) 6 2 [1] = true := Head61Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head62Proof : PLift (checkBatch headTable true 25 (-4) 6 2 [2] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head62 : checkBatch headTable true 25 (-4) 6 2 [2] = true := Head62Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head63Proof : PLift (checkBatch headTable true 25 (-4) 6 2 [3] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel⟩

private theorem Head63 : checkBatch headTable true 25 (-4) 6 2 [3] = true := Head63Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head64Proof : PLift (checkBatch headTable true 25 (-4) 6 2 [4] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel⟩

private theorem Head64 : checkBatch headTable true 25 (-4) 6 2 [4] = true := Head64Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head65Proof : PLift (checkBatch headTable true 25 (-4) 6 2 [5] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel⟩

private theorem Head65 : checkBatch headTable true 25 (-4) 6 2 [5] = true := Head65Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head66Proof : PLift (checkBatch headTable true 25 (-4) 6 2 [6] = true) := ⟨by
    decide +kernel⟩

private theorem Head66 : checkBatch headTable true 25 (-4) 6 2 [6] = true := Head66Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head67Proof : PLift (checkBatch headTable true 25 (-4) 6 2 [7] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head67 : checkBatch headTable true 25 (-4) 6 2 [7] = true := Head67Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head68Proof : PLift (checkBatch headTable true 25 (-4) 6 2 [8] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head68 : checkBatch headTable true 25 (-4) 6 2 [8] = true := Head68Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head69Proof : PLift (checkBatch headTable true 25 (-4) 6 2 [9] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head69 : checkBatch headTable true 25 (-4) 6 2 [9] = true := Head69Proof.down

theorem Head6 : checkBatch headTable true 25 (-4) 6 3 [] = true := by
  apply checkBatch_of_next
  intro d bound
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Head60
  · exact Head61
  · exact Head62
  · exact Head63
  · exact Head64
  · exact Head65
  · exact Head66
  · exact Head67
  · exact Head68
  · exact Head69

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head70Proof : PLift (checkBatch headTable true 25 (-4) 7 2 [0] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head70 : checkBatch headTable true 25 (-4) 7 2 [0] = true := Head70Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head71Proof : PLift (checkBatch headTable true 25 (-4) 7 2 [1] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head71 : checkBatch headTable true 25 (-4) 7 2 [1] = true := Head71Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head72Proof : PLift (checkBatch headTable true 25 (-4) 7 2 [2] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head72 : checkBatch headTable true 25 (-4) 7 2 [2] = true := Head72Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head73Proof : PLift (checkBatch headTable true 25 (-4) 7 2 [3] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head73 : checkBatch headTable true 25 (-4) 7 2 [3] = true := Head73Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head74Proof : PLift (checkBatch headTable true 25 (-4) 7 2 [4] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head74 : checkBatch headTable true 25 (-4) 7 2 [4] = true := Head74Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head75Proof : PLift (checkBatch headTable true 25 (-4) 7 2 [5] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head75 : checkBatch headTable true 25 (-4) 7 2 [5] = true := Head75Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head76Proof : PLift (checkBatch headTable true 25 (-4) 7 2 [6] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head76 : checkBatch headTable true 25 (-4) 7 2 [6] = true := Head76Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head77Proof : PLift (checkBatch headTable true 25 (-4) 7 2 [7] = true) := ⟨by
    decide +kernel⟩

private theorem Head77 : checkBatch headTable true 25 (-4) 7 2 [7] = true := Head77Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head78Proof : PLift (checkBatch headTable true 25 (-4) 7 2 [8] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head78 : checkBatch headTable true 25 (-4) 7 2 [8] = true := Head78Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head79Proof : PLift (checkBatch headTable true 25 (-4) 7 2 [9] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel⟩

private theorem Head79 : checkBatch headTable true 25 (-4) 7 2 [9] = true := Head79Proof.down

theorem Head7 : checkBatch headTable true 25 (-4) 7 3 [] = true := by
  apply checkBatch_of_next
  intro d bound
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Head70
  · exact Head71
  · exact Head72
  · exact Head73
  · exact Head74
  · exact Head75
  · exact Head76
  · exact Head77
  · exact Head78
  · exact Head79

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head80Proof : PLift (checkBatch headTable true 25 (-4) 8 2 [0] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel⟩

private theorem Head80 : checkBatch headTable true 25 (-4) 8 2 [0] = true := Head80Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head81Proof : PLift (checkBatch headTable true 25 (-4) 8 2 [1] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head81 : checkBatch headTable true 25 (-4) 8 2 [1] = true := Head81Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head82Proof : PLift (checkBatch headTable true 25 (-4) 8 2 [2] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head82 : checkBatch headTable true 25 (-4) 8 2 [2] = true := Head82Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head83Proof : PLift (checkBatch headTable true 25 (-4) 8 2 [3] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel⟩

private theorem Head83 : checkBatch headTable true 25 (-4) 8 2 [3] = true := Head83Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head84Proof : PLift (checkBatch headTable true 25 (-4) 8 2 [4] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel⟩

private theorem Head84 : checkBatch headTable true 25 (-4) 8 2 [4] = true := Head84Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head85Proof : PLift (checkBatch headTable true 25 (-4) 8 2 [5] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head85 : checkBatch headTable true 25 (-4) 8 2 [5] = true := Head85Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head86Proof : PLift (checkBatch headTable true 25 (-4) 8 2 [6] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head86 : checkBatch headTable true 25 (-4) 8 2 [6] = true := Head86Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head87Proof : PLift (checkBatch headTable true 25 (-4) 8 2 [7] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head87 : checkBatch headTable true 25 (-4) 8 2 [7] = true := Head87Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head88Proof : PLift (checkBatch headTable true 25 (-4) 8 2 [8] = true) := ⟨by
    decide +kernel⟩

private theorem Head88 : checkBatch headTable true 25 (-4) 8 2 [8] = true := Head88Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head89Proof : PLift (checkBatch headTable true 25 (-4) 8 2 [9] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head89 : checkBatch headTable true 25 (-4) 8 2 [9] = true := Head89Proof.down

theorem Head8 : checkBatch headTable true 25 (-4) 8 3 [] = true := by
  apply checkBatch_of_next
  intro d bound
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Head80
  · exact Head81
  · exact Head82
  · exact Head83
  · exact Head84
  · exact Head85
  · exact Head86
  · exact Head87
  · exact Head88
  · exact Head89

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head90Proof : PLift (checkBatch headTable true 25 (-4) 9 2 [0] = true) := ⟨by
    decide +kernel⟩

private theorem Head90 : checkBatch headTable true 25 (-4) 9 2 [0] = true := Head90Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head91Proof : PLift (checkBatch headTable true 25 (-4) 9 2 [1] = true) := ⟨by
    decide +kernel⟩

private theorem Head91 : checkBatch headTable true 25 (-4) 9 2 [1] = true := Head91Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head92Proof : PLift (checkBatch headTable true 25 (-4) 9 2 [2] = true) := ⟨by
    decide +kernel⟩

private theorem Head92 : checkBatch headTable true 25 (-4) 9 2 [2] = true := Head92Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head93Proof : PLift (checkBatch headTable true 25 (-4) 9 2 [3] = true) := ⟨by
    decide +kernel⟩

private theorem Head93 : checkBatch headTable true 25 (-4) 9 2 [3] = true := Head93Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head94Proof : PLift (checkBatch headTable true 25 (-4) 9 2 [4] = true) := ⟨by
    decide +kernel⟩

private theorem Head94 : checkBatch headTable true 25 (-4) 9 2 [4] = true := Head94Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head95Proof : PLift (checkBatch headTable true 25 (-4) 9 2 [5] = true) := ⟨by
    decide +kernel⟩

private theorem Head95 : checkBatch headTable true 25 (-4) 9 2 [5] = true := Head95Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head96Proof : PLift (checkBatch headTable true 25 (-4) 9 2 [6] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head96 : checkBatch headTable true 25 (-4) 9 2 [6] = true := Head96Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head97Proof : PLift (checkBatch headTable true 25 (-4) 9 2 [7] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel⟩

private theorem Head97 : checkBatch headTable true 25 (-4) 9 2 [7] = true := Head97Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head98Proof : PLift (checkBatch headTable true 25 (-4) 9 2 [8] = true) := ⟨by
    apply checkBatch_of_next
    intro d bound
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · apply checkBatch_of_next
      intro d bound
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · decide +kernel
    · decide +kernel⟩

private theorem Head98 : checkBatch headTable true 25 (-4) 9 2 [8] = true := Head98Proof.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def Head99Proof : PLift (checkBatch headTable true 25 (-4) 9 2 [9] = true) := ⟨by
    decide +kernel⟩

private theorem Head99 : checkBatch headTable true 25 (-4) 9 2 [9] = true := Head99Proof.down

theorem Head9 : checkBatch headTable true 25 (-4) 9 3 [] = true := by
  apply checkBatch_of_next
  intro d bound
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Head90
  · exact Head91
  · exact Head92
  · exact Head93
  · exact Head94
  · exact Head95
  · exact Head96
  · exact Head97
  · exact Head98
  · exact Head99

theorem headChecks : HeadChecks := by
  intro d bound nonzero
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (nonzero rfl).elim
  · exact checkRoot_of_batch (by decide : 3 ≤ 7) Head1
  · exact checkRoot_of_batch (by decide : 3 ≤ 7) Head2
  · exact checkRoot_of_batch (by decide : 3 ≤ 7) Head3
  · exact checkRoot_of_batch (by decide : 3 ≤ 7) Head4
  · exact checkRoot_of_batch (by decide : 3 ≤ 7) Head5
  · exact checkRoot_of_batch (by decide : 3 ≤ 7) Head6
  · exact checkRoot_of_batch (by decide : 3 ≤ 7) Head7
  · exact checkRoot_of_batch (by decide : 3 ≤ 7) Head8
  · exact checkRoot_of_batch (by decide : 3 ≤ 7) Head9

end A323831Verify.Replays

theorem OMA.solution : OMA.R_oeis_a323831_R1.H2 :=
  (A323831Verify.verifiedBounds A323831Verify.Replays.headChecks
    A323831Verify.Replays.tailChecks).2.2
