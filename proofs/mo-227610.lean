import OMAStatements.S_mo_227610
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Perm.Basic

/-!
# Product tables for comparing residuals and a sharp two-input adversary

Source: https://mathoverflow.net/questions/227610 (joro).
For each layer of the first order retain only one path to each state.
When two paths merge, test the corresponding restrictions of the second
diagram in its own order. This avoids reordering either diagram.
-/

namespace OMA.P_mo_227610
open OMA.S_mo_227610

variable {n m k : ℕ}

theorem walk_ext (A : Table n m) (L : List (Fin n)) (x y : Input n)
    (h : ∀ i ∈ L, x i = y i) (q : State m) :
    walk A x L q = walk A y L q := by
  induction L generalizing q with
  | nil => rfl
  | cons i t ih =>
    simp only [walk, h i (by simp)]
    exact ih (fun j hj => h j (by simp [hj])) _

-- At the leading position both values can be prescribed independently
-- of the suffix. This is where the ordered read-once condition is used.
theorem pair_iff (B : Table n k) (g h : Fin n → Bool → Bool)
    (L : List (Fin n)) (hd : L.Nodup) (u v : State k) :
    (u,v) ∈ pairs B g h L ↔ ∀ x : Input n,
      walk B (fun j => g j (x j)) L u = walk B (fun j => h j (x j)) L v := by
  induction L generalizing u v with
  | nil =>
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, walk]
    exact ⟨fun e _ => e, fun f => f (fun _ => false)⟩
  | cons i t ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hd
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, ih ht, walk]
    constructor
    · rintro ⟨hf,hg⟩ x
      cases e : x i
      · exact hf x
      · exact hg x
    · intro he
      have takeBit (b : Bool) (x : Input n) :
          walk B (fun j => g j (x j)) t (step B i u (g i b)) =
          walk B (fun j => h j (x j)) t (step B i v (h i b)) := by
        have e := he (Function.update x i b)
        simp only [Function.update_self] at e
        have hs (f : Fin n → Bool → Bool) (q : State k) :
            walk B (fun j => f j (Function.update x i b j)) t q =
            walk B (fun j => f j (x j)) t q := by
          apply walk_ext
          intro j hj
          rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
        rw [hs g, hs h] at e
        exact e
      exact ⟨takeBit false, takeBit true⟩

def fill (L : List (Fin n)) (a x : Input n) : Input n :=
  fun j => if j ∈ L then x j else a j

theorem equalOn_iff (B : Table n k) (v : State k) (π : Equiv.Perm (Fin n))
    (L : List (Fin n)) (a d : Input n) :
    equalOn B v π L a d = true ↔ ∀ x : Input n,
      value B v (fill L a x ∘ π) = value B v (fill L d x ∘ π) := by
  rw [equalOn, decide_eq_true_eq, pair_iff _ _ _ _ (List.nodup_finRange n)]
  constructor
  · exact fun h x => h (x ∘ π)
  · intro h x
    specialize h (x ∘ π.symm)
    simpa only [value, Function.comp_def, fill, mask, Equiv.symm_apply_apply] using h

theorem thin_spec (rows : List (Row n m)) :
    ((thin rows).map Prod.fst).Nodup ∧
    (∀ r ∈ thin rows, r ∈ rows) ∧
    (∀ r ∈ rows, ∃ z ∈ thin rows, z.1 = r.1) := by
  induction rows with
  | nil => simp [thin]
  | cons r rs ih =>
    obtain ⟨hn,hs,hc⟩ := ih
    rw [thin]
    split
    · rename_i h
      simp only [List.any_eq_true, decide_eq_true_eq] at h
      refine ⟨hn, fun z hz => List.mem_cons_of_mem _ (hs z hz), ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h
      · exact hc z hz
    · rename_i h
      simp only [List.any_eq_true, decide_eq_true_eq] at h
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        exact ⟨fun hm => h (List.mem_map.mp hm), hn⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs z hz)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨z, List.mem_cons_self, rfl⟩
        · obtain ⟨w,hw,e⟩ := hc z hz
          exact ⟨w, List.mem_cons_of_mem _ hw, e⟩

end OMA.P_mo_227610

namespace OMA.P_mo_227610
open OMA.S_mo_227610
variable {n m k : ℕ} (A : Table n m) (B : Table n k) (v : State k) (π : Equiv.Perm (Fin n))

-- A row stores a state of A and an assignment to the already read variables.
def agrees (L : List (Fin n)) (r : Row n m) : Prop :=
  ∀ x, walk A x L r.1 = value B v (fill L r.2 x ∘ π)

theorem fill_step (t : List (Fin n)) (i : Fin n) (a x : Input n) (hi : i ∉ t) :
    fill (i :: t) a x = fill t (Function.update a i (x i)) x := by
  funext j
  by_cases hj : j = i
  · subst j; simp [fill, hi]
  · simp [fill,hj]

theorem expand_iff (i : Fin n) (t : List (Fin n)) (hi : i ∉ t) (rows : List (Row n m)) :
    (∀ r ∈ expandRows A i rows, agrees A B v π t r) ↔
    (∀ r ∈ rows, agrees A B v π (i :: t) r) := by
  constructor
  · intro h r hr x
    have hm : extendRow A i r (x i) ∈ expandRows A i rows := by
      refine List.mem_flatMap.mpr ⟨r,hr,?_⟩
      cases x i <;> simp
    rw [walk, fill_step _ _ _ _ hi]
    exact h _ hm x
  · intro h z hz
    obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp hz
    have both (b : Bool) : agrees A B v π t (extendRow A i r b) := by
      intro x
      have hv := h r hr (Function.update x i b)
      rw [walk, fill_step _ _ _ _ hi, Function.update_self] at hv
      have ht : fill t (Function.update r.2 i b) (Function.update x i b) =
          fill t (Function.update r.2 i b) x := by
        funext j
        by_cases hj : j = i
        · subst j; simp [fill,hi]
        · simp [fill,hj]
      rw [ht] at hv
      refine Eq.trans (walk_ext A t x (Function.update x i b) ?_ _) hv
      exact fun j hj => (Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _).symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact both false
    · exact both true

theorem compress_iff (L : List (Fin n)) (rows : List (Row n m)) :
    ((rows.all (sameRow B v π L (thin rows))) = true ∧
      ∀ z ∈ thin rows, agrees A B v π L z) ↔ ∀ r ∈ rows, agrees A B v π L r := by
  obtain ⟨_,hs,hc⟩ := thin_spec rows
  rw [List.all_eq_true]
  constructor
  · rintro ⟨he,ht⟩ r hr
    specialize he r hr
    unfold sameRow at he
    split at he
    · contradiction
    · rename_i z hz
      have eq : z.1 = r.1 := by simpa using List.find?_some hz
      intro x
      rw [← eq, ht z (List.mem_of_find?_eq_some hz) x]
      exact ((equalOn_iff _ _ _ _ _ _).mp he x).symm
  · intro h
    refine ⟨?_, fun z hz => h z (hs z hz)⟩
    intro r hr
    unfold sameRow
    split
    · rename_i hn
      obtain ⟨z,hz,he⟩ := hc r hr
      exact (List.find?_eq_none.mp hn z hz (decide_eq_true he)).elim
    · rename_i z hz
      have eq : z.1 = r.1 := by simpa using List.find?_some hz
      apply (equalOn_iff _ _ _ _ _ _).mpr
      intro x
      rw [← h r hr x, ← h z (hs z (List.mem_of_find?_eq_some hz)) x, eq]

theorem scan_iff (L : List (Fin n)) (hd : L.Nodup) (rows : List (Row n m)) :
    (scan A B v π L rows).1 = true ↔ ∀ r ∈ rows, agrees A B v π L r := by
  induction L generalizing rows with
  | nil =>
    simp only [scan, List.all_eq_true, beq_iff_eq]
    constructor
    · intro h r hr x
      simpa [walk, fill, Function.comp_def] using h r hr
    · intro h r hr
      simpa [walk, fill, Function.comp_def] using h r hr (fun _ => false)
  | cons i t ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hd
    simp only [scan, Bool.and_eq_true, ih ht]
    exact (compress_iff A B v π t _).trans (expand_iff A B v π i t hi rows)

end OMA.P_mo_227610

namespace OMA.P_mo_227610
open OMA.S_mo_227610
variable {n m k : ℕ}

theorem thin_length (rs : List (Row n m)) : (thin rs).length ≤ m + 2 := by
  simpa [State, Fintype.card_sum] using (thin_spec rs).1.length_le_card

theorem expand_length (A : Table n m) (i : Fin n) (rs : List (Row n m)) :
    (expandRows A i rs).length = 2 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    unfold expandRows at *
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp [Nat.mul_add, Nat.add_comm]

theorem scan_bound (A : Table n m) (B : Table n k) (v : State k) (π : Equiv.Perm (Fin n))
    (L : List (Fin n)) (rs : List (Row n m)) (hs : rs.length ≤ m+2) :
    (scan A B v π L rs).2 ≤ L.length * (2 * (m+2) * ((n+1) * ((k+2)*(k+2)))) := by
  induction L generalizing rs with
  | nil => exact Nat.zero_le _
  | cons i t ih =>
    simp only [scan, expand_length, List.length_cons]
    rw [Nat.succ_mul t.length, Nat.add_comm (t.length * _)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hs))
      (ih _ (thin_length _))

theorem verified (A : Table n m) (u : State m) (B : Table n k) (v : State k)
    (π : Equiv.Perm (Fin n)) :
    ((verify A u B v π).1 = true ↔ ∀ x, value A u x = value B v (x ∘ π)) ∧
    (verify A u B v π).2 ≤ n * (2 * (m+2) * ((n+1) * ((k+2)*(k+2)))) := by
  constructor
  · rw [verify, scan_iff _ _ _ _ _ (List.nodup_finRange n)]
    have hf (a x : Input n) : fill (List.finRange n) a x = x := by
      funext j
      simp [fill, List.mem_finRange]
    simp only [List.mem_singleton, forall_eq, agrees, hf, value]
  · simpa only [verify,List.length_finRange] using
      scan_bound A B v π (List.finRange n) [(u, fun _ => false)] (by simp)

end OMA.P_mo_227610

namespace OMA.P_mo_227610
open OMA.S_mo_227610
variable {n m k : ℕ}

-- Reading an arbitrary set of entries leaves only a finite computation
-- at the leaf. This lemma does not assume the two variable orders agree.
theorem readAll (u : State m) (v : State k) (L : List (Fin m)) (R : List (Fin k))
    (a : Table n m) (b : Table n k) :
    ∃ T : Test n m k, ∀ (A : Table n m) (B : Table n k),
      (∀ i, i ∉ L → A i = a i) → (∀ j, j ∉ R → B j = b j) →
      ((play A B T).1 = true ↔ Iso A u B v) ∧ (play A B T).2 = L.length + R.length := by
  classical
  induction L generalizing a with
  | nil =>
    induction R generalizing b with
    | nil =>
      refine ⟨.done (decide (Iso a u b v)), ?_⟩
      intro A B ha hb
      have aa : A = a := funext fun i => ha i (by simp)
      have bb : B = b := funext fun i => hb i (by simp)
      subst A B
      simp [play]
    | cons j R ih =>
      have ex := fun x => ih (Function.update b j x)
      refine ⟨.right j (fun x => (ex x).choose), ?_⟩
      intro A B ha hb
      have hb' : ∀ i, i ∉ R → B i = Function.update b j (B j) i := by
        intro i hi
        by_cases h : i = j
        · simp [h]
        · rw [Function.update_of_ne h, hb i (by simp [h,hi])]
      obtain ⟨h₁,h₂⟩ := (ex (B j)).choose_spec A B ha hb'
      exact ⟨h₁, by rw [List.length_cons, Nat.add_succ]; exact congrArg Nat.succ h₂⟩
  | cons i L ih =>
    have ex := fun x => ih (Function.update a i x)
    refine ⟨.left i (fun x => (ex x).choose), ?_⟩
    intro A B ha hb
    have ha' : ∀ j, j ∉ L → A j = Function.update a i (A i) j := by
      intro j hj
      by_cases h : j = i
      · simp [h]
      · rw [Function.update_of_ne h, ha j (by simp [h,hj])]
    obtain ⟨h₁,h₂⟩ := (ex (A i)).choose_spec A B ha' hb
    exact ⟨h₁, by simp only [play, h₂, List.length_cons, Nat.succ_add]⟩

theorem upper (u : State m) (v : State k) :
    ∃ T : Test n m k, Correct u v T ∧ ∀ A B, (play A B T).2 ≤ m + k := by
  by_cases h : ∃ (_ : Table n m) (_ : Table n k), True
  · obtain ⟨a,b,_⟩ := h
    obtain ⟨T,hT⟩ := readAll u v (List.finRange m) (List.finRange k) a b
    have ok (A : Table n m) (B : Table n k) :=
      hT A B (fun i hi => (hi (List.mem_finRange i)).elim)
        (fun j hj => (hj (List.mem_finRange j)).elim)
    exact ⟨T, fun A B _ _ => (ok A B).1,
      fun A B => by simpa only [List.length_finRange] using (ok A B).2.le⟩
  · exact ⟨.done false, fun A B => (h ⟨A,B,trivial⟩).elim,
      fun A B => (h ⟨A,B,trivial⟩).elim⟩

-- One unqueried record would be enough to change a yes instance to a no.
def trace (A : Table n m) (B : Table n k) : Test n m k → List (Fin m ⊕ Fin k)
  | .done _ => []
  | .left i c => .inl i :: trace A B (c (A i))
  | .right j c => .inr j :: trace A B (c (B j))

theorem trace_length (A : Table n m) (B : Table n k) (T : Test n m k) :
    (trace A B T).length = (play A B T).2 := by
  induction T with
  | done => rfl
  | left i c ih => simp [trace,play,ih]
  | right j c ih => simp [trace,play,ih]

theorem trace_congr (A a : Table n m) (B b : Table n k) (T : Test n m k)
    (ha : ∀ i, .inl i ∈ trace A B T → A i = a i)
    (hb : ∀ j, .inr j ∈ trace A B T → B j = b j) :
    play A B T = play a b T := by
  induction T with
  | done => rfl
  | left i c ih =>
    have e := ha i (by simp [trace])
    have h := ih (A i) (fun j hj => ha j (by simp [trace,hj]))
      (fun j hj => hb j (by simp [trace,hj]))
    simp only [play, ← e, h]
  | right i c ih =>
    have e := hb i (by simp [trace])
    have h := ih (B i) (fun j hj => ha j (by simp [trace,hj]))
      (fun j hj => hb j (by simp [trace,hj]))
    simp only [play, ← e, h]

end OMA.P_mo_227610

namespace OMA.P_mo_227610
open OMA.S_mo_227610
variable {n m k : ℕ}

-- For unequal sizes the two chains compute the first variable. Marking
-- a single record makes the all-true assignment fail. All internal nodes
-- remain reachable, by taking the low branch at the marked node.
def advance (i : Fin m) : State m :=
  if h : i.val + 1 < m then .inl ⟨i.val + 1,h⟩ else .inr true

def allow (bad : Fin m → Bool) (i : Fin m) (b : Bool) : Bool :=
  if bad i then !b else if i.val = 0 then b else true

def chain (h : m ≤ n) (bad : Fin m → Bool) : Table n m :=
  fun i => (i.castLE h, fun b => if allow bad i b then advance i else .inr false)

theorem chain_ordered (h : m ≤ n) (bad : Fin m → Bool) : Ordered (chain h bad) := by
  intro i b j he
  simp only [chain] at he ⊢
  split at he
  · unfold advance at he
    split at he
    · cases he; exact Nat.lt_succ_self _
    · contradiction
  · contradiction

theorem sink (A : Table n m) (x : Input n) (t : List (Fin n)) (b : Bool) :
    walk A x t (.inr b) = b := by
  induction t with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem chain_walk (h : m ≤ n) (bad : Fin m → Bool) (x : Input n)
    (L : List (Fin n)) (hd : L.Pairwise (· < ·)) (i : Fin m)
    (hc : ∀ j : Fin m, i.val ≤ j.val → j.castLE h ∈ L) :
    walk (chain h bad) x L (.inl i) = true ↔
      ∀ j : Fin m, i.val ≤ j.val → allow bad j (x (j.castLE h)) = true := by
  induction L generalizing i with
  | nil => exact (List.not_mem_nil (hc i (Nat.le_refl _))).elim
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hd
    rw [walk]
    by_cases he : i.castLE h = a
    · subst a
      simp only [step, chain, if_true]
      by_cases hi : allow bad i (x (i.castLE h)) = true
      · rw [if_pos hi, advance]
        split
        · rename_i hn
          let u : Fin m := ⟨i.val+1,hn⟩
          have hnext (j : Fin m) (hj : u.val ≤ j.val) : j.castLE h ∈ t := by
            have gt : i.val < j.val := hj
            rcases List.mem_cons.mp (hc j gt.le) with eq | hj'
            · have := congrArg Fin.val eq
              simp only [Fin.val_castLE] at this
              omega
            · exact hj'
          rw [ih ht u hnext]
          constructor
          · intro H j hj
            rcases eq_or_lt_of_le hj with eq | lt
            · rw [← Fin.ext eq]; exact hi
            · exact H j lt
          · exact fun H j hj => H j (Nat.le_trans (Nat.le_succ _) hj)
        · rename_i hn
          rw [sink]
          refine iff_of_true rfl ?_
          intro j hj
          have eq : i = j := Fin.ext (by omega)
          subst j; exact hi
      · rw [if_neg hi, sink]
        exact ⟨by intro h'; contradiction, fun H => (hi (H i (Nat.le_refl _))).elim⟩
    · have hmem : i.castLE h ∈ t := (List.mem_cons.mp (hc i (Nat.le_refl _))).resolve_left he
      have lt := ha _ hmem
      simp only [step, chain, he]
      apply ih ht
      intro j hj
      rcases List.mem_cons.mp (hc j hj) with eq | hm
      · rw [← eq] at lt
        exact (Nat.not_lt_of_le hj lt).elim
      · exact hm

def start (p : 0 < m) : State m := .inl ⟨0,p⟩

theorem chain_value (p : 0 < m) (h : m ≤ n) (bad : Fin m → Bool) (x : Input n) :
    value (chain h bad) (start p) x = true ↔
      ∀ j : Fin m, allow bad j (x (j.castLE h)) = true := by
  simpa only [value, start, Nat.zero_le, forall_const] using
    chain_walk h bad x (List.finRange n) (List.pairwise_lt_finRange n)
      ⟨0,p⟩ (fun j _ => List.mem_finRange _)

theorem first_value (p : 0 < m) (h : m ≤ n) (x : Input n) :
    value (chain h (fun _ => false)) (start p) x = x ⟨0, Nat.lt_of_lt_of_le p h⟩ := by
  apply Bool.eq_iff_iff.mpr
  rw [chain_value]
  constructor
  · exact fun H => H ⟨0,p⟩
  · intro hx j
    simp only [allow, Bool.false_eq_true, if_false]
    split
    · rename_i e
      have eq : j.castLE h = (⟨0, Nat.lt_of_lt_of_le p h⟩ : Fin n) := Fin.ext e
      rw [eq]; exact hx
    · rfl

def mark (i : Fin m) : Fin m → Bool := fun j => decide (j = i)

theorem changed (p : 0 < m) (h : m ≤ n) (i : Fin m) :
    value (chain h (mark i)) (start p) (fun _ => true) ≠ true := by
  intro hv
  have hx := (chain_value p h (mark i) (fun _ => true)).mp hv i
  simp [allow,mark] at hx

theorem same_entry (h : m ≤ n) (i j : Fin m) (hne : j ≠ i) :
    chain h (fun _ => false) j = chain h (mark i) j := by
  simp [chain,allow,mark,hne]

end OMA.P_mo_227610

namespace OMA.P_mo_227610
open OMA.S_mo_227610
variable {n : ℕ}

-- Three kinds of memory: empty, one vertex, or a nonedge. An edge
-- or any third selected vertex leads directly to the accepting sink.
abbrev Mem (n : ℕ) := Option (Option (Fin n))
abbrev Numbering (n : ℕ) := (Fin n × Mem n) ≃ Fin (n*(n+2))

def loc (e : Numbering n) (d : ℕ) (s : Mem n) : State (n*(n+2)) :=
  if h : d < n then .inl (e (⟨d,h⟩,s)) else .inr false

def go (e : Numbering n) (G : GraphBits n) (i : Fin n) (s : Mem n) (b : Bool) :
    State (n*(n+2)) :=
  if b then
    match s with
    | none => loc e (i.val+1) (some (some i))
    | some (some j) => if G j i then .inr true else loc e (i.val+1) (some none)
    | some none => .inr true
  else loc e (i.val+1) s

def encode (e : Numbering n) (G : GraphBits n) : Table n (n*(n+2)) :=
  fun r => ((e.symm r).1, go e G (e.symm r).1 (e.symm r).2)

theorem local_bit (e : Numbering n) (r : Fin (n*(n+2))) :
    ∃ i j, ∀ G H : GraphBits n, G i j = H i j → encode e G r = encode e H r := by
  obtain ⟨⟨i,s⟩,rfl⟩ := e.surjective r
  cases s with
  | none =>
    refine ⟨i,i,fun G H _ => ?_⟩
    simp [encode,funext_iff,go]
  | some s =>
    cases s with
    | none =>
      refine ⟨i,i,fun G H _ => ?_⟩
      simp [encode,funext_iff,go]
    | some j =>
      refine ⟨j,i,fun G H he => ?_⟩
      simp [encode,funext_iff,go,he]

theorem encode_order (e : Numbering n) (G : GraphBits n) : Ordered (encode e G) := by
  intro r b v h
  obtain ⟨⟨i,s⟩,rfl⟩ := e.surjective r
  simp only [encode, Equiv.symm_apply_apply] at h ⊢
  have next (s : Mem n) (hv : loc e (i.val+1) s = .inl v) : i < (e.symm v).1 := by
    unfold loc at hv
    split at hv
    · cases hv; rw [Equiv.symm_apply_apply]; exact Nat.lt_succ_self _
    · contradiction
  unfold go at h
  split at h
  · split at h
    · exact next _ h
    · split at h
      · contradiction
      · exact next _ h
    · contradiction
  · exact next _ h

def score (G : GraphBits n) : List (Fin n) → Bool
  | [] => false
  | [_] => false
  | [i,j] => G i j
  | _ :: _ :: _ :: _ => true

def future (G : GraphBits n) (s : Mem n) (L : List (Fin n)) : Bool :=
  match s with
  | none => score G L
  | some (some j) => score G (j :: L)
  | some none => !L.isEmpty

theorem graph_walk (e : Numbering n) (G : GraphBits n) (x : Input n) (L : List (Fin n))
    (hd : L.Pairwise (· < ·)) (d : ℕ) (hc : ∀ j : Fin n, j ∈ L ↔ d ≤ j.val) (s : Mem n) :
    walk (encode e G) x L (loc e d s) = future G s (L.filter x) := by
  induction L generalizing d s with
  | nil =>
    have h : ¬ d < n := fun h => List.not_mem_nil ((hc ⟨d,h⟩).mpr (Nat.le_refl _))
    simp only [loc, dif_neg h, walk, output, List.filter_nil]
    rcases s with _ | (_ | j) <;> rfl
  | cons i t ih =>
    obtain ⟨hi,ht⟩ := List.pairwise_cons.mp hd
    have di := (hc i).mp List.mem_cons_self
    have de : d = i.val := by
      have dn := Nat.lt_of_le_of_lt di i.isLt
      rcases List.mem_cons.mp ((hc ⟨d,dn⟩).mpr (Nat.le_refl _)) with he | hm
      · exact congrArg Fin.val he
      · have bad : i.val < d := hi _ hm
        omega
    subst d
    have tail (j : Fin n) : j ∈ t ↔ i.val + 1 ≤ j.val := by
      refine ⟨fun h => hi j h, fun hj => ?_⟩
      rcases List.mem_cons.mp ((hc j).mpr (Nat.le_trans (Nat.le_succ _) hj)) with he | hm
      · subst j; omega
      · exact hm
    have at_i : loc e i.val s = .inl (e (i,s)) := by simp [loc,i.isLt]
    rw [at_i, walk]
    simp only [step,encode,Equiv.symm_apply_apply,if_true,List.filter_cons]
    cases hb : x i with
    | false => simpa only [go, Bool.false_eq_true, if_false] using ih ht _ tail s
    | true =>
      rcases s with _ | (_ | j)
      · simp only [go, if_true, ih ht _ tail, future]
      · simp only [go, if_true, sink, future,List.isEmpty_cons,Bool.not_false]
      · cases hji : G j i <;>
          simp only [go,hji,if_true,Bool.false_eq_true,if_false,sink,ih ht _ tail,future] <;>
          cases t.filter x <;> simp [score,hji]

theorem graph_value (e : Numbering n) (G : GraphBits n) (x : Input n) :
    value (encode e G) (loc e 0 none) x = score G ((List.finRange n).filter x) := by
  exact graph_walk e G x _ (List.pairwise_lt_finRange n) 0
    (fun j => iff_of_true (List.mem_finRange _) (Nat.zero_le _)) none

end OMA.P_mo_227610

namespace OMA.P_mo_227610
open OMA.S_mo_227610
variable {n : ℕ}

theorem big_score (G : GraphBits n) (L : List (Fin n)) (h : 3 ≤ L.length) :
    score G L = true := by
  match L with
  | [] | [_] | [_,_] => simp at h
  | _ :: _ :: _ :: _ => rfl

theorem score_perm (G : GraphBits n) (hg : Simple G) {L R : List (Fin n)}
    (h : L.Perm R) : score G L = score G R := by
  induction h with
  | nil => rfl
  | cons i p ih =>
    rename_i l r
    by_cases hs : 2 ≤ l.length
    · exact (big_score G _ (by simp; omega : 3 ≤ (i :: l).length)).trans
        (big_score G _ (by rw [List.length_cons, ← p.length_eq]; omega : 3 ≤ (i :: r).length)).symm
    · cases l with
      | nil =>
        have e := p.length_eq
        have hr : r = [] := List.length_eq_zero_iff.mp e.symm
        rw [hr]
      | cons j l =>
        have e : l = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at hs; omega)
        subst l
        have eq : r = [j] := by simpa using p.symm
        rw [eq]
  | swap i j t =>
    cases t with
    | nil => exact hg.2 j i
    | cons => rfl
  | trans _ _ ha hb => exact ha.trans hb

theorem filter_sub (x y : Input n) (h : ∀ i, x i = true → y i = true)
    (L : List (Fin n)) : (L.filter x).Sublist (L.filter y) := by
  induction L with
  | nil => exact .slnil
  | cons i t ih =>
    rw [List.filter_cons, List.filter_cons]
    by_cases hx : x i = true
    · rw [if_pos hx, if_pos (h i hx)]
      exact ih.cons_cons _
    · rw [if_neg hx]
      split
      · exact ih.cons _
      · exact ih

theorem monotone_score (G : GraphBits n) {L R : List (Fin n)}
    (h : L.Sublist R) (hx : score G L = true) : score G R = true := by
  by_cases hr : 3 ≤ R.length
  · exact big_score G R hr
  · have hl : 2 ≤ L.length := by
      match L with
      | [] | [_] => simp [score] at hx
      | _ :: _ :: _ => simp
    rw [← h.eq_of_length_le (by omega)]
    exact hx

theorem rename_score (G : GraphBits n) (hg : Simple G) (π : Equiv.Perm (Fin n)) (x : Input n) :
    score G ((List.finRange n).filter x) =
    score (fun i j => G (π i) (π j)) ((List.finRange n).filter (x ∘ π)) := by
  have p : (List.finRange n).Perm ((List.finRange n).map π) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange n)
      ((List.nodup_finRange n).map π.injective)).mpr
    intro j
    exact iff_of_true (List.mem_finRange j)
      (List.mem_map.mpr ⟨π.symm j,List.mem_finRange _,π.apply_symm_apply _⟩)
  have e := score_perm G hg (p.filter x)
  rw [List.filter_map] at e
  rw [e]
  match (List.finRange n).filter (x ∘ π) with
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ => rfl

theorem read_edge (G : GraphBits n) (hg : Simple G) (i j : Fin n) (hne : i ≠ j) :
    score G ((List.finRange n).filter (fun a => decide (a = i ∨ a = j))) = G i j := by
  have p : ((List.finRange n).filter (fun a => decide (a = i ∨ a = j))).Perm [i,j] := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) (by simp [hne])).mpr
    intro a
    simp [List.mem_finRange]
  exact score_perm G hg p

theorem projection_all (n : ℕ) : Projection n := by
  let e : Numbering n := Fintype.equivFinOfCardEq (by
    simp [Mem, Fintype.card_prod, Fintype.card_option])
  refine ⟨loc e 0 none, encode e, local_bit e, encode_order e, ?_, ?_⟩
  · intro G _ x y h
    rw [graph_value, graph_value]
    exact monotone_score G (filter_sub x y h _)
  · intro G H hg hh π
    let D : GraphBits n := fun i j => G (π i) (π j)
    have hd : Simple D := ⟨fun i => hg.1 _, fun i j => hg.2 _ _⟩
    simp only [graph_value, rename_score G hg π]
    constructor
    · intro eq i j
      by_cases he : i = j
      · subst j; rw [hg.1,hh.1]
      · let y : Input n := fun a => decide (a = i ∨ a = j)
        have hcomp : (y ∘ π.symm) ∘ π = y := by funext a; simp
        have ev := eq (y ∘ π.symm)
        rw [hcomp] at ev
        exact (read_edge D hd i j he).symm.trans (ev.trans (read_edge H hh i j he))
    · intro edges x
      have eq : D = H := funext fun i => funext (edges i)
      exact congrArg (fun U => score U ((List.finRange n).filter (x ∘ π))) eq

end OMA.P_mo_227610

namespace OMA.P_mo_227610
open OMA.S_mo_227610
variable {n m k : ℕ}

theorem lower (p : 0 < m) (q : 0 < k) (h : m ≤ n) (g : k ≤ n) :
    ∃ (u : State m) (v : State k) (A : Table n m) (B : Table n k),
      Ordered A ∧ Ordered B ∧ Iso A u B v ∧
      ∀ T : Test n m k, Correct u v T → m + k ≤ (play A B T).2 := by
  let A := chain h (fun _ => false)
  let B := chain g (fun _ => false)
  have ha : Ordered A := chain_ordered h _
  have hb : Ordered B := chain_ordered g _
  have iso : Iso A (start p) B (start q) := by
    refine ⟨Equiv.refl _, fun x => ?_⟩
    exact (first_value p h x).trans (first_value q g x).symm
  refine ⟨start p, start q, A, B, ha, hb, iso, ?_⟩
  intro T ok
  have yes := (ok A B ha hb).mpr iso
  have all : ∀ e, e ∈ trace A B T := by
    rintro (i | j)
    · by_contra hn
      have diff := trace_congr A (chain h (mark i)) B B T
        (fun w hw => same_entry h i w (by intro e; subst w; exact hn hw))
        (fun _ _ => rfl)
      rw [diff] at yes
      obtain ⟨π,hπ⟩ := (ok _ _ (chain_ordered h _) hb).mp yes
      have e := hπ (fun _ => true)
      exact changed p h i (e.trans (first_value q g _))
    · by_contra hn
      have diff := trace_congr A A B (chain g (mark j)) T
        (fun _ _ => rfl)
        (fun w hw => same_entry g j w (by intro e; subst w; exact hn hw))
      rw [diff] at yes
      obtain ⟨π,hπ⟩ := (ok _ _ ha (chain_ordered g _)).mp yes
      have e := hπ (fun _ => true)
      exact changed q g j (e.symm.trans (first_value p h _))
  have complete : (trace A B T).toFinset = Finset.univ := by
    ext e
    simp [all e]
  have bound := (trace A B T).toFinset_card_le
  rw [complete, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, trace_length] at bound
  exact bound

end OMA.P_mo_227610

open OMA.P_mo_227610

theorem OMA.solution : type_of% @OMA.S_mo_227610.main := by
  exact ⟨fun _ _ _ A u B v π _ _ => verified A u B v π, projection_all,
    fun _ _ _ u v => upper u v, fun _ _ _ p q h g => lower p q h g⟩
