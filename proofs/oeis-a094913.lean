import OMAStatements.S_oeis_a094913
import Mathlib

-- Credit: @jsnider3

namespace OMAa094913
open List
open OMA.S_oeis_a094913 (σ w)

def q1 (k : ℕ) : List Bool := List.replicate k false

def q2 : ℕ → List Bool
  | 0 => [true]
  | k + 1 => q2 k ++ q2 k ++ [false]

theorem q3 (u v : List Bool) : σ (u ++ v) = σ u ++ σ v := by
  simp [σ, List.flatMap_append]

theorem q4 (k : ℕ) : σ (q2 k) = q2 (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [q2, q3, ih]
    rfl

theorem q5 (k : ℕ) : σ^[k] [true] = q2 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, q4]

theorem q6 (k : ℕ) : q2 k <+: q2 (k+1) :=
  ⟨q2 k ++ [false], by simp [q2, List.append_assoc]⟩

theorem q7 {k j : ℕ} (h : k ≤ j) : q2 k <+: q2 j :=
  Nat.le_induction (by simp : q2 k <+: q2 k) (fun j _ hj => hj.trans (q6 j)) j h

theorem q8 (k : ℕ) : (q2 k).length + 1 = 2 ^ (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k + 1 + 1 = (k+1)+1 by rfl, pow_succ]
    simp only [q2, List.length_append, List.length_singleton]
    omega

theorem q9 (k : ℕ) : k < (q2 k).length := by
  induction k with
  | zero => decide
  | succ k ih => simp only [q2, List.length_append, List.length_singleton]; omega

theorem q10 (k : ℕ) : ∃ t, q2 k = true :: t := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t ++ q2 k ++ [false], by simp only [q2, ht, List.cons_append]⟩

theorem q11 {a : Bool} {pre post u v : List Bool}
    (h : pre ++ (a :: post) = u ++ v) :
      (∃ r, u = pre ++ (a :: r) ∧ post = r ++ v) ∨
      (∃ l, pre = u ++ l ∧ v = l ++ (a :: post)) := by
  induction pre generalizing u with
  | nil =>
    cases u with
    | nil => exact Or.inr ⟨[], rfl, h.symm⟩
    | cons x u =>
      obtain ⟨rfl, htail⟩ := List.cons.inj h
      exact Or.inl ⟨u, rfl, htail⟩
  | cons x pre ih =>
    cases u with
    | nil => exact Or.inr ⟨x::pre, rfl, h.symm⟩
    | cons y u =>
      obtain ⟨rfl, htail⟩ := List.cons.inj h
      rcases ih htail with ⟨r, hr, he⟩ | ⟨l, hl, he⟩
      · exact Or.inl ⟨r, congrArg (List.cons x) hr, he⟩
      · exact Or.inr ⟨l, congrArg (List.cons x) hl, he⟩

theorem q12 (k : ℕ) : q1 k ++ [false] = q1 (k+1) := by
  simp [q1, List.replicate_succ']

theorem q13 {k : ℕ} {pre post : List Bool}
    (h : q2 k = pre ++ true :: post) :
    post = q1 k ∨ ∃ j < k, ∃ r, post = q1 j ++ true :: r := by
  induction k generalizing pre post with
  | zero =>
    cases pre with
    | nil => simpa [q2, q1] using h.symm
    | cons a pre =>
      have := congrArg List.length h
      simp [q2] at this
  | succ k ih =>
    have hs : pre ++ true :: post = q2 k ++ (q2 k ++ [false]) := by
      simpa only [q2, List.append_assoc] using h.symm
    rcases q11 hs with ⟨r, hr, hp⟩ | ⟨l, hl, ht⟩
    · rcases ih hr with he | ⟨j, hj, r', hj'⟩
      · obtain ⟨tail, ht⟩ := q10 k
        exact Or.inr ⟨k, by omega, tail ++ [false], by simp [hp, he, ht]⟩
      · exact Or.inr ⟨j, by omega, r' ++ q2 k ++ [false], by
          simp [hp, hj', List.append_assoc]⟩
    · rcases q11 ht.symm with ⟨r, hr, hp⟩ | ⟨l', hl', he⟩
      · rcases ih hr with he | ⟨j, hj, r', hj'⟩
        · exact Or.inl (by rw [hp, he, q12])
        · exact Or.inr ⟨j, by omega, r' ++ [false], by simp [hp, hj', List.append_assoc]⟩
      · cases l' <;> simp at he

theorem q14 (k : ℕ) : ∃ pre, q2 k = pre ++ true :: q1 k := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨pre, hp⟩ := ih
    refine ⟨q2 k ++ pre, ?_⟩
    conv_lhs =>
      rw [q2]
      arg 1
      arg 2
      rw [hp]
    simp only [List.append_assoc, List.cons_append, q12]

def q15 (k : ℕ) (b : Bool) : List Bool :=
  if b then q2 k ++ q2 k ++ [false] else [false]

def q16 (k : ℕ) (l : List Bool) : List Bool := l.flatMap (q15 k)

theorem q17 (k s : ℕ) : q16 k (q2 s) = q2 (k + 1 + s) := by
  induction s with
  | zero => simp [q16, q2, q15]
  | succ s ih =>
    change q16 k (q2 s ++ q2 s ++ [false]) =
      q2 (k+1+s) ++ q2 (k+1+s) ++ [false]
    simp only [q16, List.flatMap_append] at ih ⊢
    rw [ih]
    rfl

theorem q18 (k : ℕ) {l pre post : List Bool}
    (h : pre ++ true :: post = q16 k l) :
    ∃ l₁ l₂ u v, l = l₁ ++ true :: l₂ ∧
      q15 k true = u ++ true :: v ∧ pre = q16 k l₁ ++ u ∧ post = v ++ q16 k l₂ := by
  induction l generalizing pre post with
  | nil => cases pre <;> simp [q16] at h
  | cons b l ih =>
    change pre ++ true :: post = q15 k b ++ q16 k l at h
    rcases q11 h with ⟨r, hr, hp⟩ | ⟨p, hp, ht⟩
    · cases b
      · cases pre <;> simp [q15] at hr
      · exact ⟨[], l, pre, r, rfl, hr, rfl, hp⟩
    · obtain ⟨l₁, l₂, u, v, hl, hc, hp', ht'⟩ := ih ht.symm
      refine ⟨b::l₁, l₂, u, v, congrArg (List.cons b) hl, hc, ?_, ht'⟩
      rw [hp, hp']
      simp [q16, List.append_assoc]

theorem q19 (k : ℕ) : (q1 k).length = k := by simp [q1]

theorem q20 (k : ℕ) : true ∉ q1 k := by simp [q1]

theorem q21 {j k : ℕ} (h : j ≤ k) : q1 k = q1 j ++ q1 (k-j) := by
  unfold q1
  rw [← List.replicate_add, Nat.add_sub_of_le h]

theorem q22 {r s : List Bool} {j k : ℕ} {b : Bool} (hj : j < k) :
    q1 k ++ b :: s ≠ q1 j ++ true :: r := by
  intro h
  have h1 : q1 (j+1) <+: q1 k ++ b :: s := by
    conv_rhs => rw [q21 (show j+1 ≤ k by omega)]
    exact ⟨q1 (k-(j+1)) ++ b::s, by simp [List.append_assoc]⟩
  have h2 : q1 j ++ [true] <+: q1 k ++ b :: s := ⟨r, by simpa [List.append_assoc] using h.symm⟩
  have he := (List.prefix_of_prefix_length_le h2 h1 (by simp [q1])).eq_of_length (by simp [q1])
  exact q20 (j+1) (he ▸ (by simp : true ∈ q1 j ++ [true]))

theorem q23 (k : ℕ) {l pre post : List Bool} {b : Bool}
    (h : pre ++ true :: (q1 k ++ b :: post) = q16 k l) :
    ∃ s : List Bool, pre ++ true :: q1 k =
      if b then q16 k s ++ q2 k else q16 k s ++ q2 k ++ q2 k := by
  obtain ⟨s, t, u, v, _, hc, hp, ht⟩ := q18 k h
  have hcv : u ++ true :: v = q2 k ++ (q2 k ++ [false]) := by
    simpa [q15, List.append_assoc] using hc.symm
  rcases q11 hcv with ⟨r, hr, hv⟩ | ⟨l', hu, hv⟩
  · have ht' : q1 k ++ b :: post = r ++ (q2 k ++ [false]) ++ q16 k t := by
      rw [ht, hv]
    rcases q13 hr with he | ⟨j, hj, r', hshort⟩
    · have hb : b = true := by
        obtain ⟨tail, hhead⟩ := q10 k
        rw [he, hhead, List.append_assoc, List.append_assoc] at ht'
        exact (List.cons.inj (List.append_cancel_left ht')).1
      rw [he] at hr
      refine ⟨s, ?_⟩
      rw [hp, hb, hr]
      simp [List.append_assoc]
    · exfalso
      apply q22 (b := b) hj
      simpa [hshort, List.append_assoc] using ht'
  · rcases q11 hv.symm with ⟨r, hr, ht''⟩ | ⟨x, _, hx⟩
    · have ht' : q1 k ++ b :: post = r ++ [false] ++ q16 k t := by rw [ht, ht'']
      rcases q13 hr with he | ⟨j, hj, r', hshort⟩
      · have hb : b = false := by
          rw [he, List.append_assoc] at ht'
          exact (List.cons.inj (List.append_cancel_left ht')).1
        rw [he] at hr
        refine ⟨s, ?_⟩
        rw [hp, hu, hb, hr]
        simp [List.append_assoc]
      · exfalso
        apply q22 (b := b) hj
        simpa [hshort, List.append_assoc] using ht'
    · cases x <;> simp at hx

theorem q24 (k : ℕ) : q1 k <:+ q2 k := by
  obtain ⟨s, h⟩ := q14 k
  exact ⟨s ++ [true], by simpa [List.append_assoc] using h.symm⟩

theorem q25 (k : ℕ) : q1 (k+1) <:+ q15 k true := by
  obtain ⟨p, hp⟩ := q24 k
  refine ⟨q2 k ++ p, ?_⟩
  simpa [← q12, q15, List.append_assoc] using congrArg (fun x => q2 k ++ x ++ [false]) hp

theorem q26 (k : ℕ) (s : List Bool) (j : ℕ)
    (hj : j ≤ k+1) (hlen : j ≤ (q16 k s).length) : q1 j <:+ q16 k s := by
  induction s using List.reverseRecOn generalizing j with
  | nil => simp [q16] at hlen; subst j; simp [q1]
  | append_singleton s b ih =>
    have hex : q16 k (s ++ [b]) = q16 k s ++ q15 k b := by
      simp [q16, List.flatMap_append]
    rw [hex] at hlen ⊢
    cases b with
    | true =>
      have hz : q1 j <:+ q1 (k+1) := by
        refine ⟨q1 (k+1-j), ?_⟩
        unfold q1
        rw [← replicate_add, show k+1-j+j=k+1 by omega]
      exact hz.trans ((q25 k).trans (List.suffix_append _ _))
    | false =>
      change j ≤ (q16 k s ++ [false]).length at hlen
      change q1 j <:+ q16 k s ++ [false]
      cases j with
      | zero => simp [q1]
      | succ j =>
        have h' : j ≤ (q16 k s).length := by simp at hlen; omega
        obtain ⟨p, hp⟩ := ih j (by omega) h'
        exact ⟨p, by rw [← q12, ← List.append_assoc, ← hp]⟩

def q27 (u : List Bool) : Prop := ∃ k, u <:+: q2 k

def q28 (u : List Bool) : Prop := q27 (u++[true]) ∧ q27 (u++[false])

theorem q29 (u : List Bool) (h : q27 u) : ∃ b, q27 (u++[b]) := by
  obtain ⟨k, l, r, hr⟩ := h
  cases r with
  | nil =>
    obtain ⟨tail, ht⟩ := q10 k
    refine ⟨true, k+1, l, tail ++ [false], ?_⟩
    simp only [List.append_nil] at hr
    rw [q2]
    calc
      _ = (l ++ u) ++ (true :: tail) ++ [false] := by simp [List.append_assoc]
      _ = _ := by rw [hr, ← ht]
  | cons b r =>
    exact ⟨b, k, l, r, by simpa [List.append_assoc] using hr⟩

theorem q30 {u v : List Bool} (h : q28 v) (hs : u <:+ v) : q28 u := by
  obtain ⟨l, rfl⟩ := hs
  constructor
  · obtain ⟨k, p, q, he⟩ := h.1
    exact ⟨k, p++l, q, by simpa [List.append_assoc] using he⟩
  · obtain ⟨k, p, q, he⟩ := h.2
    exact ⟨k, p++l, q, by simpa [List.append_assoc] using he⟩

def q31 (k : ℕ) := q1 k ++ q2 k

theorem q32 (k : ℕ) : q28 (q31 k) := by
  obtain ⟨l, ht⟩ := q24 k
  obtain ⟨r, hr⟩ := q10 k
  constructor
  · refine ⟨k+2, ?_⟩
    have hblock : q2 (k+2) = q15 k true ++ q15 k true ++ [false] := by
      simp only [q2, q15, if_true]
    have hzero : q1 k <:+ q1 (k+1) := ⟨[false], by simp [q1, List.replicate_succ]⟩
    obtain ⟨s, hs⟩ := hzero.trans (q25 k)
    refine ⟨s, r ++ [false] ++ [false], ?_⟩
    calc
      _ = (s ++ q1 k) ++ (q2 k ++ (true :: r) ++ [false]) ++ [false] := by
        simp [q31, List.append_assoc]
      _ = q15 k true ++ q15 k true ++ [false] := by rw [hs, ← hr]; rfl
      _ = _ := hblock.symm
  · refine ⟨k+1, l, [], ?_⟩
    calc
      _ = (l ++ q1 k) ++ q2 k ++ [false] := by simp [q31, List.append_assoc]
      _ = _ := by rw [ht]; rfl

theorem q33 {p : List Bool} {k : ℕ} {b : Bool}
    (h : q27 ((p ++ true :: q1 k) ++ [b])) :
    ∃ s, p ++ true :: q1 k <:+
      (if b then q16 k s ++ q2 k else q16 k s ++ q2 k ++ q2 k) := by
  obtain ⟨m,l,r,hr⟩ := h
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ max m (k+1) by omega)
  have hinf : ((p ++ true :: q1 k) ++ [b]) <:+: q2 (k+1+t) := by
    rw [← ht]
    exact (show ((p ++ true :: q1 k) ++ [b]) <:+: q2 m from ⟨l,r,hr⟩).trans
      ((q7 (show m ≤ max m (k+1) by omega)).isInfix)
  obtain ⟨l',r',h'⟩ := hinf
  have h'' : (l' ++ p) ++ true :: (q1 k ++ b :: r') = q16 k (q2 t) := by
    rw [q17]
    simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using h'
  obtain ⟨s, hs⟩ := q23 k h''
  exact ⟨s, ⟨l', by simpa [List.append_assoc] using hs⟩⟩

/-- The longest q31 suffix permitting both next letters for a fixed zero-run length. -/
theorem q34 (p : List Bool) (k : ℕ) :
    q28 (p ++ true :: q1 k) ↔ p ++ true :: q1 k <:+ q31 k := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := q33 h.1
    obtain ⟨t, ht⟩ := q33 h.2
    simp only [if_true, if_false, Bool.false_eq_true] at hs ht
    let u := p ++ true :: q1 k
    have hcomm : q31 k <:+ q16 k t ++ q2 k ++ q2 k := by
      obtain ⟨v, hv⟩ := q24 k
      refine ⟨q16 k t ++ v, ?_⟩
      rw [show q16 k t ++ q2 k ++ q2 k =
        (q16 k t ++ (v ++ q1 k)) ++ q2 k by rw [← hv]]
      simp [q31, List.append_assoc]
    by_cases hlen : u.length ≤ (q31 k).length
    · exact List.suffix_of_suffix_length_le ht hcomm hlen
    · exfalso
      have htrue : (true :: q31 k) <:+ q16 k t ++ q2 k ++ q2 k := by
        obtain ⟨v, hv⟩ := q14 k
        refine ⟨q16 k t ++ v, ?_⟩
        simpa only [q31, List.append_assoc, List.cons_append] using
          congrArg (fun x => q16 k t ++ x ++ q2 k) hv.symm
      have hlarge : (true :: q31 k) <:+ u :=
        List.suffix_of_suffix_length_le htrue ht (by simp; omega)
      have hwrong := hlarge.trans hs
      have hsize : k+1 ≤ (q16 k s).length := by
        have hl := hwrong.length_le
        simp [q31, q1] at hl
        omega
      obtain ⟨v, hv⟩ := q26 k s (k+1) (by omega) hsize
      have hfalse : (false :: q31 k) <:+ q16 k s ++ q2 k := by
        refine ⟨v, ?_⟩
        rw [← hv]
        simp [q31, q1, List.replicate_succ, List.append_assoc]
      have he := (List.suffix_of_suffix_length_le hwrong hfalse (by simp)).eq_of_length (by simp)
      simp at he
  · exact q30 (q32 k)

theorem q35 {i k : ℕ} (h : i < (q2 k).length) : w i = (q2 k)[i] := by
  have h' : i < (q2 (i+1)).length := by have := q9 (i+1); omega
  have hw : w i = (q2 (i+1))[i] := by
    simp [w, q5, List.getD_eq_getElem?_getD, h']
  rcases le_total k (i+1) with hk | hk
  · exact hw.trans ((q7 hk).getElem h).symm
  · exact hw.trans ((q7 hk).getElem h')

theorem q36 (u : List Bool) :
    q27 u ↔ ∃ i : ℕ, ∀ j : Fin u.length, w (i+j) = u[j] := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨i, hi, hh⟩ := List.infix_iff_getElem?.mp hk
    refine ⟨i, fun j => ?_⟩
    rw [Nat.add_comm i, q35 (show (j:ℕ)+i < (q2 k).length by omega)]
    exact (List.getElem?_eq_some_iff.mp (hh j j.isLt)).2
  · rintro ⟨i, hi⟩
    let k := i+u.length
    have hk := q9 k
    refine ⟨k, List.infix_iff_getElem?.mpr ⟨i, by omega, fun j hj => ?_⟩⟩
    apply List.getElem?_eq_some_iff.mpr
    exact ⟨by omega, (q35 (show j+i < (q2 k).length by omega)).symm.trans
      (by simpa [Nat.add_comm] using hi ⟨j,hj⟩)⟩

def q37 (n : ℕ) : Set (List Bool) := {l | l.length = n ∧ q27 l}

def q38 (n : ℕ) (b : Bool) : Set (List Bool) :=
  {l | l.length = n ∧ q27 (l++[b])}

def q39 (n : ℕ) : Set (List Bool) := {l | l.length = n ∧ q28 l}

theorem q40 (n : ℕ) :
    OMA.S_oeis_a094913.A006697 n = (q37 n).ncard := by
  unfold OMA.S_oeis_a094913.A006697
  refine Set.ncard_congr (fun u _ => List.ofFn u) ?_ ?_ ?_
  · intro u hu
    refine ⟨by simp, (q36 _).mpr ?_⟩
    rcases hu with ⟨i, hi⟩
    refine ⟨i, fun j => ?_⟩
    simp only [Fin.getElem_fin, List.getElem_ofFn]
    exact hi ⟨j.val, by simpa using j.isLt⟩
  · intro _ _ _ _ h
    exact List.ofFn_injective h
  · intro u hu
    obtain ⟨hlen, hfactor⟩ := hu
    subst n
    refine ⟨fun i => u[i], (q36 _).mp hfactor, List.ofFn_getElem⟩

theorem q41 (n : ℕ) : {l : List Bool | l.length = n}.Finite := by
  apply (Set.finite_range (List.ofFn : (Fin n → Bool) → List Bool)).subset
  intro l hl
  change l.length = n at hl
  subst n
  exact ⟨fun i => l[i], List.ofFn_getElem⟩

theorem q42 {u v : List Bool} (h : q27 (u++v)) : q27 u :=
  h.imp (fun _ hw => (List.infix_append_left : u <:+: u++v).trans hw)

/-- Every q27 has at least one extension, and a q28 q27 contributes one extra extension. -/
theorem q43 (n : ℕ) :
    (q37 (n+1)).ncard = (q37 n).ncard+(q39 n).ncard := by
  have hfinite (b) : (q38 n b).Finite := (q41 n).subset fun _ h => h.1
  have hleft : q37 n = q38 n true ∪ q38 n false := by
    ext l
    change (l.length=n ∧ q27 l) ↔
      (l.length=n ∧ q27 (l++[true])) ∨ (l.length=n ∧ q27 (l++[false]))
    constructor
    · rintro ⟨hl, hf⟩
      obtain ⟨b, hb⟩ := q29 l hf
      cases b
      · exact Or.inr ⟨hl,hb⟩
      · exact Or.inl ⟨hl,hb⟩
    · rintro (⟨hl,hf⟩ | ⟨hl,hf⟩) <;> exact ⟨hl,q42 hf⟩
  have hright : q37 (n+1) =
      (fun l => l++[true]) '' q38 n true ∪
      (fun l => l++[false]) '' q38 n false := by
    ext l
    constructor
    · intro hl
      have hlen : l.length=n+1 := hl.1
      have hne : l ≠ [] := by intro he; simp [he] at hlen
      obtain ⟨p,b,rfl⟩ : ∃ p b, p ++ [b] = l :=
        ⟨l.dropLast, l.getLast hne, List.dropLast_append_getLast hne⟩
      have hp : p.length = n := by simpa using hlen
      cases b
      · exact Or.inr ⟨p,⟨hp,hl.2⟩,rfl⟩
      · exact Or.inl ⟨p,⟨hp,hl.2⟩,rfl⟩
    · rintro (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩) <;> exact ⟨by simp [hp.1],hp.2⟩
  have hinter : q38 n true ∩ q38 n false = q39 n := by
    ext l
    change ((l.length=n ∧ q27 (l++[true])) ∧
      (l.length=n ∧ q27 (l++[false]))) ↔ l.length=n ∧ q28 l
    unfold q28
    tauto
  have hf (b : Bool) : Function.Injective (fun l : List Bool => l++[b]) :=
    fun _ _ he => List.append_cancel_right he
  have hdis : Disjoint ((fun l => l++[true]) '' q38 n true)
      ((fun l => l++[false]) '' q38 n false) := by
    rw [Set.disjoint_left]
    rintro l ⟨p,_,rfl⟩ ⟨q,_,hq⟩
    have he := congrArg List.reverse hq
    simp at he
  rw [hright, Set.ncard_union_eq hdis ((hfinite true).image _) ((hfinite false).image _),
    Set.ncard_image_of_injective _ (hf true), Set.ncard_image_of_injective _ (hf false)]
  have h := Set.ncard_union_add_ncard_inter (q38 n true) (q38 n false) (hfinite true) (hfinite false)
  simpa only [← hleft, hinter] using h.symm

theorem q44 (l : List Bool) : l = q1 l.length ∨
    ∃ p k, l = p ++ true :: q1 k := by
  induction l using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton l b ih =>
    cases b
    · rcases ih with ih | ⟨p,k,ih⟩
      · exact Or.inl (by rw [List.length_append, List.length_singleton, ← q12, ← ih])
      · exact Or.inr ⟨p,k+1,by rw [ih, List.append_assoc, List.cons_append, q12]⟩
    · exact Or.inr ⟨l,0,rfl⟩

theorem q45 (k : ℕ) (r : List Bool) :
    ((q1 k ++ true :: r).takeWhile (!·)).length = k := by
  induction k with
  | zero => simp [q1]
  | succ k ih => simp [q1, List.replicate_succ] at ih ⊢

theorem q46 {p q : List Bool} {i j : ℕ}
    (h : p ++ true :: q1 i = q ++ true :: q1 j) : i = j := by
  have hr := congrArg (fun l : List Bool => (l.reverse.takeWhile (!·)).length) h
  simpa only [List.reverse_append, List.reverse_cons, show ∀ k, (q1 k).reverse=q1 k
    from fun k => by simp [q1], List.append_assoc, List.singleton_append, q45] using hr

def q47 (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun k => n ≤ (q31 k).length

def q48 (n k : ℕ) : List Bool :=
  (q31 k).drop ((q31 k).length-n)

theorem q49 {n k : ℕ} (h : k ∈ q47 n) :
    (q48 n k).length=n := by
  have hlen := (Finset.mem_filter.mp h).2
  simp [q48]
  omega

theorem q50 {n k : ℕ} (h : k ∈ q47 n) :
    ∃ p, q48 n k = p ++ true :: q1 k := by
  obtain ⟨p,hp⟩ := q14 k
  have hs : true :: q1 k <:+ q31 k := ⟨q1 k ++ p,by
    simp only [q31, hp, List.append_assoc]⟩
  have hi := Finset.mem_range.mp (Finset.mem_filter.mp h).1
  have hlen : (true :: q1 k).length ≤ (q48 n k).length := by
    rw [q49 h]
    simp [q1]
    omega
  obtain ⟨p', hp'⟩ := List.suffix_of_suffix_length_le hs
    (show q48 n k <:+ q31 k from List.drop_suffix _ _) hlen
  exact ⟨p', hp'.symm⟩

theorem q51 (n : ℕ) : (q39 n).ncard = 1 + (q47 n).card := by
  classical
  let s : Set (List Bool) := {q1 n}
  let t : Set (List Bool) := q48 n '' (↑(q47 n) : Set ℕ)
  have hst : q39 n = s ∪ t := by
    ext u
    constructor
    · intro hu
      have hlen : u.length = n := hu.1
      rcases q44 u with hu' | ⟨p,k,hu'⟩
      · exact Or.inl (by simpa only [s, Set.mem_singleton_iff, hlen] using hu')
      · have hs : u <:+ q31 k := by
          rw [hu']
          exact (q34 p k).mp (hu' ▸ hu.2)
        have hk : k ∈ q47 n := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hlen ▸ hs.length_le⟩
          have h := congrArg List.length hu'
          simp [hlen, q1] at h
          omega
        have hsu := List.suffix_of_suffix_length_le hs
          (show q48 n k <:+ q31 k from List.drop_suffix _ _)
          (by rw [q49 hk, hlen])
        exact Or.inr ⟨k,hk,(hsu.eq_of_length (by rw [hlen,q49 hk])).symm⟩
    · rintro (hs | ⟨k,hk,rfl⟩)
      · change u = q1 n at hs
        subst u
        exact ⟨q19 n,q30 (q32 n)
          ((q24 n).trans (List.suffix_append _ _))⟩
      · exact ⟨q49 hk, q30 (q32 k) (List.drop_suffix _ _)⟩
  have hdis : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro u hu ⟨k,hk,rfl⟩
    change q48 n k = q1 n at hu
    obtain ⟨p,hp⟩ := q50 hk
    exact q20 n (hu ▸ (hp.symm ▸ (by simp : true ∈ p ++ true :: q1 k)))
  have hcount : t.ncard = (q47 n).card := by
    change (q48 n '' (↑(q47 n) : Set ℕ)).ncard = _
    rw [Set.InjOn.ncard_image]
    · exact Set.ncard_coe_finset _
    · intro i hi j hj hij
      obtain ⟨p,hp⟩ := q50 hi
      obtain ⟨q,hq⟩ := q50 hj
      exact q46 (hp.symm.trans (hij.trans hq))
  rw [hst, Set.ncard_union_eq hdis (Set.finite_singleton _) ((q47 n).finite_toSet.image _),
    hcount]
  simp [s]

def formula (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n+1), min (2^i) (n-i+1)

theorem q52 (n : ℕ) : formula (n+1) = formula n + 1 + (q47 n).card := by
  unfold formula
  rw [Finset.sum_range_succ (fun i => min (2^i) (n+1-i+1)) (n+1)]
  have hp : (0:ℕ) < 2^(n+1) := by positivity
  simp only [Nat.sub_self, Nat.zero_add, Nat.min_eq_right (show 1 ≤ (2:ℕ)^(n+1) by omega)]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hsum (k : ℕ) (hk : k ∈ Finset.range n) :
      min (2 ^ (k+1)) (n+1-(k+1)+1) =
        min (2^(k+1)) (n-(k+1)+1) + if n ≤ (q31 k).length then 1 else 0 := by
    have hk' := Finset.mem_range.mp hk
    have h := q8 k
    simp only [q31, List.length_append, q19]
    split_ifs with h' <;> omega
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib]
  have hc : (∑ k ∈ Finset.range n, if n ≤ (q31 k).length then 1 else 0) =
      (q47 n).card := by
    simp [q47]
  rw [hc]
  simp
  have hp : (0:ℕ) < 2^n := by positivity
  omega

theorem complexity (n : ℕ) : OMA.S_oeis_a094913.A006697 n = formula n := by
  induction n with
  | zero =>
    have h : q37 0 = {[]} := by
      ext l
      cases l <;> simp [q37, q27]
    rw [q40, h]
    simp [formula]
  | succ n ih =>
    rw [q40, q43, q51, ← q40,
      ih, q52]
    omega

abbrev q53 := List Bool

def q54 : ℕ → List q53
  | 0 => [[]]
  | k+1 => (q54 k).map (false :: ·) ++ (q54 k).map (true :: ·)

@[simp] theorem q55 (v : q53) (k : ℕ) : v ∈ q54 k ↔ v.length = k := by
  induction k generalizing v with
  | zero => simp [q54]
  | succ k ih =>
    cases v with
    | nil => simp [q54]
    | cons b v => cases b <;> simp [q54, ih]

@[simp] theorem q56 (k : ℕ) : (q54 k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [q54, ih, pow_succ, Nat.mul_two]

theorem q57 (k : ℕ) : (q54 k).Nodup := by
  induction k with
  | zero => simp [q54]
  | succ k ih =>
    rw [q54, List.nodup_append]
    exact ⟨ih.map (fun _ _ h => (List.cons.inj h).2), ih.map (fun _ _ h => (List.cons.inj h).2), by
      intro x hx y hy hxy
      subst y
      simp at hx hy
      grind⟩

theorem q58 (b : Bool) : Function.Injective (fun v : q53 => v ++ [b]) := by
  intro v w h
  simpa using congrArg List.dropLast h

theorem q59 (k : ℕ) :
    ((q54 (k+1)).map List.dropLast).Perm ((q54 (k+1)).map List.tail) := by
  let l := (q54 k).map (· ++ [false]) ++ (q54 k).map (· ++ [true])
  have hn : l.Nodup := by
    refine List.nodup_append.mpr ⟨(q57 k).map (q58 _),
      (q57 k).map (q58 _), ?_⟩
    intro x hx y hy hxy
    subst y
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨w, _, h⟩ := List.mem_map.mp hy
    have := congrArg List.getLast? h
    simp at this
  have hp : (q54 (k+1)).Perm l := by
    apply List.perm_ext_iff_of_nodup (q57 _) hn |>.mpr
    intro x
    constructor
    · intro hx
      have hl := (q55 _ _).mp hx
      have hne : x ≠ [] := by rintro rfl; simp at hl
      have he := x.dropLast_concat_getLast hne
      have hm : x.dropLast ∈ q54 k := by simp [hl]
      cases hb : x.getLast hne <;> rw [hb] at he
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hm, he⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, he⟩)
    · simp only [l, List.mem_append, List.mem_map, q55]
      rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> simp [hv]
  apply (hp.map List.dropLast).trans
  simp [l, q54, List.map_map, Function.comp_def]

inductive Wk : q53 → List q53 → q53 → Prop
  | nil (s) : Wk s [] s
  | step (e) {es t} : Wk e.tail es t → Wk e.dropLast (e :: es) t

theorem Wk.append {s m t p q} (h : Wk s p m) (g : Wk m q t) : Wk s (p++q) t := by
  induction h with
  | nil => exact g
  | step e _ ih => exact .step e (ih g)

theorem Wk.cut {s t p q} (h : Wk s (p++q) t) :
    ∃ m, Wk s p m ∧ Wk m q t := by
  induction p generalizing s with
  | nil => exact ⟨s, .nil _, h⟩
  | cons e p ih =>
    cases h with
    | step _ h =>
      obtain ⟨m, h₁, h₂⟩ := ih h
      exact ⟨m, .step _ h₁, h₂⟩

theorem Wk.balance {s p t} (h : Wk s p t) (v : q53) :
    (p.map List.dropLast).count v + (if t = v then 1 else 0) =
    (p.map List.tail).count v + (if s = v then 1 else 0) := by
  induction h with
  | nil => simp
  | step e _ ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq]
    omega

theorem Wk.rotateAt {s p v} (h : Wk s p s) (hv : v ∈ p.map List.dropLast) :
    ∃ q, Wk v q v ∧ q.Perm p := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
  obtain ⟨l, r, rfl⟩ := List.append_of_mem he
  obtain ⟨m, hl, hr⟩ := h.cut
  cases hr with
  | step _ hrest =>
    exact ⟨_, (Wk.step e hrest).append hl, List.perm_append_comm⟩

def q61 (k m : ℕ) : Prop := ∃ s p t r, Wk s p t ∧ p.length = m ∧
  (p ++ r).Perm (q54 (k+1)) ∧ q54 k ⊆ p.map List.dropLast

theorem q62 {k s p t r} (h : Wk s p t)
    (hp : (p ++ r).Perm (q54 (k+1))) (ht : t ∉ r.map List.dropLast) : s = t := by
  have h₁ := ((hp.map List.dropLast).trans ((q59 k).trans (hp.map List.tail).symm)).count_eq t
  have h₂ := h.balance t
  simp [List.count_eq_zero_of_not_mem ht] at h₁
  by_contra hn
  simp [hn] at h₂
  omega

theorem q63 {k m} (h : q61 k m) (hm : m < 2^(k+1)) : q61 k (m+1) := by
  obtain ⟨s,p,t,r, hw, hl, hp, hc⟩ := h
  have hr : r ≠ [] := by
    intro h
    have := hp.length_eq
    simp [hl, h] at this
    omega
  have next : ∃ s' p' e, Wk s' p' e.dropLast ∧ p'.Perm p ∧ e ∈ r := by
    by_cases ht : t ∈ r.map List.dropLast
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact ⟨_, _, _, hw, .refl _, he⟩
    · obtain rfl := q62 hw hp ht
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil r hr
      have hew := hp.subset (List.mem_append_right p he)
      have hd : e.dropLast ∈ q54 k := by
        have := (q55 _ _).mp hew
        simp [this]
      obtain ⟨q, hq, hperm⟩ := hw.rotateAt (hc hd)
      exact ⟨_, _, _, hq, hperm, he⟩
  obtain ⟨s',q,e,hq,hperm,he⟩ := next
  obtain ⟨l, r', rfl⟩ := List.append_of_mem he
  refine ⟨s', q ++ [e], e.tail, l++r', hq.append (.step _ (.nil _)), by simp [hperm.length_eq, hl], ?_, ?_⟩
  · simp only [List.append_assoc, List.singleton_append]
    exact (hperm.append (List.perm_cons_append_cons e (.refl _))).trans hp
  · intro v hv
    rw [List.map_append]
    exact List.mem_append_left _ ((hperm.map List.dropLast).symm.subset (hc hv))

def q64 (k : ℕ) : Prop := ∃ s p, Wk s p s ∧ (p.map List.dropLast).Perm (q54 k) ∧
  p ⊆ q54 (k+1)

theorem q65 {k} (h : q64 k) {m} (hlo : 2^k ≤ m) (hhi : m ≤ 2^(k+1)) : q61 k m := by
  induction m, hlo using Nat.le_induction with
  | base =>
    obtain ⟨s,p,hw,hp,hs⟩ := h
    have hn := (hp.nodup_iff.mpr (q57 _)).of_map
    have hsub := hn.subperm hs
    exact ⟨s,p,s,_,hw,by simpa using hp.length_eq,
      List.subperm_append_diff_self_of_count_le (List.subperm_ext_iff.mp hsub), hp.symm.subset⟩
  | succ m _ ih => exact q63 (ih (by omega)) (by omega)

theorem Wk.head_src {s p t} (h : Wk s p t) (z : q53) (hz : z.dropLast = t) :
    (p.headD z).dropLast = s := by cases h <;> simp_all

theorem Wk.lift {s p t} (hw : Wk s p t) {z : q53} (hz : z.dropLast = t)
    (hne : z ≠ []) (hn : ∀ e ∈ p, e ≠ []) :
    ∃ q, Wk (p.headD z) q z ∧ q.map List.dropLast = p ∧
      ∀ e ∈ q, ∃ v ∈ p, e.length = v.length + 1 := by
  induction hw with
  | nil => exact ⟨[], .nil _, rfl, by simp⟩
  | @step e es t h ih =>
    obtain ⟨q, hq, hm, hl⟩ := ih hz (fun v hv => hn _ (.tail _ hv))
    let d := es.headD z
    have hd : d.dropLast = e.tail := h.head_src z hz
    have hdne : d ≠ [] := by cases es <;> simp_all [d]
    let a := d.getLast hdne
    have he : e ≠ [] := hn _ (.head _)
    have ht : (e ++ [a]).tail = d := by
      rw [List.tail_append_of_ne_nil he, ← hd]
      exact d.dropLast_concat_getLast hdne
    refine ⟨(e++[a])::q, ?_, by simp [hm], ?_⟩
    · have hstep := Wk.step (e++[a]) (show Wk (e++[a]).tail q z by rw [ht]; exact hq)
      simpa using hstep
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, .head _, by simp⟩
      · obtain ⟨v,hv,hv'⟩ := hl x hx
        exact ⟨_, .tail _ hv, hv'⟩

theorem q66 (k : ℕ) : q64 k := by
  induction k with
  | zero =>
    exact ⟨[], [[false]], .step [false] (.nil _), .refl _, by simp [q54]⟩
  | succ k ih =>
    obtain ⟨s,p,t,r,hw,hl,hp,_⟩ := q65 ih (m := 2^(k+1)) (by simp [pow_succ]) le_rfl
    have hr : r = [] := by
      have := hp.length_eq
      simp [hl] at this
      simpa using this
    subst r
    obtain rfl := q62 hw hp (by simp)
    simp only [List.append_nil] at hp
    cases p with
    | nil => have : 0 < (2:ℕ)^(k+1) := by positivity
             simp at hl
             omega
    | cons e es =>
      have hd : e.dropLast = s := by cases hw; rfl
      have he (x) (hx : x ∈ e::es) : x.length = k+1 := (q55 _ _).mp (hp.subset hx)
      have hn (x) (hx : x ∈ e::es) : x ≠ [] := by have := he x hx; rintro rfl; simp at this
      obtain ⟨q,hq,hm,hql⟩ := hw.lift hd (hn e (.head _)) hn
      refine ⟨e, q, hq, hm ▸ hp, ?_⟩
      intro x hx
      obtain ⟨v,hv,hh⟩ := hql x hx
      simp [hh, he _ hv]

def q67 (k : ℕ) (u : q53) : List q53 :=
  (List.range (u.length + 1 - k)).map (fun i => (u.drop i).take k)

theorem q68 (k : ℕ) (b : Bool) (u : q53) (h : k ≤ u.length + 1) :
    q67 k (b::u) = (b::u).take k :: q67 k u := by
  unfold q67
  rw [List.length_cons, show u.length + 1 + 1 - k = (u.length + 1 - k) + 1 by omega,
    List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

theorem Wk.spell {s p t} (hw : Wk s p t) (k : ℕ) (ht : t.length = k)
    (hp : p ⊆ q54 (k+1)) :
    ∃ u : q53, u.length = k+p.length ∧ u.take k = s ∧ q67 (k+1) u = p ∧
      q67 k u = p.map List.dropLast ++ [t] := by
  induction hw with
  | nil s => exact ⟨s, by simp [ht], by simp [← ht], by simp [q67, ht],
      by subst k; simp [q67, show s.length + 1 - s.length = 1 by omega]⟩
  | @step e es t hw ih =>
    obtain ⟨u,hu,hv,he,hk⟩ := ih ht (fun _ hx => hp (.tail _ hx))
    have hl := (q55 _ _).mp (hp (.head _))
    cases e with
    | nil => simp at hl
    | cons b v =>
      have htake : (b::u).take (k+1) = b::v := by simpa using congrArg (b::·) hv
      have hshort : (b::u).take k = (b::v).dropLast := by
        rw [List.dropLast_eq_take, hl, Nat.add_sub_cancel, ← htake, List.take_take, Nat.min_eq_left (by omega)]
      refine ⟨b::u, by simp [hu, Nat.add_assoc], hshort, ?_, ?_⟩
      · rw [q68 _ _ _ (by omega), htake, he]
      · rw [q68 _ _ _ (by omega), hshort, hk]
        rfl

theorem Wk.end_length {s p t} (hw : Wk s p t) {k} (hs : s.length = k)
    (hp : p ⊆ q54 (k+1)) : t.length = k := by
  induction hw with
  | nil => exact hs
  | step e _ ih =>
    apply ih _ (fun _ hx => hp (.tail _ hx))
    have hl := (q55 _ _).mp (hp (.head _))
    simp [hl]

theorem q69 (k m : ℕ) (hlo : 2^k ≤ m+1) (hhi : m ≤ 2^(k+1)) :
    ∃ u : q53, u.length = k+m ∧ q54 k ⊆ q67 k u ∧ (q67 (k+1) u).Nodup := by
  obtain hh := q66 k
  by_cases hm : 2^k ≤ m
  · obtain ⟨s,p,t,r,hw,hl,hp,hc⟩ := q65 hh hm hhi
    have hs : p ⊆ q54 (k+1) := fun _ h => hp.subset (List.mem_append_left _ h)
    have hne : p ≠ [] := by
      have : 0 < (2:ℕ)^k := by positivity
      rintro rfl
      simp at hl
      omega
    have hstart : s.length = k := by
      cases p with
      | nil => contradiction
      | cons e es =>
        have he := (q55 _ _).mp (hs (.head _))
        cases hw
        simp [he]
    obtain ⟨u,hu,_,he,hv⟩ := hw.spell k (hw.end_length hstart hs) hs
    refine ⟨u, by simpa [hl] using hu, ?_, ?_⟩
    · rw [hv]
      exact fun _ h => List.mem_append_left _ (hc h)
    · rw [he]
      exact (List.nodup_append.mp (hp.nodup_iff.mpr (q57 _))).1
  · obtain ⟨s,p,hw,hp,hs⟩ := hh
    have hl : p.length = 2^k := by simpa using hp.length_eq
    cases p with
    | nil => have : 0 < (2:ℕ)^k := by positivity
             simp at hl
             omega
    | cons e es =>
      have he := (q55 _ _).mp (hs (.head _))
      have hd : e.dropLast = s := by cases hw; rfl
      have hs' : es ⊆ q54 (k+1) := fun _ h => hs (.tail _ h)
      have hw' : Wk e.tail es s := by cases hw; assumption
      obtain ⟨u,hu,_,hwins,hv⟩ := hw'.spell k (by simp [← hd, he]) hs'
      refine ⟨u, by simp at hl; omega, ?_, ?_⟩
      · intro v h
        have hv' := hp.symm.subset h
        simpa [hv, hd, or_comm] using hv'
      · rw [hwins]
        exact (List.nodup_cons.mp (hp.nodup_iff.mpr (q57 _)).of_map).2

theorem q70 (n : ℕ) : ∃ k m : ℕ, n = k+m ∧ 2^k ≤ m+1 ∧ m ≤ 2^(k+1) := by
  induction n with
  | zero => exact ⟨0,0,rfl,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨k,m,rfl,hl,hh⟩ := ih
    by_cases h : m < 2^(k+1)
    · exact ⟨k,m+1,by omega,by omega,by omega⟩
    · exact ⟨k+1,m,by omega,by omega,by rw [pow_succ (n := k+1)]; omega⟩

theorem q71 (u v : q53) (j : ℕ) :
    v ∈ q67 j u ↔ v.length = j ∧ v <:+: u := by
  simp only [q67, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨by simp only [List.length_take, List.length_drop]; omega,
      (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
  · rintro ⟨rfl, p, q, rfl⟩
    exact ⟨p.length, by simp; omega, by simp [List.append_assoc]⟩

def q72 (u : q53) (j : ℕ) := (q67 j u).toFinset.card

theorem q73 (u : q53) {j : ℕ} (hj : j ≤ u.length) :
    q72 u j ≤ min (2^j) (u.length-j+1) := by
  apply le_min
  · rw [← q56, ← List.toFinset_card_of_nodup (q57 j)]
    apply Finset.card_le_card
    intro v hv
    exact List.mem_toFinset.mpr ((q55 _ _).mpr ((q71 _ _ _).mp (List.mem_toFinset.mp hv)).1)
  · have h := (q67 j u).toFinset_card_le
    simp only [q67, List.length_map, List.length_range] at h
    unfold q72
    unfold q67
    omega

theorem q74 {u : q53} {k j : ℕ} (hj : j ≤ u.length)
    (hc : q54 k ⊆ q67 k u) (hn : (q67 (k+1) u).Nodup) :
    q72 u j = min (2^j) (u.length-j+1) := by
  apply le_antisymm (q73 _ hj)
  by_cases h : j ≤ k
  · apply le_trans (min_le_left _ _)
    rw [← q56, ← List.toFinset_card_of_nodup (q57 j)]
    apply Finset.card_le_card
    intro v hv
    have hl := (q55 _ _).mp (List.mem_toFinset.mp hv)
    let x := v ++ List.replicate (k-j) false
    have hx : x ∈ q54 k := by simp [x, hl]; omega
    have hi := ((q71 _ _ _).mp (hc hx)).2
    exact List.mem_toFinset.mpr ((q71 _ _ _).mpr ⟨hl, List.infix_append_left.trans hi⟩)
  · apply le_trans (min_le_right _ _)
    have hnd : (q67 j u).Nodup := by
      apply List.nodup_range.map_on
      intro i hi t ht he
      apply List.inj_on_of_nodup_map hn
      · apply List.mem_range.mpr
        have := List.mem_range.mp hi
        omega
      · apply List.mem_range.mpr
        have := List.mem_range.mp ht
        omega
      · have he' := congrArg (List.take (k+1)) he
        simpa only [List.take_take, Nat.min_eq_left (show k+1 ≤ j by omega)] using he'
    rw [q72, List.toFinset_card_of_nodup hnd]
    simp only [q67, List.length_map, List.length_range]
    omega

theorem q75 (u : q53) :
    Set.ncard {v : q53 | v ≠ [] ∧ v <:+: u} =
    ∑ i ∈ Finset.range u.length, q72 u (i+1) := by
  let f := fun i => (q67 (i+1) u).toFinset
  have hs : {v : q53 | v ≠ [] ∧ v <:+: u} =
      ↑((Finset.range u.length).biUnion f) := by
    ext v
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, f, List.mem_toFinset,
      q71, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hn,hi⟩
      have hp : 0 < v.length := List.length_pos_iff.mpr hn
      have := hi.length_le
      exact ⟨v.length-1,by omega,by omega,hi⟩
    · rintro ⟨i,_,hl,hi⟩
      exact ⟨by rintro rfl; simp at hl,hi⟩
  rw [hs, Set.ncard_coe_finset, Finset.card_biUnion]
  · rfl
  · intro i _ j _ h
    apply Finset.disjoint_left.mpr
    intro v hi hj
    have h₁ := ((q71 _ _ _).mp (List.mem_toFinset.mp hi)).1
    have h₂ := ((q71 _ _ _).mp (List.mem_toFinset.mp hj)).1
    omega

def bound (n : ℕ) := ∑ i ∈ Finset.range n, min (2^(i+1)) (n-(i+1)+1)

theorem maximum_count (n : ℕ) : OMA.S_oeis_a094913.a n = bound n := by
  classical
  unfold OMA.S_oeis_a094913.a
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    rw [q75, List.length_ofFn]
    apply Finset.sum_le_sum
    intro j hj
    have h := Finset.mem_range.mp hj
    simpa using q73 (List.ofFn v) (j := j+1) (by simp; omega)
  · obtain ⟨k,m,hm,hlo,hhi⟩ := q70 n
    obtain ⟨u,hu,hc,hn⟩ := q69 k m hlo hhi
    have hul : u.length = n := hu.trans hm.symm
    rw [← hul]
    let v : Fin u.length → Bool := fun i => u[i]
    apply le_trans _ (Finset.le_sup (f := fun w => Set.ncard {x : q53 | x ≠ [] ∧ x <:+: List.ofFn w})
      (Finset.mem_univ v))
    rw [show List.ofFn v = u from List.ofFn_getElem, q75]
    apply Finset.sum_le_sum
    intro i hi
    have := Finset.mem_range.mp hi
    exact (q74 (j := i+1) (by omega) hc hn).ge

end OMAa094913

theorem OMA.solution : type_of% @OMA.S_oeis_a094913.main := by
  intro n
  rw [OMAa094913.complexity, OMAa094913.maximum_count]
  unfold OMAa094913.formula OMAa094913.bound
  rw [Finset.sum_range_succ']
  simp
