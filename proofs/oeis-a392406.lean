import OMAStatements.S_oeis_a392406

/-!
# Every runs-resistance extension reaches Faye's test

Source: https://oeis.org/A392406 (OEIS Foundation, CC BY-SA 4.0)
Problem: Frederik G. Faye
Credit: @czm111111

Keep the newest entry at the head. Write w for the first list of run
lengths and t for the second. At a change of symbol following a block
of size at least two, the transition on t either increments its head or
prefixes [1,k] with k in {1,2,3}. We show that an infinite play would
force arbitrarily long initial strings of ones in the encoding of t,
with the resistance still changing. A long enough string of ones has
constant resistance as it grows. The other possible obstruction would
build up a string of twos, and three twos already prevent it.
-/

noncomputable section

namespace OMA.RunGame

open OMA.S_oeis_a392406

section Basics

variable {α : Type} [DecidableEq α]

lemma runs_head (a : α) (s : List α) : ∃ n w, runs (a :: s) = (n+1) :: w := by
  induction s generalizing a with
  | nil => exact ⟨0, [], by simp [runs]⟩
  | cons b s ih =>
    obtain ⟨n, w, h⟩ := ih b
    by_cases e : b = a
    · exact ⟨n+1, w, by rw [runs, h]; simp [e, bump]⟩
    · exact ⟨0, runs (b :: s), by rw [runs]; simp [e]⟩

lemma diff {a b : α} (h : a ≠ b) (s : List α) :
    runs (a :: b :: s) = 1 :: runs (b :: s) := by
  rw [runs, if_neg (by simpa using h.symm)]

lemma same (a : α) (s : List α) :
    runs (a :: a :: s) = bump (runs (a :: s)) := by
  rw [runs, if_pos (by simp)]

lemma size (s : List α) : (runs s).length ≤ s.length ∧
    ((runs s).length = s.length → runs s = List.replicate s.length 1) := by
  induction s with
  | nil => simp [runs]
  | cons a s ih =>
    rw [runs]
    split
    · have hl : (bump (runs s)).length = (runs s).length := by
        cases runs s <;> rfl
      rw [List.length_cons]
      constructor <;> omega
    · rw [List.length_cons, List.length_cons]
      refine ⟨by omega, ?_⟩
      intro h
      rw [ih.2 (by omega), List.replicate_succ]

lemma ones_runs (k : ℕ) : runs (List.replicate (k+1) 1 : List ℕ) = [k+1] := by
  induction k with
  | zero => simp [runs]
  | succ k ih =>
    rw [List.replicate_succ, runs, if_pos (by simp [List.replicate_succ]), ih]
    rfl

lemma reaches (w : List ℕ) : ∃ n : ℕ, (runs^[n] w).length ≤ 1 := by
  by_cases h : w.length ≤ 1
  · exact ⟨0, h⟩
  · obtain ⟨n, hn⟩ := reaches (runs w)
    exact ⟨n+1, by rwa [Function.iterate_succ_apply]⟩
termination_by w.length + (runs w).length
decreasing_by
  have h₁ := (size w).1
  have h₂ := (size (runs w)).1
  by_cases he : (runs w).length = w.length
  · have ht : (runs (runs w)).length = 1 := by
      rw [(size w).2 he]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show w.length ≠ 0 by omega)
      rw [hk, ones_runs]
      rfl
    omega
  · omega

lemma R_le (w : List ℕ) {n : ℕ} (h : (runs^[n] w).length ≤ 1) : R w ≤ n :=
  Nat.sInf_le (s := {k : ℕ | (runs^[k] w).length ≤ 1}) h

lemma at_R (w : List ℕ) : (runs^[R w] w).length ≤ 1 :=
  Nat.sInf_mem (s := {k : ℕ | (runs^[k] w).length ≤ 1}) (reaches w)

lemma R_step {w : List ℕ} (h : 1 < w.length) : R w = R (runs w) + 1 := by
  apply le_antisymm
  · apply R_le
    rw [Function.iterate_succ_apply]
    exact at_R _
  · have ht := at_R w
    cases he : R w with
    | zero =>
      rw [he, Function.iterate_zero_apply] at ht
      omega
    | succ n =>
      rw [he, Function.iterate_succ_apply] at ht
      exact Nat.succ_le_succ (R_le _ ht)

lemma pair (a b : ℕ) (s : List ℕ) : R (a :: b :: s) = R (runs (a :: b :: s)) + 1 :=
  R_step (by simp)

lemma R_one (a : ℕ) : R [a] = 0 := Nat.eq_zero_of_le_zero (R_le _ (by simp))

lemma R_new {a b : ℕ} (s : List ℕ) (ha : s.head? ≠ some a) (hb : s.head? ≠ some b) :
    R (a :: s) = R (b :: s) := by
  cases s with
  | nil => rw [R_one, R_one]
  | cons c s =>
    have hac : a ≠ c := Ne.symm (by simpa using ha)
    have hbc : b ≠ c := Ne.symm (by simpa using hb)
    rw [pair, pair b c, diff hac, diff hbc]

lemma R_fresh {a b c : ℕ} (ha : a ≠ c) (hb : b ≠ c) (s : List ℕ) :
    R (a :: c :: s) = R (b :: c :: s) :=
  R_new _ (by simpa using ha.symm) (by simpa using hb.symm)

end Basics

section Tail

def ones (w : List ℕ) : ℕ → List ℕ
  | 0 => w
  | n + 1 => 1 :: ones w n

lemma grow (w : List ℕ) : ∃ n z, ∀ j : ℕ, runs (ones w (j+1)) = (n+j) :: z := by
  obtain ⟨n, z, hz⟩ := runs_head 1 w
  refine ⟨n+1, z, ?_⟩
  intro j
  induction j with
  | zero => exact hz
  | succ j ih =>
    change runs (1 :: 1 :: ones w j) = _
    rw [same]
    change bump (runs (ones w (j+1))) = _
    rw [ih]
    rfl

lemma stable (w : List ℕ) : ∃ N : ℕ, ∀ n ≥ N, R (ones w n) = R (ones w (n+1)) := by
  obtain ⟨a, z, h⟩ := grow w
  refine ⟨z.headD 0 + 2, ?_⟩
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n-2, by omega⟩
  have eq : R ((a + (j+1)) :: z) = R ((a + (j+2)) :: z) := by
    apply R_new <;> cases z <;> simp_all only [List.headD_cons, List.head?_cons,
      List.head?_nil, reduceCtorEq, not_false_eq_true, ne_eq, Option.some.injEq] <;> omega
  rw [R_step (w := ones w (j+2)) (by simp [ones]), R_step (w := ones w (j+2+1))
    (by simp [ones]), h, h, eq]

lemma bump_change {b : ℕ} {s : List ℕ} (h : R (b :: s) ≠ R ((b+1) :: s)) :
    s.head? = some b ∨ s.head? = some (b+1) := by
  by_contra! h'
  exact h (R_new s h'.1 h'.2)

lemma not_three (a : ℕ) (w : List ℕ)
    (h₀ : R (a :: w) ≠ R ((a+1) :: w))
    (h₂ : R ((a+2) :: w) ≠ R ((a+3) :: w)) : False := by
  rcases bump_change h₀ with h | h <;> rcases bump_change h₂ with k | k <;>
    (rw [h] at k; simp at k <;> omega)

end Tail

section Play

def Trapped (s : List ℤ) : Prop := ∀ k : ℕ, ¬stop (extend^[k] s)

lemma Trapped.next {s : List ℤ} (h : Trapped s) : Trapped (extend s) := by
  intro n
  simpa only [Function.iterate_succ_apply] using h (n+1)

/-- E means that the next entry equals the current head. -/
def Live (w : List ℕ) (E : Prop) : Prop :=
  ∃ s : List ℤ, 1 < s.length ∧ Trapped s ∧ runs s = w ∧ (s.head? = some (value s) ↔ E)

variable {w : List ℕ} {E : Prop}

lemma Live.yes (h : Live w E) (he : E) : Live w True := by
  simpa [he] using h

lemma Live.no (h : Live w E) (he : ¬E) : Live w False := by
  simpa [he] using h

lemma next_flag (s : List ℤ) (hs : 1 < s.length) :
    (extend s).head? = some (value (extend s)) ↔ R (runs s) = R (runs (extend s)) := by
  have ht : 1 < (extend s).length := by simp [extend]; omega
  change some (value s) = _ ↔ _
  rw [value, if_pos hs, value, if_pos ht]
  simp

lemma Live.more (h : Live w True) : Live (bump w) (R w = R (bump w)) := by
  obtain ⟨s, hs, ht, rfl, he⟩ := h
  have hx : runs (extend s) = bump (runs s) := by
    unfold extend
    rw [runs, if_pos (he.mpr trivial)]
  refine ⟨extend s, by simp [extend]; omega, ht.next, hx, ?_⟩
  rw [next_flag s hs, hx]

lemma Live.fresh (h : Live w False) : Live (1 :: w) (R w = R (1 :: w)) := by
  obtain ⟨s, hs, ht, rfl, he⟩ := h
  have hx : runs (extend s) = 1 :: runs s := by
    unfold extend
    rw [runs, if_neg he.mp]
  refine ⟨extend s, by simp [extend]; omega, ht.next, hx, ?_⟩
  rw [next_flag s hs, hx]

lemma Live.not_up {a b : ℕ} (h : Live (b :: a :: w) E) (hab : a < b) : ¬E := by
  obtain ⟨s, hs, ht, hw, he⟩ := h
  intro e
  exact ht 0 ⟨hs, he.mpr e, Or.inr ⟨a, b, w, hw, hab⟩⟩

lemma Live.single {a : ℕ} (h : Live [a] E) : Live [a] False := by
  apply h.no
  obtain ⟨s, hs, ht, hw, he⟩ := h
  intro e
  exact ht 0 ⟨hs, he.mpr e, Or.inl (by change (runs s).length = 1; rw [hw]; rfl)⟩

/-- At a change of symbol after a repeated block we remember the second encoding. -/
def Bad (t : List ℕ) : Prop :=
  ∃ (a b : ℕ) (u : List ℕ), 1 < a ∧ Live (a :: b :: u) False ∧ runs (a :: b :: u) = t

lemma big_change (a b : ℕ) (u : List ℕ) (ha : 1 < a) (h : Live (a :: b :: u) E) :
    ∃ t, Bad t := by
  by_contra hn
  have all (j : ℕ) : Live ((a+j) :: b :: u) True := by
    induction j with
    | zero =>
      apply h.yes
      by_contra he
      exact hn ⟨_, a, b, u, ha, h.no he, rfl⟩
    | succ j ih =>
      have next := ih.more
      apply next.yes
      by_contra he
      exact hn ⟨_, a+j+1, b, u, by omega, next.no he, rfl⟩
  exact (all b).not_up (by omega) trivial

lemma start_two (a b : ℕ) (u : List ℕ) (h : Live (a :: b :: u) E) : ∃ t, Bad t := by
  by_contra hn
  have he : Live (a :: b :: u) False := by
    apply h.no
    intro e
    have h' := (h.yes e).more
    by_cases ha : 0 < a
    · exact hn (big_change (a+1) b u (by omega) h')
    · have hz : a = 0 := by omega
      obtain ⟨s, hs, _, hw, _⟩ := h
      cases s with
      | nil => simp at hs
      | cons x s =>
        obtain ⟨n, t, hv⟩ := runs_head x s
        rw [hw, hz] at hv
        simp at hv
  let v := a :: b :: u
  have all (j : ℕ) : Live (ones v j) False ∧ R (ones v j) ≠ R (ones v (j+1)) := by
    have step {w : List ℕ} (ne : w ≠ []) (h₀ : Live w False) :
        R w ≠ R (1 :: w) := by
      intro eq
      have ht := (h₀.fresh.yes eq).more
      cases w with
      | nil => contradiction
      | cons c t => exact hn (big_change 2 c t (by decide) ht)
    have nev (n : ℕ) : ones v n ≠ [] := by cases n <;> simp [ones, v]
    induction j with
    | zero => exact ⟨he, step (nev 0) he⟩
    | succ j ih =>
      have live : Live (ones v (j+1)) False := ih.1.fresh.no ih.2
      exact ⟨live, step (nev _) live⟩
  obtain ⟨N, hN⟩ := stable v
  exact (all N).2 (hN N le_rfl)

lemma start (s : List ℤ) (hs : s ≠ []) (ht : Trapped s) : ∃ t, Bad t := by
  let v := extend s
  have hlen : 1 < v.length := by simpa [v, extend] using List.length_pos_iff.mpr hs
  have live : Live (runs v) (v.head? = some (value v)) := ⟨v, hlen, ht.next, rfl, Iff.rfl⟩
  obtain ⟨a, w, hw⟩ := runs_head (value s) s
  change runs v = _ at hw
  rw [hw] at live
  cases w with
  | nil => exact start_two 1 (a+1) [] live.single.fresh
  | cons b u => exact start_two (a+1) b u live

end Play

section Transitions

def Change (t : List ℕ) : Prop := R t ≠ R (1 :: t)

def Steps (t : List ℕ) : Prop :=
  (¬Change t ∧ R t ≠ R (bump t) ∧ Bad (bump t)) ∨
  (Change t ∧ R (1 :: t) = R (2 :: t) ∧ Change (1 :: t) ∧ Bad (1 :: 1 :: t)) ∨
  (t.head? = some 1 ∧ Change t ∧ Change (2 :: t) ∧ Bad (1 :: 2 :: t)) ∨
  (t.head? = some 2 ∧ Change t ∧ Change (3 :: t) ∧ Bad (1 :: 3 :: t))

/-- An equal entry below the preceding run size has to keep growing up to
that size. Growing past it without a change would already stop the play. -/
lemma climb {a b : ℕ} {u t : List ℕ} (ha : 1 < a) (hr : runs (a :: b :: u) = t)
    (h : Live (1 :: a :: b :: u) True) (hstart : R t = R (1 :: t)) :
    R t ≠ R (bump t) ∧ Bad (bump t) := by
  have tall (i : ℕ) (hi : 1 ≤ i) (h' : i < a) : Live (i :: a :: b :: u) True := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases e : i = 0
      · subst i
        exact h
      · have e' := (ih (by omega) (by omega)).more
        exact e'.yes (R_fresh (by omega) (by omega) _)
  have last := (tall (a-1) (by omega) (by omega)).more
  change Live ((a-1+1) :: a :: b :: u)
    (R ((a-1) :: a :: b :: u) = R ((a-1+1) :: a :: b :: u)) at last
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at last
  have hne : R ((a-1) :: a :: b :: u) ≠ R (a :: a :: b :: u) := by
    intro e
    have h' := (last.yes e).more
    apply h'.not_up (by omega)
    exact e.symm.trans (R_fresh (by omega) (by omega) _)
  refine ⟨?_, a, a, b :: u, ha, last.no hne, by rw [same, hr]⟩
  intro e
  apply hne
  rw [pair, pair a a, diff (show a-1 ≠ a by omega), same, hr, ← e]
  rw [← hstart]

lemma split_one {w t : List ℕ} {k : ℕ} (h : Live (1 :: 1 :: w) True)
    (hr : runs (1 :: w) = k :: t) (he : R (k :: t) = R ((k+1) :: t)) :
    Change (k :: t) ∧ Bad (1 :: k :: t) := by
  have hx := h.more
  have hne : R (1 :: 1 :: w) ≠ R (2 :: 1 :: w) := hx.not_up (by decide)
  refine ⟨?_, 2, 1, w, by decide, hx.no hne, by rw [diff (by decide : 2 ≠ (1 : ℕ)), hr]⟩
  intro e
  apply hne
  rw [pair, pair 2, same, diff (by decide : 2 ≠ (1 : ℕ)), hr, bump, ← he, e]

lemma switch_flag {x y : List ℕ} (hx : 1 < x.length) (hy : 1 < y.length)
    {t v : List ℕ} (ht : runs x = t) (hv : runs y = v) :
    (R x = R y) = (R t = R v) := by
  rw [R_step hx, R_step hy, ht, hv]
  simp

lemma transition {t : List ℕ} (bad : Bad t) : Steps t := by
  obtain ⟨a, b, u, ha, hl, hr⟩ := bad
  let w := a :: b :: u
  have h₁ : runs (1 :: w) = 1 :: t := by
    unfold w
    rw [diff (show 1 ≠ a by omega), hr]
  have h₂ : runs (1 :: 1 :: w) = 2 :: t := by rw [same, h₁]; rfl
  have h₃ : runs (1 :: 1 :: 1 :: w) = 3 :: t := by rw [same, h₂]; rfl
  have h₄ : runs (1 :: 1 :: 1 :: 1 :: w) = 4 :: t := by rw [same, h₃]; rfl
  have l₁ : Live (1 :: w) (R t = R (1 :: t)) := by
    rw [← switch_flag (by simp) (by simp [w]) hr h₁]
    exact hl.fresh
  by_cases e : R t = R (1 :: t)
  · exact Or.inl ⟨fun h => h e, climb ha hr (l₁.yes e) e⟩
  have l₂ := (l₁.no e).fresh
  rw [switch_flag (by simp [w]) (by simp) h₁ h₂] at l₂
  by_cases e' : R (1 :: t) = R (2 :: t)
  · exact Or.inr (Or.inl ⟨e, e', split_one (l₂.yes e') h₁ e'⟩)
  have l₃ := (l₂.no e').fresh
  rw [switch_flag (by simp) (by simp) h₂ h₃] at l₃
  have cases : t.head? = some 1 ∨ t.head? = some 2 := bump_change e'
  rcases cases with h | h
  · have h' : R (2 :: t) = R (3 :: t) := R_new t (by simp [h]) (by simp [h])
    exact Or.inr (Or.inr (Or.inl ⟨h, e, split_one (l₃.yes h') h₂ h'⟩))
  · have h' : R (2 :: t) ≠ R (3 :: t) := by
      have eq : R (1 :: t) = R (3 :: t) := R_new t (by simp [h]) (by simp [h])
      exact fun h'' => e' (eq.trans h''.symm)
    have l₄ := (l₃.no h').fresh
    rw [switch_flag (by simp) (by simp) h₃ h₄] at l₄
    have eq : R (3 :: t) = R (4 :: t) := R_new t (by simp [h]) (by simp [h])
    exact Or.inr (Or.inr (Or.inr ⟨h, e, split_one (l₄.yes eq) h₃ eq⟩))

end Transitions

section Shapes

/-- The first two entries are distinct. We only need the two orientations
arising after moves of the game. -/
def Normal (t : List ℕ) : Prop :=
  (∃ x y u, t = x :: y :: u ∧ y < x ∧ 1 < x) ∨
  ∃ y u, t = 1 :: y :: u ∧ 1 < y

def Active (v : List ℕ) : Prop := ∃ t, Bad t ∧ Normal t ∧ runs t = v

def Advance (v : List ℕ) : Prop :=
  (Change v ∨ Change (1 :: v)) ∧ Active (1 :: 1 :: v)

variable {x y : ℕ} {t u v : List ℕ}

lemma push_change (hx : x ≠ 1) (h : Change (x :: y :: u)) : Change (runs (x :: y :: u)) := by
  intro e
  apply h
  rw [pair, pair 1 x, diff hx.symm, e]

lemma no_bump (h : y < x) : R (x :: y :: u) = R (bump (x :: y :: u)) :=
  R_fresh (by omega) (by omega : x+1 ≠ y) _

lemma force_bump (h : Bad t) (h' : ¬Change t) : Bad (bump t) := by
  rcases transition h with a | b | c | d
  · exact a.2.2
  · exact False.elim (h' b.1)
  · exact False.elim (h' c.2.1)
  · exact False.elim (h' d.2.1)

/-- Once a size two in the encoding is followed by a singleton,
changing the two to three has no effect. -/
lemma fixed_two (hr : runs (1 :: u) = 2 :: 1 :: v) : ¬Change (1 :: u) := by
  intro h
  apply h
  have hu : 1 < (1 :: u).length := by
    have ht := (size (1 :: u)).1
    rw [hr] at ht
    exact lt_of_lt_of_le (by simp) ht
  rw [R_step hu, pair 1 1, same, hr, bump]
  exact congrArg (· + 1) (R_fresh (by decide : 2 ≠ (1 : ℕ)) (by decide : 3 ≠ (1 : ℕ)) _)

lemma after_double (hx : 1 < x) (hne : x ≠ y)
    (h : Bad (1 :: 1 :: x :: y :: u)) : Bad (2 :: 1 :: x :: y :: u) := by
  apply force_bump h
  apply fixed_two (v := runs (y :: u))
  rw [same, diff (show 1 ≠ x by omega), diff hne]
  rfl

lemma rising (hy : y < x) (hx : 1 < x) (h : Bad (x :: y :: u)) :
    Advance (runs (x :: y :: u)) := by
  rcases transition h with a | b | c | d
  · exact False.elim (a.2.1 (no_bump hy))
  · obtain ⟨hc, _, _, hb⟩ := b
    refine ⟨Or.inl (push_change (by omega) hc), _, after_double hx (by omega) hb,
      Or.inl ⟨2, 1, _, rfl, by decide, by decide⟩, ?_⟩
    rw [diff (by decide : 2 ≠ (1 : ℕ)), diff (show 1 ≠ x by omega)]
  · have e : x = 1 := Option.some.inj c.1
    omega
  · obtain ⟨he, hc, _, hb⟩ := d
    have e : x = 2 := Option.some.inj he
    refine ⟨Or.inl (push_change (by omega) hc), _, hb,
      Or.inr ⟨3, _, rfl, by decide⟩, ?_⟩
    rw [diff (by decide : 1 ≠ (3 : ℕ)), diff (show 3 ≠ x by omega)]

/-- In a descending pair with at least two leading singletons in the
encoding, move 1 is impossible. A bump can occur only for the pair 1,2. -/
lemma falling (hy : 1 < y) (hr : runs (1 :: y :: u) = 1 :: 1 :: v)
    (h : Bad (1 :: y :: u)) :
    (y = 2 ∧ Bad (2 :: y :: u)) ∨
    (Change (1 :: runs (1 :: y :: u)) ∧ Bad (1 :: 2 :: 1 :: y :: u)) := by
  have hne : ¬Change (1 :: 1 :: y :: u) := by
    apply fixed_two (v := v)
    rw [same, hr]
    rfl
  rcases transition h with a | b | c | d
  · have ht := a.2.1
    have h' : y = 2 := by
      by_contra e
      exact ht (R_fresh (by omega) (by omega : 2 ≠ y) _)
    exact Or.inl ⟨h', a.2.2⟩
  · exact False.elim (hne b.2.2.1)
  · have he := push_change (by decide : 2 ≠ (1 : ℕ)) c.2.2.1
    rw [diff (by decide : 2 ≠ (1 : ℕ))] at he
    exact Or.inr ⟨he, c.2.2.2⟩
  · have he : (1 : ℕ) = 2 := Option.some.inj d.1
    contradiction

lemma blocked_three (hr : runs (1 :: 3 :: u) = 1 :: 1 :: 2 :: 1 :: v)
    (h : Bad (1 :: 3 :: u)) : False := by
  rcases falling (by decide) hr h with a | b
  · exact absurd a.1 (by decide)
  · have ht := b.1
    rw [hr] at ht
    apply ht
    rw [pair, pair 1 1 (1 :: 1 :: 2 :: 1 :: v)]
    let w := runs (1 :: v)
    have h₀ : runs (2 :: 1 :: v) = 1 :: w := diff (by decide) _
    have h₁ : runs (1 :: 2 :: 1 :: v) = 1 :: 1 :: w := by
      rw [diff (by decide : 1 ≠ (2 : ℕ)), h₀]
    rw [same, same, same, same, same, h₁]
    exact congrArg (· + 1) (R_fresh (by decide : 3 ≠ (1 : ℕ)) (by decide : 4 ≠ (1 : ℕ)) w)

end Shapes

section Long

variable {u v : List ℕ}

/-- A transient double two has only one possible exit when it was formed
from three or more singleton blocks. -/
lemma across (hr : runs (1 :: 2 :: u) = 1 :: 1 :: 1 :: v)
    (h : Bad (2 :: 2 :: u)) : Bad (3 :: 2 :: u) := by
  have h₀ : runs (2 :: u) = 1 :: 1 :: v := by
    rw [diff (by decide : 1 ≠ (2 : ℕ))] at hr
    exact (List.cons.inj hr).2
  have h₂ : runs (2 :: 2 :: u) = 2 :: 1 :: v := by rw [same, h₀]; rfl
  rcases transition h with a | b | c | d
  · exact a.2.2
  · apply False.elim
    apply b.1
    rw [b.2.1, pair 2 2 u, pair 2 2 (2 :: u), same 2 (2 :: u), h₂, bump]
    exact congrArg (· + 1) (R_fresh (by decide : 2 ≠ (1 : ℕ)) (by decide : 3 ≠ (1 : ℕ)) _)
  · exact False.elim ((by decide : (2 : ℕ) ≠ 1) (Option.some.inj c.1))
  · apply False.elim
    apply blocked_three (v := v) _ d.2.2.2
    rw [diff (by decide : 1 ≠ (3 : ℕ)), diff (by decide : 3 ≠ (2 : ℕ)), h₂]

lemma advance_long (h : Active (1 :: 1 :: 1 :: v)) : Advance (1 :: 1 :: 1 :: v) := by
  obtain ⟨t, hb, hn, hr⟩ := h
  rcases hn with ⟨x, y, u, rfl, hy, hx⟩ | ⟨y, u, rfl, hy⟩
  · rw [← hr]
    exact rising hy hx hb
  · rcases falling hy hr hb with ⟨rfl, ht⟩ | ⟨hc, ht⟩
    · have hz := rising (by decide : (2 : ℕ) < 3) (by decide) (across hr ht)
      rw [diff (by decide : 3 ≠ (2 : ℕ))] at hz
      rw [diff (by decide : 1 ≠ (2 : ℕ))] at hr
      rwa [hr] at hz
    · rw [← hr]
      refine ⟨Or.inr hc, _, ht, Or.inr ⟨2, _, rfl, by decide⟩, ?_⟩
      rw [diff (by decide : 1 ≠ (2 : ℕ)), diff (by decide : 2 ≠ (1 : ℕ))]

lemma no_long (h : Active (1 :: 1 :: 1 :: v)) : False := by
  have grow_by_two (n : ℕ) : Advance (ones v (2*n+3)) := by
    induction n with
    | zero => exact advance_long h
    | succ n ih =>
      rw [show 2 * (n+1) + 3 = 2*n+3+2 by omega]
      exact advance_long (v := ones v (2*n+2)) ih.2
  obtain ⟨N, hN⟩ := stable v
  rcases (grow_by_two N).1 with hc | hc
  · exact hc (hN (2*N+3) (by omega))
  · exact hc (hN (2*N+4) (by omega))

lemma no_rise {x y : ℕ} (hy : y < x) (hx : 1 < x) (h : Bad (x :: y :: u)) : False := by
  have ht := (rising hy hx h).2
  rw [diff (show x ≠ y by omega)] at ht
  exact no_long ht

lemma down_forced {y : ℕ} (hy : 1 < y) (hr : runs (1 :: y :: u) = 1 :: 1 :: v)
    (h : Bad (1 :: y :: u)) : y = 2 ∧ Bad (2 :: y :: u) := by
  rcases falling hy hr h with ht | ht
  · exact ht
  · apply False.elim
    refine no_long (v := 1 :: v)
      ⟨_, ht.2, Or.inr ⟨2, _, rfl, by decide⟩, ?_⟩
    rw [diff (by decide : 1 ≠ (2 : ℕ)), diff (by decide : 2 ≠ (1 : ℕ)), hr]

lemma no_third {t : List ℕ} (he : t.head? = some 2) (hb : Bad (1 :: 3 :: t)) : False := by
  cases t with
  | nil => simp at he
  | cons x u =>
    have h : x = 2 := Option.some.inj he
    subst x
    have hh : runs (1 :: 3 :: 2 :: u) = 1 :: 1 :: runs (2 :: u) := by
      rw [diff (by decide : 1 ≠ (3 : ℕ)), diff (by decide : 3 ≠ (2 : ℕ))]
    exact (by decide : (3 : ℕ) ≠ 2) (down_forced (by decide) hh hb).1

lemma second_effect {t : List ℕ} (he : t.head? = some 1) (hb : Bad (1 :: 2 :: t)) :
    Bad (1 :: 1 :: 2 :: 2 :: t) := by
  cases t with
  | nil => simp at he
  | cons x u =>
    have h : x = 1 := Option.some.inj he
    subst x
    have hh : runs (1 :: 2 :: 1 :: u) = 1 :: 1 :: runs (1 :: u) := by
      rw [diff (by decide : 1 ≠ (2 : ℕ)), diff (by decide : 2 ≠ (1 : ℕ))]
    have h₂ := (down_forced (by decide) hh hb).2
    rcases transition h₂ with a | b | c | d
    · exact False.elim (no_rise (by decide : (2 : ℕ) < 3) (by decide) a.2.2)
    · exact b.2.2.2
    · exact False.elim ((by decide : (2 : ℕ) ≠ 1) (Option.some.inj c.1))
    · exact False.elim (no_third d.1 d.2.2.2)

end Long

section Twos

variable {t u : List ℕ}

lemma double_changes (h : Bad (1 :: 1 :: u)) : Change (1 :: 1 :: u) := by
  by_contra he
  exact no_rise (by decide : (1 : ℕ) < 2) (by decide) (force_bump h he)

lemma double_forced (h : Bad (1 :: 1 :: u)) :
    Change (2 :: 1 :: 1 :: u) ∧ Bad (1 :: 1 :: 2 :: 2 :: 1 :: 1 :: u) := by
  rcases transition h with a | b | c | d
  · exact False.elim (a.1 (double_changes h))
  · have hc := b.1
    have hd := double_changes b.2.2.2
    obtain ⟨a, w, hw⟩ := runs_head 1 (1 :: u)
    apply False.elim
    apply not_three (a+1) w
    · intro he
      apply hc
      rw [pair 1 1 u, pair 1 1 (1 :: u), same 1 (1 :: u), hw, bump, he]
    · intro he
      apply hd
      rw [pair 1 1 (1 :: 1 :: u), pair 1 1 (1 :: 1 :: 1 :: u)]
      rw [same 1 (1 :: 1 :: 1 :: u), same 1 (1 :: 1 :: u), same 1 (1 :: u),
        hw, bump, bump, bump, he]
  · exact ⟨c.2.2.1, second_effect c.1 c.2.2.2⟩
  · exact False.elim (no_third d.1 d.2.2.2)

lemma two_more (u : List ℕ) : runs (1 :: 1 :: 2 :: 2 :: 1 :: 1 :: u) =
    2 :: 2 :: runs (1 :: 1 :: u) := by
  rw [same, diff (by decide : 1 ≠ (2 : ℕ)), same, diff (by decide : 2 ≠ (1 : ℕ))]
  rfl

lemma blocked_twos (v : List ℕ) : ¬Change (1 :: 2 :: 2 :: 2 :: v) := by
  intro hc
  obtain ⟨a, w, hw⟩ := runs_head 2 v
  apply hc
  rw [pair 1 2, pair 1 1, same, diff (by decide : 1 ≠ (2 : ℕ)), same, same, hw,
    bump, bump, bump]
  exact congrArg (· + 1)
    (R_fresh (a := 1) (b := 2) (c := a+1+1+1) (by omega) (by omega) w)

lemma no_double (h : Bad (1 :: 1 :: u)) : False := by
  have h₂ := (double_forced h).2
  have h₃ := (double_forced h₂).2
  have hc := push_change (by decide : 2 ≠ (1 : ℕ)) (double_forced h₃).1
  rw [diff (by decide : 2 ≠ (1 : ℕ)), two_more, two_more] at hc
  exact blocked_twos _ hc

lemma only_bump (h : Bad t) : R t ≠ R (bump t) ∧ Bad (bump t) := by
  rcases transition h with a | b | c | d
  · exact a.2
  · exact False.elim (no_double b.2.2.2)
  · exact False.elim (no_double (second_effect c.1 c.2.2.2))
  · exact False.elim (no_third d.1 d.2.2.2)

lemma terminates (s : List ℤ) (hs : s ≠ []) : ∃ k, stop (extend^[k] s) := by
  by_contra! h
  obtain ⟨t, ht⟩ := start s hs h
  have h₁ := only_bump ht
  have h₂ := only_bump (only_bump h₁.2).2
  cases t with
  | nil => exact h₁.1 rfl
  | cons a u => exact not_three a u h₁.1 h₂.1

end Twos

lemma persists {s : List ℤ} (h : stop s) : stop (extend s) ∧ value (extend s) = value s := by
  obtain ⟨hs, he, hu⟩ := h
  have hx : runs (extend s) = bump (runs s) := by
    unfold extend
    rw [runs, if_pos he]
  have hlen : 1 < (extend s).length := by simp [extend]; omega
  have hh : R (runs s) = R (runs (extend s)) := by
    rw [hx]
    rcases hu with hu | ⟨a, b, u, hw, hab⟩
    · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hu
      rw [ha, bump, R_one, R_one]
    · rw [hw, no_bump hab]
  have hz := (next_flag s hs).mpr hh
  refine ⟨⟨hlen, hz, ?_⟩, (Option.some.inj hz).symm⟩
  rw [hx]
  rcases hu with hu | ⟨a, b, u, hw, hab⟩
  · left
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hu
    rw [ha]
    rfl
  · exact Or.inr ⟨a, b+1, u, by rw [hw]; rfl, by omega⟩

end OMA.RunGame

open OMA.S_oeis_a392406 OMA.RunGame

theorem OMA.solution : type_of% @OMA.S_oeis_a392406.main := by
  intro seed hn
  obtain ⟨k, hk⟩ := terminates seed.reverse (by simpa using hn)
  refine ⟨k, ?_⟩
  intro j
  induction j with
  | zero => exact ⟨hk, rfl⟩
  | succ j ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply']
    obtain ⟨h, he⟩ := persists ih.1
    exact ⟨h, he.trans ih.2⟩

end
