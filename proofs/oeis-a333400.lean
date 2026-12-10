import OMAStatements.S_oeis_a333400
import Mathlib
namespace OMA.S_oeis_a333400

theorem q0 : Function.Injective priority := by
  intro x y h
  cases x <;> cases y <;> simp [priority] at h ⊢ <;> omega

theorem q1 (x y : Int) :
    priority x < priority y ↔ x.natAbs < y.natAbs ∨ (x.natAbs = y.natAbs ∧ x < y) := by
  cases x <;> cases y <;> simp [priority] <;> omega

def q2 (a : Nat → Int) (n : Nat) (d : Int) : Prop :=
  ∀ j, j ≤ n → d ≠ a j ∧ partialSum a n + d ≠ partialSum a j

def q3 (a : Nat → Int) : Prop :=
  a 0 = 0 ∧ ∀ n,
    q2 a n (a (n + 1)) ∧ ∀ d, q2 a n d → priority (a (n + 1)) ≤ priority d

private theorem q4 (f : Nat → Int) (N : Nat) :
    ∃ L U : Int, ∀ i, i < N → L ≤ f i ∧ f i ≤ U := by
  induction N with
  | zero =>
      exact ⟨0, 0, fun i hi => by omega⟩
  | succ N ih =>
      obtain ⟨L, U, h⟩ := ih
      refine ⟨min L (f N), max U (f N), ?_⟩
      intro i hi
      by_cases hlt : i < N
      · obtain ⟨lo, up⟩ := h i hlt
        exact ⟨Int.le_trans (Int.min_le_left ..) lo, Int.le_trans up (Int.le_max_left ..)⟩
      · have heq : i = N := by omega
        subst i
        exact ⟨Int.min_le_right .., Int.le_max_right ..⟩

private theorem q5 {α : Type} (f : Nat → α) (hf : Function.Injective f) (x : α) :
    ∃ M, ∀ n, M ≤ n → f n ≠ x := by
  by_cases hx : ∃ i, f i = x
  · obtain ⟨i, hi⟩ := hx
    refine ⟨i + 1, fun n hn he => ?_⟩
    have hni := hf (he.trans hi.symm)
    omega
  · exact ⟨0, fun n _ hn => hx ⟨n, hn⟩⟩

private theorem q6 (f : Nat → Nat) (hf : Function.Injective f) (k : Nat) :
    ∃ M, ∀ n, M ≤ n → k ≤ f n := by
  induction k with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨J, hJ⟩ := q5 f hf k
      refine ⟨max M J, fun n hn => ?_⟩
      have h₁ := hM n (Nat.le_trans (Nat.le_max_left ..) hn)
      have h₂ := hJ n (Nat.le_trans (Nat.le_max_right ..) hn)
      omega

private theorem q7 (p : Nat → Int) (hp : Function.Injective p)
    (U L : Int) (hU : ∀ n, p n ≤ U) :
    ∃ M, ∀ n, M ≤ n → p n < L := by
  have peel : ∀ k : Nat, (∃ M, ∀ n, M ≤ n → p n < L + (k : Int)) →
      ∃ M, ∀ n, M ≤ n → p n < L := by
    intro k
    induction k with
    | zero => simpa
    | succ k ih =>
        intro hex
        obtain ⟨M, hM⟩ := hex
        obtain ⟨J, hJ⟩ := q5 p hp (L + (k : Int))
        apply ih
        refine ⟨max M J, fun n hn => ?_⟩
        have h₁ := hM n (Nat.le_trans (Nat.le_max_left ..) hn)
        have h₂ := hJ n (Nat.le_trans (Nat.le_max_right ..) hn)
        omega
  by_cases h : U < L
  · exact ⟨0, fun n _ => by have := hU n; omega⟩
  · apply peel (U + 1 - L).toNat
    refine ⟨0, fun n _ => ?_⟩
    have hc := Int.toNat_of_nonneg (a := U + 1 - L) (by omega)
    have := hU n
    omega

def q8 (p : Nat → Int) (n : Nat) : Int := p (n + 1) - p n

def q9 (p : Nat → Int) (e : Int) : Prop :=
  ∃ N, ∀ n, N ≤ n → ∃ j, j < n ∧ p j = p n + e

private theorem qa (p : Nat → Int) {e : Int} (he : 0 < e)
    (h : q9 p e) :
    ∃ U, ∀ n, p n ≤ U := by
  obtain ⟨N, parent⟩ := h
  obtain ⟨_, U, hPrefix⟩ := q4 p N
  refine ⟨U, ?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hn : n < N
      · exact (hPrefix n hn).2
      · obtain ⟨j, hj, heq⟩ := parent n (by omega)
        have := ih j hj
        omega

private theorem qb {p : Nat → Int} {e : Int} (h : q9 p e) :
    q9 (fun n => -p n) (-e) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨j, hj, heq⟩ := hN n hn
  refine ⟨j, hj, ?_⟩
  change -p j = -p n + -e
  rw [heq]
  ring

private def qc (e : Int) : Nat → Int
  | 0 => 0
  | n + 1 => qc e n + e

private theorem qd {e : Int} (he : 0 < e) (k : Nat) :
    (k : Int) ≤ qc e k := by
  induction k with
  | zero => simp [qc]
  | succ k ih => simp only [qc]; omega

private theorem qe (p : Nat → Int) (e L : Int) (N : Nat) (he : 0 < e)
    (hL : ∀ j, j < N → L ≤ p j)
    (parent : ∀ n, N ≤ n → ∃ j, j < n ∧ p j = p n + e)
    (k : Nat) :
    ∀ i, p i + qc e k < L → ∃ j, j ≤ i ∧ p j = p i + qc e k := by
  induction k with
  | zero => exact fun i _ => ⟨i, Nat.le_refl i, by simp [qc]⟩
  | succ k ih =>
      intro i hi
      have hk := qd he k
      simp only [qc] at hi
      have hiN : N ≤ i := by
        apply Classical.byContradiction
        intro h
        have := hL i (by omega)
        omega
      obtain ⟨j, hj, hej⟩ := parent i hiN
      obtain ⟨m, hm, hem⟩ := ih j (by omega)
      exact ⟨m, by omega, by simp only [qc]; omega⟩

private theorem qf (p : Nat → Int) (hp : Function.Injective p)
    (hParent : ∀ e, e ≠ 0 → (∀ n, q8 p n ≠ e) → q9 p e)
    {e : Int} (he : 0 < e) (hm : ∀ n, q8 p n ≠ e) : False := by
  have heParent := hParent e (by omega) hm
  obtain ⟨U, hU⟩ := qa p he heParent
  obtain ⟨N, parent⟩ := heParent
  obtain ⟨L, _, hPrefix⟩ := q4 p N
  have hL : ∀ j, j < N → L ≤ p j := fun j hj => (hPrefix j hj).1
  obtain ⟨M, hM⟩ := q7 p hp U L hU
  have forbidden : ∀ n, M ≤ n → ∀ k, q8 p n ≠ -qc e (k + 2) := by
    intro n hn k hstep
    have hnL := hM n hn
    have hk := qd he k
    simp only [q8, qc] at hstep
    have hnN : N ≤ n + 1 := by
      apply Classical.byContradiction
      intro h
      have := hL (n + 1) (by omega)
      omega
    obtain ⟨i, hi, hei⟩ := parent (n + 1) hnN
    have hin : i < n := by
      have hne : i ≠ n := by
        intro h
        subst i
        omega
      omega
    have hEnd : p i + qc e (k + 1) = p n := by
      simp only [qc]
      omega
    obtain ⟨j, hj, hej⟩ := qe p e L N he hL parent (k + 1) i (by omega)
    have heq := hp (hej.trans hEnd)
    omega
  obtain ⟨D, _, hDiff⟩ := q4 (q8 p) M
  let k := (-D).toNat
  let c := -qc e (k + 2)
  have hLarge := qd he (k + 2)
  have hk : -D ≤ (k : Int) := by
    dsimp [k]
    omega
  have hcD : c < D := by
    change -qc e (k + 2) < D
    omega
  have hc : c < 0 := by
    change -qc e (k + 2) < 0
    omega
  have hcMissing : ∀ n, q8 p n ≠ c := by
    intro n hn
    by_cases hi : n < M
    · have := (hDiff n hi).1
      omega
    · exact forbidden n (by omega) k hn
  obtain ⟨V, hV⟩ := qa (fun n => -p n) (e := -c) (by omega)
    (qb (hParent c (by omega) hcMissing))
  obtain ⟨K, hK⟩ := q7 p hp U (-V) hU
  have h₁ := hK K (Nat.le_refl K)
  have h₂ := hV K
  omega

theorem qg (p : Nat → Int) (hp : Function.Injective p)
    (hParent : ∀ e, e ≠ 0 → (∀ n, q8 p n ≠ e) → q9 p e)
    {e : Int} (he : e ≠ 0) :
    ∃ n, q8 p n = e := by
  apply Classical.byContradiction
  intro h
  have hm : ∀ n, q8 p n ≠ e := fun n hn => h ⟨n, hn⟩
  by_cases hPos : 0 < e
  · exact qf p hp hParent hPos hm
  · let q : Nat → Int := fun n => -p n
    have hq : Function.Injective q := by
      intro i j hij
      apply hp
      dsimp [q] at hij
      omega
    have hNeg (n : Nat) : q8 q n = -q8 p n := by
      simp only [q, q8]
      omega
    have hqParent : ∀ d, d ≠ 0 → (∀ n, q8 q n ≠ d) → q9 q d := by
      intro d hd0 hd
      have missing : ∀ n, q8 p n ≠ -d := by
        intro n hn
        apply hd n
        rw [hNeg, hn]
        simp
      have reflected := qb (hParent (-d) (by omega) missing)
      simpa [q] using reflected
    have hqMissing : ∀ n, q8 q n ≠ -e := by
      intro n hn
      apply hm n
      rw [hNeg] at hn
      omega
    exact qf q hq hqParent (by omega) hqMissing

theorem qh {a : Nat → Int} (h : q3 a) : IsLegal a := by
  have forward : ∀ i j, i < j → a j ≠ a i ∧ partialSum a j ≠ partialSum a i := by
    intro i j hij
    cases j with
    | zero => omega
    | succ n =>
        simpa only [partialSum] using (h.2 n).1 i (by omega)
  constructor
  · intro i j heq
    by_cases h₁ : i < j
    · exact False.elim ((forward i j h₁).1 heq.symm)
    · by_cases h₂ : j < i
      · exact False.elim ((forward j i h₂).1 heq)
      · omega
  · intro i j heq
    by_cases h₁ : i < j
    · exact False.elim ((forward i j h₁).2 heq.symm)
    · by_cases h₂ : j < i
      · exact False.elim ((forward j i h₂).2 heq)
      · omega

private theorem qi {a : Nat → Int} (h : q3 a)
    {e : Int} (h0 : e ≠ 0) (missing : ∀ i, a i ≠ e) :
    q9 (partialSum a) e := by
  have hRank : Function.Injective (fun i => priority (a (i + 1))) := by
    intro i j hij
    have := (qh h).1 (q0 hij)
    omega
  obtain ⟨N, hN⟩ := q6 (fun i => priority (a (i + 1))) hRank (priority e + 1)
  refine ⟨N, fun n hn => ?_⟩
  apply Classical.byContradiction
  intro hnone
  have hadm : q2 a n e := by
    intro j hj
    refine ⟨(missing j).symm, ?_⟩
    intro heq
    have hne : j ≠ n := by
      intro hEq
      subst j
      omega
    exact hnone ⟨j, by omega, heq.symm⟩
  have hMin := (h.2 n).2 e hadm
  have := hN n hn
  omega

theorem qj {a : Nat → Int} (h : q3 a) :
    Function.Injective a ∧ Function.Surjective a := by
  have legal := qh h
  refine ⟨legal.1, ?_⟩
  intro e
  by_cases he : e = 0
  · exact ⟨0, h.1.trans he.symm⟩
  have hInc (n : Nat) : q8 (partialSum a) n = a (n + 1) := by
    simp only [q8, partialSum]
    omega
  have hParent : ∀ d, d ≠ 0 → (∀ n, q8 (partialSum a) n ≠ d) →
      q9 (partialSum a) d := by
    intro d hd0 hd
    apply qi h hd0
    intro i hi
    cases i with
    | zero => exact hd0 (hi.symm.trans h.1)
    | succ i => exact hd i ((hInc i).trans hi)
  obtain ⟨n, hn⟩ := qg (partialSum a) legal.2 hParent he
  exact ⟨n + 1, (hInc n).symm.trans hn⟩

private theorem qk {a b : Nat → Int} {n : Nat}
    (h : ∀ j, j ≤ n → a j = b j) : partialSum a n = partialSum b n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
      simp only [partialSum]
      rw [ih (fun j hj => h j (by omega)), h (n + 1) (Nat.le_refl _)]

private theorem ql {a b : Nat → Int} {n : Nat} {d : Int}
    (h : ∀ j, j ≤ n → a j = b j) : q2 a n d ↔ q2 b n d := by
  have totals (j : Nat) (hj : j ≤ n) : partialSum a j = partialSum b j :=
    qk fun i hi => h i (Nat.le_trans hi hj)
  constructor
  · intro ha j hj
    rw [← h j hj, ← totals n (Nat.le_refl _), ← totals j hj]
    exact ha j hj
  · intro hb j hj
    rw [h j hj, totals n (Nat.le_refl _), totals j hj]
    exact hb j hj

private theorem qm (a : Nat → Int) (n : Nat) : ∃ d, q2 a n d := by
  obtain ⟨_, U, hU⟩ := q4 a (n + 1)
  obtain ⟨_, V, hV⟩ := q4 (partialSum a) (n + 1)
  refine ⟨max U (V - partialSum a n) + 1, fun j hj => ?_⟩
  have h₁ := Int.le_max_left U (V - partialSum a n)
  have h₂ := Int.le_max_right U (V - partialSum a n)
  have ha := (hU j (by omega)).2
  have hs := (hV j (by omega)).2
  exact ⟨by omega, by omega⟩

private theorem qn (a : Nat → Int) (n : Nat) :
    ∃ d, q2 a n d ∧ ∀ e, q2 a n e → priority d ≤ priority e := by
  have least : ∀ r, (∃ d, q2 a n d ∧ priority d = r) →
      ∃ d, q2 a n d ∧ ∀ e, q2 a n e → priority d ≤ priority e := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
        intro atRank
        obtain ⟨d, hd, hr⟩ := atRank
        by_cases smaller : ∃ e, q2 a n e ∧ priority e < r
        · obtain ⟨e, he, hlt⟩ := smaller
          exact ih (priority e) hlt ⟨e, he, rfl⟩
        · refine ⟨d, hd, fun e he => ?_⟩
          apply Classical.byContradiction
          intro h
          exact smaller ⟨e, he, by omega⟩
  obtain ⟨d, hd⟩ := qm a n
  exact least (priority d) ⟨d, hd, rfl⟩

private noncomputable def qo (a : Nat → Int) (n : Nat) : Int :=
  Classical.choose (qn a n)

private theorem qp (a : Nat → Int) (n : Nat) :
    q2 a n (qo a n) ∧
      ∀ d, q2 a n d → priority (qo a n) ≤ priority d :=
  Classical.choose_spec (qn a n)

private noncomputable def qq : Nat → Nat → Int
  | 0 => fun _ => 0
  | n + 1 =>
      let old := qq n
      fun j => if j = n + 1 then qo old n else old j

noncomputable def sequence (n : Nat) : Int := qq n n

private theorem qr {n j : Nat} (hj : j ≤ n) : qq n j = sequence j := by
  induction n with
  | zero =>
      have h : j = 0 := by omega
      subst j
      rfl
  | succ n ih =>
      by_cases h : j = n + 1
      · subst j
        rfl
      · simp only [qq, if_neg h]
        exact ih (by omega)

theorem qs : q3 sequence := by
  refine ⟨rfl, ?_⟩
  intro n
  have hNext : sequence (n + 1) = qo (qq n) n := by
    simp only [sequence, qq, if_pos rfl]
  have hPrefix : ∀ j, j ≤ n → qq n j = sequence j := fun _ hj => qr hj
  rw [hNext]
  refine ⟨(ql hPrefix).1 (qp _ _).1, ?_⟩
  intro d hd
  exact (qp _ _).2 d ((ql hPrefix).2 hd)

theorem qt {a : Nat → Int} (h : q3 a) : LexEarliest a := by
  refine ⟨qh h, ?_⟩
  intro b hb n agreement
  cases n with
  | zero =>
      rw [h.1]
      exact Nat.zero_le _
  | succ n =>
      have legalStep : q2 b n (b (n + 1)) := by
        intro j hj
        constructor
        · intro hSame
          have := hb.1 hSame
          omega
        · intro hSame
          have hSum : partialSum b (n + 1) = partialSum b j := by
            simpa only [partialSum] using hSame
          have := hb.2 hSum
          omega
      have hPrefix : ∀ j, j ≤ n → a j = b j := fun j hj => agreement j (by omega)
      exact (h.2 n).2 _ ((ql hPrefix).2 legalStep)

theorem qu {a b : Nat → Int} (ha : LexEarliest a) (hb : LexEarliest b) :
    a = b := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      apply q0
      exact Nat.le_antisymm (ha.2 b hb.1 n ih) (hb.2 a ha.1 n (fun j h => (ih j h).symm))

theorem qv (a : Nat → Int) : q3 a ↔ LexEarliest a := by
  refine ⟨qt, ?_⟩
  intro h
  rw [qu h (qt qs)]
  exact qs

theorem lexEarliest_exists_and_is_bijective :
    (∃ a, LexEarliest a) ∧
      ∀ a, LexEarliest a → Function.Injective a ∧ Function.Surjective a :=
  ⟨⟨sequence, qt qs⟩,
    fun a h => qj ((qv a).2 h)⟩

end OMA.S_oeis_a333400

theorem OMA.solution : type_of% @OMA.S_oeis_a333400.main := by
  exact OMA.S_oeis_a333400.lexEarliest_exists_and_is_bijective
