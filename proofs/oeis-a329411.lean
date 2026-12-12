import OMAStatements.S_oeis_a329411
import Mathlib
namespace OMA.P_oeis_a329411

open OMA.S_oeis_a329411

private def q0 (x : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (2 * x + 1))

private theorem q1 (x : ℕ) :
    2 * x + 1 ≤ q0 x ∧ (q0 x).Prime := by
  unfold q0
  exact Nat.find_spec (Nat.exists_infinite_primes (2 * x + 1))

private def q2 : ℕ → ℕ
  | 0 => 1
  | n + 1 => q0 (q2 n) - q2 n

private theorem q3 (n : ℕ) : q2 n < q2 (n + 1) := by
  change q2 n < q0 (q2 n) - q2 n
  have h := (q1 (q2 n)).1
  omega

private theorem q4 : q2 1 = 2 := by
  have hle : q0 1 ≤ 3 :=
    Nat.find_min' _ (by decide : 2 * (1 : ℕ) + 1 ≤ 3 ∧ Nat.Prime 3)
  have hge := (q1 1).1
  change q0 1 - 1 = 2
  omega

private theorem q5 (n : ℕ) :
    (q2 n + q2 (n + 1)).Prime := by
  change (q2 n + (q0 (q2 n) - q2 n)).Prime
  have h := q1 (q2 n)
  have he : q2 n + (q0 (q2 n) - q2 n) =
      q0 (q2 n) := by omega
  rw [he]
  exact h.2

private theorem q6 : PositiveValid q2 := by
  have hmono := strictMono_nat_of_lt_succ q3
  have hpos (n : ℕ) : 0 < q2 n :=
    lt_of_lt_of_le (by decide : 0 < q2 0) (hmono.monotone (Nat.zero_le n))
  refine ⟨⟨hmono.injective, ?_⟩, hpos⟩
  intro n
  have h₁ := q5 n
  have h₂ : (q2 (n + 1) + q2 (n + 2)).Prime :=
    q5 (n + 1)
  have hlt₁ := q3 n
  have hlt₂ : q2 (n + 1) < q2 (n + 2) :=
    q3 (n + 1)
  have hpositive := hpos n
  have hodd₁ := h₁.eq_two_or_odd.resolve_left (by omega)
  have hodd₂ : (q2 (n + 1) + q2 (n + 2)) % 2 = 1 :=
    h₂.eq_two_or_odd.resolve_left (by omega)
  have houter : ¬ (q2 n + q2 (n + 2)).Prime := by
    intro h
    rcases h.eq_two_or_odd with he | ho <;> omega
  simp [primeCount, h₁, h₂, houter]

private abbrev q7 := {a : ℕ → ℕ // PositiveValid a}

private theorem q8 (n : ℕ) (f : q7) :
    ∃ v, ∃ g : q7, (∀ j < n, g.val j = f.val j) ∧ g.val n = v :=
  ⟨f.val n, f, fun _ _ => rfl, rfl⟩

private noncomputable def q9 (n : ℕ) (f : q7) : q7 := by
  classical
  exact Classical.choose (Nat.find_spec (q8 n f))

private theorem qa (n : ℕ) (f : q7) :
    ∀ j < n, (q9 n f).val j = f.val j := by
  classical
  exact (Classical.choose_spec (Nat.find_spec (q8 n f))).1

private theorem qb (n : ℕ) (f g : q7)
    (h : ∀ j < n, g.val j = f.val j) :
    (q9 n f).val n ≤ g.val n := by
  classical
  have he : (q9 n f).val n = Nat.find (q8 n f) :=
    (Classical.choose_spec (Nat.find_spec (q8 n f))).2
  rw [he]
  exact Nat.find_min' (q8 n f) ⟨g, h, rfl⟩

private noncomputable def stage (f : q7) : ℕ → q7
  | 0 => f
  | n + 1 => q9 n (stage f n)

private noncomputable def limit (f : q7) (n : ℕ) : ℕ := (stage f (n + 1)).val n

private theorem qc (f : q7) (n : ℕ) :
    ∀ i < n, limit f i = (stage f n).val i := by
  induction n with
  | zero =>
      intro i hi
      omega
  | succ n ih =>
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact (ih i h).trans ((qa n (stage f n) i h).symm)
      · rfl

private theorem qd (f : q7) : PositiveValid (limit f) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j he
    let n := max i j + 1
    have hi := qc f n i (Nat.lt_succ_of_le (Nat.le_max_left i j))
    have hj := qc f n j (Nat.lt_succ_of_le (Nat.le_max_right i j))
    exact (stage f n).property.1.1 (hi.symm.trans (he.trans hj))
  · intro i
    have h0 := qc f (i + 3) i (by omega)
    have h1 := qc f (i + 3) (i + 1) (by omega)
    have h2 := qc f (i + 3) (i + 2) (by omega)
    rw [h0, h1, h2]
    exact (stage f (i + 3)).property.1.2 i
  · intro i
    exact (stage f (i + 1)).property.2 i

private theorem qe (f : q7) (n : ℕ) (g : q7)
    (h : ∀ j < n, g.val j = limit f j) : limit f n ≤ g.val n :=
  qb n (stage f n) g fun j hj => (h j hj).trans (qc f n j hj)

private theorem qf (f : q7) : LexLeast PositiveValid (limit f) := by
  refine ⟨qd f, ?_⟩
  intro b hb hne
  have diff : ∃ i, limit f i ≠ b i := by
    by_contra! h
    exact hne (funext fun i => (h i).symm)
  let i := Nat.find diff
  have hagree : ∀ j < i, limit f j = b j := by
    intro j hj
    exact not_not.mp (Nat.find_min diff hj)
  have hle := qe f i ⟨b, hb⟩ fun j hj => (hagree j hj).symm
  exact ⟨i, hagree, lt_of_le_of_ne hle (Nat.find_spec diff)⟩

private theorem qg {a : ℕ → ℕ} (ha : PositiveValid a) (h0 : a 0 = 1)
    (h1 : a 1 = 2) : Valid (prependZero a) := by
  refine ⟨?_, ?_⟩
  · intro i j h
    cases i with
    | zero =>
        cases j with
        | zero => rfl
        | succ j => exact False.elim ((Nat.ne_of_gt (ha.2 j)) h.symm)
    | succ i =>
        cases j with
        | zero => exact False.elim ((Nat.ne_of_gt (ha.2 i)) h)
        | succ j => exact congrArg Nat.succ (ha.1.1 h)
  · intro n
    cases n with
    | zero =>
        change primeCount 0 (a 0) (a 1) = 2
        rw [h0, h1]
        decide
    | succ n => exact ha.1.2 n

private theorem qh {a : ℕ → ℕ} (ha : LexLeast PositiveValid a)
    (h0 : a 0 = 1) (h1 : a 1 = 2) : LexLeast Valid (prependZero a) := by
  refine ⟨qg ha.1 h0 h1, ?_⟩
  intro b hb hne
  by_cases hzero : b 0 = 0
  · let tail : ℕ → ℕ := fun n => b (n + 1)
    have ht : PositiveValid tail := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i j h
        exact Nat.succ.inj (hb.1 h)
      · intro n
        exact hb.2 (n + 1)
      · intro n
        have hd : b (n + 1) ≠ b 0 := hb.1.ne (by omega)
        rw [hzero] at hd
        exact Nat.pos_of_ne_zero hd
    have htne : tail ≠ a := by
      intro ht'
      apply hne
      funext i
      cases i with
      | zero => exact hzero
      | succ n => exact congrFun ht' n
    obtain ⟨i, hi, hi'⟩ := ha.2 tail ht htne
    refine ⟨i + 1, ?_, hi'⟩
    intro j hj
    cases j with
    | zero => exact hzero.symm
    | succ j => exact hi j (Nat.lt_of_succ_lt_succ hj)
  · exact ⟨0, fun _ hj => (Nat.not_lt_zero _ hj).elim, Nat.pos_of_ne_zero hzero⟩

theorem result : ∃ a : ℕ → ℕ, LexLeast PositiveValid a ∧ LexLeast Valid (prependZero a) := by
  let f : q7 := ⟨q2, q6⟩
  let a := limit f
  have ha : LexLeast PositiveValid a := qf f
  have h0 : a 0 = 1 := by
    have hle : a 0 ≤ 1 :=
      qe f 0 f fun _ hj => (Nat.not_lt_zero _ hj).elim
    have hpos := ha.1.2 0
    omega
  have h1 : a 1 = 2 := by
    have hle : a 1 ≤ q2 1 := by
      apply qe f 1 f
      intro j hj
      have hj' : j = 0 := by omega
      subst j
      exact h0.symm
    have hpos := ha.1.2 1
    have hne : a 1 ≠ a 0 := ha.1.1.1.ne (by decide : (1 : ℕ) ≠ 0)
    rw [q4] at hle
    omega
  exact ⟨a, ha, qh ha h0 h1⟩

end OMA.P_oeis_a329411

theorem OMA.solution : type_of% @OMA.S_oeis_a329411.main := by
  exact OMA.P_oeis_a329411.result
