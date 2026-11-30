import OMAStatements.S_mo_477118

-- Problem: Are two notions of power-associativity equivalent for loops?
-- Upstream: formal-conjectures statements/mo-477118.lean:0 (declaration OMA.S_mo_477118.main)
-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_mo_477118

namespace Mo477118Counterexample

/-- Our counterexample loop carrier: `ℤ × Bool`. -/
abbrev L := ℤ × Bool

/-- A single-point twist at `(2, -1)`, which never triggers on same-sign pairs, zero, or inverses. -/
def twist (x y : ℤ) : Bool :=
  decide (x = 2 ∧ y = -1)

instance : One L := ⟨(0, false)⟩

instance : Mul L :=
  ⟨fun p q => (p.1 + q.1, xor (xor p.2 q.2) (twist p.1 q.1))⟩

private lemma mul_def (p q : L) :
    p * q = (p.1 + q.1, xor (xor p.2 q.2) (twist p.1 q.1)) := rfl

private lemma one_def : (1 : L) = (0, false) := rfl

private lemma twist_zero_left (y : ℤ) : twist 0 y = false := by
  simp [twist]

private lemma twist_zero_right (x : ℤ) : twist x 0 = false := by
  simp [twist]

private lemma twist_neg_self (x : ℤ) : twist x (-x) = false := by
  simp only [twist, decide_eq_false_iff_not]
  omega

private lemma twist_self_neg (x : ℤ) : twist (-x) x = false := by
  simp only [twist, decide_eq_false_iff_not]
  omega

private lemma twist_same_sign (x : ℤ) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    twist ((m : ℤ) * x) ((n : ℤ) * x) = false := by
  simp only [twist, decide_eq_false_iff_not]
  rintro ⟨h1, h2⟩
  have h1' : (m : ℤ) * x > 0 := by omega
  have h2' : (n : ℤ) * x < 0 := by omega
  have hm' : (0 : ℤ) < m := by omega
  have hn' : (0 : ℤ) < n := by omega
  have hx1 : 0 < x := by nlinarith
  have hx2 : x < 0 := by nlinarith
  omega

private lemma isLoop_L : IsLoop L := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨x, a⟩
    simp [mul_def, one_def, twist_zero_left]
  · intro ⟨x, a⟩
    simp [mul_def, one_def, twist_zero_right]
  · intro ⟨x, a⟩ ⟨z, c⟩
    refine ⟨(z - x, xor (xor a c) (twist x (z - x))), ?_, ?_⟩
    · simp only [mul_def, Prod.mk.injEq]
      refine ⟨by omega, ?_⟩
      cases a <;> cases c <;> cases twist x (z - x) <;> rfl
    · intro ⟨y, b⟩ hy
      simp only [mul_def, Prod.mk.injEq] at hy
      rcases hy with ⟨hy1, hy2⟩
      have hyeq : y = z - x := by omega
      subst hyeq
      ext
      · rfl
      · revert hy2
        cases a <;> cases b <;> cases c <;> cases twist x (z - x) <;> simp
  · intro ⟨x, a⟩ ⟨z, c⟩
    refine ⟨(z - x, xor (xor c a) (twist (z - x) x)), ?_, ?_⟩
    · simp only [mul_def, Prod.mk.injEq]
      refine ⟨by omega, ?_⟩
      cases a <;> cases c <;> cases twist (z - x) x <;> rfl
    · intro ⟨y, b⟩ hy
      simp only [mul_def, Prod.mk.injEq] at hy
      rcases hy with ⟨hy1, hy2⟩
      have hyeq : y = z - x := by omega
      subst hyeq
      ext
      · rfl
      · revert hy2
        cases a <;> cases b <;> cases c <;> cases twist (z - x) x <;> simp

private lemma hasTwoSidedInverses_L : HasTwoSidedInverses L := by
  intro ⟨x, a⟩
  refine ⟨(-x, a), ?_, ?_⟩
  · simp only [mul_def, one_def, Prod.mk.injEq, twist_neg_self, twist_self_neg]
    refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
    · cases a <;> rfl
    · cases a <;> rfl
  · intro ⟨y, b⟩ ⟨h1, _⟩
    simp only [mul_def, one_def, Prod.mk.injEq] at h1
    rcases h1 with ⟨hy1, hy2⟩
    have hyeq : y = -x := by omega
    subst hyeq
    rw [twist_neg_self] at hy2
    ext
    · rfl
    · revert hy2
      cases a <;> cases b <;> simp

private lemma magmaPowAssoc_L : MagmaPowAssoc L := by
  intro ⟨x, a⟩
  refine ⟨fun n => ((n : ℤ) * x, if n % 2 = 1 then a else false), ?_, ?_⟩
  · simp
  · intro m n hm hn
    simp only [mul_def, Prod.mk.injEq, twist_same_sign x m n hm hn]
    refine ⟨by push_cast; ring, ?_⟩
    have hmod : (m + n) % 2 = (m % 2 + n % 2) % 2 := Nat.add_mod m n 2
    have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
    have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hm2 with hmv | hmv <;> rcases hn2 with hnv | hnv <;>
      cases a <;> simp [hmod, hmv, hnv]

private lemma not_loopPowAssoc_L : ¬ LoopPowAssoc L := by
  intro hlp
  rcases hlp ((1 : ℤ), false) with ⟨p, hp1, hmul⟩
  have hp0 : p 0 = ((0 : ℤ), false) := by
    have h := hmul 1 0
    simp only [add_zero, hp1] at h
    have hu := isLoop_L.2.2.1 ((1 : ℤ), false) ((1 : ℤ), false)
    have h1 : (((1 : ℤ), false) : L) * ((0 : ℤ), false) = ((1 : ℤ), false) :=
      isLoop_L.2.1 ((1 : ℤ), false)
    exact hu.unique h h1
  have hp2 : p 2 = ((2 : ℤ), false) := by
    have h := hmul 1 1
    norm_num at h
    rw [hp1] at h
    rw [← h]
    decide
  have hpm1 : p (-1) = ((-1 : ℤ), false) := by
    have h := hmul 1 (-1)
    norm_num at h
    rw [hp1, hp0] at h
    have hinv : (((1 : ℤ), false) : L) * ((-1 : ℤ), false) = ((0 : ℤ), false) := by decide
    exact (isLoop_L.2.2.1 ((1 : ℤ), false) ((0 : ℤ), false)).unique h hinv
  have hbad := hmul 2 (-1)
  norm_num at hbad
  rw [hp2, hpm1, hp1] at hbad
  have hcalc : (((2 : ℤ), false) : L) * ((-1 : ℤ), false) = ((1 : ℤ), true) := by decide
  rw [hcalc] at hbad
  exact absurd (congrArg Prod.snd hbad) (by decide)

end Mo477118Counterexample

theorem OMA.solution : type_of% @OMA.S_mo_477118.main := by
  intro hall
  exact Mo477118Counterexample.not_loopPowAssoc_L
    (hall Mo477118Counterexample.L
      Mo477118Counterexample.isLoop_L
      Mo477118Counterexample.hasTwoSidedInverses_L
      Mo477118Counterexample.magmaPowAssoc_L)
