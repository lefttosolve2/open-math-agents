import OMAStatements.S_mo_221176
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_221176

section Words
variable (i : ℕ)

theorem sig_nil : sig i [] = (0, 0) := rfl

theorem sig_cons_i (xs : List ℕ) : sig i (i :: xs) = ((sig i xs).1 + 1, (sig i xs).2) := by
  simp [sig]

theorem sig_cons_s (xs : List ℕ) : sig i ((i + 1) :: xs) =
    ((sig i xs).1 - 1, if (sig i xs).1 = 0 then (sig i xs).2 + 1 else (sig i xs).2) := by
  simp [sig]

theorem sig_cons_o {x : ℕ} (h1 : x ≠ i) (h2 : x ≠ i + 1) (xs : List ℕ) :
    sig i (x :: xs) = sig i xs := by
  simp [sig, h1, h2]

theorem e_cons_s (xs : List ℕ) : crystalE i ((i + 1) :: xs) =
    if (sig i xs).1 = 0 then some (i :: xs) else (crystalE i xs).map ((i + 1) :: ·) := by
  simp [crystalE]

theorem e_cons_o {x : ℕ} (h : x ≠ i + 1) (xs : List ℕ) :
    crystalE i (x :: xs) = (crystalE i xs).map (x :: ·) := by
  simp [crystalE, h]

def opn (o x : ℕ) : ℕ :=
  if x == i + 1 then o + 1 else if x == i && o > 0 then o - 1 else o

theorem opn_i (o : ℕ) : opn i o i = o - 1 := by
  unfold opn; split_ifs <;> simp_all <;> omega

theorem opn_s (o : ℕ) : opn i o (i + 1) = o + 1 := by
  simp [opn]

theorem opn_o {x : ℕ} (h1 : x ≠ i) (h2 : x ≠ i + 1) (o : ℕ) : opn i o x = o := by
  simp [opn, h1, h2]

theorem faux_cons_some {o x : ℕ} {xs ys : List ℕ} (h : crystalFAux i (opn i o x) xs = some ys) :
    crystalFAux i o (x :: xs) = some (x :: ys) := by
  unfold opn at h
  simp only [crystalFAux, h]

theorem faux_cons_none {o x : ℕ} {xs : List ℕ} (h : crystalFAux i (opn i o x) xs = none) :
    crystalFAux i o (x :: xs) = if x = i ∧ o = 0 then some ((i + 1) :: xs) else none := by
  unfold opn at h
  simp only [crystalFAux, h]
  by_cases h1 : x = i <;> by_cases h2 : o = 0 <;> simp [h1, h2]

theorem faux_none (w : List ℕ) : ∀ o, crystalFAux i o w = none ↔ (sig i w).1 ≤ o := by
  induction w with
  | nil => intro o; simp [crystalFAux, sig]
  | cons x xs ih =>
    intro o
    rcases Option.eq_none_or_eq_some (crystalFAux i (opn i o x) xs) with h | ⟨ys, h⟩
    · rw [faux_cons_none i h]
      have h' := (ih _).1 h
      by_cases hx : x = i
      · subst hx
        rw [opn_i] at h'
        rw [sig_cons_i]
        by_cases ho : o = 0 <;> simp [ho] <;> omega
      · by_cases hx2 : x = i + 1
        · subst hx2; rw [opn_s] at h'; rw [sig_cons_s]; simp [hx]; omega
        · rw [opn_o i hx hx2] at h'; rw [sig_cons_o i hx hx2]; simp [hx, h']
    · rw [faux_cons_some i h]
      have h' : ¬ (sig i xs).1 ≤ opn i o x := by rw [← ih]; simp [h]
      simp only [reduceCtorEq, false_iff]
      by_cases hx : x = i
      · subst hx; rw [opn_i] at h'; rw [sig_cons_i]; simp; omega
      · by_cases hx2 : x = i + 1
        · subst hx2; rw [opn_s] at h'; rw [sig_cons_s]; simp; omega
        · rw [opn_o i hx hx2] at h'; rw [sig_cons_o i hx hx2]; exact h'

theorem e_none (w : List ℕ) : crystalE i w = none ↔ (sig i w).2 = 0 := by
  induction w with
  | nil => simp [crystalE, sig]
  | cons x xs ih =>
    by_cases hx2 : x = i + 1
    · subst hx2
      rw [e_cons_s, sig_cons_s]
      by_cases h0 : (sig i xs).1 = 0
      · simp [h0]
      · simp [h0, ih]
    · rw [e_cons_o i hx2]
      by_cases hx : x = i
      · subst hx; rw [sig_cons_i]; simp [ih]
      · rw [sig_cons_o i hx hx2]; simp [ih]

theorem e_spec (w : List ℕ) : ∀ w', crystalE i w = some w' →
    (sig i w').1 = (sig i w).1 + 1 ∧ (sig i w').2 + 1 = (sig i w).2 ∧
    ∀ o ≤ (sig i w).1, crystalFAux i o w' = some w := by
  induction w with
  | nil => intro w' h; simp [crystalE] at h
  | cons x xs ih =>
    intro w' h
    by_cases hx2 : x = i + 1
    · subst hx2
      rw [e_cons_s] at h
      by_cases h0 : (sig i xs).1 = 0
      · rw [if_pos h0] at h
        cases h
        rw [sig_cons_s, sig_cons_i]
        simp only [h0, if_true]
        refine ⟨by simp, by simp, fun o ho => ?_⟩
        have ho0 : o = 0 := by omega
        subst ho0
        have hn : crystalFAux i (opn i 0 i) xs = none := by
          rw [faux_none, opn_i]; omega
        rw [faux_cons_none i hn]; simp
      · rw [if_neg h0] at h
        obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨a1, a2, a3⟩ := ih ys hys
        rw [sig_cons_s, sig_cons_s, a1]
        simp only [h0, if_false, Nat.add_one_ne_zero]
        refine ⟨by omega, a2, fun o ho => ?_⟩
        apply faux_cons_some
        rw [opn_s]; apply a3; omega
    · rw [e_cons_o i hx2] at h
      obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨a1, a2, a3⟩ := ih ys hys
      by_cases hx : x = i
      · subst hx
        rw [sig_cons_i, sig_cons_i, a1]
        refine ⟨rfl, a2, fun o ho => ?_⟩
        apply faux_cons_some
        rw [opn_i]; apply a3; omega
      · rw [sig_cons_o i hx hx2, sig_cons_o i hx hx2]
        refine ⟨a1, a2, fun o ho => ?_⟩
        apply faux_cons_some
        rw [opn_o i hx hx2]; exact a3 o ho

theorem faux_spec (w : List ℕ) : ∀ o w', crystalFAux i o w = some w' →
    (sig i w').1 + 1 = (sig i w).1 ∧ (sig i w').2 = (sig i w).2 + 1 ∧
    crystalE i w' = some w := by
  induction w with
  | nil => intro o w' h; simp [crystalFAux] at h
  | cons x xs ih =>
    intro o w' h
    rcases Option.eq_none_or_eq_some (crystalFAux i (opn i o x) xs) with hr | ⟨ys, hr⟩
    · rw [faux_cons_none i hr] at h
      by_cases hc : x = i ∧ o = 0
      · rw [if_pos hc] at h
        cases h
        obtain ⟨rfl, rfl⟩ := hc
        have h0 := (faux_none _ xs _).1 hr
        rw [opn_i] at h0
        have h0' : (sig x xs).1 = 0 := by omega
        rw [sig_cons_s, sig_cons_i, e_cons_s]
        simp [h0']
      · rw [if_neg hc] at h; cases h
    · rw [faux_cons_some i hr] at h
      cases h
      obtain ⟨a1, a2, a3⟩ := ih _ ys hr
      have hgt : ¬ (sig i xs).1 ≤ opn i o x := by rw [← faux_none]; simp [hr]
      by_cases hx : x = i
      · subst hx
        rw [sig_cons_i, sig_cons_i, e_cons_o x (by omega), a3]
        exact ⟨by omega, a2, rfl⟩
      · by_cases hx2 : x = i + 1
        · subst hx2
          rw [opn_s] at hgt
          rw [sig_cons_s, sig_cons_s, e_cons_s, a3]
          have hne : (sig i ys).1 ≠ 0 := by omega
          have hne' : (sig i xs).1 ≠ 0 := by omega
          simp only [hne, hne', if_false, Option.map_some]
          refine ⟨by omega, a2, by simp⟩
        · rw [sig_cons_o i hx hx2, sig_cons_o i hx hx2, e_cons_o i hx2, a3]
          exact ⟨a1, a2, rfl⟩

end Words

section Words2
variable (i : ℕ)

theorem e_pos (w : List ℕ) : ∀ w', crystalE i w = some w' →
    ∃ p, w[p]? = some (i + 1) ∧ w' = w.set p i := by
  induction w with
  | nil => intro w' h; simp [crystalE] at h
  | cons x xs ih =>
    intro w' h
    have hrec : ∀ ys, crystalE i xs = some ys → w' = x :: ys →
        ∃ p, (x :: xs)[p]? = some (i + 1) ∧ w' = (x :: xs).set p i := by
      intro ys hys hw
      obtain ⟨p, hp, rfl⟩ := ih ys hys
      exact ⟨p + 1, by simpa using hp, by rw [hw]; simp⟩
    by_cases hx2 : x = i + 1
    · subst hx2
      rw [e_cons_s] at h
      by_cases h0 : (sig i xs).1 = 0
      · rw [if_pos h0] at h; cases h
        exact ⟨0, by simp, by simp⟩
      · rw [if_neg h0] at h
        obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.1 h
        exact hrec ys hys rfl
    · rw [e_cons_o i hx2] at h
      obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.1 h
      exact hrec ys hys rfl

theorem faux_pos (w : List ℕ) : ∀ o w', crystalFAux i o w = some w' →
    ∃ p, w[p]? = some i ∧ w' = w.set p (i + 1) := by
  induction w with
  | nil => intro o w' h; simp [crystalFAux] at h
  | cons x xs ih =>
    intro o w' h
    rcases Option.eq_none_or_eq_some (crystalFAux i (opn i o x) xs) with hr | ⟨ys, hr⟩
    · rw [faux_cons_none i hr] at h
      by_cases hc : x = i ∧ o = 0
      · rw [if_pos hc] at h
        cases h
        exact ⟨0, by simp [hc.1], by simp⟩
      · rw [if_neg hc] at h; cases h
    · rw [faux_cons_some i hr] at h
      cases h
      obtain ⟨p, hp, rfl⟩ := ih _ ys hr
      exact ⟨p + 1, by simpa using hp, by simp⟩

theorem sig_set (w : List ℕ) : ∀ (p c x : ℕ), w[p]? = some x → x ≠ i → x ≠ i + 1 →
    c ≠ i → c ≠ i + 1 → sig i (w.set p c) = sig i w := by
  induction w with
  | nil => intro p c x h; simp at h
  | cons y ys ih =>
    intro p c x h hx1 hx2 hc1 hc2
    cases p with
    | zero =>
      simp at h; subst h
      simp only [List.set_cons_zero]
      rw [sig_cons_o i hc1 hc2, sig_cons_o i hx1 hx2]
    | succ p =>
      simp at h
      simp only [List.set_cons_succ]
      have := ih p c x h hx1 hx2 hc1 hc2
      by_cases hy : y = i
      · subst hy; rw [sig_cons_i, sig_cons_i, this]
      · by_cases hy2 : y = i + 1
        · subst hy2; rw [sig_cons_s, sig_cons_s, this]
        · rw [sig_cons_o i hy hy2, sig_cons_o i hy hy2, this]

theorem e_set (w : List ℕ) : ∀ (p c x : ℕ), w[p]? = some x → x ≠ i → x ≠ i + 1 →
    c ≠ i → c ≠ i + 1 → crystalE i (w.set p c) = (crystalE i w).map (·.set p c) := by
  induction w with
  | nil => intro p c x h; simp at h
  | cons y ys ih =>
    intro p c x h hx1 hx2 hc1 hc2
    cases p with
    | zero =>
      simp at h; subst h
      simp only [List.set_cons_zero]
      rw [e_cons_o i hc2, e_cons_o i hx2, Option.map_map]
      rfl
    | succ p =>
      simp at h
      simp only [List.set_cons_succ]
      have := ih p c x h hx1 hx2 hc1 hc2
      by_cases hy2 : y = i + 1
      · subst hy2
        rw [e_cons_s, e_cons_s, sig_set i ys p c x h hx1 hx2 hc1 hc2]
        by_cases h0 : (sig i ys).1 = 0
        · simp only [h0, if_true, Option.map_some, List.set_cons_succ]
        · simp only [h0, if_false, this, Option.map_map]
          rfl
      · rw [e_cons_o i hy2, e_cons_o i hy2, this, Option.map_map, Option.map_map]
        rfl

theorem faux_set (w : List ℕ) : ∀ (o p c x : ℕ), w[p]? = some x → x ≠ i → x ≠ i + 1 →
    c ≠ i → c ≠ i + 1 →
    crystalFAux i o (w.set p c) = (crystalFAux i o w).map (·.set p c) := by
  induction w with
  | nil => intro o p c x h; simp at h
  | cons y ys ih =>
    intro o p c x h hx1 hx2 hc1 hc2
    cases p with
    | zero =>
      simp at h; subst h
      simp only [List.set_cons_zero]
      rcases Option.eq_none_or_eq_some (crystalFAux i (opn i o y) ys) with hr | ⟨zs, hr⟩
      · have hr' : crystalFAux i (opn i o c) ys = none := by rw [opn_o i hc1 hc2]; rwa [opn_o i hx1 hx2] at hr
        rw [faux_cons_none i hr, faux_cons_none i hr']
        simp [hx1, hc1]
      · have hr' : crystalFAux i (opn i o c) ys = some zs := by
          rw [opn_o i hc1 hc2]; rwa [opn_o i hx1 hx2] at hr
        rw [faux_cons_some i hr, faux_cons_some i hr']
        simp
    | succ p =>
      simp at h
      simp only [List.set_cons_succ]
      have := ih (opn i o y) p c x h hx1 hx2 hc1 hc2
      rcases Option.eq_none_or_eq_some (crystalFAux i (opn i o y) ys) with hr | ⟨zs, hr⟩
      · have hr' : crystalFAux i (opn i o y) (ys.set p c) = none := by rw [this, hr]; rfl
        rw [faux_cons_none i hr, faux_cons_none i hr']
        by_cases hc : y = i ∧ o = 0 <;> simp [hc]
      · have hr' : crystalFAux i (opn i o y) (ys.set p c) = some (zs.set p c) := by
          rw [this, hr]; rfl
        rw [faux_cons_some i hr, faux_cons_some i hr']
        simp

/-- One application of `op`, keeping the word on failure. -/
def stepOf (op : List ℕ → Option (List ℕ)) (v : List ℕ) : List ℕ := (op v).getD v

theorem iterOpt_eq (op : List ℕ → Option (List ℕ)) (n : ℕ) :
    ∀ w, iterOpt op n w = (stepOf op)^[n] w := by
  induction n with
  | zero => intro w; rfl
  | succ n ih =>
    intro w
    rw [Function.iterate_succ_apply]
    rcases Option.eq_none_or_eq_some (op w) with h | ⟨w', h⟩
    · have hs : stepOf op w = w := by simp [stepOf, h]
      rw [hs, Function.iterate_fixed hs]
      simp [iterOpt, h]
    · have hs : stepOf op w = w' := by simp [stepOf, h]
      rw [hs, ← ih]
      simp [iterOpt, h]

end Words2

section Words3
variable (i : ℕ)

theorem stepE_spec (w : List ℕ) (h : 1 ≤ (sig i w).2) :
    sig i (stepOf (crystalE i) w) = ((sig i w).1 + 1, (sig i w).2 - 1) ∧
    stepOf (crystalF i) (stepOf (crystalE i) w) = w := by
  obtain ⟨w', hw⟩ : ∃ w', crystalE i w = some w' := by
    rcases Option.eq_none_or_eq_some (crystalE i w) with h0 | h0
    · rw [e_none] at h0; omega
    · exact h0
  obtain ⟨a1, a2, a3⟩ := e_spec i w w' hw
  have hs : stepOf (crystalE i) w = w' := by simp [stepOf, hw]
  rw [hs]
  refine ⟨Prod.ext (by simp [a1]) (by simp; omega), ?_⟩
  have : crystalF i w' = some w := a3 0 (Nat.zero_le _)
  simp [stepOf, this]

theorem stepF_spec (w : List ℕ) (h : 1 ≤ (sig i w).1) :
    sig i (stepOf (crystalF i) w) = ((sig i w).1 - 1, (sig i w).2 + 1) ∧
    stepOf (crystalE i) (stepOf (crystalF i) w) = w := by
  obtain ⟨w', hw⟩ : ∃ w', crystalF i w = some w' := by
    rcases Option.eq_none_or_eq_some (crystalF i w) with h0 | h0
    · unfold crystalF at h0; rw [faux_none] at h0; omega
    · exact h0
  obtain ⟨a1, a2, a3⟩ := faux_spec i w 0 w' hw
  have hs : stepOf (crystalF i) w = w' := by simp [stepOf, hw]
  rw [hs]
  refine ⟨Prod.ext (by simp; omega) (by simp [a2]), ?_⟩
  simp [stepOf, a3]

theorem iterE_spec (n : ℕ) : ∀ w, n ≤ (sig i w).2 →
    sig i ((stepOf (crystalE i))^[n] w) = ((sig i w).1 + n, (sig i w).2 - n) ∧
    (stepOf (crystalF i))^[n] ((stepOf (crystalE i))^[n] w) = w := by
  induction n with
  | zero => intro w _; simp
  | succ n ih =>
    intro w hn
    obtain ⟨s1, s2⟩ := stepE_spec i w (by omega)
    obtain ⟨t1, t2⟩ := ih (stepOf (crystalE i) w) (by rw [s1]; simp; omega)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', t2, s2, t1, s1]
    refine ⟨Prod.ext (by simp; omega) (by simp; omega), rfl⟩

theorem iterF_spec (n : ℕ) : ∀ w, n ≤ (sig i w).1 →
    sig i ((stepOf (crystalF i))^[n] w) = ((sig i w).1 - n, (sig i w).2 + n) ∧
    (stepOf (crystalE i))^[n] ((stepOf (crystalF i))^[n] w) = w := by
  induction n with
  | zero => intro w _; simp
  | succ n ih =>
    intro w hn
    obtain ⟨s1, s2⟩ := stepF_spec i w (by omega)
    obtain ⟨t1, t2⟩ := ih (stepOf (crystalF i) w) (by rw [s1]; simp; omega)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', t2, s2, t1, s1]
    refine ⟨Prod.ext (by simp; omega) (by simp; omega), rfl⟩

/-- The reflection as a function of a precomputed signature. -/
def reflG (s : ℕ × ℕ) : List ℕ → List ℕ :=
  if s.1 ≤ s.2 then (stepOf (crystalE i))^[s.2 - s.1] else (stepOf (crystalF i))^[s.1 - s.2]

theorem reflect_G (w : List ℕ) : reflectWord i w = reflG i (sig i w) w := by
  unfold reflectWord reflG
  simp only [iterOpt_eq]
  split_ifs <;> rfl

theorem reflect_sig (w : List ℕ) : sig i (reflectWord i w) = ((sig i w).2, (sig i w).1) := by
  rw [reflect_G]
  unfold reflG
  split_ifs with h
  · rw [(iterE_spec i _ w (by omega)).1]; ext <;> simp <;> omega
  · rw [(iterF_spec i _ w (by omega)).1]; ext <;> simp <;> omega

theorem reflect_invol (w : List ℕ) : reflectWord i (reflectWord i w) = w := by
  rw [reflect_G i (reflectWord i w), reflect_sig]
  rw [reflect_G i w]
  unfold reflG
  simp only
  by_cases h : (sig i w).1 ≤ (sig i w).2
  · rw [if_pos h]
    by_cases h' : (sig i w).2 ≤ (sig i w).1
    · have : (sig i w).2 - (sig i w).1 = 0 := by omega
      have h2 : (sig i w).1 - (sig i w).2 = 0 := by omega
      rw [if_pos h', this, h2]; simp
    · rw [if_neg h']
      exact (iterE_spec i _ w (by omega)).2
  · rw [if_neg h, if_pos (by omega)]
    exact (iterF_spec i _ w (by omega)).2

end Words3

section Words4
variable (i : ℕ)

theorem cl_cons (k y : ℕ) (ys : List ℕ) :
    countLetter k (y :: ys) = (if y = k then 1 else 0) + countLetter k ys := by
  simp [countLetter]

theorem count_set (k : ℕ) (w : List ℕ) : ∀ p c x, w[p]? = some x →
    countLetter k (w.set p c) + (if k = x then 1 else 0) =
      countLetter k w + (if k = c then 1 else 0) := by
  induction w with
  | nil => intro p c x h; simp at h
  | cons y ys ih =>
    intro p c x h
    cases p with
    | zero =>
      simp at h; subst h
      simp only [List.set_cons_zero, cl_cons]
      split_ifs <;> omega
    | succ p =>
      simp at h
      simp only [List.set_cons_succ, cl_cons]
      have := ih p c x h
      omega

theorem count_sig (w : List ℕ) :
    countLetter i w + (sig i w).2 = countLetter (i + 1) w + (sig i w).1 := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = i
    · subst hx; rw [sig_cons_i, cl_cons, cl_cons]; simp; omega
    · by_cases hx2 : x = i + 1
      · subst hx2; rw [sig_cons_s, cl_cons, cl_cons]
        by_cases h0 : (sig i xs).1 = 0 <;> simp [h0] <;> omega
      · rw [sig_cons_o i hx hx2, cl_cons, cl_cons]
        simp [hx, hx2]; omega

theorem count_stepE (k : ℕ) (w : List ℕ) :
    countLetter k (stepOf (crystalE i) w) + (if k = i + 1 then 1 else 0) * (if 1 ≤ (sig i w).2 then 1 else 0) =
      countLetter k w + (if k = i then 1 else 0) * (if 1 ≤ (sig i w).2 then 1 else 0) := by
  rcases Option.eq_none_or_eq_some (crystalE i w) with h | ⟨w', h⟩
  · have h0 := (e_none i w).1 h
    simp [stepOf, h, h0]
  · have h0 : 1 ≤ (sig i w).2 := by
      by_contra hc; have := (e_none i w).2 (by omega); rw [this] at h; cases h
    obtain ⟨p, hp, rfl⟩ := e_pos i w _ h
    simp only [stepOf, h, Option.getD_some, if_pos h0, mul_one]
    exact count_set k w p i (i + 1) hp

theorem count_stepF (k : ℕ) (w : List ℕ) :
    countLetter k (stepOf (crystalF i) w) + (if k = i then 1 else 0) * (if 1 ≤ (sig i w).1 then 1 else 0) =
      countLetter k w + (if k = i + 1 then 1 else 0) * (if 1 ≤ (sig i w).1 then 1 else 0) := by
  rcases Option.eq_none_or_eq_some (crystalF i w) with h | ⟨w', h⟩
  · have h0 := (faux_none i w 0).1 h
    have : ¬ 1 ≤ (sig i w).1 := by omega
    simp [stepOf, h, this]
  · have h0 : 1 ≤ (sig i w).1 := by
      by_contra hc; have := (faux_none i w 0).2 (by omega); unfold crystalF at h; rw [this] at h; cases h
    obtain ⟨p, hp, rfl⟩ := faux_pos i w 0 _ h
    simp only [stepOf, h, Option.getD_some, if_pos h0, mul_one]
    exact count_set k w p (i + 1) i hp

theorem count_iterE (k n : ℕ) : ∀ w, n ≤ (sig i w).2 →
    countLetter k ((stepOf (crystalE i))^[n] w) + n * (if k = i + 1 then 1 else 0) =
      countLetter k w + n * (if k = i then 1 else 0) := by
  induction n with
  | zero => intro w _; simp
  | succ n ih =>
    intro w hn
    have s1 := (stepE_spec i w (by omega)).1
    have h1 := ih (stepOf (crystalE i) w) (by rw [s1]; simp; omega)
    have h2 := count_stepE i k w
    rw [if_pos (by omega : 1 ≤ (sig i w).2)] at h2
    rw [Function.iterate_succ_apply]
    simp only [mul_one] at h2
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

theorem count_iterF (k n : ℕ) : ∀ w, n ≤ (sig i w).1 →
    countLetter k ((stepOf (crystalF i))^[n] w) + n * (if k = i then 1 else 0) =
      countLetter k w + n * (if k = i + 1 then 1 else 0) := by
  induction n with
  | zero => intro w _; simp
  | succ n ih =>
    intro w hn
    have s1 := (stepF_spec i w (by omega)).1
    have h1 := ih (stepOf (crystalF i) w) (by rw [s1]; simp; omega)
    have h2 := count_stepF i k w
    rw [if_pos (by omega : 1 ≤ (sig i w).1)] at h2
    rw [Function.iterate_succ_apply]
    simp only [mul_one] at h2
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

theorem count_reflect (k : ℕ) (w : List ℕ) :
    countLetter k (reflectWord i w) = countLetter (swapAdj i k) w := by
  have hs := count_sig i w
  rw [reflect_G]
  unfold reflG
  by_cases hk : k = i
  · subst hk
    have hsw : swapAdj k k = k + 1 := by simp [swapAdj]
    rw [hsw]
    split_ifs with h
    · have := count_iterE k k ((sig k w).2 - (sig k w).1) w (by omega)
      simp at this; omega
    · have := count_iterF k k ((sig k w).1 - (sig k w).2) w (by omega)
      simp at this; omega
  · by_cases hk2 : k = i + 1
    · subst hk2
      have hsw : swapAdj i (i + 1) = i := by simp [swapAdj]
      rw [hsw]
      split_ifs with h
      · have := count_iterE i (i + 1) ((sig i w).2 - (sig i w).1) w (by omega)
        simp at this; omega
      · have := count_iterF i (i + 1) ((sig i w).1 - (sig i w).2) w (by omega)
        simp at this; omega
    · have hsw : swapAdj i k = k := by simp [swapAdj, hk, hk2]
      rw [hsw]
      split_ifs with h
      · have := count_iterE i k ((sig i w).2 - (sig i w).1) w (by omega)
        simp [hk, hk2] at this; omega
      · have := count_iterF i k ((sig i w).1 - (sig i w).2) w (by omega)
        simp [hk, hk2] at this; omega

end Words4

section Commute

/-- `A` changes exactly one letter, inside the letter class `I`, and commutes with edits outside `I`. -/
def IsOpOf (I : ℕ → Prop) (A : List ℕ → Option (List ℕ)) : Prop :=
  (∀ w w', A w = some w' → ∃ p c x, w[p]? = some x ∧ I x ∧ I c ∧ w' = w.set p c) ∧
  (∀ w p c x, w[p]? = some x → ¬ I x → ¬ I c → A (w.set p c) = (A w).map (·.set p c))

theorem opE (i : ℕ) : IsOpOf (fun x => x = i ∨ x = i + 1) (crystalE i) := by
  refine ⟨fun w w' h => ?_, fun w p c x h hx hc => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := e_pos i w w' h
    exact ⟨p, i, i + 1, hp, Or.inr rfl, Or.inl rfl, rfl⟩
  · push Not at hx hc
    exact e_set i w p c x h hx.1 hx.2 hc.1 hc.2

theorem opF (i : ℕ) : IsOpOf (fun x => x = i ∨ x = i + 1) (crystalF i) := by
  refine ⟨fun w w' h => ?_, fun w p c x h hx hc => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := faux_pos i w 0 w' h
    exact ⟨p, i + 1, i, hp, Or.inl rfl, Or.inr rfl, rfl⟩
  · push Not at hx hc
    exact faux_set i w 0 p c x h hx.1 hx.2 hc.1 hc.2

theorem step_comm {I J : ℕ → Prop} {A B : List ℕ → Option (List ℕ)}
    (hA : IsOpOf I A) (hB : IsOpOf J B) (hIJ : ∀ x, I x → ¬ J x) :
    Function.Commute (stepOf A) (stepOf B) := by
  intro w
  rcases Option.eq_none_or_eq_some (A w) with ha | ⟨wa, ha⟩ <;>
    rcases Option.eq_none_or_eq_some (B w) with hb | ⟨wb, hb⟩
  · simp [stepOf, ha, hb]
  · obtain ⟨p, c, x, hp, hx, hc, rfl⟩ := hB.1 w wb hb
    have := hA.2 w p c x hp (fun h => hIJ x h hx) (fun h => hIJ c h hc)
    simp [stepOf, ha, hb, this]
  · obtain ⟨p, c, x, hp, hx, hc, rfl⟩ := hA.1 w wa ha
    have := hB.2 w p c x hp (hIJ x hx) (hIJ c hc)
    simp [stepOf, ha, hb, this]
  · obtain ⟨p, c, x, hp, hx, hc, rfl⟩ := hB.1 w wb hb
    obtain ⟨r, d, y, hr, hy, hd, e⟩ := hA.1 w wa ha
    have h1 := hA.2 w p c x hp (fun h => hIJ x h hx) (fun h => hIJ c h hc)
    have h2 := hB.2 w r d y hr (hIJ y hy) (hIJ d hd)
    have hpr : r ≠ p := by
      rintro rfl; rw [hp] at hr; cases hr; exact hIJ x hy hx
    simp only [stepOf, ha, hb, h1, h2, Option.map_some, Option.getD_some, e]
    exact List.set_comm _ _ hpr

theorem sig_step_other {i j : ℕ} {A : List ℕ → Option (List ℕ)}
    (hA : IsOpOf (fun x => x = i ∨ x = i + 1) A)
    (hd : ∀ x, (x = i ∨ x = i + 1) → x ≠ j ∧ x ≠ j + 1) (w : List ℕ) :
    sig j (stepOf A w) = sig j w := by
  rcases Option.eq_none_or_eq_some (A w) with ha | ⟨wa, ha⟩
  · simp [stepOf, ha]
  · obtain ⟨p, c, x, hp, hx, hc, rfl⟩ := hA.1 w wa ha
    simp only [stepOf, ha, Option.getD_some]
    exact sig_set j w p c x hp (hd x hx).1 (hd x hx).2 (hd c hc).1 (hd c hc).2

theorem sig_iter_other {i j : ℕ} {A : List ℕ → Option (List ℕ)}
    (hA : IsOpOf (fun x => x = i ∨ x = i + 1) A)
    (hd : ∀ x, (x = i ∨ x = i + 1) → x ≠ j ∧ x ≠ j + 1) (n : ℕ) :
    ∀ w, sig j ((stepOf A)^[n] w) = sig j w := by
  induction n with
  | zero => intro w; rfl
  | succ n ih =>
    intro w
    rw [Function.iterate_succ_apply, ih, sig_step_other hA hd]

theorem sig_reflect_other {i j : ℕ} (hd : ∀ x, (x = i ∨ x = i + 1) → x ≠ j ∧ x ≠ j + 1)
    (w : List ℕ) : sig j (reflectWord i w) = sig j w := by
  rw [reflect_G]
  unfold reflG
  split_ifs
  · exact sig_iter_other (opE i) hd _ w
  · exact sig_iter_other (opF i) hd _ w

theorem reflG_comm {i j : ℕ} (hd : ∀ x, (x = i ∨ x = i + 1) → ¬ (x = j ∨ x = j + 1))
    (s t : ℕ × ℕ) : Function.Commute (reflG i s) (reflG j t) := by
  unfold reflG
  split_ifs
  · exact (step_comm (opE i) (opE j) hd).iterate_iterate _ _
  · exact (step_comm (opE i) (opF j) hd).iterate_iterate _ _
  · exact (step_comm (opF i) (opE j) hd).iterate_iterate _ _
  · exact (step_comm (opF i) (opF j) hd).iterate_iterate _ _

theorem reflect_comm {i j : ℕ} (hij : i + 1 < j) (w : List ℕ) :
    reflectWord i (reflectWord j w) = reflectWord j (reflectWord i w) := by
  have d1 : ∀ x, (x = i ∨ x = i + 1) → x ≠ j ∧ x ≠ j + 1 := by omega
  have d2 : ∀ x, (x = j ∨ x = j + 1) → x ≠ i ∧ x ≠ i + 1 := by omega
  have d3 : ∀ x, (x = i ∨ x = i + 1) → ¬ (x = j ∨ x = j + 1) := by omega
  rw [reflect_G i (reflectWord j w), sig_reflect_other d2, reflect_G j (reflectWord i w),
    sig_reflect_other d1, reflect_G i w, reflect_G j w]
  exact reflG_comm d3 _ _ w

theorem step_len {I : ℕ → Prop} {A : List ℕ → Option (List ℕ)} (hA : IsOpOf I A)
    (w : List ℕ) : (stepOf A w).length = w.length := by
  rcases Option.eq_none_or_eq_some (A w) with ha | ⟨wa, ha⟩
  · simp [stepOf, ha]
  · obtain ⟨p, c, x, -, -, -, rfl⟩ := hA.1 w wa ha
    simp [stepOf, ha]

theorem iter_len {I : ℕ → Prop} {A : List ℕ → Option (List ℕ)} (hA : IsOpOf I A) (n : ℕ) :
    ∀ w, ((stepOf A)^[n] w).length = w.length := by
  induction n with
  | zero => intro w; rfl
  | succ n ih => intro w; rw [Function.iterate_succ_apply, ih, step_len hA]

theorem reflect_len (i : ℕ) (w : List ℕ) : (reflectWord i w).length = w.length := by
  rw [reflect_G]
  unfold reflG
  split_ifs
  · exact iter_len (opE i) _ w
  · exact iter_len (opF i) _ w

end Commute

section Tableaux

theorem split_spec (sh : List ℕ) : ∀ v : List ℕ, v.length = sh.sum →
    (splitByShape sh v).map List.length = sh ∧ (splitByShape sh v).flatten = v := by
  induction sh with
  | nil => intro v h; simp at h; subst h; simp [splitByShape]
  | cons l sh ih =>
    intro v h
    simp only [List.sum_cons] at h
    obtain ⟨h1, h2⟩ := ih (v.drop l) (by simp; omega)
    simp only [splitByShape, List.map_cons, List.flatten_cons, h1, h2, List.take_append_drop]
    simp; omega

theorem split_flatten (L : List (List ℕ)) : splitByShape (L.map List.length) L.flatten = L := by
  induction L with
  | nil => rfl
  | cons l L ih => simp [splitByShape, ih]

/-- Reshape a tableau after transforming its reading word. -/
def phiT (f : List ℕ → List ℕ) (T : List (List ℕ)) : List (List ℕ) :=
  (splitByShape (shapeT T).reverse (f (readingWord T))).reverse

theorem reflectSSYT_eq (i : ℕ) (T : List (List ℕ)) : reflectSSYT i T = phiT (reflectWord i) T := rfl

theorem phi_comp (f g : List ℕ → List ℕ) (hf : ∀ v, (f v).length = v.length)
    (hg : ∀ v, (g v).length = v.length) (T : List (List ℕ)) :
    phiT f (phiT g T) = phiT (f ∘ g) T := by
  have hlen : (g (readingWord T)).length = ((shapeT T).reverse).sum := by
    rw [hg]; simp [readingWord, shapeT, List.length_flatten, List.map_reverse]
  obtain ⟨h1, h2⟩ := split_spec _ _ hlen
  have e1 : (shapeT (phiT g T)).reverse = (shapeT T).reverse := by
    unfold phiT shapeT
    rw [List.map_reverse, List.reverse_reverse]
    exact h1
  have e2 : readingWord (phiT g T) = g (readingWord T) := by
    simp only [phiT, readingWord, List.reverse_reverse]
    exact h2
  unfold phiT at e1 e2 ⊢
  rw [e1, e2]
  rfl

theorem phi_id (T : List (List ℕ)) : phiT id T = T := by
  unfold phiT
  have : (shapeT T).reverse = T.reverse.map List.length := by simp [shapeT, List.map_reverse]
  rw [this]
  simp only [id, readingWord]
  rw [split_flatten, List.reverse_reverse]

theorem reflectSSYT_invol (i : ℕ) (T : List (List ℕ)) :
    reflectSSYT i (reflectSSYT i T) = T := by
  rw [reflectSSYT_eq, reflectSSYT_eq, phi_comp _ _ (reflect_len i) (reflect_len i)]
  have : reflectWord i ∘ reflectWord i = id := funext (reflect_invol i)
  rw [this, phi_id]

theorem reflectSSYT_comm {j k : ℕ} (h : j + 1 < k) (T : List (List ℕ)) :
    reflectSSYT j (reflectSSYT k T) = reflectSSYT k (reflectSSYT j T) := by
  rw [reflectSSYT_eq, reflectSSYT_eq, reflectSSYT_eq, reflectSSYT_eq,
    phi_comp _ _ (reflect_len j) (reflect_len k), phi_comp _ _ (reflect_len k) (reflect_len j)]
  have : reflectWord j ∘ reflectWord k = reflectWord k ∘ reflectWord j :=
    funext (reflect_comm h)
  rw [this]

end Tableaux


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dec_bk : (let T0 : List (List Nat) := [[1, 2], [3]]
     isSSYT T0 = true ∧
     isSSYT (bkSSYT 1 T0) = true ∧ isSSYT (bkSSYT 2 T0) = true ∧
     bkSSYT 1 (bkSSYT 1 T0) = T0 ∧ bkSSYT 2 (bkSSYT 2 T0) = T0 ∧
     bkSSYT 1 (bkSSYT 2 (bkSSYT 1 T0)) ≠ bkSSYT 2 (bkSSYT 1 (bkSSYT 2 T0))) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dec_rsk : (let bw : List (Nat × Nat) := [(1, 2), (1, 3), (2, 1), (3, 2), (3, 3)]
     let pq := rskPair bw
     isSSYT pq.1 = true ∧ isSSYT pq.2 = true ∧ shapeT pq.1 = shapeT pq.2 ∧
     sRight 1 (sRight 2 (sRight 1 pq)) = sRight 2 (sRight 1 (sRight 2 pq)) ∧
     (sRight 1 (sRight 2 pq)).1 = pq.1) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dec_words (n : ℕ) (hn : n ≤ 5) : ∀ w ∈ words123 n,
      reflectWord 1 (reflectWord 2 (reflectWord 1 w)) =
        reflectWord 2 (reflectWord 1 (reflectWord 2 w)) := by
  interval_cases n <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dec_ssyt : ∀ T ∈ allSmallSSYTs123,
      isSSYT (reflectSSYT 1 T) = true ∧
      isSSYT (reflectSSYT 2 T) = true ∧
      shapeT (reflectSSYT 1 T) = shapeT T ∧
      shapeT (reflectSSYT 2 T) = shapeT T ∧
      reflectSSYT 1 (reflectSSYT 2 (reflectSSYT 1 T)) =
        reflectSSYT 2 (reflectSSYT 1 (reflectSSYT 2 T)) := by
  decide

end OMA.S_mo_221176

theorem OMA.solution : type_of% @OMA.S_mo_221176.main := by
  refine ⟨fun i w w' h => ?_, fun i w w' h => ?_, fun i w => OMA.S_mo_221176.reflect_invol i w,
    fun i j w h => OMA.S_mo_221176.reflect_comm h w,
    fun i k w => OMA.S_mo_221176.count_reflect i k w, OMA.S_mo_221176.dec_words,
    OMA.S_mo_221176.dec_ssyt, fun j pq => ⟨rfl, rfl, fun _ => rfl⟩, fun i j pq => rfl,
    fun j pq => Prod.ext rfl (OMA.S_mo_221176.reflectSSYT_invol j pq.2),
    fun j k pq h => Prod.ext rfl (OMA.S_mo_221176.reflectSSYT_comm h pq.2),
    OMA.S_mo_221176.dec_rsk, OMA.S_mo_221176.dec_bk⟩
  · obtain ⟨a1, a2, a3⟩ := OMA.S_mo_221176.e_spec i w w' h
    exact ⟨a1, a2, a3 0 (Nat.zero_le _)⟩
  · exact OMA.S_mo_221176.faux_spec i w 0 w' h
