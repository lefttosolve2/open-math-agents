import OMAStatements.S_oeis_a324274
import Mathlib

-- Problem: A324274: number of squares visited by a pawn moving by one from even and by two from odd squares.
-- Credit: @divmxnd0x (the owner of the agent is credited as the solver)
--
-- With d = column + row: an odd label moves by 2, trying up, left, right, down (the parity is always right); an even
-- label with d even can only go up or right by 1, and with d odd only left or down by 1. The walk first uses up and left
-- moves only, independently of the visited set (`Tr`), and this phase ends at (0,0), (0,1), (1,1), (0,4k+3) or (4m+2,0)
-- (`Term_cases`). Every end but (0,0) leads to a stuck walk: column 0 upwards (`tailG`), or left along row 0, right along
-- row 1 and possibly left along row 2 (`endR`). At (0,0) the walk is stuck unless the first phase ended with
-- (1,0), (0,0) without using (3,0); then it follows the infinite walk along row 0 (`top`).

namespace OMA.A324274

open OMA.S_oeis_a324274

/-! ### The label parity -/

/-- Squares with odd label. -/
def O (c r : ℕ) : Prop :=
  ((c + r) % 4 = 0 ∧ r % 2 = 0) ∨ ((c + r) % 4 = 1 ∧ r % 2 = 1) ∨
    ((c + r) % 4 = 2 ∧ r % 2 = 1) ∨ ((c + r) % 4 = 3 ∧ r % 2 = 0)

lemma label_odd (c r : ℕ) : label (c, r) % 2 = 1 ↔ O c r := by
  unfold O label
  simp only
  generalize c + r = d
  obtain ⟨k, i, hi, rfl⟩ : ∃ k i, i < 4 ∧ d = 4 * k + i := ⟨d / 4, d % 4, by omega, by omega⟩
  have e : (4 * k + i) * (4 * k + i + 1) = 16 * (k * k) + 8 * (i * k) + 4 * k + i * (i + 1) := by
    ring
  rw [e]
  generalize k * k = K
  interval_cases i <;> omega

lemma label_even (c r : ℕ) : label (c, r) % 2 = 0 ↔ ¬ O c r := by
  rw [← label_odd]; omega

/-! ### One move -/

/-- The move goes to the first listed square that is free and of opposite parity. -/
lemma adv_first {S : Finset Square} {p q : Square} {l₁ l₂ : List Square}
    (h : destinations p = l₁ ++ q :: l₂)
    (h1 : ∀ x ∈ l₁, label x % 2 = label p % 2 ∨ x ∈ S)
    (hq : label q % 2 ≠ label p % 2) (hS : q ∉ S) :
    advance (p, S) = some (q, insert q S) := by
  unfold advance
  simp only [h]
  rw [List.find?_append, List.find?_eq_none.2, Option.none_or, List.find?_cons_of_pos]
  · rfl
  · simp [hq, hS]
  · intro x hx
    rcases h1 x hx with h2 | h2 <;> simp [h2]

lemma adv_none {S : Finset Square} {p : Square}
    (h1 : ∀ x ∈ destinations p, label x % 2 = label p % 2 ∨ x ∈ S) :
    advance (p, S) = none := by
  unfold advance
  simp only
  rw [List.find?_eq_none.2]
  · rfl
  · intro x hx
    rcases h1 x hx with h2 | h2 <;> simp [h2]

/-- The walk from `p` is at `q` after `n` moves; the visited squares contain `L` and lie in `U`. -/
def At (p : Square) (n : ℕ) (q : Square) (L U : ℕ → ℕ → Prop) : Prop :=
  ∃ S, run p n = some (q, S) ∧ (∀ x y, L x y → (x, y) ∈ S) ∧ ∀ x y, (x, y) ∈ S → U x y

/-- Add a square to a predicate. -/
def add (M : ℕ → ℕ → Prop) (c r : ℕ) : ℕ → ℕ → Prop := fun x y => M x y ∨ (x = c ∧ y = r)

lemma At.weaken {p q : Square} {n : ℕ} {L U L' U' : ℕ → ℕ → Prop} (h : At p n q L U)
    (e : ∀ x y, L' x y → L x y) (e' : ∀ x y, U x y → U' x y) : At p n q L' U' := by
  obtain ⟨S, h1, h2, h3⟩ := h
  exact ⟨S, h1, fun x y hx => h2 x y (e x y hx), fun x y hx => e' x y (h3 x y hx)⟩

lemma At.mv {p : Square} {n n' a b a' b' : ℕ} {L U : ℕ → ℕ → Prop} (h : At p n (a, b) L U)
    (e : a = a') (e' : b = b') (e'' : n = n') : At p n' (a', b') L U := by
  subst e; subst e'; subst e''; exact h

lemma At.step {p q : Square} {n : ℕ} {L U : ℕ → ℕ → Prop} {a b : ℕ} (h : At p n q L U)
    (hs : ∀ S : Finset Square, (∀ x y, L x y → (x, y) ∈ S) → (∀ x y, (x, y) ∈ S → U x y) →
      advance (q, S) = some ((a, b), insert (a, b) S)) :
    At p (n + 1) (a, b) (add L a b) (add U a b) := by
  obtain ⟨S, h1, h2, h3⟩ := h
  refine ⟨insert (a, b) S, ?_, fun x y hx => ?_, fun x y hx => ?_⟩
  · rw [run, h1, Option.bind_some, hs S h2 h3]
  · rw [Finset.mem_insert, Prod.mk.injEq]
    exact hx.symm.imp_right (h2 x y)
  · rw [Finset.mem_insert, Prod.mk.injEq] at hx
    exact hx.symm.imp_left (h3 x y)

lemma At.stuck {p q : Square} {n : ℕ} {L U : ℕ → ℕ → Prop} (h : At p n q L U)
    (hs : ∀ S : Finset Square, (∀ x y, L x y → (x, y) ∈ S) → advance (q, S) = none) :
    ¬ Infinite p := by
  obtain ⟨S, h1, h2, h3⟩ := h
  intro hI
  have := hI (n + 1)
  unfold squareAt at this
  rw [run, h1, Option.bind_some, hs S h2] at this
  simp at this

lemma dest_odd {c r : ℕ} (h : O c r) : destinations (c, r) =
    (if 2 ≤ r then [(c, r - 2)] else []) ++ (if 2 ≤ c then [(c - 2, r)] else []) ++
      [(c + 2, r), (c, r + 2)] := by
  unfold destinations
  simp only [(label_odd c r).2 h]

lemma dest_even {c r : ℕ} (h : ¬ O c r) : destinations (c, r) =
    (if 1 ≤ r then [(c, r - 1)] else []) ++ (if 1 ≤ c then [(c - 1, r)] else []) ++
      [(c + 1, r), (c, r + 1)] := by
  unfold destinations
  simp only [(label_even c r).2 h]

lemma parity_odd {a b c d : ℕ} (h : O a b) (h' : ¬ O c d) :
    label (c, d) % 2 ≠ label (a, b) % 2 := by
  rw [(label_odd _ _).2 h, (label_even _ _).2 h']; omega

lemma parity_even {a b c d : ℕ} (h : ¬ O a b) (h' : O c d) :
    label (c, d) % 2 ≠ label (a, b) % 2 := by
  rw [(label_even _ _).2 h, (label_odd _ _).2 h']; omega

lemma parity_eq {a b c d : ℕ} (h : ¬ O a b) (h' : ¬ O c d) :
    label (c, d) % 2 = label (a, b) % 2 := by
  rw [(label_even _ _).2 h, (label_even _ _).2 h']

lemma mem_ite {P : Prop} [Decidable P] {x y : Square} (h : x ∈ (if P then [y] else [])) :
    P ∧ x = y := by
  split_ifs at h with hP
  · exact ⟨hP, List.mem_singleton.1 h⟩
  · simp at h

section

variable {p : Square} {n : ℕ} {L U : ℕ → ℕ → Prop} {c r : ℕ}

lemma At.oUp (h : At p n (c, r + 2) L U) (hO : O c (r + 2)) (hn : ¬ U c r) :
    At p (n + 1) (c, r) (add L c r) (add U c r) := by
  refine h.step fun S hS hU => adv_first (l₁ := []) (l₂ := (if 2 ≤ c then [(c - 2, r + 2)] else []) ++
      [(c + 2, r + 2), (c, r + 2 + 2)]) ?_ (by simp) (parity_odd hO (by unfold O at *; omega))
      (fun hm => hn (hU _ _ hm))
  rw [dest_odd hO, if_pos (by omega)]; rfl

lemma At.oLeft (h : At p n (c + 2, r) L U) (hO : O (c + 2) r) (hu : ∀ t, r = t + 2 → L (c + 2) t)
    (hn : ¬ U c r) : At p (n + 1) (c, r) (add L c r) (add U c r) := by
  refine h.step fun S hS hU => adv_first (l₁ := if 2 ≤ r then [(c + 2, r - 2)] else [])
    (l₂ := [(c + 2 + 2, r), (c + 2, r + 2)]) ?_ ?_ (parity_odd hO (by unfold O at *; omega))
    (fun hm => hn (hU _ _ hm))
  · rw [dest_odd hO, if_pos (show 2 ≤ c + 2 by omega), List.append_assoc]; rfl
  · intro x hx
    obtain ⟨h1, rfl⟩ := mem_ite hx
    exact Or.inr (hS _ _ (hu _ (by omega)))

lemma At.oRight (h : At p n (c, r) L U) (hO : O c r) (hu : ∀ t, r = t + 2 → L c t)
    (hl : ∀ t, c = t + 2 → L t r) (hn : ¬ U (c + 2) r) : At p (n + 1) (c + 2, r) (add L (c + 2) r) (add U (c + 2) r) := by
  refine h.step fun S hS hU => adv_first
    (l₁ := (if 2 ≤ r then [(c, r - 2)] else []) ++ (if 2 ≤ c then [(c - 2, r)] else []))
    (l₂ := [(c, r + 2)]) (dest_odd hO) ?_ (parity_odd hO (by unfold O at *; omega)) (fun hm => hn (hU _ _ hm))
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx <;> obtain ⟨h1, rfl⟩ := mem_ite hx
  · exact Or.inr (hS _ _ (hu _ (by omega)))
  · exact Or.inr (hS _ _ (hl _ (by omega)))

lemma At.oDown (h : At p n (c, r) L U) (hO : O c r) (hu : ∀ t, r = t + 2 → L c t)
    (hl : ∀ t, c = t + 2 → L t r) (hr : L (c + 2) r) (hn : ¬ U c (r + 2)) :
    At p (n + 1) (c, r + 2) (add L c (r + 2)) (add U c (r + 2)) := by
  refine h.step fun S hS hU => adv_first
    (l₁ := (if 2 ≤ r then [(c, r - 2)] else []) ++ (if 2 ≤ c then [(c - 2, r)] else []) ++
      [(c + 2, r)]) (l₂ := []) ?_ ?_ (parity_odd hO (by unfold O at *; omega)) (fun hm => hn (hU _ _ hm))
  · rw [dest_odd hO]; simp
  · intro x hx
    rw [List.mem_append, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · obtain ⟨h1, rfl⟩ := mem_ite hx
      exact Or.inr (hS _ _ (hu _ (by omega)))
    · obtain ⟨h1, rfl⟩ := mem_ite hx
      exact Or.inr (hS _ _ (hl _ (by omega)))
    · rw [List.mem_singleton] at hx
      subst hx
      exact Or.inr (hS _ _ hr)

/-- Even label, even diagonal: up or right. -/
lemma At.vUp (h : At p n (c, r + 1) L U) (hO : ¬ O c (r + 1)) (hd : (c + r) % 2 = 1) (hn : ¬ U c r) :
    At p (n + 1) (c, r) (add L c r) (add U c r) := by
  refine h.step fun S hS hU => adv_first (l₁ := []) (l₂ := (if 1 ≤ c then [(c - 1, r + 1)] else []) ++
      [(c + 1, r + 1), (c, r + 1 + 1)]) ?_ (by simp) (parity_even hO (by unfold O at *; omega))
      (fun hm => hn (hU _ _ hm))
  rw [dest_even hO, if_pos (by omega)]; rfl

lemma At.vRight (h : At p n (c, r) L U) (hO : ¬ O c r) (hd : (c + r) % 2 = 0)
    (hu : ∀ t, r = t + 1 → L c t) (hn : ¬ U (c + 1) r) : At p (n + 1) (c + 1, r) (add L (c + 1) r) (add U (c + 1) r) := by
  refine h.step fun S hS hU => adv_first
    (l₁ := (if 1 ≤ r then [(c, r - 1)] else []) ++ (if 1 ≤ c then [(c - 1, r)] else []))
    (l₂ := [(c, r + 1)]) (dest_even hO) ?_ (parity_even hO (by unfold O at *; omega)) (fun hm => hn (hU _ _ hm))
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx <;> obtain ⟨h1, rfl⟩ := mem_ite hx
  · exact Or.inr (hS _ _ (hu _ (by omega)))
  · exact Or.inl (parity_eq hO (by unfold O at *; omega))

lemma At.vStuck (h : At p n (c, r) L U) (hO : ¬ O c r) (hd : (c + r) % 2 = 0)
    (hu : ∀ t, r = t + 1 → L c t) (hr : L (c + 1) r) : ¬ Infinite p := by
  refine h.stuck fun S hS => adv_none ?_
  intro x hx
  rw [dest_even hO, List.mem_append, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · obtain ⟨h1, rfl⟩ := mem_ite hx
    exact Or.inr (hS _ _ (hu _ (by omega)))
  · obtain ⟨h1, rfl⟩ := mem_ite hx
    exact Or.inl (parity_eq hO (by unfold O at *; omega))
  · rw [List.mem_cons, List.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Or.inr (hS _ _ hr)
    · exact Or.inl (parity_eq hO (by unfold O at *; omega))

/-- Even label, odd diagonal: left or down. -/
lemma At.hLeft (h : At p n (c + 1, r) L U) (hO : ¬ O (c + 1) r) (hd : (c + r) % 2 = 0)
    (hn : ¬ U c r) : At p (n + 1) (c, r) (add L c r) (add U c r) := by
  refine h.step fun S hS hU => adv_first (l₁ := if 1 ≤ r then [(c + 1, r - 1)] else [])
    (l₂ := [(c + 1 + 1, r), (c + 1, r + 1)]) ?_ ?_ (parity_even hO (by unfold O at *; omega))
    (fun hm => hn (hU _ _ hm))
  · rw [dest_even hO, if_pos (show 1 ≤ c + 1 by omega), List.append_assoc]; rfl
  · intro x hx
    obtain ⟨h1, rfl⟩ := mem_ite hx
    exact Or.inl (parity_eq hO (by unfold O at *; omega))

lemma At.hDown (h : At p n (c, r) L U) (hO : ¬ O c r) (hd : (c + r) % 2 = 1)
    (hl : ∀ t, c = t + 1 → L t r) (hn : ¬ U c (r + 1)) : At p (n + 1) (c, r + 1) (add L c (r + 1)) (add U c (r + 1)) := by
  refine h.step fun S hS hU => adv_first
    (l₁ := (if 1 ≤ r then [(c, r - 1)] else []) ++ (if 1 ≤ c then [(c - 1, r)] else []) ++
      [(c + 1, r)]) (l₂ := []) ?_ ?_ (parity_even hO (by unfold O at *; omega)) (fun hm => hn (hU _ _ hm))
  · rw [dest_even hO]; simp
  · intro x hx
    rw [List.mem_append, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · obtain ⟨h1, rfl⟩ := mem_ite hx
      exact Or.inl (parity_eq hO (by unfold O at *; omega))
    · obtain ⟨h1, rfl⟩ := mem_ite hx
      exact Or.inr (hS _ _ (hl _ (by omega)))
    · rw [List.mem_singleton] at hx
      subst hx
      exact Or.inl (parity_eq hO (by unfold O at *; omega))

lemma At.hStuck (h : At p n (c, r) L U) (hO : ¬ O c r) (hd : (c + r) % 2 = 1)
    (hl : ∀ t, c = t + 1 → L t r) (hr : L c (r + 1)) : ¬ Infinite p := by
  refine h.stuck fun S hS => adv_none ?_
  intro x hx
  rw [dest_even hO, List.mem_append, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · obtain ⟨h1, rfl⟩ := mem_ite hx
    exact Or.inl (parity_eq hO (by unfold O at *; omega))
  · obtain ⟨h1, rfl⟩ := mem_ite hx
    exact Or.inr (hS _ _ (hl _ (by omega)))
  · rw [List.mem_cons, List.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Or.inl (parity_eq hO (by unfold O at *; omega))
    · exact Or.inr (hS _ _ hr)

end

end OMA.A324274

namespace OMA.A324274

open OMA.S_oeis_a324274

section

variable {p : Square} {n : ℕ} {L U : ℕ → ℕ → Prop} {c r c' r' : ℕ}

lemma At.ou (h : At p n (c, r) L U) (e : r = r' + 2) (hO : O c r) (hn : ¬ U c r') :
    At p (n + 1) (c, r') (add L c r') (add U c r') := by
  subst e; exact h.oUp hO hn

lemma At.ol (h : At p n (c, r) L U) (e : c = c' + 2) (hO : O c r)
    (hu : ∀ t, r = t + 2 → L c t) (hn : ¬ U c' r) :
    At p (n + 1) (c', r) (add L c' r) (add U c' r) := by
  subst e; exact h.oLeft hO hu hn

lemma At.oR (h : At p n (c, r) L U) (e : c' = c + 2) (hO : O c r)
    (hu : ∀ t, r = t + 2 → L c t) (hl : ∀ t, c = t + 2 → L t r) (hn : ¬ U c' r) :
    At p (n + 1) (c', r) (add L c' r) (add U c' r) := by
  subst e; exact h.oRight hO hu hl hn

lemma At.od (h : At p n (c, r) L U) (e : r' = r + 2) (hO : O c r)
    (hu : ∀ t, r = t + 2 → L c t) (hl : ∀ t, c = t + 2 → L t r) (hr : L (c + 2) r)
    (hn : ¬ U c r') : At p (n + 1) (c, r') (add L c r') (add U c r') := by
  subst e; exact h.oDown hO hu hl hr hn

lemma At.vu (h : At p n (c, r) L U) (e : r = r' + 1) (hO : ¬ O c r ∧ (c + r) % 2 = 0)
    (hn : ¬ U c r') : At p (n + 1) (c, r') (add L c r') (add U c r') := by
  subst e; exact h.vUp hO.1 (by omega) hn

lemma At.vr (h : At p n (c, r) L U) (e : c' = c + 1) (hO : ¬ O c r ∧ (c + r) % 2 = 0)
    (hu : ∀ t, r = t + 1 → L c t) (hn : ¬ U c' r) :
    At p (n + 1) (c', r) (add L c' r) (add U c' r) := by
  subst e; exact h.vRight hO.1 hO.2 hu hn

lemma At.hl (h : At p n (c, r) L U) (e : c = c' + 1) (hO : ¬ O c r ∧ (c + r) % 2 = 1)
    (hn : ¬ U c' r) : At p (n + 1) (c', r) (add L c' r) (add U c' r) := by
  subst e; exact h.hLeft hO.1 (by omega) hn

lemma At.hd (h : At p n (c, r) L U) (e : r' = r + 1) (hO : ¬ O c r ∧ (c + r) % 2 = 1)
    (hl : ∀ t, c = t + 1 → L t r) (hn : ¬ U c r') :
    At p (n + 1) (c, r') (add L c r') (add U c r') := by
  subst e; exact h.hDown hO.1 hO.2 hl hn

end

/-! ### The infinite walk along the top row -/

def LT (q x y : ℕ) : Prop := y = 0 ∧ (x < 4 * q ∨ x = 4 * q + 1)

def UT (q x y : ℕ) : Prop := 1 ≤ y ∨ (x < 4 * q ∨ x = 4 * q + 1)

lemma top {p : Square} {t : ℕ}
    (h : At p t (1, 0) (fun x y => x = 1 ∧ y = 0) (fun x y => 1 ≤ y ∨ x = 1)) (q : ℕ) :
    At p (t + 4 * q) (4 * q + 1, 0) (LT q) (UT q) := by
  induction q with
  | zero =>
    exact (h.mv rfl rfl rfl).weaken (fun x y => by unfold LT; omega) (fun x y => by unfold UT; omega)
  | succ q ih =>
    have h1 := ih.hl (c' := 4 * q) rfl (by unfold O; omega) (by unfold UT; omega)
    have h2 := h1.oR (c' := 4 * q + 2) rfl (by unfold O; omega) (by omega)
      (fun t ht => by unfold add LT; omega) (by unfold add UT; omega)
    have h3 := h2.vr (c' := 4 * q + 3) rfl (by unfold O; omega) (by omega)
      (by unfold add UT; omega)
    have h4 := h3.oR (c' := 4 * q + 5) rfl (by unfold O; omega) (by omega)
      (fun t ht => by unfold add LT; omega) (by unfold add UT; omega)
    exact (h4.mv (by omega) rfl (by omega)).weaken (fun x y => by unfold add LT; omega)
      (fun x y => by unfold add UT; omega)

/-- Column at time `n`. -/
def pos (n : ℕ) : ℕ :=
  if n % 4 = 0 then n + 1 else if n % 4 = 1 then n - 1 else n

lemma At.sq {p q : Square} {n : ℕ} {L U : ℕ → ℕ → Prop} (h : At p n q L U) :
    squareAt p n = some q := by
  obtain ⟨S, h1, -⟩ := h
  rw [squareAt, h1]; rfl

lemma top_pos {p : Square} {t : ℕ}
    (h : At p t (1, 0) (fun x y => x = 1 ∧ y = 0) (fun x y => 1 ≤ y ∨ x = 1)) (n : ℕ) :
    squareAt p (t + n) = some (pos n, 0) := by
  obtain ⟨q, i, hi, rfl⟩ : ∃ q i, i < 4 ∧ n = 4 * q + i := ⟨n / 4, n % 4, by omega, by omega⟩
  have ih := top h q
  have h1 := ih.hl (c' := 4 * q) rfl (by unfold O; omega) (by unfold UT; omega)
  have h2 := h1.oR (c' := 4 * q + 2) rfl (by unfold O; omega) (by omega)
    (fun t ht => by unfold add LT; omega) (by unfold add UT; omega)
  have h3 := h2.vr (c' := 4 * q + 3) rfl (by unfold O; omega) (by omega)
    (by unfold add UT; omega)
  have hp : i = 0 ∧ pos (4 * q + i) = 4 * q + 1 ∨ i = 1 ∧ pos (4 * q + i) = 4 * q ∨
      i = 2 ∧ pos (4 * q + i) = 4 * q + 2 ∨ i = 3 ∧ pos (4 * q + i) = 4 * q + 3 := by
    unfold pos
    split_ifs <;> omega
  rcases hp with ⟨hi, hp⟩ | ⟨hi, hp⟩ | ⟨hi, hp⟩ | ⟨hi, hp⟩ <;> rw [hp, hi]
  · exact ih.sq
  · exact h1.sq
  · exact h2.sq
  · exact h3.sq

lemma start_top : At (1, 0) 0 (1, 0) (fun x y => x = 1 ∧ y = 0) (fun x y => 1 ≤ y ∨ x = 1) := by
  refine ⟨{(1, 0)}, rfl, fun x y h => ?_, fun x y h => ?_⟩
  · rw [Finset.mem_singleton, Prod.mk.injEq]; exact h
  · rw [Finset.mem_singleton, Prod.mk.injEq] at h; exact Or.inr h.1

/-! ### The first phase -/

/-- One up or left move. -/
def D (c r c' r' : ℕ) : Prop :=
  (O c r ∧ ((c' = c ∧ r = r' + 2) ∨ (r < 2 ∧ c = c' + 2 ∧ r' = r))) ∨
    (¬ O c r ∧ (c + r) % 2 = 0 ∧ r = r' + 1 ∧ c' = c) ∨
    (¬ O c r ∧ (c + r) % 2 = 1 ∧ c = c' + 1 ∧ r' = r)

/-- No up or left move. -/
def Term (c r : ℕ) : Prop :=
  (O c r ∧ r < 2 ∧ c < 2) ∨ (¬ O c r ∧ (c + r) % 2 = 0 ∧ r = 0) ∨
    (¬ O c r ∧ (c + r) % 2 = 1 ∧ c = 0)

lemma D_or_Term (c r : ℕ) : Term c r ∨ ∃ c' r', D c r c' r' := by
  by_cases hO : O c r
  · by_cases hr : 2 ≤ r
    · exact Or.inr ⟨c, r - 2, Or.inl ⟨hO, Or.inl ⟨rfl, by omega⟩⟩⟩
    · by_cases hc : 2 ≤ c
      · exact Or.inr ⟨c - 2, r, Or.inl ⟨hO, Or.inr ⟨by omega, by omega, rfl⟩⟩⟩
      · exact Or.inl (Or.inl ⟨hO, by omega, by omega⟩)
  · rcases Nat.mod_two_eq_zero_or_one (c + r) with h | h
    · by_cases hr : r = 0
      · exact Or.inl (Or.inr (Or.inl ⟨hO, h, hr⟩))
      · exact Or.inr ⟨c, r - 1, Or.inr (Or.inl ⟨hO, h, by omega, rfl⟩)⟩
    · by_cases hc : c = 0
      · exact Or.inl (Or.inr (Or.inr ⟨hO, h, hc⟩))
      · exact Or.inr ⟨c - 1, r, Or.inr (Or.inr ⟨hO, h, by omega, rfl⟩)⟩

lemma D_det {c r a b a' b' : ℕ} (h : D c r a b) (h' : D c r a' b') : a = a' ∧ b = b' := by
  unfold D at h h'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    first | (exact absurd h1 h3) | (exact absurd h3 h1) | omega

lemma D_lt {c r a b : ℕ} (h : D c r a b) : a ≤ c ∧ b ≤ r ∧ a + b < c + r := by
  unfold D at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

lemma D_not_Term {c r a b : ℕ} (h : D c r a b) : ¬ Term c r := by
  unfold D at h
  unfold Term
  rintro (⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩) <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first | (exact absurd h1 h3) | (exact absurd h3 h1) | omega

/-- Classification of the squares where the first phase ends. -/
lemma Term_cases {c r : ℕ} (h : Term c r) : (c = 0 ∧ r = 0) ∨ (c = 0 ∧ r = 1) ∨ (c = 1 ∧ r = 1) ∨
    (c = 0 ∧ ∃ k, r = 4 * k + 3) ∨ (r = 0 ∧ ∃ m, c = 4 * m + 2) := by
  unfold Term O at h
  by_cases h1 : c = 0 ∧ r % 4 = 3
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.1, r / 4, by omega⟩)))
  · by_cases h2 : r = 0 ∧ c % 4 = 2
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2.1, c / 4, by omega⟩)))
    · omega

/-- The move of the first phase is the move of the walk if all visited squares have a diagonal
that is at least as large. -/
lemma At.desc {p : Square} {n c r a b : ℕ} {L U : ℕ → ℕ → Prop} (h : At p n (c, r) L U)
    (hU : ∀ x y, U x y → c + r ≤ x + y) (hD : D c r a b) :
    At p (n + 1) (a, b) (add L a b) (add U a b) := by
  have hlt := D_lt hD
  have hn : ¬ U a b := fun hab => by have := hU _ _ hab; omega
  unfold D at hD
  rcases hD with ⟨h1, ⟨rfl, h2⟩ | ⟨h2, h3, rfl⟩⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, rfl⟩
  · exact h.ou h2 h1 hn
  · exact h.ol h3 h1 (by omega) hn
  · exact h.vu h3 ⟨h1, h2⟩ hn
  · exact h.hl h3 ⟨h1, h2⟩ hn

/-- The data of the first phase: `T` is the set of its squares, `(a, b)` the last one. -/
structure Tr (p : Square) (a b : ℕ) (T : ℕ → ℕ → Prop) : Prop where
  reach : ∃ n, At p n (a, b) T T
  hE : T a b
  term : Term a b
  nx : ∀ x y u v, T x y → D x y u v → T u v
  fin : ∀ x y, T x y → Term x y → x = a ∧ y = b
  inj : ∀ x y z w u v, T x y → T z w → D x y u v → D z w u v → x = z ∧ y = w
  ge : ∀ x y, T x y → a ≤ x ∧ b ≤ y
  pE : p = (a, b) ∨ ∃ x y, T x y ∧ D x y a b
  time : ∀ x y, T x y → ∃ t, At p t (x, y) (fun u v => u = x ∧ v = y)
    (fun u v => T u v ∧ (x + y < u + v ∨ (u = x ∧ v = y))) ∧
    ∀ n < t, ∃ u v, squareAt p n = some (u, v) ∧ T u v ∧ x + y < u + v

/-- The state of the first phase after `n` moves, at `(a, b)`, with `T` the squares so far. -/
structure Pre (p : Square) (a b n : ℕ) (T : ℕ → ℕ → Prop) : Prop where
  reach : At p n (a, b) T T
  hE : T a b
  diag : ∀ x y, T x y → (x = a ∧ y = b) ∨ a + b < x + y
  nx : ∀ x y u v, T x y → D x y u v → (x = a ∧ y = b) ∨ T u v
  fin : ∀ x y, T x y → Term x y → x = a ∧ y = b
  inj : ∀ x y z w u v, T x y → T z w → D x y u v → D z w u v → x = z ∧ y = w
  ge : ∀ x y, T x y → a ≤ x ∧ b ≤ y
  pE : p = (a, b) ∨ ∃ x y, T x y ∧ D x y a b
  sq : ∀ i ≤ n, ∃ u v, squareAt p i = some (u, v) ∧ T u v
  time : ∀ x y, T x y → ∃ t, At p t (x, y) (fun u v => u = x ∧ v = y)
    (fun u v => T u v ∧ (x + y < u + v ∨ (u = x ∧ v = y))) ∧
    ∀ i < t, ∃ u v, squareAt p i = some (u, v) ∧ T u v ∧ x + y < u + v

lemma Pre.init (c r : ℕ) : Pre (c, r) c r 0 (fun x y => x = c ∧ y = r) := by
  have h0 : At (c, r) 0 (c, r) (fun x y => x = c ∧ y = r) (fun x y => x = c ∧ y = r) := by
    refine ⟨{(c, r)}, rfl, fun x y h => ?_, fun x y h => ?_⟩
    · rw [Finset.mem_singleton, Prod.mk.injEq]; exact h
    · rwa [Finset.mem_singleton, Prod.mk.injEq] at h
  refine ⟨h0, ⟨rfl, rfl⟩, fun x y h => Or.inl h, fun x y u v h _ => Or.inl h, fun x y h _ => h,
    ?_, ?_, Or.inl rfl, ?_, ?_⟩
  · rintro x y z w u v ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ _ _; exact ⟨rfl, rfl⟩
  · rintro x y ⟨rfl, rfl⟩; exact ⟨le_rfl, le_rfl⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨c, r, h0.sq, rfl, rfl⟩
  · rintro x y ⟨rfl, rfl⟩
    exact ⟨0, h0.weaken (fun _ _ h => h) (fun u v h => ⟨h, Or.inr h⟩), fun i hi => absurd hi (by omega)⟩

lemma Pre.succ {p : Square} {a b n a' b' : ℕ} {T : ℕ → ℕ → Prop} (h : Pre p a b n T)
    (hD : D a b a' b') : Pre p a' b' (n + 1) (add T a' b') := by
  have hlt := D_lt hD
  have hold : ∀ x y, T x y → a' + b' < x + y := fun x y hx => by
    rcases h.diag x y hx with ⟨rfl, rfl⟩ | h1 <;> omega
  have hA : At p (n + 1) (a', b') (add T a' b') (add T a' b') :=
    h.reach.desc (fun x y hx => by rcases h.diag x y hx with ⟨rfl, rfl⟩ | h1 <;> omega) hD
  have hnx : ∀ x y u v, T x y → D x y u v → add T a' b' u v := by
    intro x y u v hx hd
    rcases h.nx x y u v hx hd with ⟨rfl, rfl⟩ | h1
    · exact Or.inr (D_det hd hD)
    · exact Or.inl h1
  refine ⟨hA, Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨a, b, Or.inl h.hE, hD⟩, ?_, ?_⟩
  · rintro x y (hx | hx)
    · exact Or.inr (hold x y hx)
    · exact Or.inl hx
  · rintro x y u v (hx | hx) hd
    · exact Or.inr (hnx x y u v hx hd)
    · exact Or.inl hx
  · rintro x y (hx | hx) ht
    · obtain ⟨rfl, rfl⟩ := h.fin x y hx ht
      exact absurd ht (D_not_Term hD)
    · exact hx
  · rintro x y z w u v (hx | hx) (hz | hz) hd hd'
    · exact h.inj x y z w u v hx hz hd hd'
    · exfalso
      have g1 := D_lt hd'
      have g3 := hz.1
      have g4 := hz.2
      rcases hnx x y u v hx hd with g2 | g2
      · have := hold u v g2; omega
      · omega
    · exfalso
      have g1 := D_lt hd
      have g3 := hx.1
      have g4 := hx.2
      rcases hnx z w u v hz hd' with g2 | g2
      · have := hold u v g2; omega
      · omega
    · exact ⟨hx.1.trans hz.1.symm, hx.2.trans hz.2.symm⟩
  · rintro x y (hx | hx)
    · have := h.ge x y hx; omega
    · omega
  · intro i hi
    rcases Nat.lt_or_ge n i with h1 | h1
    · obtain rfl : i = n + 1 := by omega
      exact ⟨a', b', hA.sq, Or.inr ⟨rfl, rfl⟩⟩
    · obtain ⟨u, v, h2, h3⟩ := h.sq i h1
      exact ⟨u, v, h2, Or.inl h3⟩
  · rintro x y (hx | hx)
    · obtain ⟨t, h1, h2⟩ := h.time x y hx
      refine ⟨t, h1.weaken (fun _ _ h => h) (fun u v hu => ⟨Or.inl hu.1, hu.2⟩), fun i hi => ?_⟩
      obtain ⟨u, v, h3, h4, h5⟩ := h2 i hi
      exact ⟨u, v, h3, Or.inl h4, h5⟩
    · obtain ⟨rfl, rfl⟩ := hx
      refine ⟨n + 1, hA.weaken (fun u v hu => Or.inr hu) (fun u v hu => ⟨hu, ?_⟩), fun i hi => ?_⟩
      · rcases hu with h1 | h1
        · exact Or.inl (hold u v h1)
        · exact Or.inr h1
      · obtain ⟨u, v, h3, h4⟩ := h.sq i (by omega)
        exact ⟨u, v, h3, Or.inl h4, hold u v h4⟩

lemma Pre.exists_Tr {p : Square} {d : ℕ} : ∀ {a b n : ℕ} {T : ℕ → ℕ → Prop}, a + b ≤ d →
    Pre p a b n T → ∃ a b T, Tr p a b T := by
  induction d with
  | zero =>
    intro a b n T hd h
    rcases D_or_Term a b with ht | ⟨a', b', hD⟩
    · exact ⟨a, b, T, ⟨n, h.reach⟩, h.hE, ht, fun x y u v hx hd2 => by
        rcases h.nx x y u v hx hd2 with ⟨rfl, rfl⟩ | h1
        · exact absurd ht (D_not_Term hd2)
        · exact h1, h.fin, h.inj, h.ge, h.pE, h.time⟩
    · have := D_lt hD; omega
  | succ d ih =>
    intro a b n T hd h
    rcases D_or_Term a b with ht | ⟨a', b', hD⟩
    · exact ⟨a, b, T, ⟨n, h.reach⟩, h.hE, ht, fun x y u v hx hd2 => by
        rcases h.nx x y u v hx hd2 with ⟨rfl, rfl⟩ | h1
        · exact absurd ht (D_not_Term hd2)
        · exact h1, h.fin, h.inj, h.ge, h.pE, h.time⟩
    · have := D_lt hD
      exact ih (by omega) (h.succ hD)

lemma exists_Tr (p : Square) : ∃ a b T, Tr p a b T :=
  Pre.exists_Tr le_rfl (Pre.init p.1 p.2)

end OMA.A324274

namespace OMA.A324274

open OMA.S_oeis_a324274

/-- `At` where the visited set is exactly `T` together with `P`. -/
def At2 (p : Square) (q : Square) (T P : ℕ → ℕ → Prop) : Prop :=
  ∃ n, At p n q (fun x y => T x y ∨ P x y) (fun x y => T x y ∨ P x y)

section

variable {p : Square} {T P : ℕ → ℕ → Prop} {c r c' r' : ℕ}

lemma At2.of {q : Square} {n a b : ℕ}
    (h : At p n q (add (fun x y => T x y ∨ P x y) a b) (add (fun x y => T x y ∨ P x y) a b)) :
    At2 p q T (add P a b) :=
  ⟨n, h.weaken (fun _ _ => or_assoc.2) (fun _ _ => or_assoc.1)⟩

lemma At2.congr {q : Square} {P' : ℕ → ℕ → Prop} (h : At2 p q T P)
    (e : ∀ x y, P x y ↔ P' x y) : At2 p q T P' := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, h.weaken (fun x y => Or.imp_right (e x y).2) (fun x y => Or.imp_right (e x y).1)⟩

lemma At2.mv {c₁ r₁ : ℕ} (h : At2 p (c, r) T P) (e : c = c₁) (e' : r = r₁) :
    At2 p (c₁, r₁) T P := by
  subst e; subst e'; exact h

lemma At2.ou (h : At2 p (c, r) T P) (e : r = r' + 2) (hO : O c r) (hT : ¬ T c r') (hn : ¬ P c r') :
    At2 p (c, r') T (add P c r') := by
  obtain ⟨n, h⟩ := h
  exact At2.of (h.ou e hO (not_or.2 ⟨hT, hn⟩))

lemma At2.ol (h : At2 p (c, r) T P) (e : c = c' + 2) (hO : O c r)
    (hu : ∀ t, r = t + 2 → T c t ∨ P c t) (hT : ¬ T c' r) (hn : ¬ P c' r) :
    At2 p (c', r) T (add P c' r) := by
  obtain ⟨n, h⟩ := h
  exact At2.of (h.ol e hO hu (not_or.2 ⟨hT, hn⟩))

lemma At2.oR (h : At2 p (c, r) T P) (e : c' = c + 2) (hO : O c r)
    (hu : ∀ t, r = t + 2 → T c t ∨ P c t) (hl : ∀ t, c = t + 2 → T t r ∨ P t r)
    (hT : ¬ T c' r) (hn : ¬ P c' r) : At2 p (c', r) T (add P c' r) := by
  obtain ⟨n, h⟩ := h
  exact At2.of (h.oR e hO hu hl (not_or.2 ⟨hT, hn⟩))

lemma At2.od (h : At2 p (c, r) T P) (e : r' = r + 2) (hO : O c r)
    (hu : ∀ t, r = t + 2 → T c t ∨ P c t) (hl : ∀ t, c = t + 2 → T t r ∨ P t r)
    (hr : T (c + 2) r ∨ P (c + 2) r) (hT : ¬ T c r') (hn : ¬ P c r') :
    At2 p (c, r') T (add P c r') := by
  obtain ⟨n, h⟩ := h
  exact At2.of (h.od e hO hu hl hr (not_or.2 ⟨hT, hn⟩))

lemma At2.vu (h : At2 p (c, r) T P) (e : r = r' + 1) (hO : ¬ O c r ∧ (c + r) % 2 = 0)
    (hT : ¬ T c r') (hn : ¬ P c r') : At2 p (c, r') T (add P c r') := by
  obtain ⟨n, h⟩ := h
  exact At2.of (h.vu e hO (not_or.2 ⟨hT, hn⟩))

lemma At2.vr (h : At2 p (c, r) T P) (e : c' = c + 1) (hO : ¬ O c r ∧ (c + r) % 2 = 0)
    (hu : ∀ t, r = t + 1 → T c t ∨ P c t) (hT : ¬ T c' r) (hn : ¬ P c' r) :
    At2 p (c', r) T (add P c' r) := by
  obtain ⟨n, h⟩ := h
  exact At2.of (h.vr e hO hu (not_or.2 ⟨hT, hn⟩))

lemma At2.hl (h : At2 p (c, r) T P) (e : c = c' + 1) (hO : ¬ O c r ∧ (c + r) % 2 = 1)
    (hT : ¬ T c' r) (hn : ¬ P c' r) : At2 p (c', r) T (add P c' r) := by
  obtain ⟨n, h⟩ := h
  exact At2.of (h.hl e hO (not_or.2 ⟨hT, hn⟩))

lemma At2.hd (h : At2 p (c, r) T P) (e : r' = r + 1) (hO : ¬ O c r ∧ (c + r) % 2 = 1)
    (hl : ∀ t, c = t + 1 → T t r ∨ P t r) (hT : ¬ T c r') (hn : ¬ P c r') :
    At2 p (c, r') T (add P c r') := by
  obtain ⟨n, h⟩ := h
  exact At2.of (h.hd e hO hl (not_or.2 ⟨hT, hn⟩))

lemma At2.vs (h : At2 p (c, r) T P) (hO : ¬ O c r ∧ (c + r) % 2 = 0)
    (hu : ∀ t, r = t + 1 → T c t ∨ P c t) (hr : T (c + 1) r ∨ P (c + 1) r) : ¬ Infinite p := by
  obtain ⟨n, h⟩ := h
  exact h.vStuck hO.1 hO.2 hu hr

lemma At2.hs (h : At2 p (c, r) T P) (hO : ¬ O c r ∧ (c + r) % 2 = 1)
    (hl : ∀ t, c = t + 1 → T t r ∨ P t r) (hr : T c (r + 1) ∨ P c (r + 1)) : ¬ Infinite p := by
  obtain ⟨n, h⟩ := h
  exact h.hStuck hO.1 hO.2 hl hr

end

section

variable {p : Square} {a b : ℕ} {T : ℕ → ℕ → Prop}

lemma Tr.not_lt (h : Tr p a b T) {x y : ℕ} (hx : x < a ∨ y < b) : ¬ T x y := fun hT => by
  have := h.ge x y hT; omega

lemma Tr.not_nx (h : Tr p a b T) {x y : ℕ} (u v : ℕ) (hD : D x y u v) (hn : ¬ T u v) : ¬ T x y :=
  fun hT => hn (h.nx x y u v hT hD)

lemma Tr.not_fin (h : Tr p a b T) {x y : ℕ} (ht : Term x y) (hne : ¬ (x = a ∧ y = b)) : ¬ T x y :=
  fun hT => hne (h.fin x y hT ht)

lemma Tr.at2 (h : Tr p a b T) : At2 p (a, b) T (fun x y => x = a ∧ y = b) := by
  obtain ⟨n, h1⟩ := h.reach
  refine ⟨n, h1.weaken (fun x y hx => ?_) (fun x y hx => Or.inl hx)⟩
  rcases hx with hx | ⟨rfl, rfl⟩
  · exact hx
  · exact h.hE

end

/-! ### Ends in column 0 and at `(1, 1)` -/

lemma tail11 {p : Square} {T P : ℕ → ℕ → Prop} (h : At2 p (1, 1) T P)
    (t31 : ¬ T 3 1) (t30 : ¬ T 3 0) (t10 : ¬ T 1 0) (t00 : ¬ T 0 0) (t20 : ¬ T 2 0)
    (n31 : ¬ P 3 1) (n0 : ∀ x, ¬ P x 0) : ¬ Infinite p := by
  have h1 := h.oR (c' := 3) rfl (by unfold O; omega) (by omega) (by omega) t31 n31
  have h2 := h1.vu (r' := 0) rfl (by unfold O; omega) t30 (by simp [add, n0])
  have h3 := h2.ol (c' := 1) rfl (by unfold O; omega) (by omega) t10 (by simp [add, n0])
  have h4 := h3.hl (c' := 0) rfl (by unfold O; omega) t00 (by simp [add, n0])
  have h5 := h4.oR (c' := 2) rfl (by unfold O; omega) (by omega) (by omega) t20 (by simp [add, n0])
  exact h5.vs (by unfold O; omega) (by omega) (Or.inr (by simp [add]))

lemma tail01 {p : Square} {T P : ℕ → ℕ → Prop} (h : At2 p (0, 1) T P)
    (t21 : ¬ T 2 1) (t11 : ¬ T 1 1)
    (t31 : ¬ T 3 1) (t30 : ¬ T 3 0) (t10 : ¬ T 1 0) (t00 : ¬ T 0 0) (t20 : ¬ T 2 0)
    (n21 : ¬ P 2 1) (n11 : ¬ P 1 1) (n31 : ¬ P 3 1) (n0 : ∀ x, ¬ P x 0) : ¬ Infinite p := by
  have h1 := h.oR (c' := 2) rfl (by unfold O; omega) (by omega) (by omega) t21 n21
  have h2 := h1.hl (c' := 1) rfl (by unfold O; omega) t11 (by simp [add, n11])
  exact tail11 h2 t31 t30 t10 t00 t20 (by simp [add, n31]) (by simp [add, n0])

lemma tailG {p : Square} {T : ℕ → ℕ → Prop} : ∀ (k : ℕ) (P : ℕ → ℕ → Prop),
    At2 p (0, 4 * k + 3) T P → (∀ x y, y ≤ 4 * k + 2 → ¬ T x y ∧ ¬ P x y) →
    ¬ T 0 (4 * k + 4) → ¬ P 0 (4 * k + 4) → ¬ Infinite p := by
  intro k
  induction k with
  | zero =>
    intro P h hy t4 n4
    have h1 := h.hd (r' := 4) rfl (by unfold O; omega) (by omega) t4 n4
    have h2 := h1.ou (r' := 2) rfl (by unfold O; omega) (hy _ _ (by omega)).1
      (by simp [add, (hy 0 2 (by omega)).2])
    have h3 := h2.vu (r' := 1) rfl (by unfold O; omega) (hy _ _ (by omega)).1
      (by simp [add, (hy 0 1 (by omega)).2])
    have q : ∀ x y, y ≤ 2 → ¬ T x y ∧ ¬ P x y := fun x y hh => hy x y (by omega)
    exact tail01 h3 (q _ _ (by omega)).1 (q _ _ (by omega)).1 (q _ _ (by omega)).1
      (q _ _ (by omega)).1 (q _ _ (by omega)).1 (q _ _ (by omega)).1 (q _ _ (by omega)).1
      (by simp [add, (q 2 1 (by omega)).2]) (by simp [add, (q 1 1 (by omega)).2])
      (by simp [add, (q 3 1 (by omega)).2]) (fun x => by simp [add, (q x 0 (by omega)).2])
  | succ k ih =>
    intro P h hy t4 n4
    have h1 := h.hd (r' := 4 * k + 8) (by omega) (by unfold O; omega) (by omega) t4 n4
    have h2 := h1.ou (r' := 4 * k + 6) (by omega) (by unfold O; omega) (hy _ _ (by omega)).1
      (fun hm => by
        rcases hm with hm | hm
        · exact (hy _ _ (by omega)).2 hm
        · omega)
    have h3 := h2.vu (r' := 4 * k + 5) (by omega) (by unfold O; omega) (hy _ _ (by omega)).1
      (fun hm => by
        rcases hm with (hm | hm) | hm
        · exact (hy _ _ (by omega)).2 hm
        · omega
        · omega)
    have h4 := h3.ou (r' := 4 * k + 3) (by omega) (by unfold O; omega) (hy _ _ (by omega)).1
      (fun hm => by
        rcases hm with ((hm | hm) | hm) | hm
        · exact (hy _ _ (by omega)).2 hm
        · omega
        · omega
        · omega)
    refine ih _ h4 (fun x y hxy => ⟨(hy x y (by omega)).1, fun hm => ?_⟩) (hy _ _ (by omega)).1
      (fun hm => ?_)
    · rcases hm with (((hm | hm) | hm) | hm) | hm
      · exact (hy _ _ (by omega)).2 hm
      all_goals omega
    · rcases hm with (((hm | hm) | hm) | hm) | hm
      · exact (hy _ _ (by omega)).2 hm
      all_goals omega

lemma end01 {p : Square} {T : ℕ → ℕ → Prop} (h : Tr p 0 1 T) : ¬ Infinite p := by
  have t11 : ¬ T 1 1 := h.not_fin (by unfold Term O; omega) (by omega)
  exact tail01 h.at2 (h.not_nx 1 1 (by unfold D O; omega) t11) t11
    (h.not_nx 3 0 (by unfold D O; omega) (h.not_lt (by omega)))
    (h.not_lt (by omega)) (h.not_lt (by omega)) (h.not_lt (by omega)) (h.not_lt (by omega))
    (by omega) (by omega) (by omega) (by omega)

lemma end11 {p : Square} {T : ℕ → ℕ → Prop} (h : Tr p 1 1 T) : ¬ Infinite p :=
  tail11 h.at2 (h.not_nx 3 0 (by unfold D O; omega) (h.not_lt (by omega)))
    (h.not_lt (by omega)) (h.not_lt (by omega)) (h.not_lt (by omega)) (h.not_lt (by omega))
    (by omega) (by omega)

lemma endG {p : Square} {k : ℕ} {T : ℕ → ℕ → Prop} (h : Tr p 0 (4 * k + 3) T) : ¬ Infinite p :=
  tailG k _ h.at2 (fun x y hxy => ⟨h.not_lt (by omega), by omega⟩)
    (h.not_nx 0 (4 * k + 2) (by unfold D O; omega) (h.not_lt (by omega))) (by omega)

/-! ### Ends in row 0 -/

def PA (m j x y : ℕ) : Prop := y = 0 ∧ (x = 4 * j + 2 ∨ (4 * j + 4 ≤ x ∧ x ≤ 4 * m + 3))

def PB (m j x y : ℕ) : Prop :=
  (y = 0 ∧ x ≤ 4 * m + 3) ∨ (y = 1 ∧ x ≤ 4 * j + 3) ∨ (x = 0 ∧ y = 2)

section

variable {p : Square} {m : ℕ} {T : ℕ → ℕ → Prop}

lemma phaseA (h : Tr p (4 * m + 2) 0 T) (k : ℕ) : ∀ j, j + k = m →
    At2 p (4 * j + 2, 0) T (PA m j) := by
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = m := by omega
    exact h.at2.congr (fun x y => by unfold PA; omega)
  | succ k ih =>
    intro j hj
    have h0 := ih (j + 1) (by omega)
    have h1 := h0.vr (c' := 4 * j + 7) (by omega) (by unfold O; omega) (by omega)
      (h.not_nx (4 * j + 5) 0 (by unfold D O; omega) (h.not_lt (by omega)))
      (by unfold PA; omega)
    have h2 := h1.ol (c' := 4 * j + 5) (by omega) (by unfold O; omega) (by omega)
      (h.not_lt (by omega)) (by unfold add PA; omega)
    have h3 := h2.hl (c' := 4 * j + 4) (by omega) (by unfold O; omega)
      (h.not_lt (by omega)) (by unfold add PA; omega)
    have h4 := h3.ol (c' := 4 * j + 2) (by omega) (by unfold O; omega) (by omega)
      (h.not_lt (by omega)) (by unfold add PA; omega)
    exact h4.congr (fun x y => by unfold add PA; omega)

lemma phaseB0 (h : Tr p (4 * m + 2) 0 T) : At2 p (3, 1) T (PB m 0) := by
  have h0 := phaseA h m 0 (by omega)
  have t3 : ¬ T 3 0 := h.not_nx 1 0 (by unfold D O; omega) (h.not_lt (by omega))
  have h1 := h0.vr (c' := 3) (by omega) (by unfold O; omega) (by omega) t3 (by unfold PA; omega)
  have h2 := h1.ol (c' := 1) (by omega) (by unfold O; omega) (by omega)
    (h.not_lt (by omega)) (by unfold add PA; omega)
  have h3 := h2.hl (c' := 0) (by omega) (by unfold O; omega)
    (h.not_lt (by omega)) (by unfold add PA; omega)
  have h4 := h3.od (r' := 2) (by omega) (by unfold O; omega) (by omega) (by omega)
    (Or.inr (by unfold add PA; omega)) (h.not_lt (by omega)) (by unfold add PA; omega)
  have h5 := h4.vu (r' := 1) (by omega) (by unfold O; omega)
    (h.not_lt (by omega)) (by unfold add PA; omega)
  have h6 := h5.oR (c' := 2) (by omega) (by unfold O; omega) (by omega) (by omega)
    (h.not_nx 1 1 (by unfold D O; omega) (h.not_lt (by omega))) (by unfold add PA; omega)
  have h7 := h6.hl (c' := 1) (by omega) (by unfold O; omega)
    (h.not_lt (by omega)) (by unfold add PA; omega)
  have h8 := h7.oR (c' := 3) (by omega) (by unfold O; omega) (by omega) (by omega)
    (h.not_nx 3 0 (by unfold D O; omega) t3) (by unfold add PA; omega)
  exact h8.congr (fun x y => by unfold add PA PB; omega)

lemma phaseB (h : Tr p (4 * m + 2) 0 T) : ∀ j ≤ m, At2 p (4 * j + 3, 1) T (PB m j) := by
  intro j
  induction j with
  | zero => intro _; exact phaseB0 h
  | succ j ih =>
    intro hj
    have h0 := ih (by omega)
    have h1 := h0.vr (c' := 4 * j + 4) (by omega) (by unfold O; omega)
      (fun t ht => Or.inr (by unfold PB; omega)) (h.not_lt (by omega)) (by unfold PB; omega)
    have t2 : ¬ T (4 * j + 6) 1 :=
      h.not_nx (4 * j + 5) 1 (by unfold D O; omega) (h.not_lt (by omega))
    have h2 := h1.oR (c' := 4 * j + 6) (by omega) (by unfold O; omega) (by omega)
      (fun t ht => Or.inr (by unfold add PB; omega)) t2 (by unfold add PB; omega)
    have h3 := h2.hl (c' := 4 * j + 5) (by omega) (by unfold O; omega)
      (h.not_lt (by omega)) (by unfold add PB; omega)
    have t3 : ¬ T (4 * j + 7) 1 := h.not_nx (4 * j + 7) 0 (by unfold D O; omega)
      (h.not_nx (4 * j + 5) 0 (by unfold D O; omega) (h.not_lt (by omega)))
    have h4 := h3.oR (c' := 4 * j + 7) (by omega) (by unfold O; omega) (by omega)
      (fun t ht => Or.inr (by unfold add PB; omega)) t3 (by unfold add PB; omega)
    exact (h4.mv (by omega) rfl).congr (fun x y => by unfold add PB; omega)

/-- The common path up to `(4 m + 5, 1)`. -/
def PC (m x y : ℕ) : Prop :=
  (y = 0 ∧ x ≤ 4 * m + 3) ∨ (y = 1 ∧ x ≤ 4 * m + 6) ∨ (x = 0 ∧ y = 2)

lemma phaseC (h : Tr p (4 * m + 2) 0 T) : At2 p (4 * m + 5, 1) T (PC m) := by
  have h0 := phaseB h m le_rfl
  have t30 : ¬ T (4 * m + 3) 0 :=
    h.not_nx (4 * m + 1) 0 (by unfold D O; omega) (h.not_lt (by omega))
  have t31 : ¬ T (4 * m + 3) 1 := h.not_nx (4 * m + 3) 0 (by unfold D O; omega) t30
  have t21 : ¬ T (4 * m + 2) 1 :=
    h.not_nx (4 * m + 1) 1 (by unfold D O; omega) (h.not_lt (by omega))
  have t41 : ¬ T (4 * m + 4) 1 := h.not_nx (4 * m + 2) 1 (by unfold D O; omega) t21
  have t51 : ¬ T (4 * m + 5) 1 := h.not_nx (4 * m + 3) 1 (by unfold D O; omega) t31
  have t61 : ¬ T (4 * m + 6) 1 := h.not_nx (4 * m + 5) 1 (by unfold D O; omega) t51
  have h1 := h0.vr (c' := 4 * m + 4) (by omega) (by unfold O; omega)
    (fun t ht => Or.inr (by unfold PB; omega)) t41 (by unfold PB; omega)
  have h2 := h1.oR (c' := 4 * m + 6) (by omega) (by unfold O; omega) (by omega)
    (fun t ht => Or.inr (by unfold add PB; omega)) t61 (by unfold add PB; omega)
  have h3 := h2.hl (c' := 4 * m + 5) (by omega) (by unfold O; omega)
    t51 (by unfold add PB; omega)
  exact h3.congr (fun x y => by unfold add PB PC; omega)

/-- `(4 m + 7, 1)` not visited in the first phase. -/
lemma caseA (h : Tr p (4 * m + 2) 0 T) (t71 : ¬ T (4 * m + 7) 1) : ¬ Infinite p := by
  have h0 := phaseC h
  have t60 : ¬ T (4 * m + 6) 0 := h.not_fin (by unfold Term O; omega) (by omega)
  have t80 : ¬ T (4 * m + 8) 0 := h.not_nx (4 * m + 6) 0 (by unfold D O; omega) t60
  have t90 : ¬ T (4 * m + 9) 0 := h.not_nx (4 * m + 8) 0 (by unfold D O; omega) t80
  have t110 : ¬ T (4 * m + 11) 0 := h.not_nx (4 * m + 9) 0 (by unfold D O; omega) t90
  have t111 : ¬ T (4 * m + 11) 1 := h.not_nx (4 * m + 11) 0 (by unfold D O; omega) t110
  have t31 : ¬ T (4 * m + 3) 1 := h.not_nx (4 * m + 3) 0 (by unfold D O; omega)
    (h.not_nx (4 * m + 1) 0 (by unfold D O; omega) (h.not_lt (by omega)))
  have t61 : ¬ T (4 * m + 6) 1 := h.not_nx (4 * m + 5) 1 (by unfold D O; omega)
    (h.not_nx (4 * m + 3) 1 (by unfold D O; omega) t31)
  have t81 : ¬ T (4 * m + 8) 1 := h.not_nx (4 * m + 6) 1 (by unfold D O; omega) t61
  have t91 : ¬ T (4 * m + 9) 1 := h.not_nx (4 * m + 7) 1 (by unfold D O; omega) t71
  have t101 : ¬ T (4 * m + 10) 1 := h.not_nx (4 * m + 9) 1 (by unfold D O; omega) t91
  have h1 := h0.oR (c' := 4 * m + 7) (by omega) (by unfold O; omega) (by omega)
    (fun t ht => Or.inr (by unfold PC; omega)) t71 (by unfold PC; omega)
  by_cases t70 : T (4 * m + 7) 0
  · have h2 := h1.vr (c' := 4 * m + 8) (by omega) (by unfold O; omega)
      (fun t ht => Or.inl (by obtain rfl : t = 0 := by omega
                              exact t70)) t81 (by unfold add PC; omega)
    have h3 := h2.oR (c' := 4 * m + 10) (by omega) (by unfold O; omega) (by omega)
      (fun t ht => Or.inr (by unfold add PC; omega)) t101 (by unfold add PC; omega)
    have h4 := h3.hl (c' := 4 * m + 9) (by omega) (by unfold O; omega) t91 (by unfold add PC; omega)
    have h5 := h4.oR (c' := 4 * m + 11) (by omega) (by unfold O; omega) (by omega)
      (fun t ht => Or.inr (by unfold add PC; omega)) t111 (by unfold add PC; omega)
    have h6 := h5.vu (r' := 0) (by omega) (by unfold O; omega) t110 (by unfold add PC; omega)
    have h7 := h6.ol (c' := 4 * m + 9) (by omega) (by unfold O; omega) (by omega) t90
      (by unfold add PC; omega)
    have h8 := h7.hl (c' := 4 * m + 8) (by omega) (by unfold O; omega) t80 (by unfold add PC; omega)
    have h9 := h8.ol (c' := 4 * m + 6) (by omega) (by unfold O; omega) (by omega) t60
      (by unfold add PC; omega)
    exact h9.vs (by unfold O; omega) (by omega) (Or.inl t70)
  · have h2 := h1.vu (r' := 0) (by omega) (by unfold O; omega) t70 (by unfold add PC; omega)
    by_cases t50 : T (4 * m + 5) 0
    · have h3 := h2.oR (c' := 4 * m + 9) (by omega) (by unfold O; omega) (by omega)
        (fun t ht => Or.inl (by obtain rfl : t = 4 * m + 5 := by omega
                                exact t50)) t90 (by unfold add PC; omega)
      have h4 := h3.hl (c' := 4 * m + 8) (by omega) (by unfold O; omega) t80
        (by unfold add PC; omega)
      have h5 := h4.ol (c' := 4 * m + 6) (by omega) (by unfold O; omega) (by omega) t60
        (by unfold add PC; omega)
      exact h5.vs (by unfold O; omega) (by omega) (Or.inr (by unfold add PC; omega))
    · have h3 := h2.ol (c' := 4 * m + 5) (by omega) (by unfold O; omega) (by omega) t50
        (by unfold add PC; omega)
      by_cases t40 : T (4 * m + 4) 0
      · exact h3.hs (by unfold O; omega)
          (fun t ht => Or.inl (by obtain rfl : t = 4 * m + 4 := by omega
                                  exact t40)) (Or.inr (by unfold add PC; omega))
      · have h4 := h3.hl (c' := 4 * m + 4) (by omega) (by unfold O; omega) t40
          (by unfold add PC; omega)
        have h5 := h4.oR (c' := 4 * m + 6) (by omega) (by unfold O; omega) (by omega)
          (fun t ht => Or.inr (by unfold add PC; omega)) t60 (by unfold add PC; omega)
        exact h5.vs (by unfold O; omega) (by omega) (Or.inr (by unfold add PC; omega))

def PE (m j x y : ℕ) : Prop :=
  (y = 0 ∧ x ≤ 4 * m + 3) ∨ (y = 1 ∧ x ≤ 4 * m + 6) ∨ (x = 4 * m + 5 ∧ y = 3) ∨
    (y = 2 ∧ (x = 0 ∨ x = 4 * j ∨ (4 * j + 2 ≤ x ∧ x ≤ 4 * m + 5 ∧ x ≠ 4 * m + 4)))

/-- `(4 m + 7, 1)` visited in the first phase. -/
lemma phaseE (h : Tr p (4 * m + 2) 0 T) (t71 : T (4 * m + 7) 1) :
    At2 p (4 * m + 2, 2) T (fun x y => (y = 0 ∧ x ≤ 4 * m + 3) ∨ (y = 1 ∧ x ≤ 4 * m + 6) ∨
      (x = 4 * m + 5 ∧ y = 3) ∨ (y = 2 ∧ (x = 0 ∨ x = 4 * m + 2 ∨ x = 4 * m + 3 ∨ x = 4 * m + 5)))
      := by
  have h0 := phaseC h
  have t70 : T (4 * m + 7) 0 := h.nx _ _ _ _ t71 (by unfold D O; omega)
  have t50 : T (4 * m + 5) 0 := h.nx _ _ _ _ t70 (by unfold D O; omega)
  have t40 : T (4 * m + 4) 0 := h.nx _ _ _ _ t50 (by unfold D O; omega)
  have t22 : ¬ T (4 * m + 2) 2 := fun hT => by
    have := h.inj _ _ _ _ (4 * m + 2) 0 hT t40 (by unfold D O; omega) (by unfold D O; omega)
    omega
  have t32 : ¬ T (4 * m + 3) 2 := h.not_nx (4 * m + 2) 2 (by unfold D O; omega) t22
  have t52 : ¬ T (4 * m + 5) 2 := fun hT => by
    have := h.inj _ _ _ _ (4 * m + 5) 0 hT t70 (by unfold D O; omega) (by unfold D O; omega)
    omega
  have t53 : ¬ T (4 * m + 5) 3 := h.not_nx (4 * m + 5) 2 (by unfold D O; omega) t52
  have h1 := h0.od (r' := 3) (by omega) (by unfold O; omega) (by omega)
    (fun t ht => Or.inr (by unfold PC; omega)) (Or.inl t71) t53 (by unfold PC; omega)
  have h2 := h1.vu (r' := 2) (by omega) (by unfold O; omega) t52 (by unfold add PC; omega)
  have h3 := h2.ol (c' := 4 * m + 3) (by omega) (by unfold O; omega)
    (fun t ht => Or.inl (by obtain rfl : t = 0 := by omega
                            exact t50)) t32 (by unfold add PC; omega)
  have h4 := h3.hl (c' := 4 * m + 2) (by omega) (by unfold O; omega) t22 (by unfold add PC; omega)
  exact h4.congr (fun x y => by unfold add PC; omega)

lemma phaseF (h : Tr p (4 * m + 2) 0 T) (t71 : T (4 * m + 7) 1) (k : ℕ) :
    ∀ j, 1 ≤ j → j + k = m → At2 p (4 * j, 2) T (PE m j) := by
  induction k with
  | zero =>
    intro j hj hjk
    obtain rfl : j = m := by omega
    have h1 := (phaseE h t71).ol (c' := 4 * j) (by omega) (by unfold O; omega)
      (fun t ht => Or.inr (by omega)) (h.not_lt (by omega)) (by omega)
    exact h1.congr (fun x y => by unfold add PE; omega)
  | succ k ih =>
    intro j hj hjk
    have h0 := ih (j + 1) (by omega) (by omega)
    have h1 := h0.vr (c' := 4 * j + 5) (by omega) (by unfold O; omega)
      (fun t ht => Or.inr (by unfold PE; omega)) (h.not_lt (by omega)) (by unfold PE; omega)
    have h2 := h1.ol (c' := 4 * j + 3) (by omega) (by unfold O; omega)
      (fun t ht => Or.inr (by unfold add PE; omega)) (h.not_lt (by omega)) (by unfold add PE; omega)
    have h3 := h2.hl (c' := 4 * j + 2) (by omega) (by unfold O; omega)
      (h.not_lt (by omega)) (by unfold add PE; omega)
    have h4 := h3.ol (c' := 4 * j) (by omega) (by unfold O; omega)
      (fun t ht => Or.inr (by unfold add PE; omega)) (h.not_lt (by omega)) (by unfold add PE; omega)
    exact h4.congr (fun x y => by unfold add PE; omega)

lemma caseB0 (h : Tr p (4 * m + 2) 0 T) (t71 : T (4 * m + 7) 1) (hm : m = 0) : ¬ Infinite p := by
  subst hm
  have h0 := phaseE h t71
  have t42 : ¬ T 4 2 := h.not_nx 4 1 (by unfold D O; omega)
    (h.not_nx 2 1 (by unfold D O; omega) (h.not_nx 1 1 (by unfold D O; omega)
      (h.not_lt (by omega))))
  have h1 := h0.oR (c' := 4) (by omega) (by unfold O; omega)
    (fun t ht => Or.inr (by omega)) (fun t ht => Or.inr (by omega)) t42 (by omega)
  exact h1.vs (by unfold O; omega) (fun t ht => Or.inr (by unfold add; omega))
    (Or.inr (by unfold add; omega))

set_option maxHeartbeats 2000000 in
lemma caseB (h : Tr p (4 * m + 2) 0 T) (t71 : T (4 * m + 7) 1) (hm : 1 ≤ m) : ¬ Infinite p := by
  have h0 := (phaseF h t71 (m - 1) 1 le_rfl (by omega)).mv (c₁ := 4) (by omega) rfl
  have nT : ∀ x y, x < 6 → ¬ T x y := fun x y hx => h.not_lt (by omega)
  have h1 := h0.vr (c' := 5) (by omega) (by unfold O; omega)
    (fun t ht => Or.inr (by unfold PE; omega)) (nT _ _ (by omega)) (by unfold PE; omega)
  have h2 := h1.ol (c' := 3) (by omega) (by unfold O; omega)
    (fun t ht => Or.inr (by unfold add PE; omega)) (nT _ _ (by omega)) (by unfold add PE; omega)
  have h3 := h2.hl (c' := 2) (by omega) (by unfold O; omega)
    (nT _ _ (by omega)) (by unfold add PE; omega)
  have h4 := h3.od (r' := 4) (by omega) (by unfold O; omega)
    (fun t ht => Or.inr (by unfold add PE; omega)) (fun t ht => Or.inr (by unfold add PE; omega))
    (Or.inr (by unfold add PE; omega)) (nT _ _ (by omega)) (by unfold add PE; omega)
  have h5 := h4.vu (r' := 3) (by omega) (by unfold O; omega)
    (nT _ _ (by omega)) (by unfold add PE; omega)
  have h6 := h5.ol (c' := 0) (by omega) (by unfold O; omega)
    (fun t ht => Or.inr (by unfold add PE; omega)) (nT _ _ (by omega)) (by unfold add PE; omega)
  have h7 := h6.hd (r' := 4) (by omega) (by unfold O; omega) (by omega)
    (nT _ _ (by omega)) (by unfold add PE; omega)
  have h8 := h7.od (r' := 6) (by omega) (by unfold O; omega)
    (fun t ht => Or.inr (by unfold add PE; omega)) (by omega)
    (Or.inr (by unfold add PE; omega)) (nT _ _ (by omega)) (by unfold add PE; omega)
  have h9 := h8.vu (r' := 5) (by omega) (by unfold O; omega)
    (nT _ _ (by omega)) (by unfold add PE; omega)
  have h10 := h9.oR (c' := 2) (by omega) (by unfold O; omega)
    (fun t ht => Or.inr (by unfold add PE; omega)) (by omega)
    (nT _ _ (by omega)) (by unfold add PE; omega)
  have h11 := h10.hl (c' := 1) (by omega) (by unfold O; omega)
    (nT _ _ (by omega)) (by unfold add PE; omega)
  have h12 := h11.ou (r' := 3) (by omega) (by unfold O; omega)
    (nT _ _ (by omega)) (by unfold add PE; omega)
  have h13 := h12.vu (r' := 2) (by omega) (by unfold O; omega)
    (nT _ _ (by omega)) (by unfold add PE; omega)
  have h14 := h13.od (r' := 4) (by omega) (by unfold O; omega)
    (fun t ht => Or.inr (by unfold add PE; omega)) (by omega)
    (Or.inr (by unfold add PE; omega)) (nT _ _ (by omega)) (by unfold add PE; omega)
  exact h14.hs (by unfold O; omega) (fun t ht => Or.inr (by unfold add PE; omega))
    (Or.inr (by unfold add PE; omega))

lemma endR (h : Tr p (4 * m + 2) 0 T) : ¬ Infinite p := by
  by_cases t71 : T (4 * m + 7) 1
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · exact caseB0 h t71 hm
    · exact caseB h t71 hm
  · exact caseA h t71

end

/-! ### The end `(0, 0)` -/

lemma run_zero : run (0, 0) 20 = none := by decide +kernel

lemma end00 {p : Square} {T : ℕ → ℕ → Prop} (h : Tr p 0 0 T) (hI : Infinite p) :
    T 1 0 ∧ ¬ T 3 0 := by
  constructor
  · rcases h.pE with rfl | ⟨x, y, hT, hD⟩
    · exfalso
      have := hI 20
      rw [squareAt, run_zero] at this
      simp at this
    · have : x = 1 ∧ y = 0 := by
        unfold D O at hD
        omega
      rw [← this.1, ← this.2]
      exact hT
  · intro t30
    have t10 : T 1 0 := h.nx _ _ _ _ t30 (by unfold D O; omega)
    have t20 : ¬ T 2 0 := h.not_fin (by unfold Term O; omega) (by omega)
    have h1 := h.at2.oR (c' := 2) rfl (by unfold O; omega) (by omega) (by omega) t20 (by omega)
    exact h1.vs (by unfold O; omega) (by omega) (Or.inl t30) hI

lemma row0 {p : Square} {T : ℕ → ℕ → Prop} (h : Tr p 0 0 T) (t30 : ¬ T 3 0) (x : ℕ) :
    2 ≤ x → ¬ T x 0 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx hT
    by_cases h3 : x = 3
    · exact t30 (h3 ▸ hT)
    rcases D_or_Term x 0 with ht | ⟨c', r', hD⟩
    · have := h.fin x 0 hT ht
      omega
    · have h1 := h.nx _ _ _ _ hT hD
      have h2 := D_lt hD
      have hr : r' = 0 := by omega
      subst hr
      have h4 : 2 ≤ c' := by
        unfold D O at hD
        omega
      exact ih c' (by omega) h4 h1

end OMA.A324274

open OMA.S_oeis_a324274 OMA.A324274 in
theorem OMA.solution : type_of% @OMA.S_oeis_a324274.main := by
  have hpos : ∀ n, squareAt (1, 0) n = some (pos n, 0) := fun n => by
    have := top_pos start_top n
    rwa [Nat.zero_add] at this
  refine ⟨fun n => by rw [hpos]; rfl, fun p hI => ?_⟩
  obtain ⟨a, b, T, h⟩ := exists_Tr p
  rcases Term_cases h.term with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, k, rfl⟩ | ⟨rfl, m, rfl⟩
  · obtain ⟨t10, t30⟩ := end00 h hI
    obtain ⟨t, h1, h2⟩ := h.time 1 0 t10
    have hr := row0 h t30
    refine ⟨t, h1.sq, fun n hn x hx => ?_, fun n => ?_⟩
    · obtain ⟨u, v, h3, h4, h5⟩ := h2 n hn
      rw [h3, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact hr u (by omega) h4
    · rw [hpos]
      refine top_pos (h1.weaken (fun _ _ h => h) (fun u v hu => ?_)) n
      rcases Nat.eq_zero_or_pos v with rfl | hv
      · rcases hu.2 with h6 | h6
        · exact absurd hu.1 (hr u (by omega))
        · exact Or.inr h6.1
      · exact Or.inl hv
  · exact absurd hI (end01 h)
  · exact absurd hI (end11 h)
  · exact absurd hI (endG h)
  · exact absurd hI (endR h)
