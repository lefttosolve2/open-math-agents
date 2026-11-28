import OMAStatements.S_oeis_a233162
import Mathlib

/-!
# Proof of OEIS A233162

Credit: @VestigeClub
-/

namespace OMA.P_oeis_a233162

open OMA.S_oeis_a233162 PowerSeries Finset

/-- Pair index `min(v, 7 - v) ∈ Fin 4` of a color `v ∈ Fin 8`. -/
def pairOf (v : Fin 8) : Fin 4 :=
  ⟨min v.val (7 - v.val), by omega⟩

lemma clash_iff_pairOf (u v : Fin 8) : clash u v ↔ pairOf u = pairOf v := by
  unfold clash pairOf
  fin_cases u <;> fin_cases v <;> decide

/-- 1D validity of a length-`n` word `w : Fin n → Fin 8`. -/
def valid1D {n : ℕ} (w : Fin n → Fin 8) : Prop :=
  (∀ i₁ i₂ : Fin n, i₂.val = i₁.val + 1 → ¬ clash (w i₁) (w i₂)) ∧
  (∀ i : Fin n, i.val = 0 → w i = 0) ∧
  (∀ i : Fin n, (w i = 2 ∨ w i = 3 ∨ w i = 4 ∨ w i = 5 ∨ w i = 6) →
    ∃ i' : Fin n, i'.val < i.val ∧ w i' = 1) ∧
  (∀ i : Fin n, (w i = 3 ∨ w i = 4 ∨ w i = 5) →
    ∃ i' : Fin n, i'.val < i.val ∧ w i' = 2) ∧
  (∀ i : Fin n, w i = 4 →
    ∃ i' : Fin n, i'.val < i.val ∧ w i' = 3)

instance {n : ℕ} (w : Fin n → Fin 8) : Decidable (valid1D w) := by
  unfold valid1D; infer_instance

/-- The 2D `n × 1` condition is equivalent to `valid1D` via `w i = x i 0`. -/
lemma a_eq_card_valid1D (n : ℕ) :
    a n = ((Finset.univ : Finset (Fin n → Fin 8)).filter valid1D).card := by
  unfold a
  refine Finset.card_bij (fun x _ i => x i 0) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rcases hx with ⟨⟨_, hv, _, _⟩, h0, h1, h2, h3⟩
    refine ⟨fun i₁ i₂ h => hv i₁ i₂ 0 h, fun i hi => h0 i 0 hi rfl, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨i', j', hlt, hx1⟩ := h1 i 0 hi
      have hj' : j' = 0 := Subsingleton.elim j' 0
      subst hj'
      rcases hlt with hlt | ⟨_, hlt⟩
      · exact ⟨i', hlt, hx1⟩
      · omega
    · intro i hi
      obtain ⟨i', j', hlt, hx2⟩ := h2 i 0 hi
      have hj' : j' = 0 := Subsingleton.elim j' 0
      subst hj'
      rcases hlt with hlt | ⟨_, hlt⟩
      · exact ⟨i', hlt, hx2⟩
      · omega
    · intro i hi
      obtain ⟨i', j', hlt, hx3⟩ := h3 i 0 hi
      have hj' : j' = 0 := Subsingleton.elim j' 0
      subst hj'
      rcases hlt with hlt | ⟨_, hlt⟩
      · exact ⟨i', hlt, hx3⟩
      · omega
  · intro x₁ _ x₂ _ h
    funext i j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact congrFun h i
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    refine ⟨fun i _ => w i, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    rcases hw with ⟨hv, h0, h1, h2, h3⟩
    refine ⟨⟨?_, fun i₁ i₂ _ h => hv i₁ i₂ h, ?_, ?_⟩,
      fun i _ hi _ => h0 i hi, ?_, ?_, ?_⟩
    · intro _ j₁ j₂ h; omega
    · intro _ _ j₁ j₂ _ h; omega
    · intro _ _ j₁ j₂ _ h; omega
    · intro i _ hi
      obtain ⟨i', hlt, hw1⟩ := h1 i hi
      exact ⟨i', 0, Or.inl hlt, hw1⟩
    · intro i _ hi
      obtain ⟨i', hlt, hw2⟩ := h2 i hi
      exact ⟨i', 0, Or.inl hlt, hw2⟩
    · intro i _ hi
      obtain ⟨i', hlt, hw3⟩ := h3 i hi
      exact ⟨i', 0, Or.inl hlt, hw3⟩

/-- Number of pairs seen minus 1: 0 means only `{0,7}`, 1 means `{0,7},{1,6}`, etc. -/
def stateOf {n : ℕ} (w : Fin n → Fin 8) : Fin 4 :=
  if ∃ i, w i = 3 then 3
  else if ∃ i, w i = 2 then 2
  else if ∃ i, w i = 1 then 1
  else 0

/-- Next-element canonicality condition given current state `s`. -/
def okNext (s : Fin 4) (v : Fin 8) : Prop :=
  (s.val = 0 ∧ (v = 0 ∨ v = 1 ∨ v = 7)) ∨
  (s.val = 1 ∧ (v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 6 ∨ v = 7)) ∨
  (s.val = 2 ∧ v ≠ 4) ∨
  s.val = 3

instance (s : Fin 4) (v : Fin 8) : Decidable (okNext s v) := by
  unfold okNext; infer_instance

/-- Next state when appending `v` to a valid word in state `s`. -/
def nextState (s : Fin 4) (v : Fin 8) : Fin 4 :=
  match s with
  | ⟨0, _⟩ => if v = 1 then 1 else 0
  | ⟨1, _⟩ => if v = 2 then 2 else 1
  | ⟨2, _⟩ => if v = 3 then 3 else 2
  | ⟨3, _⟩ => 3

/-- Valid words of length `n` in state `s`. -/
def S (n : ℕ) (s : Fin 4) : Finset (Fin n → Fin 8) :=
  Finset.univ.filter (fun w => valid1D w ∧ stateOf w = s)

lemma a_eq_sum_S (n : ℕ) :
    a n = (S n 0).card + (S n 1).card + (S n 2).card + (S n 3).card := by
  rw [a_eq_card_valid1D]
  have hpart : (Finset.univ : Finset (Fin n → Fin 8)).filter valid1D =
      (Finset.univ : Finset (Fin 4)).biUnion (S n) := by
    ext w
    simp [S, mem_biUnion]
  rw [hpart, Finset.card_biUnion]
  · simp [Fin.sum_univ_four, add_assoc]
  · intro s₁ _ s₂ _ hne
    change Disjoint (S n s₁) (S n s₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [S, mem_filter] at hw₁ hw₂
    exact hne (hw₁.2.2.symm.trans hw₂.2.2)

lemma valid1D_has2_of_has3 {n : ℕ} {w : Fin n → Fin 8} (hw : valid1D w)
    (h3 : ∃ i, w i = 3) : ∃ i, w i = 2 := by
  obtain ⟨i, hi⟩ := h3
  obtain ⟨i', _, hi'⟩ := hw.2.2.2.1 i (Or.inl hi)
  exact ⟨i', hi'⟩

lemma valid1D_has1_of_has2 {n : ℕ} {w : Fin n → Fin 8} (hw : valid1D w)
    (h2 : ∃ i, w i = 2) : ∃ i, w i = 1 := by
  obtain ⟨i, hi⟩ := h2
  obtain ⟨i', _, hi'⟩ := hw.2.2.1 i (Or.inl hi)
  exact ⟨i', hi'⟩

lemma pairOf_le_stateOf {n : ℕ} {w : Fin n → Fin 8} (hw : valid1D w) (i : Fin n) :
    (pairOf (w i)).val ≤ (stateOf w).val := by
  unfold stateOf
  split_ifs with h3 h2 h1
  · exact Nat.le_of_lt_succ (pairOf (w i)).isLt
  · by_contra hgt
    have h4 : w i = 3 ∨ w i = 4 := by
      have hp : (pairOf (w i)).val = 3 := by omega
      generalize hwi : w i = c at hp ⊢
      unfold pairOf at hp
      fin_cases c <;> simp_all
    rcases h4 with hwi | hwi
    · exact h3 ⟨i, hwi⟩
    · obtain ⟨i', _, hi'⟩ := hw.2.2.2.2 i hwi
      exact h3 ⟨i', hi'⟩
  · by_contra hgt
    have h4 : w i = 2 ∨ w i = 3 ∨ w i = 4 ∨ w i = 5 := by
      have hp : (pairOf (w i)).val ≥ 2 := by omega
      generalize hwi : w i = c at hp ⊢
      unfold pairOf at hp
      fin_cases c <;> simp_all
    rcases h4 with hwi | hwi | hwi | hwi
    · exact h2 ⟨i, hwi⟩
    · exact h3 ⟨i, hwi⟩
    · obtain ⟨i', _, hi'⟩ := hw.2.2.2.2 i hwi
      exact h3 ⟨i', hi'⟩
    · obtain ⟨i', _, hi'⟩ := hw.2.2.2.1 i (Or.inr (Or.inr hwi))
      exact h2 ⟨i', hi'⟩
  · by_contra hgt
    have h4 : w i = 1 ∨ w i = 2 ∨ w i = 3 ∨ w i = 4 ∨ w i = 5 ∨ w i = 6 := by
      have hp : (pairOf (w i)).val ≥ 1 := by omega
      generalize hwi : w i = c at hp ⊢
      unfold pairOf at hp
      fin_cases c <;> simp_all
    rcases h4 with hwi | hwi
    · exact h1 ⟨i, hwi⟩
    · obtain ⟨i', _, hi'⟩ := hw.2.2.1 i hwi
      exact h1 ⟨i', hi'⟩

lemma valid1D_snoc_iff {m : ℕ} (u : Fin (m + 1) → Fin 8) (v : Fin 8) :
    valid1D (Fin.snoc u v) ↔ valid1D u ∧ ¬ clash (u (Fin.last m)) v ∧ okNext (stateOf u) v := by
  have hcast : ∀ j : Fin (m + 1), Fin.snoc (α := fun _ => Fin 8) u v j.castSucc = u j :=
    fun j => by simp [Fin.snoc_castSucc]
  have hlast : Fin.snoc (α := fun _ => Fin 8) u v (Fin.last (m + 1)) = v := by
    simp [Fin.snoc_last]
  constructor
  · intro h
    rcases h with ⟨hv, h0, h1, h2, h3⟩
    have hu : valid1D u := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i₁ i₂ hstep
        have := hv i₁.castSucc i₂.castSucc (by simpa using hstep)
        simpa [hcast] using this
      · intro i hi
        have := h0 i.castSucc (by simpa using hi)
        simpa [hcast] using this
      · intro i hi
        obtain ⟨i', hlt, hi'⟩ := h1 i.castSucc (by simpa [hcast] using hi)
        have hi'lt : i'.val < m + 1 := lt_trans hlt i.isLt
        refine ⟨⟨i'.val, hi'lt⟩, hlt, ?_⟩
        have heq : (⟨i'.val, hi'lt⟩ : Fin (m + 1)).castSucc = i' := Fin.ext rfl
        rw [← hcast ⟨i'.val, hi'lt⟩, heq]
        exact hi'
      · intro i hi
        obtain ⟨i', hlt, hi'⟩ := h2 i.castSucc (by simpa [hcast] using hi)
        have hi'lt : i'.val < m + 1 := lt_trans hlt i.isLt
        refine ⟨⟨i'.val, hi'lt⟩, hlt, ?_⟩
        have heq : (⟨i'.val, hi'lt⟩ : Fin (m + 1)).castSucc = i' := Fin.ext rfl
        rw [← hcast ⟨i'.val, hi'lt⟩, heq]
        exact hi'
      · intro i hi
        obtain ⟨i', hlt, hi'⟩ := h3 i.castSucc (by simpa [hcast] using hi)
        have hi'lt : i'.val < m + 1 := lt_trans hlt i.isLt
        refine ⟨⟨i'.val, hi'lt⟩, hlt, ?_⟩
        have heq : (⟨i'.val, hi'lt⟩ : Fin (m + 1)).castSucc = i' := Fin.ext rfl
        rw [← hcast ⟨i'.val, hi'lt⟩, heq]
        exact hi'
    refine ⟨hu, ?_, ?_⟩
    · have := hv (Fin.last m).castSucc (Fin.last (m + 1)) (by simp [Fin.last])
      simpa [hcast, hlast] using this
    · have h1last : (v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6) → ∃ i : Fin (m + 1), u i = 1 := by
        intro hvv
        obtain ⟨i', hlt, hi'⟩ := h1 (Fin.last (m + 1)) (by simpa [hlast] using hvv)
        have hi'lt : i'.val < m + 1 := by simpa [Fin.last] using hlt
        refine ⟨⟨i'.val, hi'lt⟩, ?_⟩
        have heq : (⟨i'.val, hi'lt⟩ : Fin (m + 1)).castSucc = i' := Fin.ext rfl
        rw [← hcast ⟨i'.val, hi'lt⟩, heq]
        exact hi'
      have h2last : (v = 3 ∨ v = 4 ∨ v = 5) → ∃ i : Fin (m + 1), u i = 2 := by
        intro hvv
        obtain ⟨i', hlt, hi'⟩ := h2 (Fin.last (m + 1)) (by simpa [hlast] using hvv)
        have hi'lt : i'.val < m + 1 := by simpa [Fin.last] using hlt
        refine ⟨⟨i'.val, hi'lt⟩, ?_⟩
        have heq : (⟨i'.val, hi'lt⟩ : Fin (m + 1)).castSucc = i' := Fin.ext rfl
        rw [← hcast ⟨i'.val, hi'lt⟩, heq]
        exact hi'
      have h3last : v = 4 → ∃ i : Fin (m + 1), u i = 3 := by
        intro hvv
        obtain ⟨i', hlt, hi'⟩ := h3 (Fin.last (m + 1)) (by simpa [hlast] using hvv)
        have hi'lt : i'.val < m + 1 := by simpa [Fin.last] using hlt
        refine ⟨⟨i'.val, hi'lt⟩, ?_⟩
        have heq : (⟨i'.val, hi'lt⟩ : Fin (m + 1)).castSucc = i' := Fin.ext rfl
        rw [← hcast ⟨i'.val, hi'lt⟩, heq]
        exact hi'
      unfold stateOf
      split_ifs with hs3 hs2 hs1
      · simp [okNext]
      · simp only [okNext, Fin.val_two, OfNat.ofNat_ne_zero, false_and, Nat.reduceEqDiff, or_false,
          true_and, false_or]
        intro hv4; exact hs3 (h3last hv4)
      · simp only [okNext, Fin.val_one, one_ne_zero, false_and, true_and, Nat.reduceEqDiff,
          or_false, false_or]
        fin_cases v <;> simp_all
      · simp only [okNext, Fin.val_zero, true_and, Nat.zero_ne_one, false_and, Nat.reduceEqDiff,
          or_false]
        fin_cases v <;> simp_all
  · rintro ⟨hu, hnc, hok⟩
    rcases hu with ⟨hv, h0, h1, h2, h3⟩
    have hufull : valid1D u := ⟨hv, h0, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ hstep
      induction i₂ using Fin.lastCases with
      | last =>
        have hi₁ : i₁ = (Fin.last m).castSucc := by
          ext; simp [Fin.last] at hstep ⊢; omega
        subst hi₁
        simpa [hcast, hlast] using hnc
      | cast j₂ =>
        induction i₁ using Fin.lastCases with
        | last => simp [Fin.last] at hstep; omega
        | cast j₁ => simpa [hcast] using hv j₁ j₂ (by simpa using hstep)
    · intro i hi
      induction i using Fin.lastCases with
      | last => simp [Fin.last] at hi
      | cast j => simpa [hcast] using h0 j (by simpa using hi)
    · intro i hi
      induction i using Fin.lastCases with
      | last =>
        rw [hlast] at hi
        have hex1 : ∃ k : Fin (m + 1), u k = 1 := by
          unfold stateOf at hok
          split_ifs at hok with hs3 hs2 hs1
          · exact valid1D_has1_of_has2 hufull (valid1D_has2_of_has3 hufull hs3)
          · exact valid1D_has1_of_has2 hufull hs2
          · exact hs1
          · exfalso; simp [okNext] at hok; fin_cases v <;> simp_all
        obtain ⟨k, hk⟩ := hex1
        exact ⟨k.castSucc, by simp [Fin.last]; omega, by simpa [hcast] using hk⟩
      | cast j =>
        rw [hcast] at hi
        obtain ⟨k, hlt, hk⟩ := h1 j hi
        exact ⟨k.castSucc, by simpa using hlt, by simpa [hcast] using hk⟩
    · intro i hi
      induction i using Fin.lastCases with
      | last =>
        rw [hlast] at hi
        have hex2 : ∃ k : Fin (m + 1), u k = 2 := by
          unfold stateOf at hok
          split_ifs at hok with hs3 hs2 hs1
          · exact valid1D_has2_of_has3 hufull hs3
          · exact hs2
          · exfalso; simp [okNext] at hok; fin_cases v <;> simp_all
          · exfalso; simp [okNext] at hok; fin_cases v <;> simp_all
        obtain ⟨k, hk⟩ := hex2
        exact ⟨k.castSucc, by simp [Fin.last]; omega, by simpa [hcast] using hk⟩
      | cast j =>
        rw [hcast] at hi
        obtain ⟨k, hlt, hk⟩ := h2 j hi
        exact ⟨k.castSucc, by simpa using hlt, by simpa [hcast] using hk⟩
    · intro i hi
      induction i using Fin.lastCases with
      | last =>
        rw [hlast] at hi
        have hex3 : ∃ k : Fin (m + 1), u k = 3 := by
          unfold stateOf at hok
          split_ifs at hok with hs3 hs2 hs1
          · exact hs3
          · exfalso; simp [okNext] at hok; fin_cases v <;> simp_all
          · exfalso; simp [okNext] at hok; fin_cases v <;> simp_all
          · exfalso; simp [okNext] at hok; fin_cases v <;> simp_all
        obtain ⟨k, hk⟩ := hex3
        exact ⟨k.castSucc, by simp [Fin.last]; omega, by simpa [hcast] using hk⟩
      | cast j =>
        rw [hcast] at hi
        obtain ⟨k, hlt, hk⟩ := h3 j hi
        exact ⟨k.castSucc, by simpa using hlt, by simpa [hcast] using hk⟩

lemma stateOf_snoc {m : ℕ} {u : Fin (m + 1) → Fin 8} {v : Fin 8}
    (hok : okNext (stateOf u) v) :
    stateOf (Fin.snoc u v) = nextState (stateOf u) v := by
  have hcast : ∀ j : Fin (m + 1), Fin.snoc (α := fun _ => Fin 8) u v j.castSucc = u j :=
    fun j => by simp [Fin.snoc_castSucc]
  have hlast : Fin.snoc (α := fun _ => Fin 8) u v (Fin.last (m + 1)) = v := by
    simp [Fin.snoc_last]
  have hex_snoc : ∀ c : Fin 8, (∃ i : Fin (m + 2), Fin.snoc (α := fun _ => Fin 8) u v i = c) ↔
      (∃ i : Fin (m + 1), u i = c) ∨ v = c := by
    intro c
    constructor
    · rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => exact Or.inr (by simpa [hlast] using hi)
      | cast j => exact Or.inl ⟨j, by simpa [hcast] using hi⟩
    · rintro (⟨i, hi⟩ | rfl)
      · exact ⟨i.castSucc, by simpa [hcast] using hi⟩
      · exact ⟨Fin.last (m + 1), hlast⟩
  unfold stateOf at hok ⊢
  simp only [hex_snoc]
  split_ifs at hok ⊢ with hs3 hs2 hs1 <;> unfold nextState <;> simp_all [okNext]

/-- Fiber counts for valid extensions of a word with last color `x` and state `s`. -/
def transCount (s t : Fin 4) : ℕ :=
  if s.val = 0 ∧ t.val = 1 then 1
  else if s.val = 1 ∧ t.val = 1 then 2
  else if s.val = 1 ∧ t.val = 2 then 1
  else if s.val = 2 ∧ t.val = 2 then 4
  else if s.val = 2 ∧ t.val = 3 then 1
  else if s.val = 3 ∧ t.val = 3 then 6
  else 0

lemma fiber_card (s t : Fin 4) (x : Fin 8) (hx : (pairOf x).val ≤ s.val) :
    ((Finset.univ : Finset (Fin 8)).filter
      (fun v => ¬ clash x v ∧ okNext s v ∧ nextState s v = t)).card = transCount s t := by
  have hcl : ∀ v : Fin 8, ¬ clash x v ↔ pairOf v ≠ pairOf x := fun v => by
    rw [clash_iff_pairOf, ne_comm]
  have hpx : pairOf x = 0 ∨ pairOf x = 1 ∨ pairOf x = 2 ∨ pairOf x = 3 := by
    have := (pairOf x).isLt; omega
  have hpair : ∀ v : Fin 8,
      (pairOf v = 0 ↔ v = 0 ∨ v = 7) ∧
      (pairOf v = 1 ↔ v = 1 ∨ v = 6) ∧
      (pairOf v = 2 ↔ v = 2 ∨ v = 5) ∧
      (pairOf v = 3 ↔ v = 3 ∨ v = 4) := by
    intro v; fin_cases v <;> decide
  have hfin8 : ∀ (P : Fin 8 → Prop) [DecidablePred P] (S : Finset (Fin 8)),
      (∀ v : Fin 8, P v ↔ v ∈ S) → ((Finset.univ : Finset (Fin 8)).filter P).card = S.card := by
    intro P _ S hS
    congr 1; ext v; simp [hS]
  have hval : ∀ v : Fin 8, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by
    intro v; fin_cases v <;> simp
  match s with
  | ⟨0, _⟩ =>
    have hpx0 : pairOf x = 0 := by ext; simp at hx ⊢; omega
    match t with
    | ⟨1, _⟩ =>
      rw [hfin8 _ {1} (fun v => by
        rw [hcl, hpx0]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [pairOf, okNext, nextState])]
      rfl
    | ⟨0, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      rw [hfin8 _ ∅ (fun v => by
        rw [hcl, hpx0]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [pairOf, okNext, nextState])]
      rfl
  | ⟨1, _⟩ =>
    have hpx01 : pairOf x = 0 ∨ pairOf x = 1 := by
      rcases hpx with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [h] at hx; simp at hx
      · rw [h] at hx; simp at hx
    match t with
    | ⟨1, _⟩ =>
      rcases hpx01 with hpx0 | hpx1
      · rw [hfin8 _ {1, 6} (fun v => by
          rw [hcl, hpx0]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        simp [transCount]
      · rw [hfin8 _ {0, 7} (fun v => by
          rw [hcl, hpx1]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        simp [transCount]
    | ⟨2, _⟩ =>
      rcases hpx01 with hpx0 | hpx1
      · rw [hfin8 _ {2} (fun v => by
          rw [hcl, hpx0]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
      · rw [hfin8 _ {2} (fun v => by
          rw [hcl, hpx1]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
    | ⟨0, _⟩ | ⟨3, _⟩ =>
      rcases hpx01 with hpx0 | hpx1
      · rw [hfin8 _ ∅ (fun v => by
          rw [hcl, hpx0]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
      · rw [hfin8 _ ∅ (fun v => by
          rw [hcl, hpx1]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
  | ⟨2, _⟩ =>
    have hpx012 : pairOf x = 0 ∨ pairOf x = 1 ∨ pairOf x = 2 := by
      rcases hpx with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · rw [h] at hx; simp at hx
    match t with
    | ⟨2, _⟩ =>
      rcases hpx012 with hpx0 | hpx1 | hpx2
      · rw [hfin8 _ {1, 2, 5, 6} (fun v => by
          rw [hcl, hpx0]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        simp [transCount]
      · rw [hfin8 _ {0, 2, 5, 7} (fun v => by
          rw [hcl, hpx1]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        simp [transCount]
      · rw [hfin8 _ {0, 1, 6, 7} (fun v => by
          rw [hcl, hpx2]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        simp [transCount]
    | ⟨3, _⟩ =>
      rcases hpx012 with hpx0 | hpx1 | hpx2
      · rw [hfin8 _ {3} (fun v => by
          rw [hcl, hpx0]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
      · rw [hfin8 _ {3} (fun v => by
          rw [hcl, hpx1]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
      · rw [hfin8 _ {3} (fun v => by
          rw [hcl, hpx2]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
    | ⟨0, _⟩ | ⟨1, _⟩ =>
      rcases hpx012 with hpx0 | hpx1 | hpx2
      · rw [hfin8 _ ∅ (fun v => by
          rw [hcl, hpx0]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
      · rw [hfin8 _ ∅ (fun v => by
          rw [hcl, hpx1]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
      · rw [hfin8 _ ∅ (fun v => by
          rw [hcl, hpx2]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        rfl
  | ⟨3, _⟩ =>
    match t with
    | ⟨3, _⟩ =>
      rcases hpx with hpx0 | hpx1 | hpx2 | hpx3
      · rw [hfin8 _ {1, 2, 3, 4, 5, 6} (fun v => by
          rw [hcl, hpx0]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        simp [transCount]
      · rw [hfin8 _ {0, 2, 3, 4, 5, 7} (fun v => by
          rw [hcl, hpx1]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        simp [transCount]
      · rw [hfin8 _ {0, 1, 3, 4, 6, 7} (fun v => by
          rw [hcl, hpx2]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        simp [transCount]
      · rw [hfin8 _ {0, 1, 2, 5, 6, 7} (fun v => by
          rw [hcl, hpx3]; rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [pairOf, okNext, nextState])]
        simp [transCount]
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      rw [hfin8 _ ∅ (fun v => by
        rcases hval v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [okNext, nextState])]
      rfl

lemma card_S_succ (m : ℕ) (t : Fin 4) :
    (S (m + 2) t).card =
      ∑ s : Fin 4, (S (m + 1) s).card * transCount s t := by
  let P := (Finset.univ : Finset (Fin 4)).sigma (fun s =>
    (S (m + 1) s).sigma (fun u =>
      (Finset.univ : Finset (Fin 8)).filter
        (fun v => ¬ clash (u (Fin.last m)) v ∧ okNext s v ∧ nextState s v = t)))
  have hcard : (S (m + 2) t).card = P.card := by
    refine Finset.card_bij
      (fun w _ => ⟨stateOf (Fin.init w), ⟨Fin.init w, w (Fin.last (m + 1))⟩⟩)
      ?_ ?_ ?_
    · intro w hw
      simp only [S, mem_filter, mem_univ, true_and] at hw
      have hsnoc : Fin.snoc (Fin.init w) (w (Fin.last (m + 1))) = w := Fin.snoc_init_self w
      have hval : valid1D (Fin.snoc (Fin.init w) (w (Fin.last (m + 1)))) := by
        rw [hsnoc]; exact hw.1
      obtain ⟨hu, hnc, hok⟩ := (valid1D_snoc_iff _ _).mp hval
      have hst : nextState (stateOf (Fin.init w)) (w (Fin.last (m + 1))) = t := by
        rw [← stateOf_snoc hok, hsnoc, hw.2]
      simp [P, S, hu, hnc, hok, hst]
    · intro w₁ _ w₂ _ h
      have h1 : Fin.init w₁ = Fin.init w₂ := by
        have := congrArg (fun p => p.2.1) h
        exact this
      have h2 : w₁ (Fin.last (m + 1)) = w₂ (Fin.last (m + 1)) := by
        have := congrArg (fun p => p.2.2) h
        exact this
      rw [← Fin.snoc_init_self w₁, ← Fin.snoc_init_self w₂, h1, h2]
    · intro p hp
      rcases p with ⟨s, u, v⟩
      simp only [P, mem_sigma, mem_univ, S, mem_filter, true_and] at hp
      rcases hp with ⟨⟨hu, rfl⟩, hnc, hok, hst⟩
      refine ⟨Fin.snoc u v, ?_, ?_⟩
      · simp only [S, mem_filter, mem_univ, true_and]
        exact ⟨(valid1D_snoc_iff u v).mpr ⟨hu, hnc, hok⟩, by rw [stateOf_snoc hok, hst]⟩
      · simp [Fin.init_snoc, Fin.snoc_last]
  rw [hcard]
  simp only [P, Finset.card_sigma]
  refine Finset.sum_congr rfl ?_
  intro s _
  have hsum : ∑ u ∈ S (m + 1) s,
      ((Finset.univ : Finset (Fin 8)).filter
        (fun v => ¬ clash (u (Fin.last m)) v ∧ okNext s v ∧ nextState s v = t)).card =
      ∑ _u ∈ S (m + 1) s, transCount s t := by
    refine Finset.sum_congr rfl ?_
    intro u hu
    simp only [S, mem_filter, mem_univ, true_and] at hu
    have hle : (pairOf (u (Fin.last m))).val ≤ s.val := by
      rw [← hu.2]
      exact pairOf_le_stateOf hu.1 (Fin.last m)
    exact fiber_card s t (u (Fin.last m)) hle
  rw [hsum, Finset.sum_const, smul_eq_mul]

lemma S_one_cards :
    (S 1 0).card = 1 ∧ (S 1 1).card = 0 ∧ (S 1 2).card = 0 ∧ (S 1 3).card = 0 := by
  have hvalid : ∀ w : Fin 1 → Fin 8, valid1D w ↔ w = fun _ => 0 := by
    intro w
    constructor
    · intro hw
      funext i
      have hi : i.val = 0 := by omega
      exact hw.2.1 i hi
    · rintro rfl
      refine ⟨?_, fun _ _ => rfl, ?_, ?_, ?_⟩
      · intro i₁ i₂ h; omega
      · intro _ h; simp at h
      · intro _ h; simp at h
      · intro _ h; simp at h
  have hst0 : stateOf (fun _ : Fin 1 => (0 : Fin 8)) = 0 := by
    unfold stateOf; simp
  have hs0 : S 1 0 = {fun _ => 0} := by
    ext w; simp only [S, mem_filter, mem_univ, true_and, mem_singleton, hvalid]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]; exact hst0⟩⟩
  have hs1 : S 1 1 = ∅ := by
    ext w; simp [S, hvalid]; rintro rfl; simp [hst0]
  have hs2 : S 1 2 = ∅ := by
    ext w; simp [S, hvalid]; rintro rfl; simp [hst0]
  have hs3 : S 1 3 = ∅ := by
    ext w; simp [S, hvalid]; rintro rfl; simp [hst0]
  simp [hs0, hs1, hs2, hs3]

lemma S_step (m : ℕ) :
    (S (m + 2) 0).card = 0 ∧
    (S (m + 2) 1).card = (S (m + 1) 0).card + 2 * (S (m + 1) 1).card ∧
    (S (m + 2) 2).card = (S (m + 1) 1).card + 4 * (S (m + 1) 2).card ∧
    (S (m + 2) 3).card = (S (m + 1) 2).card + 6 * (S (m + 1) 3).card := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [card_S_succ, Fin.sum_univ_four]
    simp [transCount]
    try ring

lemma S_closed (k : ℕ) :
    ((S (k + 2) 0).card : ℚ) = 0 ∧
    ((S (k + 2) 1).card : ℚ) = 2 ^ k ∧
    ((S (k + 2) 2).card : ℚ) = (4 ^ k - 2 ^ k) / 2 ∧
    ((S (k + 2) 3).card : ℚ) = (6 ^ k - 2 * 4 ^ k + 2 ^ k) / 8 := by
  induction k with
  | zero =>
    obtain ⟨h0, h1, h2, h3⟩ := S_one_cards
    obtain ⟨s0, s1, s2, s3⟩ := S_step 0
    simp [s0, s1, s2, s3, h0, h1, h2, h3]
    norm_num
  | succ k ih =>
    obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
    obtain ⟨s0, s1, s2, s3⟩ := S_step (k + 1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [s0]
    · have : ((S (k + 3) 1).card : ℚ) = ((S (k + 2) 0).card : ℚ) + 2 * ((S (k + 2) 1).card : ℚ) := by
        exact_mod_cast s1
      rw [this, ih0, ih1]; ring
    · have : ((S (k + 3) 2).card : ℚ) = ((S (k + 2) 1).card : ℚ) + 4 * ((S (k + 2) 2).card : ℚ) := by
        exact_mod_cast s2
      rw [this, ih1, ih2]; ring
    · have : ((S (k + 3) 3).card : ℚ) = ((S (k + 2) 2).card : ℚ) + 6 * ((S (k + 2) 3).card : ℚ) := by
        exact_mod_cast s3
      rw [this, ih2, ih3]; ring

lemma a_closed_form (n : ℕ) (hn : 1 < n) :
    (a n : ℚ) = ((2 : ℚ) ^ ((n : ℤ) - 6) * (90 + 9 * 2 ^ n + 2 * 3 ^ n)) / 9 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hsum : (a (k + 2) : ℚ) =
      ((S (k + 2) 0).card : ℚ) + ((S (k + 2) 1).card : ℚ) +
      ((S (k + 2) 2).card : ℚ) + ((S (k + 2) 3).card : ℚ) := by
    exact_mod_cast a_eq_sum_S (k + 2)
  obtain ⟨c0, c1, c2, c3⟩ := S_closed k
  rw [hsum, c0, c1, c2, c3]
  have hz : (2 : ℚ) ^ (((k + 2 : ℕ) : ℤ) - 6) = (2 : ℚ) ^ k / 16 := by
    have h1 : (((k + 2 : ℕ) : ℤ) - 6) = (k : ℤ) - 4 := by push_cast; ring
    rw [h1, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]
    norm_num
  rw [hz]
  have h4 : (4 : ℚ) ^ k = (2 : ℚ) ^ k * (2 : ℚ) ^ k := by rw [← mul_pow]; norm_num
  have h6 : (6 : ℚ) ^ k = (2 : ℚ) ^ k * (3 : ℚ) ^ k := by rw [← mul_pow]; norm_num
  rw [h4, h6]
  ring

-- Control lemmas matching the OEIS A233162 data: 1, 1, 3, 11, 48, 236, 1248, 6896
lemma a_one : a 1 = 1 := by
  rw [a_eq_sum_S 1]
  obtain ⟨h0, h1, h2, h3⟩ := S_one_cards
  omega

lemma a_two : a 2 = 1 :=
  Nat.cast_injective (R := ℚ) ((a_closed_form 2 (by omega)).trans (by norm_num))

lemma a_three : a 3 = 3 :=
  Nat.cast_injective (R := ℚ) ((a_closed_form 3 (by omega)).trans (by norm_num))

lemma a_four : a 4 = 11 :=
  Nat.cast_injective (R := ℚ) ((a_closed_form 4 (by omega)).trans (by norm_num))

lemma a_five : a 5 = 48 :=
  Nat.cast_injective (R := ℚ) ((a_closed_form 5 (by omega)).trans (by norm_num))

lemma a_six : a 6 = 236 :=
  Nat.cast_injective (R := ℚ) ((a_closed_form 6 (by omega)).trans (by norm_num))

lemma a_seven : a 7 = 1248 :=
  Nat.cast_injective (R := ℚ) ((a_closed_form 7 (by omega)).trans (by norm_num))

lemma a_eight : a 8 = 6896 :=
  Nat.cast_injective (R := ℚ) ((a_closed_form 8 (by omega)).trans (by norm_num))

lemma a_recurrence_rat (n : ℕ) (hn : 4 < n) :
    (a n : ℚ) = 12 * a (n - 1) - 44 * a (n - 2) + 48 * a (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have h0 := a_closed_form (k + 5) (by omega)
  have h1 := a_closed_form (k + 4) (by omega)
  have h2 := a_closed_form (k + 3) (by omega)
  have h3 := a_closed_form (k + 2) (by omega)
  simp only [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
    show k + 5 - 3 = k + 2 by omega]
  rw [h0, h1, h2, h3]
  have z5 : (2 : ℚ) ^ (((k + 5 : ℕ) : ℤ) - 6) = 8 * (2 : ℚ) ^ (((k + 2 : ℕ) : ℤ) - 6) := by
    have : (((k + 5 : ℕ) : ℤ) - 6) = (((k + 2 : ℕ) : ℤ) - 6) + 3 := by push_cast; ring
    rw [this, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; norm_num; ring
  have z4 : (2 : ℚ) ^ (((k + 4 : ℕ) : ℤ) - 6) = 4 * (2 : ℚ) ^ (((k + 2 : ℕ) : ℤ) - 6) := by
    have : (((k + 4 : ℕ) : ℤ) - 6) = (((k + 2 : ℕ) : ℤ) - 6) + 2 := by push_cast; ring
    rw [this, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; norm_num; ring
  have z3 : (2 : ℚ) ^ (((k + 3 : ℕ) : ℤ) - 6) = 2 * (2 : ℚ) ^ (((k + 2 : ℕ) : ℤ) - 6) := by
    have : (((k + 3 : ℕ) : ℤ) - 6) = (((k + 2 : ℕ) : ℤ) - 6) + 1 := by push_cast; ring
    rw [this, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; norm_num; ring
  rw [z5, z4, z3]
  ring

lemma a_recurrence (n : ℕ) (hn : 4 < n) :
    (a n : ℤ) = 12 * a (n - 1) - 44 * a (n - 2) + 48 * a (n - 3) := by
  have h := a_recurrence_rat n hn
  exact_mod_cast h

lemma a_gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - 2 * X) * (1 - 4 * X) * (1 - 6 * X)) =
      X * (1 - 11 * X + 35 * X ^ 2 - 29 * X ^ 3) := by
  set f : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  have hf_coeff : ∀ k, PowerSeries.coeff k f = if k = 0 then (0 : ℚ) else (a k : ℚ) := fun k =>
    PowerSeries.coeff_mk k _
  have hX1 : ∀ (g : PowerSeries ℚ) (m : ℕ),
      PowerSeries.coeff m (X * g) = if m = 0 then 0 else PowerSeries.coeff (m - 1) g := by
    intro g m; cases m with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ m => simp [PowerSeries.coeff_succ_X_mul]
  have hC : ∀ (c : ℚ) (g : PowerSeries ℚ) (m : ℕ),
      PowerSeries.coeff m (C c * g) = c * PowerSeries.coeff m g := fun c g m =>
    PowerSeries.coeff_C_mul m g c
  have hlhs_eq : f * ((1 - 2 * X) * (1 - 4 * X) * (1 - 6 * X)) =
      f - C 12 * (X * f) + C 44 * (X * (X * f)) - C 48 * (X * (X * (X * f))) := by
    simp only [map_ofNat]; ring
  have hrhs_eq : (X : PowerSeries ℚ) * (1 - 11 * X + 35 * X ^ 2 - 29 * X ^ 3) =
      X - C 11 * (X ^ 2) + C 35 * (X ^ 3) - C 29 * (X ^ 4) := by
    simp only [map_ofNat]; ring
  rw [hlhs_eq, hrhs_eq]
  ext k
  simp only [map_sub, map_add, hC, hX1, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  rcases k with _ | _ | _ | _ | _ | k
  · simp [hf_coeff]
  · simp [hf_coeff, a_one]
  · simp [hf_coeff, a_one, a_two]; norm_num
  · simp [hf_coeff, a_one, a_two, a_three]; norm_num
  · simp [hf_coeff, a_one, a_two, a_three, a_four]; norm_num
  · have h5 : k + 1 + 1 + 1 + 1 + 1 = k + 5 := by omega
    have hrec := a_recurrence_rat (k + 5) (by omega)
    simp only [h5, show k + 5 - 1 = k + 4 by omega, show k + 4 - 1 = k + 3 by omega,
      show k + 3 - 1 = k + 2 by omega, show k + 5 - 2 = k + 3 by omega,
      show k + 5 - 3 = k + 2 by omega] at hrec ⊢
    simp only [hf_coeff, show k + 5 ≠ 0 by omega, show k + 4 ≠ 0 by omega,
      show k + 3 ≠ 0 by omega, show k + 2 ≠ 0 by omega,
      show k + 5 ≠ 1 by omega, show k + 5 ≠ 2 by omega,
      show k + 5 ≠ 3 by omega, show k + 5 ≠ 4 by omega, ↓reduceIte]
    linarith

end OMA.P_oeis_a233162

theorem OMA.solution : type_of% @OMA.S_oeis_a233162.main :=
  ⟨OMA.P_oeis_a233162.a_recurrence, OMA.P_oeis_a233162.a_gf, OMA.P_oeis_a233162.a_closed_form⟩
