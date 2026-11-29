import OMAStatements.S_mo_222059
import Mathlib

-- Problem mo-222059: removing a block of consecutive elements from one list is Nim in disguise.
-- Upstream: statements/mo-222059.lean (declaration OMA.S_mo_222059.main)
--
-- A move replaces a by b, c with b + c < a, and b xor c <= b + c < a, so from Nim sum 0 every
-- move reaches a nonzero Nim sum, while from Nim sum s != 0 some length a has a xor s < a and
-- shortening that list to a xor s reaches Nim sum 0. Misere play: with all lengths <= 1 only
-- single elements can be removed; otherwise play as in Nim, and when exactly one list has
-- length >= 2, shorten it to 0 or 1 so that an odd number of lists of length 1 remain.

namespace OMA.P_mo_222059

open OMA.S_mo_222059

theorem nimSum_zero : nimSum 0 = 0 := rfl

theorem nimSum_cons (a : ℕ) (r : Multiset ℕ) : nimSum (a ::ₘ r) = a ^^^ nimSum r := by
  unfold nimSum
  rw [Multiset.fold_cons_left]

theorem xor_eq_zero_iff {a b : ℕ} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· ^^^ b) h
    simpa [Nat.xor_assoc, Nat.xor_self] using this
  · rintro rfl
    exact Nat.xor_self a

theorem xor_le_add : ∀ b c : ℕ, b ^^^ c ≤ b + c := by
  intro b
  induction b using Nat.binaryRec with
  | zero => intro c; simp
  | bit x m ih =>
    intro c
    rw [← Nat.bit_bodd_div2 c, Nat.xor_bit]
    have := ih c.div2
    generalize c.bodd = y
    generalize c.div2 = n at this
    simp only [Nat.bit_val]
    cases x <;> cases y <;> simp <;> omega

theorem sum_lt_of_move {p q : Multiset ℕ} (h : Move p q) : q.sum < p.sum := by
  obtain ⟨r, a, b, c, hbc, rfl, rfl⟩ := h
  simp only [Multiset.sum_cons]
  omega

theorem nimSum_ne_of_move {p q : Multiset ℕ} (h : Move p q) (hp : nimSum p = 0) :
    nimSum q ≠ 0 := by
  obtain ⟨r, a, b, c, hbc, rfl, rfl⟩ := h
  rw [nimSum_cons, xor_eq_zero_iff] at hp
  rw [nimSum_cons, nimSum_cons, ← hp, ← Nat.xor_assoc]
  intro h0
  rw [xor_eq_zero_iff] at h0
  have := xor_le_add b c
  omega

theorem exists_xor_lt_aux (p : Multiset ℕ) :
    ∀ v, nimSum p ^^^ v ≠ 0 →
      v ^^^ (nimSum p ^^^ v) < v ∨ ∃ a ∈ p, a ^^^ (nimSum p ^^^ v) < a := by
  induction p using Multiset.induction_on with
  | empty =>
    intro v hv
    left
    rw [nimSum_zero, Nat.zero_xor] at *
    rw [Nat.xor_self]
    omega
  | cons a r ih =>
    intro v hv
    have hS : nimSum (a ::ₘ r) ^^^ v = nimSum r ^^^ (a ^^^ v) := by
      rw [nimSum_cons]; ac_rfl
    rw [hS] at hv ⊢
    rcases ih (a ^^^ v) hv with h | ⟨e, he, h⟩
    · rcases Nat.lt_xor_cases h with h1 | h1
      · right
        refine ⟨a, Multiset.mem_cons_self _ _, ?_⟩
        have : a ^^^ v ^^^ (nimSum r ^^^ (a ^^^ v)) ^^^ v = a ^^^ (nimSum r ^^^ (a ^^^ v)) := by
          ac_nf; simp
        rwa [this] at h1
      · left
        have : a ^^^ v ^^^ (nimSum r ^^^ (a ^^^ v)) ^^^ a = v ^^^ (nimSum r ^^^ (a ^^^ v)) := by
          ac_nf; simp
        rwa [this] at h1
    · exact Or.inr ⟨e, Multiset.mem_cons_of_mem he, h⟩

theorem exists_xor_lt {p : Multiset ℕ} (hp : nimSum p ≠ 0) : ∃ a ∈ p, a ^^^ nimSum p < a := by
  have := exists_xor_lt_aux p 0 (by rwa [Nat.xor_zero])
  rw [Nat.xor_zero] at this
  rcases this with h | h
  · omega
  · exact h

/-- From a nonzero Nim sum there is a move to Nim sum `0`. -/
theorem exists_move_zero {p : Multiset ℕ} (hp : nimSum p ≠ 0) :
    ∃ a r, p = a ::ₘ r ∧ a ^^^ nimSum p < a ∧
      Move p ((a ^^^ nimSum p) ::ₘ 0 ::ₘ r) ∧ nimSum ((a ^^^ nimSum p) ::ₘ 0 ::ₘ r) = 0 := by
  obtain ⟨a, ha, hlt⟩ := exists_xor_lt hp
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem ha
  refine ⟨a, r, rfl, hlt, ⟨r, a, _, 0, by omega, rfl, rfl⟩, ?_⟩
  rw [nimSum_cons, nimSum_cons, nimSum_cons, Nat.zero_xor, ← Nat.xor_assoc, Nat.xor_self,
    Nat.zero_xor, Nat.xor_self]

theorem normal : ∀ n, ∀ p : Multiset ℕ, p.sum = n →
    (Lose p ↔ nimSum p = 0) ∧ (Win p ↔ nimSum p ≠ 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hpn
  have IH : ∀ q, Move p q → (Lose q ↔ nimSum q = 0) ∧ (Win q ↔ nimSum q ≠ 0) :=
    fun q hq => ih _ (hpn ▸ sum_lt_of_move hq) q rfl
  by_cases hp : nimSum p = 0
  · have hL : Lose p := Lose.intro fun q hq => (IH q hq).2.mpr (nimSum_ne_of_move hq hp)
    refine ⟨⟨fun _ => hp, fun _ => hL⟩, ⟨fun hW => ?_, fun h => absurd hp h⟩⟩
    obtain ⟨hq, hLq⟩ := hW
    exact absurd ((IH _ hq).1.mp hLq) (nimSum_ne_of_move hq hp)
  · obtain ⟨a, r, -, -, hmove, hzero⟩ := exists_move_zero hp
    have hW : Win p := Win.move hmove ((IH _ hmove).1.mpr hzero)
    refine ⟨⟨fun hL => ?_, fun h => absurd h hp⟩, ⟨fun _ => hp, fun _ => hW⟩⟩
    obtain ⟨h⟩ := hL
    exact absurd hzero ((IH _ hmove).2.mp (h _ hmove))

/-- The misère losing condition. -/
def C (p : Multiset ℕ) : Prop := if ∀ a ∈ p, a ≤ 1 then Odd (p.count 1) else nimSum p = 0

theorem nimSum_le_one {r : Multiset ℕ} (hr : ∀ x ∈ r, x ≤ 1) : nimSum r ≤ 1 := by
  induction r using Multiset.induction_on with
  | empty => simp [nimSum_zero]
  | cons x r ih =>
    rw [nimSum_cons]
    have hx := hr x (Multiset.mem_cons_self _ _)
    have ht := ih fun y hy => hr y (Multiset.mem_cons_of_mem hy)
    generalize nimSum r = t at ht
    interval_cases x <;> interval_cases t <;> decide

theorem small_move {p q : Multiset ℕ} (hs : ∀ a ∈ p, a ≤ 1) (h : Move p q) :
    ∃ r, p = 1 ::ₘ r ∧ q = 0 ::ₘ 0 ::ₘ r := by
  obtain ⟨r, a, b, c, hbc, rfl, rfl⟩ := h
  have := hs a (Multiset.mem_cons_self _ _)
  obtain rfl : a = 1 := by omega
  obtain rfl : b = 0 := by omega
  obtain rfl : c = 0 := by omega
  exact ⟨r, rfl, rfl⟩

theorem small_cons {x : ℕ} {r : Multiset ℕ} (hx : x ≤ 1) (hr : ∀ a ∈ r, a ≤ 1) :
    ∀ a ∈ x ::ₘ r, a ≤ 1 := by
  intro a ha
  rcases Multiset.mem_cons.mp ha with rfl | ha
  · exact hx
  · exact hr a ha

theorem small_of_cons {x : ℕ} {r : Multiset ℕ} (h : ∀ a ∈ x ::ₘ r, a ≤ 1) : ∀ a ∈ r, a ≤ 1 :=
  fun a ha => h a (Multiset.mem_cons_of_mem ha)

theorem count_zero_cons (r : Multiset ℕ) : (0 ::ₘ r).count 1 = r.count 1 :=
  Multiset.count_cons_of_ne (by decide) r

theorem count_one_cons (r : Multiset ℕ) : (1 ::ₘ r).count 1 = r.count 1 + 1 :=
  Multiset.count_cons_self 1 r

theorem K1 {p : Multiset ℕ} (hC : C p) : (∃ q, Move p q) ∧ ∀ q, Move p q → ¬ C q := by
  unfold C at hC
  by_cases hs : ∀ a ∈ p, a ≤ 1
  · rw [if_pos hs] at hC
    have h1 : 1 ∈ p := Multiset.count_pos.mp (by obtain ⟨k, hk⟩ := hC; omega)
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem h1
    refine ⟨⟨_, r, 1, 0, 0, by omega, rfl, rfl⟩, fun q hq hCq => ?_⟩
    obtain ⟨r', hr', rfl⟩ := small_move hs hq
    rw [Multiset.cons_inj_right] at hr'
    subst hr'
    unfold C at hCq
    rw [if_pos (small_cons (by omega) (small_cons (by omega) (small_of_cons hs))),
      count_zero_cons, count_zero_cons] at hCq
    rw [count_one_cons] at hC
    obtain ⟨k, hk⟩ := hC
    obtain ⟨j, hj⟩ := hCq
    omega
  · rw [if_neg hs] at hC
    push Not at hs
    obtain ⟨a, ha, ha2⟩ := hs
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem ha
    refine ⟨⟨_, r, a, 0, 0, by omega, rfl, rfl⟩, fun q hq hCq => ?_⟩
    unfold C at hCq
    by_cases hqs : ∀ x ∈ q, x ≤ 1
    · obtain ⟨r', a', b, c, hbc, hp, rfl⟩ := hq
      have hr's : ∀ x ∈ r', x ≤ 1 := small_of_cons (small_of_cons hqs)
      have hle := nimSum_le_one hr's
      rw [hp, nimSum_cons, xor_eq_zero_iff] at hC
      have : a ∈ a' ::ₘ r' := hp ▸ Multiset.mem_cons_self _ _
      rcases Multiset.mem_cons.mp this with h | h
      · omega
      · have := hr's a h; omega
    · rw [if_neg hqs] at hCq
      exact nimSum_ne_of_move hq hC hCq

theorem K2 {p : Multiset ℕ} (hC : ¬ C p) : (∀ q, ¬ Move p q) ∨ ∃ q, Move p q ∧ C q := by
  unfold C at hC
  by_cases hs : ∀ a ∈ p, a ≤ 1
  · rw [if_pos hs] at hC
    by_cases h0 : p.count 1 = 0
    · left
      rintro q ⟨r, a, b, c, hbc, rfl, rfl⟩
      have := hs a (Multiset.mem_cons_self _ _)
      obtain rfl : a = 1 := by omega
      rw [count_one_cons] at h0
      omega
    · right
      have h1 : 1 ∈ p := Multiset.count_pos.mp (by omega)
      obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem h1
      refine ⟨_, ⟨r, 1, 0, 0, by omega, rfl, rfl⟩, ?_⟩
      unfold C
      rw [if_pos (small_cons (by omega) (small_cons (by omega) (small_of_cons hs))),
        count_zero_cons, count_zero_cons]
      rw [count_one_cons] at hC
      rcases Nat.even_or_odd (r.count 1) with h | h
      · exact absurd (h.add_one) hC
      · exact h
  · rw [if_neg hs] at hC
    right
    push Not at hs
    obtain ⟨a, ha, ha2⟩ := hs
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem ha
    by_cases hr : ∀ x ∈ r, x ≤ 1
    · rcases Nat.even_or_odd (r.count 1) with h | h
      · refine ⟨_, ⟨r, a, 1, 0, by omega, rfl, rfl⟩, ?_⟩
        unfold C
        rw [if_pos (small_cons (by omega) (small_cons (by omega) hr)), count_one_cons,
          count_zero_cons]
        exact h.add_one
      · refine ⟨_, ⟨r, a, 0, 0, by omega, rfl, rfl⟩, ?_⟩
        unfold C
        rw [if_pos (small_cons (by omega) (small_cons (by omega) hr)), count_zero_cons,
          count_zero_cons]
        exact h
    · push Not at hr
      obtain ⟨x, hx, hx2⟩ := hr
      obtain ⟨e, r', hp, -, hmove, hzero⟩ := exists_move_zero hC
      refine ⟨_, hmove, ?_⟩
      have hbig : ∃ y ∈ r', 1 < y := by
        by_cases hea : e = a
        · subst hea
          rw [Multiset.cons_inj_right] at hp
          exact ⟨x, hp ▸ hx, hx2⟩
        · have : a ∈ e ::ₘ r' := hp ▸ Multiset.mem_cons_self _ _
          rcases Multiset.mem_cons.mp this with h | h
          · exact absurd h.symm hea
          · exact ⟨a, h, ha2⟩
      obtain ⟨y, hy, hy2⟩ := hbig
      unfold C
      rw [if_neg]
      · exact hzero
      · intro hall
        have := hall y (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hy))
        omega

theorem misere : ∀ n, ∀ p : Multiset ℕ, p.sum = n → (MLose p ↔ C p) ∧ (MWin p ↔ ¬ C p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hpn
  have IH : ∀ q, Move p q → (MLose q ↔ C q) ∧ (MWin q ↔ ¬ C q) :=
    fun q hq => ih _ (hpn ▸ sum_lt_of_move hq) q rfl
  by_cases hC : C p
  · obtain ⟨⟨q₀, hq₀⟩, hall⟩ := K1 hC
    have hL : MLose p := MLose.intro hq₀ fun q hq => (IH q hq).2.mpr (hall q hq)
    refine ⟨⟨fun _ => hC, fun _ => hL⟩, ⟨fun hW => ?_, fun h => absurd hC h⟩⟩
    cases hW with
    | terminal h => exact (h q₀ hq₀).elim
    | move hq hLq => exact (hall _ hq ((IH _ hq).1.mp hLq)).elim
  · rcases K2 hC with hterm | ⟨q, hq, hCq⟩
    · have hW : MWin p := MWin.terminal hterm
      refine ⟨⟨fun hL => ?_, fun h => absurd h hC⟩, ⟨fun _ => hC, fun _ => hW⟩⟩
      cases hL with
      | intro hq₀ _ => exact (hterm _ hq₀).elim
    · have hW : MWin p := MWin.move hq ((IH q hq).1.mpr hCq)
      refine ⟨⟨fun hL => ?_, fun h => absurd h hC⟩, ⟨fun _ => hC, fun _ => hW⟩⟩
      cases hL with
      | intro _ h => exact (((IH q hq).2.mp (h q hq)) hCq).elim

end OMA.P_mo_222059

open OMA.S_mo_222059 OMA.P_mo_222059 in
theorem OMA.solution : type_of% @OMA.S_mo_222059.main := by
  exact ⟨fun p => (normal _ p rfl).1, fun p => (misere _ p rfl).1⟩
