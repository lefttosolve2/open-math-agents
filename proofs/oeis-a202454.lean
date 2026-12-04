import OMAStatements.S_oeis_a202454
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Order.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring


open Finset

namespace A202454

/-- `M` is monotone: nondecreasing along rows and columns. -/
def IsMon {R C : ℕ} (M : Fin R → Fin C → Bool) : Prop :=
  ∀ i i' : Fin R, ∀ j j' : Fin C, i ≤ i' → j ≤ j' → M i j ≤ M i' j'

instance {R C : ℕ} (M : Fin R → Fin C → Bool) : Decidable (IsMon M) := by
  unfold IsMon; infer_instance

/-- Monotone `R × C` matrices whose first `a` rows and first `b` columns vanish. -/
def monSet (R C a b : ℕ) : Finset (Fin R → Fin C → Bool) :=
  univ.filter (fun M => IsMon M ∧ (∀ i : Fin R, i.val < a → ∀ j, M i j = false) ∧
    (∀ j : Fin C, j.val < b → ∀ i, M i j = false))

lemma bool_le_false {x : Bool} (h : x ≤ false) : x = false := by
  revert h; cases x <;> decide

lemma bool_true_le {x : Bool} (h : true ≤ x) : x = true := by
  revert h; cases x <;> decide

lemma card_peel_row (R C a b : ℕ) :
    (monSet (R + 1) C (a + 1) b).card = (monSet R C a b).card := by
  apply Finset.card_nbij' (fun M => Fin.tail M) (fun N => Fin.cons (fun _ => false) N)
  · intro M hM
    simp only [monSet, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hM ⊢
    obtain ⟨hm, hr, hc⟩ := hM
    refine ⟨?_, ?_, ?_⟩
    · intro i i' j j' hi hj
      exact hm _ _ _ _ (Fin.succ_le_succ_iff.mpr hi) hj
    · intro i hi j
      exact hr i.succ (by simp; omega) j
    · intro j hj i
      exact hc j hj i.succ
  · intro N hN
    simp only [monSet, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hN ⊢
    obtain ⟨hm, hr, hc⟩ := hN
    refine ⟨?_, ?_, ?_⟩
    · intro i i' j j' hi hj
      cases i using Fin.cases with
      | zero => simp
      | succ k =>
        cases i' using Fin.cases with
        | zero => exact absurd hi (by simp [Fin.le_def])
        | succ k' =>
          simp only [Fin.cons_succ]
          exact hm _ _ _ _ (Fin.succ_le_succ_iff.mp hi) hj
    · intro i hi j
      cases i using Fin.cases with
      | zero => simp
      | succ k =>
        simp only [Fin.cons_succ]
        exact hr k (by simp at hi; omega) j
    · intro j hj i
      cases i using Fin.cases with
      | zero => simp
      | succ k =>
        simp only [Fin.cons_succ]
        exact hc j hj k
  · intro M hM
    simp only [monSet, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hM
    have h0 : M 0 = fun _ => false := funext fun j => hM.2.1 0 (by simp) j
    conv_rhs => rw [← Fin.cons_self_tail M]
    rw [h0]
  · intro N _
    simp

lemma card_peel_col (R C a b : ℕ) :
    (monSet R (C + 1) a (b + 1)).card = (monSet R C a b).card := by
  apply Finset.card_nbij' (fun M i => Fin.tail (M i)) (fun N i => Fin.cons false (N i))
  · intro M hM
    simp only [monSet, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hM ⊢
    obtain ⟨hm, hr, hc⟩ := hM
    refine ⟨?_, ?_, ?_⟩
    · intro i i' j j' hi hj
      exact hm _ _ _ _ hi (Fin.succ_le_succ_iff.mpr hj)
    · intro i hi j
      exact hr i hi j.succ
    · intro j hj i
      exact hc j.succ (by simp; omega) i
  · intro N hN
    simp only [monSet, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hN ⊢
    obtain ⟨hm, hr, hc⟩ := hN
    refine ⟨?_, ?_, ?_⟩
    · intro i i' j j' hi hj
      cases j using Fin.cases with
      | zero => simp
      | succ k =>
        cases j' using Fin.cases with
        | zero => exact absurd hj (by simp [Fin.le_def])
        | succ k' =>
          simp only [Fin.cons_succ]
          exact hm _ _ _ _ hi (Fin.succ_le_succ_iff.mp hj)
    · intro i hi j
      cases j using Fin.cases with
      | zero => simp
      | succ k =>
        simp only [Fin.cons_succ]
        exact hr i hi k
    · intro j hj i
      cases j using Fin.cases with
      | zero => simp
      | succ k =>
        simp only [Fin.cons_succ]
        exact hc k (by simp at hj; omega) i
  · intro M hM
    simp only [monSet, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hM
    funext i
    have h0 : M i 0 = false := hM.2.2 0 (by simp) i
    conv_rhs => rw [← Fin.cons_self_tail (M i)]
    rw [h0]
  · intro N _
    simp

/-- Reverse-and-complement, an involution of monotone matrices. -/
def flip {R C : ℕ} (M : Fin R → Fin C → Bool) : Fin R → Fin C → Bool :=
  fun i j => !M i.rev j.rev

lemma flip_flip {R C : ℕ} (M : Fin R → Fin C → Bool) : flip (flip M) = M := by
  funext i j; simp [flip]

lemma isMon_flip {R C : ℕ} {M : Fin R → Fin C → Bool} (h : IsMon M) : IsMon (flip M) := by
  intro i i' j j' hi hj
  have := h i'.rev i.rev j'.rev j.rev (Fin.rev_le_rev.mpr hi) (Fin.rev_le_rev.mpr hj)
  simp only [flip]
  revert this
  cases M i'.rev j'.rev <;> cases M i.rev j.rev <;> simp

lemma card_mon_zero (R C : ℕ) (hRC : R = 0 ∨ C = 0) : (monSet R C 0 0).card = 1 := by
  rcases hRC with rfl | rfl
  · have : monSet 0 C 0 0 = univ := by
      ext M; simp [monSet, IsMon]
    rw [this, card_univ]; simp
  · have : monSet R 0 0 0 = univ := by
      ext M; simp [monSet, IsMon]
    rw [this, card_univ]; simp

lemma card_mon_succ (R C : ℕ) :
    (monSet (R + 1) (C + 1) 0 0).card =
      (monSet R (C + 1) 0 0).card + (monSet (R + 1) C 0 0).card := by
  rw [← Finset.card_filter_add_card_filter_not (fun M => M 0 (Fin.last C) = false)]
  congr 1
  · rw [← card_peel_row]
    congr 1
    ext M
    simp only [monSet, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hm, -, hc⟩, h0⟩
      refine ⟨hm, ?_, hc⟩
      intro i hi j
      have hi0 : i = 0 := Fin.ext (by simpa using hi)
      subst hi0
      exact bool_le_false (h0 ▸ hm 0 0 j (Fin.last C) le_rfl (Fin.le_last j))
    · rintro ⟨hm, hr, hc⟩
      exact ⟨⟨hm, by simp, hc⟩, hr 0 (by simp) _⟩
  · rw [← card_peel_col]
    apply Finset.card_nbij' flip flip
    · intro M hM
      simp only [monSet, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        Bool.not_eq_false] at hM ⊢
      obtain ⟨⟨hm, -, -⟩, h0⟩ := hM
      refine ⟨isMon_flip hm, by simp, ?_⟩
      intro j hj i
      have hj0 : j = 0 := Fin.ext (by simpa using hj)
      subst hj0
      have : M i.rev (Fin.last C) = true :=
        bool_true_le (h0 ▸ hm 0 i.rev (Fin.last C) (Fin.last C) (Fin.zero_le _) le_rfl)
      simp [flip, this]
    · intro M hM
      simp only [monSet, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        Bool.not_eq_false] at hM ⊢
      obtain ⟨hm, -, hc⟩ := hM
      refine ⟨⟨isMon_flip hm, by simp, by simp⟩, ?_⟩
      have := hc 0 (by simp) (Fin.last R)
      simp [flip, this]
    · intro M _; exact flip_flip M
    · intro M _; exact flip_flip M

lemma card_mon (R C : ℕ) : (monSet R C 0 0).card = (R + C).choose R := by
  induction R generalizing C with
  | zero => rw [card_mon_zero 0 C (Or.inl rfl)]; simp
  | succ R ih =>
    induction C with
    | zero => rw [card_mon_zero _ 0 (Or.inr rfl)]; simp
    | succ C ihC =>
      rw [card_mon_succ, ih, ihC]
      rw [show R + 1 + (C + 1) = (R + (C + 1)) + 1 by omega, Nat.choose_succ_succ',
        show R + 1 + C = R + (C + 1) by omega]

lemma card_monSet (R C a b : ℕ) (ha : a ≤ R) (hb : b ≤ C) :
    (monSet R C a b).card = (R - a + (C - b)).choose (R - a) := by
  obtain ⟨p, rfl⟩ : ∃ p, R = p + a := ⟨R - a, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, C = q + b := ⟨C - b, by omega⟩
  simp only [Nat.add_sub_cancel]
  clear ha hb
  induction a with
  | zero =>
    induction b with
    | zero => exact card_mon p q
    | succ b ihb => exact (card_peel_col (p + 0) (q + b) 0 b).trans ihb
  | succ a iha => exact (card_peel_row (p + a) (q + b) a b).trans iha

end A202454



namespace A202454

def val3 (a b c : Bool) : ℕ := 4 * a.toNat + 2 * b.toNat + c.toNat

/-- A word read as a function on `ℕ`, `false` past the end. -/
def ext {N : ℕ} (w : Fin N → Bool) (i : ℕ) : Bool := if h : i < N then w ⟨i, h⟩ else false

lemma ext_fin {N : ℕ} (w : Fin N → Bool) (i : Fin N) : ext w i.val = w i := by
  simp [ext, i.isLt]

lemma ext_of_lt {N : ℕ} (w : Fin N → Bool) (i : ℕ) (h : i < N) : ext w i = w ⟨i, h⟩ := by
  simp [ext, h]

/-- Consecutive windows of three bits are nondecreasing. -/
def Good {N : ℕ} (w : Fin N → Bool) : Prop :=
  ∀ i : ℕ, i + 3 < N →
    val3 (ext w i) (ext w (i + 1)) (ext w (i + 2)) ≤
      val3 (ext w (i + 1)) (ext w (i + 2)) (ext w (i + 3))

def Mono {N : ℕ} (w : Fin N → Bool) : Prop :=
  ∀ i j : ℕ, i ≤ j → j < N → ext w i ≤ ext w j

def Zpre {N : ℕ} (K : ℕ) (w : Fin N → Bool) : Prop :=
  ∀ i : ℕ, i < K → ext w i = false

lemma step_aux : ∀ b c e : Bool, val3 true b c ≤ val3 b c e → b = true := by decide

lemma tail_aux : ∀ b e : Bool, val3 true true b ≤ val3 true b e → b = true ∧ e = true := by
  decide

lemma mono_aux : ∀ a b c e : Bool, a ≤ b → b ≤ c → c ≤ e → val3 a b c ≤ val3 b c e := by
  decide

lemma zpre_aux : ∀ b c e : Bool, val3 false b c ≤ val3 b c e := by decide

lemma good_iff (K : ℕ) (w : Fin (K + 3) → Bool) : Good w ↔ Mono w ∨ Zpre K w := by
  constructor
  · intro hg
    by_cases hz : Zpre K w
    · exact Or.inr hz
    · left
      have hex : ∃ i, i < K ∧ ext w i = true := by
        simp only [Zpre, not_forall] at hz
        obtain ⟨i, hi, h⟩ := hz
        exact ⟨i, hi, by simpa using h⟩
      classical
      have hi0 : Nat.find hex < K ∧ ext w (Nat.find hex) = true := Nat.find_spec hex
      have hbelow : ∀ i < Nat.find hex, ext w i = false := by
        intro i hi
        have := Nat.find_min hex hi
        simp only [not_and] at this
        cases h : ext w i
        · rfl
        · exact absurd h (this (by omega))
      have hstep : ∀ i, i < K → ext w i = true → ext w (i + 1) = true := by
        intro i hi h
        have := hg i (by omega)
        rw [h] at this
        exact step_aux _ _ _ this
      have hup : ∀ k, Nat.find hex + k ≤ K → ext w (Nat.find hex + k) = true := by
        intro k
        induction k with
        | zero => intro _; exact hi0.2
        | succ k ih =>
          intro hk
          rw [show Nat.find hex + (k + 1) = Nat.find hex + k + 1 by omega]
          exact hstep _ (by omega) (ih (by omega))
      have hK1 : ext w (K - 1) = true := by
        have := hup (K - 1 - Nat.find hex) (by omega)
        rwa [show Nat.find hex + (K - 1 - Nat.find hex) = K - 1 by omega] at this
      have hK : ext w K = true := by
        have := hup (K - Nat.find hex) (by omega)
        rwa [show Nat.find hex + (K - Nat.find hex) = K by omega] at this
      have htail : ext w (K + 1) = true ∧ ext w (K + 2) = true := by
        have := hg (K - 1) (by omega)
        rw [show K - 1 + 1 = K by omega, show K - 1 + 2 = K + 1 by omega,
          show K - 1 + 3 = K + 2 by omega, hK1, hK] at this
        exact tail_aux _ _ this
      have hall : ∀ i, Nat.find hex ≤ i → i < K + 3 → ext w i = true := by
        intro i h1 h2
        rcases (show i ≤ K ∨ i = K + 1 ∨ i = K + 2 by omega) with h | h | h
        · have := hup (i - Nat.find hex) (by omega)
          rwa [show Nat.find hex + (i - Nat.find hex) = i by omega] at this
        · subst h; exact htail.1
        · subst h; exact htail.2
      intro i j hij hj
      by_cases h : Nat.find hex ≤ i
      · rw [hall i h (by omega), hall j (by omega) hj]
      · rw [hbelow i (by omega)]; exact Bool.false_le _
  · rintro (hm | hz) i hi
    · exact mono_aux _ _ _ _ (hm i (i + 1) (by omega) (by omega))
        (hm (i + 1) (i + 2) (by omega) (by omega)) (hm (i + 2) (i + 3) (by omega) (by omega))
    · rw [hz i (by omega)]
      exact zpre_aux _ _ _

end A202454



open Finset

namespace A202454

/-- Chu–Vandermonde in upper-index form. -/
lemma conv (j : ℕ) : ∀ m k : ℕ,
    ∑ v ∈ range (m + 1), v.choose j * (m - v + k).choose k = (m + k + 1).choose (j + k + 1) := by
  intro m
  induction m with
  | zero =>
    intro k
    rcases j with _ | j
    · simp
    · rw [Nat.choose_eq_zero_of_lt (show 0 + k + 1 < j + 1 + k + 1 by omega)]
      simp
  | succ m ih =>
    intro k
    induction k with
    | zero =>
      have h := ih 0
      simp only [add_zero, Nat.choose_zero_right, mul_one] at h ⊢
      rw [sum_range_succ, h, Nat.choose_succ_succ' (m + 1) j]
      ring
    | succ k ihk =>
      rw [sum_range_succ]
      have hs : ∀ v ∈ range (m + 1), v.choose j * (m + 1 - v + (k + 1)).choose (k + 1) =
          v.choose j * (m + 1 - v + k).choose k +
            v.choose j * (m - v + (k + 1)).choose (k + 1) := by
        intro v hv
        have hv' : v ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hv)
        have e1 : m + 1 - v + (k + 1) = (m - v + k + 1) + 1 := by omega
        have e2 : m + 1 - v + k = m - v + k + 1 := by omega
        have e3 : m - v + (k + 1) = m - v + k + 1 := by omega
        rw [e1, Nat.choose_succ_succ', e2, e3]
        ring
      rw [sum_congr rfl hs, sum_add_distrib, ih (k + 1)]
      rw [sum_range_succ] at ihk
      simp only [Nat.sub_self, zero_add, Nat.choose_self, mul_one] at ihk ⊢
      have p := Nat.choose_succ_succ' (m + 1 + k + 1) (j + k + 1)
      have e1 : m + 1 + (k + 1) + 1 = m + 1 + k + 1 + 1 := by ring
      have e2 : j + (k + 1) + 1 = j + k + 1 + 1 := by ring
      have e3 : m + (k + 1) + 1 = m + 1 + k + 1 := by ring
      rw [e1, e2, e3, p]
      omega

def d (a : ℕ) : ℕ := 3 * a ^ 2 + 3 * a + 1

def c (i : ℕ) : ℕ := if i = 0 then 1 else 6

lemma d_eq' (a : ℕ) : 3 * a ^ 2 + 3 * a + 1 = 1 + 6 * a + 6 * a.choose 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := Nat.choose_succ_succ' a 1
    simp only [Nat.choose_one_right] at h
    norm_num at h
    rw [h]
    push_cast
    nlinarith [ih]

lemma d_eq (a : ℕ) : d a = ∑ i ∈ range 3, c i * a.choose i := by
  simp only [sum_range_succ, sum_range_zero, c, d]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, if_true, zero_add,
    show (1 : ℕ) ≠ 0 from one_ne_zero, show (2 : ℕ) ≠ 0 from two_ne_zero, if_false]
  linarith [d_eq' a]

/-- `F K = ∑_{a,b ≤ K} d(a) d(b) C(2K - a - b, K - a)`. -/
def F (K : ℕ) : ℕ :=
  ∑ a ∈ range (K + 1), ∑ b ∈ range (K + 1), d a * d b * (K - a + (K - b)).choose (K - a)

def P (i j K : ℕ) : ℕ :=
  ∑ a ∈ range (K + 1), a.choose i * (K + (K - a) + 1).choose (j + (K - a) + 1)

def corr (i j K : ℕ) : ℕ :=
  ∑ t ∈ range (j + 1), (K + 1 + t).choose i * (j - t + (K - j)).choose (K - j)

def B (i j K : ℕ) : ℕ := (K + 1 + j + (K - j) + 1).choose (i + (K - j) + 1)

lemma inner (K a j : ℕ) :
    ∑ b ∈ range (K + 1), b.choose j * (K - a + (K - b)).choose (K - a) =
      (K + (K - a) + 1).choose (j + (K - a) + 1) := by
  rw [← conv j K (K - a)]
  apply sum_congr rfl
  intro b _
  rw [add_comm (K - a)]

lemma outer (i j K : ℕ) (hj : j ≤ K) : P i j K + corr i j K = B i j K := by
  have h := conv i (K + 1 + j) (K - j)
  rw [show K + 1 + j + 1 = (K + 1) + (j + 1) by ring, sum_range_add] at h
  unfold P corr B
  rw [← h]
  congr 1
  · apply sum_congr rfl
    intro a ha
    have ha' : a ≤ K := Nat.lt_succ_iff.mp (mem_range.mp ha)
    rw [Nat.choose_symm_of_eq_add (show K + (K - a) + 1 = (j + (K - a) + 1) + (K - j) by omega),
      show K + 1 + j - a + (K - j) = K + (K - a) + 1 by omega]
  · apply sum_congr rfl
    intro t ht
    rw [show K + 1 + j - (K + 1 + t) = j - t by omega]

lemma F_eq (K : ℕ) : F K = ∑ i ∈ range 3, ∑ j ∈ range 3, c i * c j * P i j K := by
  have hG : ∀ a, ∑ b ∈ range (K + 1), d a * d b * (K - a + (K - b)).choose (K - a) =
      d a * ∑ j ∈ range 3, c j * (K + (K - a) + 1).choose (j + (K - a) + 1) := by
    intro a
    calc _ = d a * ∑ b ∈ range (K + 1), ∑ j ∈ range 3,
          c j * (b.choose j * (K - a + (K - b)).choose (K - a)) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro b _
            rw [d_eq b, mul_assoc, sum_mul]
            congr 1
            apply sum_congr rfl
            intro j _
            ring
      _ = d a * ∑ j ∈ range 3, ∑ b ∈ range (K + 1),
          c j * (b.choose j * (K - a + (K - b)).choose (K - a)) := by rw [sum_comm]
      _ = _ := by
            congr 1
            apply sum_congr rfl
            intro j _
            rw [← mul_sum, inner]
  unfold F
  simp_rw [hG]
  calc ∑ a ∈ range (K + 1), d a * ∑ j ∈ range 3, c j * (K + (K - a) + 1).choose (j + (K - a) + 1)
      = ∑ a ∈ range (K + 1), ∑ i ∈ range 3, ∑ j ∈ range 3,
          c i * c j * (a.choose i * (K + (K - a) + 1).choose (j + (K - a) + 1)) := by
        apply sum_congr rfl
        intro a _
        rw [d_eq a, sum_mul_sum]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        ring
    _ = ∑ i ∈ range 3, ∑ a ∈ range (K + 1), ∑ j ∈ range 3,
          c i * c j * (a.choose i * (K + (K - a) + 1).choose (j + (K - a) + 1)) := sum_comm
    _ = ∑ i ∈ range 3, ∑ j ∈ range 3, ∑ a ∈ range (K + 1),
          c i * c j * (a.choose i * (K + (K - a) + 1).choose (j + (K - a) + 1)) :=
        sum_congr rfl fun i _ => sum_comm
    _ = _ := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        unfold P
        rw [mul_sum]

/-- The closed form behind the asymptotics. -/
lemma F_closed (K : ℕ) (hK : 2 ≤ K) :
    F K + ∑ i ∈ range 3, ∑ j ∈ range 3, c i * c j * corr i j K =
      ∑ i ∈ range 3, ∑ j ∈ range 3, c i * c j * B i j K := by
  rw [F_eq, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have : j ≤ K := by have := mem_range.mp hj; omega
  rw [← mul_add, outer i j K this]

end A202454



open Finset

namespace A202454

lemma dec_mono {s j j' : ℕ} (h : j ≤ j') : decide (s ≤ j) ≤ decide (s ≤ j') := by
  by_cases h1 : s ≤ j
  · rw [decide_eq_true h1, decide_eq_true (le_trans h1 h)]
  · rw [decide_eq_false h1]; exact Bool.false_le _

lemma thr_spec {K : ℕ} (u : Fin K → Bool) (hu : ∀ a b : Fin K, a ≤ b → u a ≤ u b) (i : Fin K) :
    u i = decide ((univ.filter fun j => u j = false).card ≤ i.val) := by
  have h := Fin.lt_card_filter_univ_iff_apply_of_imp (j := i) (fun j => u j = false)
    (fun a b hba ha => bool_le_false (by have := hu b a hba; rwa [ha] at this))
  cases hui : u i
  · have := h.mpr hui
    exact (decide_eq_false (by omega)).symm
  · have : ¬ (i.val < (univ.filter fun j => u j = false).card) := fun hlt => by
      rw [h.mp hlt] at hui; exact Bool.false_ne_true hui
    exact (decide_eq_true (by omega)).symm

section
variable {K : ℕ}

/-- The array as a function on `ℕ × ℕ`, `false` outside. -/
def gx (x : Fin (K + 3) → Fin (K + 3) → Bool) (i j : ℕ) : Bool :=
  if h : i < K + 3 ∧ j < K + 3 then x ⟨i, h.1⟩ ⟨j, h.2⟩ else false

lemma gx_fin (x : Fin (K + 3) → Fin (K + 3) → Bool) (i j : Fin (K + 3)) :
    gx x i.val j.val = x i j := by
  simp [gx, i.isLt, j.isLt]

lemma ext_row (x : Fin (K + 3) → Fin (K + 3) → Bool) (i : Fin (K + 3)) (j : ℕ) :
    ext (x i) j = gx x i.val j := by
  unfold ext gx; by_cases h : j < K + 3 <;> simp [h, i.isLt]

lemma ext_col (x : Fin (K + 3) → Fin (K + 3) → Bool) (j : Fin (K + 3)) (i : ℕ) :
    ext (fun i => x i j) i = gx x i j.val := by
  unfold ext gx; by_cases h : i < K + 3 <;> simp [h, j.isLt]

def RowOK (x : Fin (K + 3) → Fin (K + 3) → Bool) (i : ℕ) : Prop :=
  (∀ j j', j ≤ j' → j' < K + 3 → gx x i j ≤ gx x i j') ∨ (∀ j, j < K → gx x i j = false)

def ColOK (x : Fin (K + 3) → Fin (K + 3) → Bool) (j : ℕ) : Prop :=
  (∀ i i', i ≤ i' → i' < K + 3 → gx x i j ≤ gx x i' j) ∨ (∀ i, i < K → gx x i j = false)

/-- All rows and columns have nondecreasing three-bit windows. -/
def Valid (x : Fin (K + 3) → Fin (K + 3) → Bool) : Prop :=
  (∀ i, Good (x i)) ∧ ∀ j, Good (fun i => x i j)

lemma valid_iff (x : Fin (K + 3) → Fin (K + 3) → Bool) :
    Valid x ↔ (∀ i : Fin (K + 3), RowOK x i.val) ∧ ∀ j : Fin (K + 3), ColOK x j.val := by
  unfold Valid RowOK ColOK
  simp only [good_iff, Mono, Zpre, ext_row, ext_col]

variable {x : Fin (K + 3) → Fin (K + 3) → Bool}

lemma rowOK_of (hx : Valid x) (i : ℕ) (hi : i < K + 3) : RowOK x i :=
  ((valid_iff x).mp hx).1 ⟨i, hi⟩

lemma colOK_of (hx : Valid x) (j : ℕ) (hj : j < K + 3) : ColOK x j :=
  ((valid_iff x).mp hx).2 ⟨j, hj⟩

lemma row_mono_of_true (hx : Valid x) {i j0 : ℕ} (hi : i < K + 3) (hj0 : j0 < K)
    (h : gx x i j0 = true) : ∀ j j', j ≤ j' → j' < K + 3 → gx x i j ≤ gx x i j' := by
  rcases rowOK_of hx i hi with hm | hz
  · exact hm
  · rw [hz j0 hj0] at h; exact absurd h Bool.false_ne_true

lemma col_mono_of_true (hx : Valid x) {j i0 : ℕ} (hj : j < K + 3) (hi0 : i0 < K)
    (h : gx x i0 j = true) : ∀ i i', i ≤ i' → i' < K + 3 → gx x i j ≤ gx x i' j := by
  rcases colOK_of hx j hj with hm | hz
  · exact hm
  · rw [hz i0 hi0] at h; exact absurd h Bool.false_ne_true

/-- The top `K` entries of any column are monotone. -/
lemma top_mono (hx : Valid x) (j : ℕ) (hj : j < K + 3) :
    ∀ a b : Fin K, a ≤ b → gx x a.val j ≤ gx x b.val j := by
  rcases colOK_of hx j hj with hm | hz
  · intro a b hab; exact hm _ _ hab (by have := b.isLt; omega)
  · intro a b _; rw [hz a a.isLt]; exact Bool.false_le _

lemma left_mono (hx : Valid x) (i : ℕ) (hi : i < K + 3) :
    ∀ a b : Fin K, a ≤ b → gx x i a.val ≤ gx x i b.val := by
  rcases rowOK_of hx i hi with hm | hz
  · intro a b hab; exact hm _ _ hab (by have := b.isLt; omega)
  · intro a b _; rw [hz a a.isLt]; exact Bool.false_le _

/-- Number of `false`s in the top part of column `j`. -/
def tc (x : Fin (K + 3) → Fin (K + 3) → Bool) (j : ℕ) : ℕ :=
  (univ.filter fun a : Fin K => gx x a.val j = false).card

/-- Number of `false`s in the left part of row `i`. -/
def tr (x : Fin (K + 3) → Fin (K + 3) → Bool) (i : ℕ) : ℕ :=
  (univ.filter fun a : Fin K => gx x i a.val = false).card

lemma tc_le (x : Fin (K + 3) → Fin (K + 3) → Bool) (j : ℕ) : tc x j ≤ K :=
  (card_filter_le _ _).trans (by simp)

lemma tr_le (x : Fin (K + 3) → Fin (K + 3) → Bool) (i : ℕ) : tr x i ≤ K :=
  (card_filter_le _ _).trans (by simp)

lemma gx_top (hx : Valid x) (j : ℕ) (hj : j < K + 3) (i : ℕ) (hi : i < K) :
    gx x i j = decide (tc x j ≤ i) :=
  thr_spec (fun a : Fin K => gx x a.val j) (top_mono hx j hj) ⟨i, hi⟩

lemma gx_left (hx : Valid x) (i : ℕ) (hi : i < K + 3) (j : ℕ) (hj : j < K) :
    gx x i j = decide (tr x i ≤ j) :=
  thr_spec (fun a : Fin K => gx x i a.val) (left_mono hx i hi) ⟨j, hj⟩

lemma lt_tc (hx : Valid x) (j : ℕ) (hj : j < K + 3) (i : ℕ) (hi : i < K) :
    i < tc x j ↔ gx x i j = false := by
  rw [gx_top hx j hj i hi]
  constructor
  · intro h; exact decide_eq_false (by omega)
  · intro h; by_contra h'; rw [decide_eq_true (by omega)] at h; exact absurd h (by decide)

lemma lt_tr (hx : Valid x) (i : ℕ) (hi : i < K + 3) (j : ℕ) (hj : j < K) :
    j < tr x i ↔ gx x i j = false := by
  rw [gx_left hx i hi j hj]
  constructor
  · intro h; exact decide_eq_false (by omega)
  · intro h; by_contra h'; rw [decide_eq_true (by omega)] at h; exact absurd h (by decide)

end

/-! ### The top-left block -/

section
variable {K : ℕ}

def blockA (x : Fin (K + 3) → Fin (K + 3) → Bool) : Fin K → Fin K → Bool :=
  fun i j => x (Fin.castAdd 3 i) (Fin.castAdd 3 j)

lemma blockA_eq (x : Fin (K + 3) → Fin (K + 3) → Bool) (i j : Fin K) :
    blockA x i j = gx x i.val j.val :=
  (gx_fin x (Fin.castAdd 3 i) (Fin.castAdd 3 j)).symm

def Ag (A : Fin K → Fin K → Bool) (i j : ℕ) : Bool :=
  if h : i < K ∧ j < K then A ⟨i, h.1⟩ ⟨j, h.2⟩ else false

lemma Ag_mono {A : Fin K → Fin K → Bool} (hA : IsMon A) {i i' j j' : ℕ} (hi : i ≤ i')
    (hj : j ≤ j') (hi' : i' < K) (hj' : j' < K) : Ag A i j ≤ Ag A i' j' := by
  unfold Ag
  rw [dif_pos ⟨by omega, by omega⟩, dif_pos ⟨hi', hj'⟩]
  exact hA ⟨i, by omega⟩ ⟨i', hi'⟩ ⟨j, by omega⟩ ⟨j', hj'⟩ hi hj

def Tr (A : Fin K → Fin K → Bool) : Finset ℕ :=
  (range (K + 1)).filter fun t => ∀ i : Fin K, i.val < t → ∀ j, A i j = false

def Tc (A : Fin K → Fin K → Bool) : Finset ℕ :=
  (range (K + 1)).filter fun t => ∀ j : Fin K, j.val < t → ∀ i, A i j = false

noncomputable def V (K : ℕ) : Finset (Fin (K + 3) → Fin (K + 3) → Bool) :=
  open Classical in univ.filter Valid

noncomputable def fib (A : Fin K → Fin K → Bool) : Finset (Fin (K + 3) → Fin (K + 3) → Bool) :=
  (V K).filter fun x => blockA x = A

lemma mem_fib {A : Fin K → Fin K → Bool} {x : Fin (K + 3) → Fin (K + 3) → Bool} :
    x ∈ fib A ↔ Valid x ∧ blockA x = A := by
  simp [fib, V]

lemma gx_of_fib {A : Fin K → Fin K → Bool} {x : Fin (K + 3) → Fin (K + 3) → Bool}
    (hb : blockA x = A) (i j : ℕ) (hi : i < K) (hj : j < K) : gx x i j = Ag A i j := by
  have := blockA_eq x ⟨i, hi⟩ ⟨j, hj⟩
  rw [hb] at this
  rw [← this, Ag, dif_pos ⟨hi, hj⟩]

lemma isMon_blockA {x : Fin (K + 3) → Fin (K + 3) → Bool} (hx : Valid x) : IsMon (blockA x) := by
  intro i i' j j' hi hj
  rw [blockA_eq, blockA_eq]
  have h1 : gx x i j ≤ gx x i j' := left_mono hx i (by have := i.isLt; omega) j j' hj
  have h2 : gx x i j' ≤ gx x i' j' := top_mono hx j' (by have := j'.isLt; omega) i i' hi
  exact le_trans h1 h2

/-- The parametrisation of a fibre over a nonzero monotone block. -/
def tg (τ : Fin 3 → ℕ) (m : ℕ) : ℕ := if h : m < 3 then τ ⟨m, h⟩ else 0

def phi (A : Fin K → Fin K → Bool) (τ σ : Fin 3 → ℕ) (i j : ℕ) : Bool :=
  if i < K then (if j < K then Ag A i j else decide (tg τ (j - K) ≤ i))
  else (if j < K then decide (tg σ (i - K) ≤ j) else true)

def Φ (A : Fin K → Fin K → Bool) (τ σ : Fin 3 → ℕ) : Fin (K + 3) → Fin (K + 3) → Bool :=
  fun i j => phi A τ σ i.val j.val

lemma gx_Φ (A : Fin K → Fin K → Bool) (τ σ : Fin 3 → ℕ) (i j : ℕ) (hi : i < K + 3)
    (hj : j < K + 3) : gx (Φ A τ σ) i j = phi A τ σ i j := by
  simp [gx, Φ, hi, hj]

def ψ (x : Fin (K + 3) → Fin (K + 3) → Bool) : (Fin 3 → ℕ) × (Fin 3 → ℕ) :=
  (fun m => tc x (K + m.val), fun m => tr x (K + m.val))

lemma tg_of (τ : Fin 3 → ℕ) (m : ℕ) (hm : m < 3) : tg τ m = τ ⟨m, hm⟩ := by
  simp [tg, hm]

lemma mem_Tr {A : Fin K → Fin K → Bool} {t : ℕ} :
    t ∈ Tr A ↔ t < K + 1 ∧ ∀ i : Fin K, i.val < t → ∀ j, A i j = false := by
  simp [Tr]

lemma mem_Tc {A : Fin K → Fin K → Bool} {t : ℕ} :
    t ∈ Tc A ↔ t < K + 1 ∧ ∀ j : Fin K, j.val < t → ∀ i, A i j = false := by
  simp [Tc]

lemma card_filter_lt_eq (t : ℕ) (ht : t ≤ K) :
    (univ.filter fun a : Fin K => a.val < t).card = t := by
  rw [Fin.card_filter_val_lt]; omega

lemma card_fib {A : Fin K → Fin K → Bool} (hA : IsMon A) (hne : ∃ i j, A i j = true) :
    (fib A).card = (Tr A).card ^ 3 * (Tc A).card ^ 3 := by
  obtain ⟨i0, j0, h0⟩ := hne
  have hAg0 : Ag A i0.val j0.val = true := by rw [Ag, dif_pos ⟨i0.isLt, j0.isLt⟩]; exact h0
  have hcard : (Tr A).card ^ 3 * (Tc A).card ^ 3 =
      (Fintype.piFinset (fun _ : Fin 3 => Tr A) ×ˢ Fintype.piFinset (fun _ : Fin 3 => Tc A)).card := by
    simp [card_product, Fintype.card_piFinset]
  rw [hcard]
  apply card_nbij' ψ (fun p => Φ A p.1 p.2)
  · -- forward map lands in the parameter set
    intro x hxm
    rw [Finset.mem_coe, mem_fib] at hxm
    obtain ⟨hx, hb⟩ := hxm
    have hx0 : gx x i0.val j0.val = true := by
      rw [gx_of_fib hb _ _ i0.isLt j0.isLt]; exact hAg0
    rw [Finset.mem_coe, mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor
    · intro m
      rw [mem_Tr]
      refine ⟨Nat.lt_succ_of_le (tc_le x (K + m.val)), ?_⟩
      intro i hi j
      by_contra hc
      have hc' : gx x i.val j.val = true := by
        rw [gx_of_fib hb _ _ i.isLt j.isLt, Ag, dif_pos ⟨i.isLt, j.isLt⟩]
        simpa using hc
      have hf : gx x i.val (K + m.val) = false :=
        (lt_tc hx (K + m.val) (by omega) i.val i.isLt).mp hi
      have := row_mono_of_true hx (by have := i.isLt; omega) j.isLt hc' j.val (K + m.val)
        (by have := j.isLt; omega) (by omega)
      rw [hc', hf] at this
      exact absurd this (by decide)
    · intro m
      rw [mem_Tc]
      refine ⟨Nat.lt_succ_of_le (tr_le x (K + m.val)), ?_⟩
      intro j hj i
      by_contra hc
      have hc' : gx x i.val j.val = true := by
        rw [gx_of_fib hb _ _ i.isLt j.isLt, Ag, dif_pos ⟨i.isLt, j.isLt⟩]
        simpa using hc
      have hf : gx x (K + m.val) j.val = false :=
        (lt_tr hx (K + m.val) (by omega) j.val j.isLt).mp hj
      have := col_mono_of_true hx (by have := j.isLt; omega) i.isLt hc' i.val (K + m.val)
        (by have := i.isLt; omega) (by omega)
      rw [hc', hf] at this
      exact absurd this (by decide)
  · -- backward map lands in the fibre
    intro p hp
    rw [Finset.mem_coe, mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
    obtain ⟨hτ, hσ⟩ := hp
    rw [Finset.mem_coe, mem_fib]
    constructor
    · rw [valid_iff]
      constructor
      · intro i
        by_cases hi : i.val < K
        · by_cases hz : ∀ j, j < K → Ag A i.val j = false
          · right
            intro j hj
            rw [gx_Φ _ _ _ _ _ i.isLt (by omega), phi, if_pos hi, if_pos hj]
            exact hz j hj
          · left
            push_neg at hz
            obtain ⟨j1, hj1, hA1⟩ := hz
            have hτle : ∀ m : Fin 3, p.1 m ≤ i.val := by
              intro m
              by_contra hlt
              have := ((mem_Tr.mp (hτ m)).2 ⟨i.val, hi⟩ (by show i.val < p.1 m; omega) ⟨j1, hj1⟩)
              rw [Ag, dif_pos ⟨hi, hj1⟩, this] at hA1
              exact Bool.false_ne_true (by simpa using hA1)
            intro j j' hjj hj'
            rw [gx_Φ _ _ _ _ _ i.isLt (by omega), gx_Φ _ _ _ _ _ i.isLt hj', phi, phi]
            by_cases hj'K : j' < K
            · have hjK : j < K := by omega
              simp only [hi, hj'K, hjK, ↓reduceIte]
              exact Ag_mono hA le_rfl hjj hi hj'K
            · have h3 : decide (tg p.1 (j' - K) ≤ i.val) = true :=
                decide_eq_true (by rw [tg_of _ (j' - K) (by omega)]; exact hτle _)
              simp only [hi, hj'K, h3, ↓reduceIte]
              exact Bool.le_true _
        · left
          intro j j' hjj hj'
          rw [gx_Φ _ _ _ _ _ i.isLt (by omega), gx_Φ _ _ _ _ _ i.isLt hj', phi, phi]
          by_cases hj'K : j' < K
          · have hjK : j < K := by omega
            simp only [hi, hj'K, hjK, ↓reduceIte]
            exact dec_mono hjj
          · simp only [hi, hj'K, ↓reduceIte]
            exact Bool.le_true _
      · intro j
        by_cases hj : j.val < K
        · by_cases hz : ∀ i, i < K → Ag A i j.val = false
          · right
            intro i hi
            rw [gx_Φ _ _ _ _ _ (by omega) j.isLt, phi, if_pos hi, if_pos hj]
            exact hz i hi
          · left
            push_neg at hz
            obtain ⟨i1, hi1, hA1⟩ := hz
            have hσle : ∀ m : Fin 3, p.2 m ≤ j.val := by
              intro m
              by_contra hlt
              have := ((mem_Tc.mp (hσ m)).2 ⟨j.val, hj⟩ (by show j.val < p.2 m; omega) ⟨i1, hi1⟩)
              rw [Ag, dif_pos ⟨hi1, hj⟩, this] at hA1
              exact Bool.false_ne_true (by simpa using hA1)
            intro i i' hii hi'
            rw [gx_Φ _ _ _ _ _ (by omega) j.isLt, gx_Φ _ _ _ _ _ hi' j.isLt, phi, phi]
            by_cases hi'K : i' < K
            · have hiK : i < K := by omega
              simp only [hi'K, hiK, hj, ↓reduceIte]
              exact Ag_mono hA hii le_rfl hi'K hj
            · have h3 : decide (tg p.2 (i' - K) ≤ j.val) = true :=
                decide_eq_true (by rw [tg_of _ (i' - K) (by omega)]; exact hσle _)
              simp only [hi'K, hj, h3, ↓reduceIte]
              exact Bool.le_true _
        · left
          intro i i' hii hi'
          rw [gx_Φ _ _ _ _ _ (by omega) j.isLt, gx_Φ _ _ _ _ _ hi' j.isLt, phi, phi]
          by_cases hi'K : i' < K
          · have hiK : i < K := by omega
            simp only [hi'K, hiK, hj, ↓reduceIte]
            exact dec_mono hii
          · simp only [hi'K, hj, ↓reduceIte]
            exact Bool.le_true _
    · funext i j
      rw [blockA_eq, gx_Φ _ _ _ _ _ (by have := i.isLt; omega) (by have := j.isLt; omega), phi,
        if_pos i.isLt, if_pos j.isLt, Ag, dif_pos ⟨i.isLt, j.isLt⟩]
  · -- left inverse
    intro x hxm
    rw [Finset.mem_coe, mem_fib] at hxm
    obtain ⟨hx, hb⟩ := hxm
    have hx0 : gx x i0.val j0.val = true := by
      rw [gx_of_fib hb _ _ i0.isLt j0.isLt]; exact hAg0
    funext i j
    show phi A (ψ x).1 (ψ x).2 i.val j.val = x i j
    rw [← gx_fin x i j, phi]
    have hi3 := i.isLt
    have hj3 := j.isLt
    by_cases hi : i.val < K
    · rw [if_pos hi]
      by_cases hj : j.val < K
      · rw [if_pos hj, gx_of_fib hb _ _ hi hj]
      · rw [if_neg hj, tg_of _ _ (by omega), gx_top hx j.val hj3 i.val hi]
        show decide (tc x (K + (j.val - K)) ≤ i.val) = decide (tc x j.val ≤ i.val)
        rw [show K + (j.val - K) = j.val by omega]
    · rw [if_neg hi]
      by_cases hj : j.val < K
      · rw [if_pos hj, tg_of _ _ (by omega), gx_left hx i.val hi3 j.val hj]
        show decide (tr x (K + (i.val - K)) ≤ j.val) = decide (tr x i.val ≤ j.val)
        rw [show K + (i.val - K) = i.val by omega]
      · rw [if_neg hj]
        have h1 : gx x i0.val j.val = true := by
          have := row_mono_of_true hx (by omega) j0.isLt hx0 j0.val j.val (by omega) hj3
          rw [hx0] at this
          exact bool_true_le this
        have := col_mono_of_true hx hj3 i0.isLt h1 i0.val i.val (by omega) hi3
        rw [h1] at this
        exact (bool_true_le this).symm
  · -- right inverse
    intro p hp
    rw [Finset.mem_coe, mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
    obtain ⟨hτ, hσ⟩ := hp
    ext m
    · show tc (Φ A p.1 p.2) (K + m.val) = p.1 m
      have hle : p.1 m ≤ K := by have := (mem_Tr.mp (hτ m)).1; omega
      rw [tc, ← card_filter_lt_eq (p.1 m) hle]
      congr 1
      apply filter_congr
      intro a _
      rw [gx_Φ _ _ _ _ _ (by have := a.isLt; omega) (by omega), phi, if_pos a.isLt,
        if_neg (by omega), show K + m.val - K = m.val by omega, tg_of _ _ m.isLt]
      simp
    · show tr (Φ A p.1 p.2) (K + m.val) = p.2 m
      have hle : p.2 m ≤ K := by have := (mem_Tc.mp (hσ m)).1; omega
      rw [tr, ← card_filter_lt_eq (p.2 m) hle]
      congr 1
      apply filter_congr
      intro a _
      rw [gx_Φ _ _ _ _ _ (by omega) (by have := a.isLt; omega), phi, if_neg (by omega),
        if_pos a.isLt, show K + m.val - K = m.val by omega, tg_of _ _ m.isLt]
      simp

/-- The fibre over the zero block is small. -/
lemma card_fib_zero :
    (fib (fun _ _ => false : Fin K → Fin K → Bool)).card ≤ (K + 1) ^ 3 * ((K + 1) ^ 3 * 512) := by
  have hT : (Fintype.piFinset (fun _ : Fin 3 => range (K + 1)) ×ˢ
      (Fintype.piFinset (fun _ : Fin 3 => range (K + 1)) ×ˢ
        (univ : Finset (Fin 3 → Fin 3 → Bool)))).card = (K + 1) ^ 3 * ((K + 1) ^ 3 * 512) := by
    simp [card_product, Fintype.card_piFinset]
  rw [← hT]
  apply card_le_card_of_injOn
    (fun x => ((ψ x).1, (ψ x).2, fun a b : Fin 3 => x (Fin.natAdd K a) (Fin.natAdd K b)))
  · intro x _
    simp only [Finset.mem_coe, mem_product, Fintype.mem_piFinset, mem_range, mem_univ, and_true]
    exact ⟨fun m => by have := tc_le x (K + m.val); simp only [ψ]; omega,
      fun m => by have := tr_le x (K + m.val); simp only [ψ]; omega⟩
  · intro x hxm y hym hxy
    rw [Finset.mem_coe, mem_fib] at hxm hym
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2, h3⟩ := hxy
    funext i j
    rw [← gx_fin x i j, ← gx_fin y i j]
    have hi3 := i.isLt
    have hj3 := j.isLt
    by_cases hi : i.val < K
    · by_cases hj : j.val < K
      · rw [gx_of_fib hxm.2 _ _ hi hj, gx_of_fib hym.2 _ _ hi hj]
      · have e := congrFun h1 ⟨j.val - K, by omega⟩
        simp only [ψ, show K + (j.val - K) = j.val by omega] at e
        rw [gx_top hxm.1 _ hj3 _ hi, gx_top hym.1 _ hj3 _ hi, e]
    · by_cases hj : j.val < K
      · have e := congrFun h2 ⟨i.val - K, by omega⟩
        simp only [ψ, show K + (i.val - K) = i.val by omega] at e
        rw [gx_left hxm.1 _ hi3 _ hj, gx_left hym.1 _ hi3 _ hj, e]
      · have e := congrFun (congrFun h3 ⟨i.val - K, by omega⟩) ⟨j.val - K, by omega⟩
        have ei : Fin.natAdd K (⟨i.val - K, by omega⟩ : Fin 3) = i := Fin.ext (by simp; omega)
        have ej : Fin.natAdd K (⟨j.val - K, by omega⟩ : Fin 3) = j := Fin.ext (by simp; omega)
        rw [ei, ej] at e
        rw [gx_fin, gx_fin, e]

lemma card_cube (P : ℕ → Prop) [DecidablePred P] (hP : ∀ a b, a ≤ b → P b → P a) (n : ℕ) :
    ((range n).filter P).card ^ 3 = ∑ a ∈ range n, if P a then d a else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, range_add_one, filter_insert]
    by_cases hn : P n
    · rw [if_pos hn, if_pos hn, card_insert_of_notMem (by simp), ← ih]
      have : (range n).filter P = range n :=
        filter_true_of_mem (fun a ha => hP a n (by simp at ha; omega) hn)
      rw [this, card_range, d]
      ring
    · rw [if_neg hn, if_neg hn, ih, add_zero]

lemma sum_weights :
    ∑ A ∈ monSet K K 0 0, (Tr A).card ^ 3 * (Tc A).card ^ 3 = F K := by
  have hcube : ∀ A : Fin K → Fin K → Bool, (Tr A).card ^ 3 * (Tc A).card ^ 3 =
      ∑ a ∈ range (K + 1), ∑ b ∈ range (K + 1),
        if (∀ i : Fin K, i.val < a → ∀ j, A i j = false) ∧
          (∀ j : Fin K, j.val < b → ∀ i, A i j = false) then d a * d b else 0 := by
    intro A
    rw [Tr, Tc, card_cube _ (fun a b hab hb i hi j => hb i (by omega) j),
      card_cube _ (fun a b hab hb j hj i => hb j (by omega) i), sum_mul_sum]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    rw [ite_zero_mul_ite_zero]
  simp_rw [hcube]
  rw [sum_comm]
  unfold F
  apply sum_congr rfl; intro a ha
  rw [sum_comm]
  apply sum_congr rfl; intro b hb
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
  have hfilt : (monSet K K 0 0).filter (fun A : Fin K → Fin K → Bool =>
      (∀ i : Fin K, i.val < a → ∀ j, A i j = false) ∧
        (∀ j : Fin K, j.val < b → ∀ i, A i j = false)) = monSet K K a b := by
    ext A
    simp only [monSet, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hm, -, -⟩, hr, hc⟩; exact ⟨hm, hr, hc⟩
    · rintro ⟨hm, hr, hc⟩
      exact ⟨⟨hm, fun i hi => absurd hi (Nat.not_lt_zero _),
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩, hr, hc⟩
  rw [hfilt, card_monSet K K a b (by simp at ha; omega) (by simp at hb; omega)]
  ring

/-- The exact decomposition of the count. -/
theorem count_decomp (K : ℕ) :
    (V K).card + (K + 1) ^ 6 = F K + (fib (fun _ _ => false : Fin K → Fin K → Bool)).card := by
  have h1 : (V K).card = ∑ A ∈ (univ : Finset (Fin K → Fin K → Bool)), (fib A).card :=
    card_eq_sum_card_fiberwise (fun x _ => mem_univ (blockA x))
  have h2 : ∑ A ∈ (univ : Finset (Fin K → Fin K → Bool)), (fib A).card =
      ∑ A ∈ monSet K K 0 0, (fib A).card := by
    symm
    apply sum_subset (subset_univ _)
    intro A _ hA
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_fib] at hx
    apply hA
    simp only [monSet, mem_filter, mem_univ, true_and]
    rw [← hx.2]
    exact ⟨isMon_blockA hx.1, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  have h0 : (fun _ _ => false : Fin K → Fin K → Bool) ∈ monSet K K 0 0 := by
    simp only [monSet, mem_filter, mem_univ, true_and]
    refine ⟨fun _ _ _ _ _ _ => le_rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  have h3 : ∑ A ∈ (monSet K K 0 0).erase (fun _ _ => false), (fib A).card =
      ∑ A ∈ (monSet K K 0 0).erase (fun _ _ => false), (Tr A).card ^ 3 * (Tc A).card ^ 3 := by
    apply sum_congr rfl
    intro A hA
    rw [mem_erase] at hA
    obtain ⟨hne, hAm⟩ := hA
    simp only [monSet, mem_filter, mem_univ, true_and] at hAm
    apply card_fib hAm.1
    by_contra hc
    push_neg at hc
    exact hne (funext fun i => funext fun j => by simpa using hc i j)
  have hTr0 : (Tr (fun _ _ => false : Fin K → Fin K → Bool)).card = K + 1 := by
    rw [Tr, filter_true_of_mem (fun _ _ _ _ _ => rfl), card_range]
  have hTc0 : (Tc (fun _ _ => false : Fin K → Fin K → Bool)).card = K + 1 := by
    rw [Tc, filter_true_of_mem (fun _ _ _ _ _ => rfl), card_range]
  rw [h1, h2, ← sum_weights, ← add_sum_erase _ _ h0, ← add_sum_erase _ _ h0, h3, hTr0, hTc0]
  ring

end

end A202454


open Finset Filter Topology Real

namespace A202454

lemma cb_pos (K : ℕ) : (0 : ℝ) < K.centralBinom := by exact_mod_cast Nat.centralBinom_pos K

/-- `C(2n, n) √n / 4^n → 1/√π`, from Stirling's formula. -/
lemma cb_asymp :
    Tendsto (fun n : ℕ => (n.centralBinom : ℝ) * √n / 4 ^ n) atTop (𝓝 (1 / √π)) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 : Tendsto (fun n : ℕ => Stirling.stirlingSeq (2 * n)) atTop (𝓝 √π) :=
    hs.comp (tendsto_id.const_mul_atTop' (by norm_num : (0 : ℕ) < 2))
  have hpi : (0 : ℝ) < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hlim : Tendsto (fun n : ℕ => Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2)
      atTop (𝓝 (√π / √π ^ 2)) := h2.div (hs.pow 2) (by positivity)
  rw [show √π / √π ^ 2 = 1 / √π by field_simp] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : ((2 * n).factorial : ℝ) = n.centralBinom * (n.factorial : ℝ) ^ 2 := by
    rw [Nat.centralBinom, ← Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n),
      show 2 * n - n = n by omega]
    push_cast; ring
  have e2 : √(2 * ((2 * n : ℕ) : ℝ)) = 2 * √n := by
    push_cast
    rw [show (2 : ℝ) * (2 * n) = 2 ^ 2 * n by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have e1 : (((2 * n : ℕ) : ℝ) / exp 1) ^ (2 * n) = 4 ^ n * (((n : ℝ) / exp 1) ^ n) ^ 2 := by
    push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_div_assoc, mul_pow]
    ring
  have e3 : √(2 * (n : ℝ)) ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
  have e4 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have hx : 0 < ((n : ℝ) / exp 1) ^ n := by positivity
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  simp only [Stirling.stirlingSeq]
  rw [e2, e1, hf]
  generalize ((n : ℝ) / exp 1) ^ n = u at hx ⊢
  rw [div_pow, mul_pow, e3]
  generalize √(n : ℝ) = s at e4 hsq ⊢
  rw [← e4]
  have h1 := hfac.ne'
  have h2 := hx.ne'
  have h3 := hsq.ne'
  field_simp

lemma lim_frac (p q : ℝ) (hq : 0 < q) :
    Tendsto (fun K : ℕ => ((K : ℝ) + p) / (K + q)) atTop (𝓝 1) := by
  have h : Tendsto (fun K : ℕ => 1 + (p - q) / ((K : ℝ) + q)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ q tendsto_natCast_atTop_atTop))
  rw [add_zero] at h
  refine h.congr fun K => ?_
  have : (0 : ℝ) < K + q := by positivity
  field_simp
  ring

/-- `C(2K+2, K+1+e)` for `e = 0, 1, 2`. -/
def Zd (e K : ℕ) : ℕ := (2 * K + 2).choose (K + 1 + e)

lemma Zd0_lim : Tendsto (fun K : ℕ => (Zd 0 K : ℝ) / K.centralBinom) atTop (𝓝 4) := by
  have h : Tendsto (fun K : ℕ => 4 * (((K : ℝ) + 1 / 2) / (K + 1))) atTop (𝓝 (4 * 1)) :=
    (lim_frac _ _ one_pos).const_mul 4
  rw [mul_one] at h
  refine h.congr fun K => ?_
  have hc := Nat.succ_mul_centralBinom_succ K
  have hZ : Zd 0 K = (K + 1).centralBinom := by
    rw [Zd, Nat.centralBinom, show 2 * (K + 1) = 2 * K + 2 by ring, add_zero]
  rw [hZ]
  have hc' : ((K : ℝ) + 1) * ((K + 1).centralBinom : ℝ) = 2 * (2 * K + 1) * K.centralBinom := by
    exact_mod_cast hc
  have hp := cb_pos K
  field_simp
  nlinarith [hc']

lemma Zd1_eq (K : ℕ) : (Zd 1 K : ℝ) * (K + 2) = Zd 0 K * (K + 1) := by
  have h := Nat.choose_succ_right_eq (2 * K + 2) (K + 1)
  rw [show 2 * K + 2 - (K + 1) = K + 1 by omega] at h
  simp only [Zd]
  rw [show K + 1 + 1 = K + 1 + 1 from rfl] at h
  have h' : (((2 * K + 2).choose (K + 1 + 1) : ℕ) : ℝ) * ((K : ℝ) + 1 + 1) =
      ((2 * K + 2).choose (K + 1) : ℝ) * ((K : ℝ) + 1) := by exact_mod_cast h
  rw [add_zero]
  linarith [h']

lemma Zd2_eq (K : ℕ) : (Zd 2 K : ℝ) * (K + 3) = Zd 1 K * K := by
  have h := Nat.choose_succ_right_eq (2 * K + 2) (K + 2)
  rw [show 2 * K + 2 - (K + 2) = K by omega] at h
  simp only [Zd]
  have h' : (((2 * K + 2).choose (K + 2 + 1) : ℕ) : ℝ) * ((K : ℝ) + 2 + 1) =
      ((2 * K + 2).choose (K + 2) : ℝ) * (K : ℝ) := by exact_mod_cast h
  rw [show K + 1 + 2 = K + 2 + 1 by ring, show K + 1 + 1 = K + 2 by ring]
  linarith [h']

lemma Zd1_lim : Tendsto (fun K : ℕ => (Zd 1 K : ℝ) / K.centralBinom) atTop (𝓝 4) := by
  have h := Zd0_lim.mul (lim_frac 1 2 two_pos)
  rw [mul_one] at h
  refine h.congr fun K => ?_
  have h1 := Zd1_eq K
  have hp := cb_pos K
  have : (0 : ℝ) < K + 2 := by positivity
  field_simp
  linarith [h1]

lemma Zd2_lim : Tendsto (fun K : ℕ => (Zd 2 K : ℝ) / K.centralBinom) atTop (𝓝 4) := by
  have h := Zd1_lim.mul (lim_frac 0 3 three_pos)
  rw [mul_one] at h
  refine h.congr fun K => ?_
  have h1 := Zd2_eq K
  have hp := cb_pos K
  have : (0 : ℝ) < K + 3 := by positivity
  field_simp
  simp only [add_zero]
  linarith [h1]

def eij (i j : ℕ) : ℕ := if i = j then 0 else if i = 2 ∧ j = 0 ∨ i = 0 ∧ j = 2 then 2 else 1

lemma B_eq (i j : ℕ) (hi : i < 3) (hj : j < 3) (K : ℕ) (hK : 2 ≤ K) :
    B i j K = Zd (eij i j) K := by
  unfold B Zd
  rw [show K + 1 + j + (K - j) + 1 = 2 * K + 2 by omega]
  interval_cases i <;> interval_cases j <;> simp only [eij] <;> norm_num <;>
    first
    | (congr 1; omega)
    | exact Nat.choose_symm_of_eq_add (by omega)

lemma Zd_lim (e : ℕ) (he : e < 3) :
    Tendsto (fun K : ℕ => (Zd e K : ℝ) / K.centralBinom) atTop (𝓝 4) := by
  interval_cases e
  · exact Zd0_lim
  · exact Zd1_lim
  · exact Zd2_lim

lemma B_lim (i j : ℕ) (hi : i < 3) (hj : j < 3) :
    Tendsto (fun K : ℕ => (B i j K : ℝ) / K.centralBinom) atTop (𝓝 4) := by
  have he : eij i j < 3 := by unfold eij; split_ifs <;> omega
  refine (Zd_lim _ he).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with K hK
  rw [B_eq i j hi hj K hK]

/-- Anything of size `poly(K) · 2^K` is negligible against `C(2K, K)`. -/
lemma small (f : ℕ → ℝ) (C : ℝ) (k : ℕ) (h0 : ∀ K, 0 ≤ f K)
    (h : ∀ K, f K ≤ C * ((K : ℝ) + 1) ^ k * 2 ^ K) :
    Tendsto (fun K => f K / K.centralBinom) atTop (𝓝 0) := by
  have hC : 0 ≤ C := by have := (h0 0).trans (h 0); simpa using this
  have hg : Tendsto (fun K : ℕ => ((K : ℝ) + 1) ^ (k + 1) / 2 ^ K) atTop (𝓝 0) := by
    have := ((tendsto_pow_const_div_const_pow_of_one_lt (k + 1) (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)).const_mul 2
    rw [mul_zero] at this
    refine this.congr fun K => ?_
    simp only [Function.comp, Nat.cast_add, Nat.cast_one, pow_succ 2 K]
    field_simp
    all_goals try ring
  have hup := hg.const_mul (2 * C)
  rw [mul_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun K => div_nonneg (h0 K) (cb_pos K).le) (fun K => ?_)
  have hcb : (4 : ℝ) ^ K ≤ (2 * K + 1) * K.centralBinom := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_central_binom K
  have hp := cb_pos K
  rw [← mul_div_assoc, div_le_div_iff₀ hp (by positivity)]
  have hX : 0 ≤ C * ((K : ℝ) + 1) ^ k := by positivity
  calc f K * 2 ^ K ≤ C * ((K : ℝ) + 1) ^ k * 2 ^ K * 2 ^ K :=
        mul_le_mul_of_nonneg_right (h K) (by positivity)
    _ = C * ((K : ℝ) + 1) ^ k * 4 ^ K := by
        rw [show (4 : ℝ) ^ K = 2 ^ K * 2 ^ K by rw [← mul_pow]; norm_num]; ring
    _ ≤ C * ((K : ℝ) + 1) ^ k * ((2 * K + 1) * K.centralBinom) :=
        mul_le_mul_of_nonneg_left hcb hX
    _ = (C * ((K : ℝ) + 1) ^ k * K.centralBinom) * (2 * K + 1) := by ring
    _ ≤ (C * ((K : ℝ) + 1) ^ k * K.centralBinom) * (2 * (K + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * C * ((K : ℝ) + 1) ^ (k + 1) * K.centralBinom := by ring

lemma corr_le (i j K : ℕ) (hi : i < 3) (hj : j < 3) :
    corr i j K ≤ 108 * (K + 1) ^ 2 * 2 ^ K := by
  have hterm : ∀ t ∈ range (j + 1),
      (K + 1 + t).choose i * (j - t + (K - j)).choose (K - j) ≤ (K + 3) ^ 2 * 2 ^ (K + 2) := by
    intro t ht
    have ht' : t ≤ 2 := by have := mem_range.mp ht; omega
    apply Nat.mul_le_mul
    · calc (K + 1 + t).choose i ≤ (K + 1 + t) ^ i := Nat.choose_le_pow _ _
        _ ≤ (K + 3) ^ i := Nat.pow_le_pow_left (by omega) _
        _ ≤ (K + 3) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    · calc (j - t + (K - j)).choose (K - j) ≤ 2 ^ (j - t + (K - j)) := Nat.choose_le_two_pow _ _
        _ ≤ 2 ^ (K + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hs := sum_le_card_nsmul _ _ _ hterm
  rw [card_range, smul_eq_mul] at hs
  unfold corr
  have h1 : (K + 3) ^ 2 ≤ 9 * (K + 1) ^ 2 := by
    calc (K + 3) ^ 2 ≤ (3 * (K + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 9 * (K + 1) ^ 2 := by ring
  calc _ ≤ (j + 1) * ((K + 3) ^ 2 * 2 ^ (K + 2)) := hs
    _ ≤ 3 * ((K + 3) ^ 2 * 2 ^ (K + 2)) := Nat.mul_le_mul_right _ (by omega)
    _ = 12 * (K + 3) ^ 2 * 2 ^ K := by ring
    _ ≤ 12 * (9 * (K + 1) ^ 2) * 2 ^ K := by gcongr
    _ = 108 * (K + 1) ^ 2 * 2 ^ K := by ring

lemma F_lim : Tendsto (fun K : ℕ => (F K : ℝ) / K.centralBinom) atTop (𝓝 676) := by
  have hB : Tendsto (fun K : ℕ => ∑ i ∈ range 3, ∑ j ∈ range 3,
      (c i * c j : ℝ) * ((B i j K : ℝ) / K.centralBinom)) atTop
      (𝓝 (∑ i ∈ range 3, ∑ j ∈ range 3, (c i * c j : ℝ) * 4)) := by
    apply tendsto_finset_sum; intro i hi
    apply tendsto_finset_sum; intro j hj
    exact (B_lim i j (mem_range.mp hi) (mem_range.mp hj)).const_mul _
  have hC : Tendsto (fun K : ℕ => ∑ i ∈ range 3, ∑ j ∈ range 3,
      (c i * c j : ℝ) * ((corr i j K : ℝ) / K.centralBinom)) atTop
      (𝓝 (∑ i ∈ range 3, ∑ j ∈ range 3, (c i * c j : ℝ) * 0)) := by
    apply tendsto_finset_sum; intro i hi
    apply tendsto_finset_sum; intro j hj
    refine (small (fun K => (corr i j K : ℝ)) 108 2 (fun K => by positivity) (fun K => ?_)).const_mul _
    exact_mod_cast corr_le i j K (mem_range.mp hi) (mem_range.mp hj)
  have h := hB.sub hC
  have hval : (∑ i ∈ range 3, ∑ j ∈ range 3, (c i * c j : ℝ) * 4) -
      ∑ i ∈ range 3, ∑ j ∈ range 3, (c i * c j : ℝ) * 0 = 676 := by
    simp [sum_range_succ, c]; norm_num
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with K hK
  have hcl := F_closed K hK
  have hcl' : (F K : ℝ) = ∑ i ∈ range 3, ∑ j ∈ range 3, (c i * c j : ℝ) * B i j K -
      ∑ i ∈ range 3, ∑ j ∈ range 3, (c i * c j : ℝ) * corr i j K := by
    have : (F K : ℝ) + ∑ i ∈ range 3, ∑ j ∈ range 3, (c i * c j : ℝ) * corr i j K =
        ∑ i ∈ range 3, ∑ j ∈ range 3, (c i * c j : ℝ) * B i j K := by exact_mod_cast hcl
    linarith
  rw [hcl', sub_div, sum_div, sum_div]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> rw [sum_div] <;> apply sum_congr rfl <;>
    intro j _ <;> ring

lemma V_lim : Tendsto (fun K : ℕ => ((V K).card : ℝ) / K.centralBinom) atTop (𝓝 676) := by
  have h1 := small (fun K => ((fib (fun _ _ => false : Fin K → Fin K → Bool)).card : ℝ)) 512 6
    (fun K => by positivity) (fun K => by
      have := card_fib_zero (K := K)
      have h2 : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
      have h3 : ((fib (fun _ _ => false : Fin K → Fin K → Bool)).card : ℝ) ≤
          (K + 1) ^ 3 * ((K + 1) ^ 3 * 512) := by exact_mod_cast this
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ K + 1 by positivity) 6])
  have h2 := small (fun K => ((K : ℝ) + 1) ^ 6) 1 6 (fun K => by positivity) (fun K => by
      have : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ K + 1 by positivity) 6])
  have h := (F_lim.add h1).sub h2
  rw [add_zero, sub_zero] at h
  refine h.congr fun K => ?_
  have hd := count_decomp K
  have hd' : ((V K).card : ℝ) = F K + (fib (fun _ _ => false : Fin K → Fin K → Bool)).card -
      ((K : ℝ) + 1) ^ 6 := by
    have : ((V K).card : ℝ) + ((K : ℝ) + 1) ^ 6 =
        F K + (fib (fun _ _ => false : Fin K → Fin K → Bool)).card := by exact_mod_cast hd
    linarith
  rw [hd']
  ring

/-- The count of `(n+2) × (n+2)` arrays, `n = K + 1`, has the asymptotic `169/√π · 4^n / √n`. -/
theorem V_asymp :
    Tendsto (fun n : ℕ => ((V (n - 1)).card : ℝ) / (4 ^ n / √n)) atTop (𝓝 (169 / √π)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hsq : Tendsto (fun K : ℕ => √((K : ℝ) + 1) / √K) atTop (𝓝 1) := by
    have h : Tendsto (fun K : ℕ => 1 + 1 / (K : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 1)
    rw [add_zero] at h
    have h' := (Real.continuous_sqrt.tendsto 1).comp h
    rw [Real.sqrt_one] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    simp only [Function.comp]
    rw [← Real.sqrt_div' _ hK'.le]
    congr 1
    field_simp
  have h := ((V_lim.mul cb_asymp).mul hsq).div_const 4
  rw [show 676 * (1 / √π) * 1 / 4 = 169 / √π by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hs : 0 < √(K : ℝ) := Real.sqrt_pos.mpr hK'
  have hp := cb_pos K
  push_cast
  field_simp
  try rw [Nat.add_sub_cancel]
  try ring

lemma const_bounds : 95.3480396 ≤ 169 / √π ∧ 169 / √π < 95.3480397 := by
  have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  constructor
  · have hs : √π ≤ 169 / 95.3480396 := by
      calc √π ≤ √((169 / 95.3480396) ^ 2) := Real.sqrt_le_sqrt (by
            have := Real.pi_lt_d20; norm_num at this ⊢; linarith)
        _ = 169 / 95.3480396 := Real.sqrt_sq (by norm_num)
    rw [le_div_iff₀ hpi]
    calc (95.3480396 : ℝ) * √π ≤ 95.3480396 * (169 / 95.3480396) := by gcongr
      _ = 169 := by norm_num
  · have hs : 169 / 95.3480397 < √π := by
      calc (169 / 95.3480397 : ℝ) = √((169 / 95.3480397) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < √π := Real.sqrt_lt_sqrt (by positivity) (by
            have := Real.pi_gt_d20; norm_num at this ⊢; linarith)
    rw [div_lt_iff₀ hpi]
    calc (169 : ℝ) = 95.3480397 * (169 / 95.3480397) := by norm_num
      _ < 95.3480397 * √π := by gcongr

end A202454


namespace A202454

open Finset Filter Topology Real

lemma ordered_iff {K : ℕ} (x : Fin (K + 3) → Fin (K + 3) → Bool) :
    OMA.S_oeis_a202454.Ordered x ↔ Valid x := by
  unfold OMA.S_oeis_a202454.Ordered Valid
  constructor
  · intro h
    constructor
    · intro r i hi
      have := (h ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ ⟨i + 3, hi⟩ rfl rfl rfl r).1
      rw [ext_of_lt _ i (by omega), ext_of_lt _ (i + 1) (by omega), ext_of_lt _ (i + 2) (by omega),
        ext_of_lt _ (i + 3) hi]
      exact this
    · intro r i hi
      have := (h ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ ⟨i + 3, hi⟩ rfl rfl rfl r).2
      rw [ext_of_lt _ i (by omega), ext_of_lt _ (i + 1) (by omega), ext_of_lt _ (i + 2) (by omega),
        ext_of_lt _ (i + 3) hi]
      exact this
  · rintro ⟨hr, hc⟩ i j k l hj hk hl r
    have hl' := l.isLt
    have hj1 : i.val + 1 < K + 3 := by omega
    have hk1 : i.val + 2 < K + 3 := by omega
    have hl1 : i.val + 3 < K + 3 := by omega
    have e1 : j = ⟨i.val + 1, hj1⟩ := Fin.ext hj
    have e2 : k = ⟨i.val + 2, hk1⟩ := Fin.ext (by show k.val = i.val + 2; omega)
    have e3 : l = ⟨i.val + 3, hl1⟩ := Fin.ext (by show l.val = i.val + 3; omega)
    subst e1 e2 e3
    constructor
    · have := hr r i.val (by omega)
      rwa [ext_of_lt _ i.val i.isLt, ext_of_lt _ (i.val + 1) (by omega),
        ext_of_lt _ (i.val + 2) (by omega), ext_of_lt _ (i.val + 3) (by omega)] at this
    · have := hc r i.val (by omega)
      rwa [ext_of_lt _ i.val i.isLt, ext_of_lt _ (i.val + 1) (by omega),
        ext_of_lt _ (i.val + 2) (by omega), ext_of_lt _ (i.val + 3) (by omega)] at this

lemma count_eq (K : ℕ) : OMA.S_oeis_a202454.count (K + 1) = (V K).card := by
  classical
  unfold OMA.S_oeis_a202454.count V
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact ordered_iff x

theorem solution82919 :
    ∃ c : ℝ, 0 < c ∧ Filter.Tendsto
      (fun n : ℕ => (OMA.S_oeis_a202454.count n : ℝ) / (c * 4 ^ n / Real.sqrt n))
      Filter.atTop (nhds 1) := by
  have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  refine ⟨169 / √π, by positivity, ?_⟩
  have h := V_asymp.div_const (169 / √π)
  rw [div_self (by positivity)] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨K, rfl⟩ : ∃ K, n = K + 1 := ⟨n - 1, by omega⟩
  rw [count_eq, Nat.add_sub_cancel]
  field_simp

end A202454


theorem OMA.solution : type_of% @OMA.S_oeis_a202454.main :=
  A202454.solution82919
