import OMAStatements.S_oeis_a163000
import Mathlib

open Finset OMA.S_oeis_a163000

namespace OMA.BIT

theorem s_zero : s 0 = 0 := by simp [s]

theorem s_even (m : ℕ) : s (2 * m) = s m := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp [s]
  · unfold s
    have e1 : 2 * m % 2 = 0 := by omega
    have e2 : 2 * m / 2 = m := by omega
    rw [Nat.digits_def' (by norm_num) (by omega), e1, e2]
    simp

theorem s_odd (m : ℕ) : s (2 * m + 1) = s m + 1 := by
  unfold s
  have e1 : (2 * m + 1) % 2 = 1 := by omega
  have e2 : (2 * m + 1) / 2 = m := by omega
  rw [Nat.digits_def' (by norm_num) (by omega), e1, e2]
  simp [add_comm]

theorem s_succ_le (x : ℕ) : s (x + 1) ≤ s x + 1 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.even_or_odd' x with ⟨m, rfl | rfl⟩
    · rw [s_odd, s_even]
    · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, s_even, s_odd]
      have := ih m (by omega)
      omega

theorem s_add_le (x y : ℕ) : s (x + y) ≤ s x + s y := by
  induction' h : x + y using Nat.strong_induction_on with n ih generalizing x y
  subst h
  rcases Nat.even_or_odd' x with ⟨a, rfl | rfl⟩ <;> rcases Nat.even_or_odd' y with ⟨b, rfl | rfl⟩
  · rw [show 2 * a + 2 * b = 2 * (a + b) by ring, s_even, s_even, s_even]
    rcases Nat.eq_zero_or_pos (a + b) with h | h
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; simp
    · exact ih (a + b) (by omega) a b rfl
  · rw [show 2 * a + (2 * b + 1) = 2 * (a + b) + 1 by ring, s_odd, s_even, s_odd]
    rcases Nat.eq_zero_or_pos (a + b) with h | h
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; simp [s_zero]
    · have := ih (a + b) (by omega) a b rfl
      omega
  · rw [show 2 * a + 1 + 2 * b = 2 * (a + b) + 1 by ring, s_odd, s_even, s_odd]
    rcases Nat.eq_zero_or_pos (a + b) with h | h
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; simp [s_zero]
    · have := ih (a + b) (by omega) a b rfl
      omega
  · rw [show 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) by ring, s_even, s_odd, s_odd]
    have h1 := s_succ_le (a + b)
    have h2 := ih (a + b) (by omega) a b rfl
    omega

def cnt (k d : ℕ) : ℕ := ((range (k + 1)).filter (fun u => s u + s (k - u) = s k + d)).card

theorem sum_split (f : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ range (2 * m + 1), f i = ∑ i ∈ range (m + 1), f (2 * i) + ∑ i ∈ range m, f (2 * i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun i => f (2 * i)) (m + 1), Finset.sum_range_succ (fun i => f (2 * i + 1)) m]
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    ring

theorem sum_split_odd (f : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ range (2 * m + 2), f i = ∑ i ∈ range (m + 1), f (2 * i) + ∑ i ∈ range (m + 1), f (2 * i + 1) := by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, Finset.sum_range_succ, sum_split,
    Finset.sum_range_succ (fun i => f (2 * i + 1)) m]
  ring

theorem split_even (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((range (2 * m + 1)).filter P).card
      = ((range (m + 1)).filter (fun u => P (2 * u))).card + ((range m).filter (fun u => P (2 * u + 1))).card := by
  simp only [Finset.card_filter]
  exact sum_split (fun i => if P i then 1 else 0) m

theorem split_odd (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((range (2 * m + 2)).filter P).card
      = ((range (m + 1)).filter (fun u => P (2 * u))).card + ((range (m + 1)).filter (fun u => P (2 * u + 1))).card := by
  simp only [Finset.card_filter]
  exact sum_split_odd (fun i => if P i then 1 else 0) m

theorem cnt_odd (m d : ℕ) : cnt (2 * m + 1) d = 2 * cnt m d := by
  unfold cnt
  rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, split_odd]
  have e1 : ((range (m + 1)).filter (fun u => s (2 * u) + s (2 * m + 1 - 2 * u) = s (2 * m + 1) + d))
      = (range (m + 1)).filter (fun u => s u + s (m - u) = s m + d) := by
    refine Finset.filter_congr (fun u hu => ?_)
    rw [Finset.mem_range] at hu
    rw [show 2 * m + 1 - 2 * u = 2 * (m - u) + 1 by omega, s_even, s_odd, s_odd]
    omega
  have e2 : ((range (m + 1)).filter (fun u => s (2 * u + 1) + s (2 * m + 1 - (2 * u + 1)) = s (2 * m + 1) + d))
      = (range (m + 1)).filter (fun u => s u + s (m - u) = s m + d) := by
    refine Finset.filter_congr (fun u hu => ?_)
    rw [Finset.mem_range] at hu
    rw [show 2 * m + 1 - (2 * u + 1) = 2 * (m - u) by omega, s_even, s_odd, s_odd]
    omega
  rw [e1, e2]; ring

theorem odd_part (m d : ℕ) :
    ((range m).filter (fun u => s (2 * u + 1) + s (2 * m - (2 * u + 1)) = s (2 * m) + d)).card
      = ((range m).filter (fun u => s u + s (m - 1 - u) + 2 = s m + d)).card := by
  refine congrArg Finset.card (Finset.filter_congr (fun u hu => ?_))
  rw [Finset.mem_range] at hu
  rw [show 2 * m - (2 * u + 1) = 2 * (m - 1 - u) + 1 by omega, s_odd, s_odd, s_even]
  omega

theorem cnt_even (m d : ℕ) :
    cnt (2 * m) d = cnt m d + ((range m).filter (fun u => s u + s (m - 1 - u) + 2 = s m + d)).card := by
  unfold cnt
  rw [split_even, odd_part]
  congr 1
  refine congrArg Finset.card (Finset.filter_congr (fun u hu => ?_))
  rw [Finset.mem_range] at hu
  rw [show 2 * m - 2 * u = 2 * (m - u) by omega, s_even, s_even, s_even]

theorem cnt_zero_zero : cnt 0 0 = 1 := by
  unfold cnt
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨h, _⟩; omega
  · rintro rfl; simp [s_zero]

theorem cnt_zero (k : ℕ) : cnt k 0 = 2 ^ s k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [cnt_zero_zero, s_zero]
      · have h0 : ((range m).filter (fun u => s u + s (m - 1 - u) + 2 = s m + 0)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u hu
          rw [Finset.mem_range] at hu
          have h1 := s_add_le u (m - 1 - u)
          rw [show u + (m - 1 - u) = m - 1 by omega] at h1
          have h2 := s_succ_le (m - 1)
          rw [show m - 1 + 1 = m by omega] at h2
          omega
        rw [cnt_even, s_even, ih m (by omega), h0]
        simp
    · rw [cnt_odd, s_odd, ih m (by omega), pow_succ]; ring

theorem s_pos (m : ℕ) (h : 0 < m) : 0 < s m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [s_even]; exact ih j (by omega) (by omega)
    · rw [s_odd]; omega

theorem cnt_zero_one : cnt 0 1 = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx
  rw [Finset.mem_range] at hx
  have : x = 0 := by omega
  subst this
  simp [s_zero]

theorem E_odd (j : ℕ) :
    ((range (2 * j + 1)).filter (fun u => s u + s (2 * j + 1 - 1 - u) + 2 = s (2 * j + 1) + 1)).card
      = 2 ^ s j := by
  have : ((range (2 * j + 1)).filter (fun u => s u + s (2 * j + 1 - 1 - u) + 2 = s (2 * j + 1) + 1))
      = (range (2 * j + 1)).filter (fun u => s u + s (2 * j - u) = s (2 * j) + 0) := by
    refine Finset.filter_congr (fun u hu => ?_)
    rw [Finset.mem_range] at hu
    rw [show 2 * j + 1 - 1 - u = 2 * j - u by omega, s_odd, s_even]
    omega
  rw [this]
  have h := cnt_zero (2 * j)
  unfold cnt at h
  rw [h, s_even]

theorem E_even (j : ℕ) :
    ((range (2 * j + 2)).filter (fun u => s u + s (2 * j + 2 - 1 - u) + 2 = s (2 * j + 2) + 1)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u hu
  rw [Finset.mem_range] at hu
  have h1 := s_add_le u (2 * j + 1 - u)
  rw [show u + (2 * j + 1 - u) = 2 * j + 1 by omega, s_odd] at h1
  have h2 := s_succ_le j
  rw [show 2 * j + 2 = 2 * (j + 1) by ring, s_even]
  rw [show 2 * (j + 1) - 1 - u = 2 * j + 1 - u by omega]
  omega

def g (L : List ℕ) : ℕ := ((L.zip L.tail).filter (fun p => p.1 = 0 ∧ p.2 = 1)).length

theorem b_eq (n : ℕ) : a033264 n = g (Nat.digits 2 n) := rfl

theorem g_nil : g [] = 0 := by simp [g]
theorem g_single (x : ℕ) : g [x] = 0 := by simp [g]
theorem g_cons2 (x y : ℕ) (L : List ℕ) :
    g (x :: y :: L) = (if x = 0 ∧ y = 1 then 1 else 0) + g (y :: L) := by
  unfold g
  simp only [List.tail_cons, List.zip_cons_cons, List.filter_cons]
  by_cases h : x = 0 ∧ y = 1
  · simp [h]; ring
  · simp [h]

theorem b_zero : a033264 0 = 0 := by simp [a033264]

theorem b_odd (m : ℕ) : a033264 (2 * m + 1) = a033264 m := by
  have e1 : (2 * m + 1) % 2 = 1 := by omega
  have e2 : (2 * m + 1) / 2 = m := by omega
  have h1 : Nat.digits 2 (2 * m + 1) = 1 :: Nat.digits 2 m := by
    rw [Nat.digits_def' (by norm_num) (by omega), e1, e2]
  rw [b_eq, b_eq, h1]
  rcases hm : Nat.digits 2 m with _ | ⟨y, L⟩
  · simp [g_single, g_nil]
  · rw [g_cons2]; simp

theorem b_two_mul (m : ℕ) : a033264 (2 * m) = a033264 m + m % 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [b_zero]
  · have e1 : 2 * m % 2 = 0 := by omega
    have e2 : 2 * m / 2 = m := by omega
    have h1 : Nat.digits 2 (2 * m) = 0 :: Nat.digits 2 m := by
      rw [Nat.digits_def' (by norm_num) (by omega), e1, e2]
    have h2 : Nat.digits 2 m = m % 2 :: Nat.digits 2 (m / 2) := Nat.digits_def' (by norm_num) hm
    rw [b_eq, b_eq, h1, h2, g_cons2]
    by_cases h : m % 2 = 1
    · simp [h]; ring
    · have : m % 2 = 0 := by omega
      simp [this]

theorem cnt_one (n : ℕ) : cnt n 1 = a033264 n * 2 ^ (s n - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [cnt_zero_one, b_zero]
      · obtain ⟨j, rfl | rfl⟩ : ∃ j, m = 2 * j + 1 ∨ m = 2 * j + 2 := ⟨(m - 1) / 2, by omega⟩
        · rw [cnt_even, E_odd, b_two_mul, s_even, ih (2 * j + 1) (by omega)]
          have : (2 * j + 1) % 2 = 1 := by omega
          rw [this]
          have hs := s_pos (2 * j + 1) (by omega)
          obtain ⟨t, ht⟩ : ∃ t, s (2 * j + 1) = t + 1 := ⟨s (2 * j + 1) - 1, by omega⟩
          have hj : s (2 * j + 1) = s j + 1 := s_odd j
          rw [ht] at hj ⊢
          have : t = s j := by omega
          subst this
          simp [pow_succ]; ring
        · rw [cnt_even, E_even, b_two_mul, s_even, ih (2 * j + 2) (by omega)]
          have : (2 * j + 2) % 2 = 0 := by omega
          rw [this]; simp
    · rw [cnt_odd, ih m (by omega), b_odd, s_odd]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [b_zero]
      · obtain ⟨t, ht⟩ : ∃ t, s m = t + 1 := ⟨s m - 1, by have := s_pos m hm; omega⟩
        rw [ht]; simp [pow_succ]; ring

theorem final (n : ℕ) : a n = a033264 n * 2 ^ (s n - 1) := by
  rw [← cnt_one]; rfl

end OMA.BIT

theorem OMA.solution : type_of% @OMA.S_oeis_a163000.main := by
  intro n
  exact OMA.BIT.final n
