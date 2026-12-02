import OMAStatements.S_arxiv_1809_09461
import Mathlib

namespace Ax180909461

open OMA.S_arxiv_1809_09461

def Y (c : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => Y c n ^ 2 + c

theorem orbit_eq (b d a c : ℤ) (h : ∀ x : ℚ, quadratic b d (x - a) + a = x ^ 2 + c)
    (hb : (b : ℚ) = 2 * a) (n : ℕ) :
    (quadratic b d)^[n] (-(b : ℚ) / 2) = (Y c n : ℚ) - a := by
  induction n with
  | zero =>
    show -(b : ℚ) / 2 = ((0 : ℤ) : ℚ) - a
    rw [hb]
    push_cast
    ring
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have h2 := h (Y c n)
    show quadratic b d ((Y c n : ℚ) - a) = ((Y c n ^ 2 + c : ℤ) : ℚ) - a
    push_cast
    linarith

theorem not_finite_of_tail_injective (u : ℕ → ℚ) (N : ℕ)
    (h : Function.Injective (fun k => u (N + k))) : ¬ (Set.range u).Finite := by
  intro hfin
  have hinf : (Set.range (fun k => u (N + k))).Infinite := Set.infinite_range_of_injective h
  refine hinf (hfin.subset ?_)
  rintro _ ⟨k, rfl⟩
  exact ⟨N + k, rfl⟩

theorem not_finite_of_eventually_increasing (u : ℕ → ℚ) (N : ℕ)
    (h : ∀ n, N ≤ n → u n < u (n + 1)) : ¬ (Set.range u).Finite := by
  have hmono : StrictMono (fun k => u (N + k)) :=
    strictMono_nat_of_lt_succ (fun k => h (N + k) (Nat.le_add_right N k))
  exact not_finite_of_tail_injective u N hmono.injective

theorem Y_pos_incr (c : ℤ) (hc : 1 ≤ c) (n : ℕ) : Y c n < Y c (n + 1) := by
  show Y c n < Y c n ^ 2 + c
  rcases le_or_gt (Y c n) 0 with h | h
  · nlinarith [sq_nonneg (Y c n)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ Y c n) (by linarith : (0 : ℤ) ≤ Y c n - 1)]

theorem Y_neg_ge (c : ℤ) (hc : c ≤ -3) (n : ℕ) : -c ≤ Y c (n + 2) := by
  induction n with
  | zero =>
    show -c ≤ ((0 : ℤ) ^ 2 + c) ^ 2 + c
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ -c) (by linarith : (0 : ℤ) ≤ -c - 2)]
  | succ n ih =>
    show -c ≤ Y c (n + 2) ^ 2 + c
    have h1 : (-c) * (-c) ≤ Y c (n + 2) * Y c (n + 2) :=
      mul_self_le_mul_self (by linarith) ih
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ -c) (by linarith : (0 : ℤ) ≤ -c - 2)]

theorem Y_neg_incr (c : ℤ) (hc : c ≤ -3) (n : ℕ) (hn : 2 ≤ n) : Y c n < Y c (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h := Y_neg_ge c hc k
  show Y c (k + 2) < Y c (k + 2) ^ 2 + c
  nlinarith [mul_pos (by linarith : (0 : ℤ) < Y c (k + 2)) (by linarith : (0 : ℤ) < Y c (k + 2) - 2)]

theorem Y_zero (n : ℕ) : Y 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Y 0 n ^ 2 + 0 = 0
    rw [ih]
    norm_num

theorem Y_one (n : ℕ) : Y (-1) n = 0 ∨ Y (-1) n = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    show Y (-1) n ^ 2 + -1 = 0 ∨ Y (-1) n ^ 2 + -1 = -1
    rcases ih with h | h <;> rw [h] <;> norm_num

theorem Y_two (n : ℕ) : Y (-2) n = 0 ∨ Y (-2) n = -2 ∨ Y (-2) n = 2 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    show Y (-2) n ^ 2 + -2 = 0 ∨ Y (-2) n ^ 2 + -2 = -2 ∨ Y (-2) n ^ 2 + -2 = 2
    rcases ih with h | h | h <;> rw [h] <;> norm_num

theorem Y_small (c : ℤ) (hc : c = 0 ∨ c = -1 ∨ c = -2) (n : ℕ) :
    Y c n = 0 ∨ Y c n = -1 ∨ Y c n = -2 ∨ Y c n = 2 := by
  rcases hc with rfl | rfl | rfl
  · exact Or.inl (Y_zero n)
  · rcases Y_one n with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases Y_two n with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem val_four : padicValRat 2 (4 : ℚ) = 2 := by
  have e4 : (4 : ℚ) = ((2 : ℕ) : ℚ) ^ 2 := by norm_num
  rw [e4, padicValRat.pow, padicValRat.self (by norm_num)]
  norm_num

theorem odd_case (b d a : ℤ) (hb : b = 2 * a + 1) :
    ¬ (Set.range (fun n : ℕ => ((quadratic b d)^[n]) (-(b : ℚ) / 2))).Finite := by
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = d - a ^ 2 := ⟨_, rfl⟩
  have hκ : (d : ℚ) - (b : ℚ) ^ 2 / 4 + (b : ℚ) / 2 = ((4 * e + 1 : ℤ) : ℚ) / 4 := by
    rw [he, hb]
    push_cast
    ring
  have hnum : ((4 * e + 1 : ℤ) : ℚ) ≠ 0 := by
    intro h
    have h2 : (4 * e + 1 : ℤ) = 0 := by exact_mod_cast h
    omega
  have hvκ : padicValRat 2 (((4 * e + 1 : ℤ) : ℚ) / 4) = -2 := by
    rw [padicValRat.div hnum (by norm_num), val_four, padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd]
    · norm_num
    · intro hdvd
      have h2 : (2 : ℤ) ∣ 4 * e + 1 := by exact_mod_cast hdvd
      omega
  have hκne : ((4 * e + 1 : ℤ) : ℚ) / 4 ≠ 0 := div_ne_zero hnum (by norm_num)
  have hstep : ∀ n, (quadratic b d)^[n + 1] (-(b : ℚ) / 2) + (b : ℚ) / 2
      = ((quadratic b d)^[n] (-(b : ℚ) / 2) + (b : ℚ) / 2) ^ 2 + ((4 * e + 1 : ℤ) : ℚ) / 4 := by
    intro n
    rw [Function.iterate_succ_apply', ← hκ]
    unfold quadratic
    ring
  have hval : ∀ n, padicValRat 2 ((quadratic b d)^[n + 1] (-(b : ℚ) / 2) + (b : ℚ) / 2)
      = -(2 : ℤ) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      rw [hstep 0]
      have h0 : (quadratic b d)^[0] (-(b : ℚ) / 2) + (b : ℚ) / 2 = 0 := by
        show -(b : ℚ) / 2 + (b : ℚ) / 2 = 0
        ring
      rw [h0]
      have h1 : (0 : ℚ) ^ 2 + ((4 * e + 1 : ℤ) : ℚ) / 4 = ((4 * e + 1 : ℤ) : ℚ) / 4 := by ring
      rw [h1, hvκ]
      norm_num
    | succ n ih =>
      rw [hstep (n + 1)]
      have hpow : (4 : ℤ) ≤ (2 : ℤ) ^ (n + 1 + 1) := by
        have h2 : (2 : ℤ) ^ (n + 1 + 1) = 4 * 2 ^ n := by ring
        have h3 : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        linarith
      have hyne : (quadratic b d)^[n + 1] (-(b : ℚ) / 2) + (b : ℚ) / 2 ≠ 0 := by
        intro h0
        rw [h0, padicValRat.zero] at ih
        have h3 : (0 : ℤ) < (2 : ℤ) ^ (n + 1) := by positivity
        linarith
      have hsq : padicValRat 2 (((quadratic b d)^[n + 1] (-(b : ℚ) / 2) + (b : ℚ) / 2) ^ 2)
          = -(2 : ℤ) ^ (n + 1 + 1) := by
        rw [padicValRat.pow, ih]
        push_cast
        ring
      have hsum : ((quadratic b d)^[n + 1] (-(b : ℚ) / 2) + (b : ℚ) / 2) ^ 2
          + ((4 * e + 1 : ℤ) : ℚ) / 4 ≠ 0 := by
        intro h0
        have h4 : ((quadratic b d)^[n + 1] (-(b : ℚ) / 2) + (b : ℚ) / 2) ^ 2
            = -(((4 * e + 1 : ℤ) : ℚ) / 4) := by linarith
        rw [h4, padicValRat.neg, hvκ] at hsq
        linarith
      rw [padicValRat.add_eq_of_lt hsum (pow_ne_zero 2 hyne) hκne (by rw [hsq, hvκ]; linarith), hsq]
  apply not_finite_of_tail_injective _ 1
  intro k k' hkk
  have h1 : (quadratic b d)^[k + 1] (-(b : ℚ) / 2) = (quadratic b d)^[k' + 1] (-(b : ℚ) / 2) := by
    have h2 : (quadratic b d)^[1 + k] (-(b : ℚ) / 2) = (quadratic b d)^[1 + k'] (-(b : ℚ) / 2) := hkk
    rw [Nat.add_comm 1 k, Nat.add_comm 1 k'] at h2
    exact h2
  have h2 := hval k
  rw [h1, hval k'] at h2
  have h3 : (2 : ℤ) ^ (k' + 1) = (2 : ℤ) ^ (k + 1) := by linarith
  have h4 := Int.pow_right_injective (by norm_num : 1 < (2 : ℤ).natAbs) h3
  omega

theorem main' (b d : ℤ) :
    (Set.range (fun n : ℕ => ((quadratic b d)^[n]) (-(b : ℚ) / 2))).Finite ↔
      ∃ a c : ℤ, (c = 0 ∨ c = -1 ∨ c = -2) ∧
        ∀ x : ℚ, quadratic b d (x - a) + a = x ^ 2 + c := by
  constructor
  · intro hfin
    rcases Int.even_or_odd' b with ⟨a, hb | hb⟩
    · have hbq : (b : ℚ) = 2 * a := by
        rw [hb]
        push_cast
        ring
      obtain ⟨c, hc⟩ : ∃ c : ℤ, c = d + a - a ^ 2 := ⟨_, rfl⟩
      have hid : ∀ x : ℚ, quadratic b d (x - a) + a = x ^ 2 + (c : ℚ) := by
        intro x
        unfold quadratic
        rw [hbq, hc]
        push_cast
        ring
      refine ⟨a, c, ?_, hid⟩
      by_contra hcc
      push_neg at hcc
      refine not_finite_of_eventually_increasing _ 2 ?_ hfin
      intro n hn
      show (quadratic b d)^[n] (-(b : ℚ) / 2) < (quadratic b d)^[n + 1] (-(b : ℚ) / 2)
      rw [orbit_eq b d a c hid hbq n, orbit_eq b d a c hid hbq (n + 1)]
      have hlt : Y c n < Y c (n + 1) := by
        rcases lt_or_ge 0 c with h | h
        · exact Y_pos_incr c h n
        · have h3 : c ≤ -3 := by
            obtain ⟨h0, h1, h2⟩ := hcc
            omega
          exact Y_neg_incr c h3 n hn
      have hq : ((Y c n : ℤ) : ℚ) < ((Y c (n + 1) : ℤ) : ℚ) := by exact_mod_cast hlt
      linarith
    · exact absurd hfin (odd_case b d a hb)
  · rintro ⟨a, c, hc, h⟩
    have h0 := h 0
    have h1 := h 1
    unfold quadratic at h0 h1
    have hbq : (b : ℚ) = 2 * a := by linear_combination h1 - h0
    have hx : ∀ n, (quadratic b d)^[n] (-(b : ℚ) / 2) = (Y c n : ℚ) - a := orbit_eq b d a c h hbq
    refine Set.Finite.subset
      ((Set.toFinite ({0, -1, -2, 2} : Set ℤ)).image (fun z : ℤ => (z : ℚ) - a)) ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨Y c n, ?_, (hx n).symm⟩
    have h5 := Y_small c hc n
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact h5

end Ax180909461

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_09461.main := fun b d => Ax180909461.main' b d
