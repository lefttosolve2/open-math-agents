import OMAStatements.S_mo_357810
import Mathlib

namespace OMA357810
open OMA.S_mo_357810

lemma upCount_eq_sum (N : ℕ) (a : Fin N → Bool) (l : ℕ) :
    upCount N a l = ∑ i : Fin N, if (i.val < l ∧ a i = true) then 1 else 0 := by
  classical
  unfold upCount
  rw [Finset.card_filter]

lemma upCount_zero (N : ℕ) (a : Fin N → Bool) : upCount N a 0 = 0 := by
  simp [upCount_eq_sum]

lemma upCount_cons (N : ℕ) (b : Bool) (a : Fin N → Bool) (l : ℕ) :
    upCount (N+1) (@Fin.cons N (fun _ => Bool) b a) (l+1)
      = (if b = true then 1 else 0) + upCount N a l := by
  rw [upCount_eq_sum, upCount_eq_sum, Fin.sum_univ_succ]
  simp

lemma upCount_le (N : ℕ) (a : Fin N → Bool) (l : ℕ) : upCount N a l ≤ N := by
  classical
  unfold upCount
  calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
    _ = N := by simp

noncomputable def wt (p : ℝ) (N : ℕ) (a : Fin N → Bool) : ℝ :=
  p ^ upCount N a N * (1-p) ^ (N - upCount N a N)

lemma wt_cons_true (p : ℝ) (N : ℕ) (a : Fin N → Bool) :
    wt p (N+1) (@Fin.cons N (fun _ => Bool) true a) = p * wt p N a := by
  unfold wt
  rw [upCount_cons]
  simp only [if_true]
  rw [show N + 1 - (1 + upCount N a N) = N - upCount N a N by omega, pow_add]
  ring

lemma wt_cons_false (p : ℝ) (N : ℕ) (a : Fin N → Bool) :
    wt p (N+1) (@Fin.cons N (fun _ => Bool) false a) = (1-p) * wt p N a := by
  unfold wt
  rw [upCount_cons]
  have h := upCount_le N a N
  simp only [Bool.false_eq_true, if_false, Nat.zero_add]
  rw [show N + 1 - upCount N a N = (N - upCount N a N) + 1 by omega, pow_succ]
  ring

def consE (N : ℕ) : Bool × (Fin N → Bool) ≃ (Fin (N+1) → Bool) :=
  Fin.consEquiv (fun _ => Bool)

lemma sum_peel (N : ℕ) (F : (Fin (N+1) → Bool) → ℝ) :
    ∑ a : Fin (N+1) → Bool, F a = ∑ a : Fin N → Bool, F (@Fin.cons N (fun _ => Bool) true a)
      + ∑ a : Fin N → Bool, F (@Fin.cons N (fun _ => Bool) false a) := by
  rw [← (consE N).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

lemma sum_wt (p : ℝ) (N : ℕ) : ∑ a : Fin N → Bool, wt p N a = 1 := by
  induction N with
  | zero => simp [wt, upCount_zero]
  | succ N ih =>
    rw [sum_peel]
    simp only [wt_cons_true, wt_cons_false, ← Finset.mul_sum, ih]
    ring

lemma wt_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) (a : Fin N → Bool) : 0 ≤ wt p N a := by
  unfold wt
  have : 0 ≤ 1 - p := by linarith
  positivity

def ev (c : ℤ) (n N : ℕ) (a : Fin N → Bool) : Prop :=
  ∃ l : ℕ, n ≤ l ∧ l ≤ N ∧ 0 ≤ c + 2 * (upCount N a l : ℤ) - l

noncomputable def G (p : ℝ) (c : ℤ) (n N : ℕ) : ℝ := by
  classical
  exact ∑ a : Fin N → Bool, if ev c n N a then wt p N a else 0

lemma ev_cons_true (c : ℤ) (n N : ℕ) (a : Fin N → Bool) :
    ev c (n+1) (N+1) (@Fin.cons N (fun _ => Bool) true a) ↔ ev (c+1) n N a := by
  unfold ev
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    rw [upCount_cons] at h3
    refine ⟨l', by omega, by omega, ?_⟩
    simp only [if_true] at h3
    push_cast at h3
    linarith
  · rintro ⟨l, h1, h2, h3⟩
    refine ⟨l+1, by omega, by omega, ?_⟩
    rw [upCount_cons]
    simp only [if_true]
    push_cast
    linarith

lemma ev_cons_false (c : ℤ) (n N : ℕ) (a : Fin N → Bool) :
    ev c (n+1) (N+1) (@Fin.cons N (fun _ => Bool) false a) ↔ ev (c-1) n N a := by
  unfold ev
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    rw [upCount_cons] at h3
    refine ⟨l', by omega, by omega, ?_⟩
    simp only [Bool.false_eq_true, if_false, Nat.zero_add] at h3
    push_cast at h3
    linarith
  · rintro ⟨l, h1, h2, h3⟩
    refine ⟨l+1, by omega, by omega, ?_⟩
    rw [upCount_cons]
    simp only [Bool.false_eq_true, if_false, Nat.zero_add]
    push_cast
    linarith

lemma G_peel (p : ℝ) (c : ℤ) (n N : ℕ) :
    G p c (n+1) (N+1) = p * G p (c+1) n N + (1-p) * G p (c-1) n N := by
  classical
  unfold G
  rw [sum_peel, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [ev_cons_true, wt_cons_true]
    split_ifs <;> simp
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [ev_cons_false, wt_cons_false]
    split_ifs <;> simp

lemma G_of_nonneg (p : ℝ) (c : ℤ) (hc : 0 ≤ c) (N : ℕ) : G p c 0 N = 1 := by
  classical
  unfold G
  rw [← sum_wt p N]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [if_pos]
  exact ⟨0, le_refl _, Nat.zero_le _, by rw [upCount_zero]; simpa using hc⟩

lemma G_of_neg (p : ℝ) (c : ℤ) (hc : c < 0) (N : ℕ) : G p c 0 N = G p c 1 N := by
  classical
  unfold G
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have : ev c 0 N a ↔ ev c 1 N a := by
    unfold ev
    constructor
    · rintro ⟨l, h1, h2, h3⟩
      refine ⟨l, ?_, h2, h3⟩
      rcases Nat.eq_zero_or_pos l with rfl | h
      · rw [upCount_zero] at h3
        simp at h3
        omega
      · exact h
    · rintro ⟨l, h1, h2, h3⟩
      exact ⟨l, Nat.zero_le _, h2, h3⟩
  simp only [this]

lemma G_one_zero (p : ℝ) (c : ℤ) : G p c 1 0 = 0 := by
  classical
  unfold G
  refine Finset.sum_eq_zero (fun a _ => ?_)
  rw [if_neg]
  rintro ⟨l, h1, h2, h3⟩
  omega

lemma G_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℤ) (n N : ℕ) : 0 ≤ G p c n N := by
  classical
  unfold G
  refine Finset.sum_nonneg (fun a _ => ?_)
  split_ifs
  · exact wt_nonneg p hp0 hp1 N a
  · exact le_refl _

lemma G_le_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℤ) (n N : ℕ) : G p c n N ≤ 1 := by
  classical
  unfold G
  rw [← sum_wt p N]
  refine Finset.sum_le_sum (fun a _ => ?_)
  split_ifs
  · exact le_refl _
  · exact wt_nonneg p hp0 hp1 N a

lemma finiteHit_eq (p : ℝ) (n m : ℕ) : finiteHit p n m = G p 0 n (n+m) := by
  classical
  unfold finiteHit G
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have : (∃ j : ℕ, j ≤ m ∧ n + j ≤ 2 * upCount (n+m) a (n+j)) ↔ ev 0 n (n+m) a := by
    unfold ev
    constructor
    · rintro ⟨j, h1, h2⟩
      exact ⟨n+j, by omega, by omega, by push_cast; omega⟩
    · rintro ⟨l, h1, h2, h3⟩
      refine ⟨l - n, by omega, ?_⟩
      have e : n + (l - n) = l := by omega
      rw [e]
      omega
  simp only [this]
  rfl


lemma G_start_bounds (p s : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hs : (1-p) * s^2 = p) :
    ∀ (N a : ℕ), (s^2)^a - (2*(1-p)*s)^N * s^a ≤ G p (-(a:ℤ)) 0 N ∧ G p (-(a:ℤ)) 0 N ≤ (s^2)^a := by
  have hq : 0 ≤ 1 - p := by linarith
  have hL : 0 ≤ 2*(1-p)*s := by positivity
  intro N
  induction N with
  | zero =>
    intro a
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [G_of_nonneg p _ (by simp)]
      simp
    · have hneg : -(a:ℤ) < 0 := by omega
      rw [G_of_neg p _ hneg, G_one_zero]
      constructor
      · have : (s^2)^a ≤ s^a := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one hs0 hs1 (by omega)
        simp only [pow_zero, one_mul]
        linarith
      · positivity
  | succ N ih =>
    intro a
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [G_of_nonneg p _ (by simp)]
      have : 0 ≤ (2*(1-p)*s)^(N+1) := by positivity
      simp only [pow_zero, mul_one]
      constructor <;> linarith
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      have hneg : -((b+1 : ℕ):ℤ) < 0 := by omega
      rw [G_of_neg p _ hneg, G_peel]
      have e1 : -((b+1 : ℕ) : ℤ) + 1 = -(b : ℤ) := by push_cast; ring
      have e2 : -((b+1 : ℕ) : ℤ) - 1 = -((b+2 : ℕ) : ℤ) := by push_cast; ring
      rw [e1, e2]
      obtain ⟨l1, u1⟩ := ih b
      obtain ⟨l2, u2⟩ := ih (b+2)
      constructor
      · have h1 := mul_le_mul_of_nonneg_left l1 hp0
        have h2 := mul_le_mul_of_nonneg_left l2 hq
        have key : p*((s^2)^b - (2*(1-p)*s)^N * s^b)
            + (1-p)*((s^2)^(b+2) - (2*(1-p)*s)^N * s^(b+2))
            = (s^2)^(b+1) - (2*(1-p)*s)^(N+1) * s^(b+1) := by
          linear_combination ((2*(1-p)*s)^N * s^b + (s^2)^b * (s^2 - 1)) * hs
        linarith
      · have h1 := mul_le_mul_of_nonneg_left u1 hp0
        have h2 := mul_le_mul_of_nonneg_left u2 hq
        have key : p*(s^2)^b + (1-p)*(s^2)^(b+2) = (s^2)^(b+1) := by
          linear_combination ((s^2)^b * (s^2 - 1)) * hs
        linarith

noncomputable def gfun (r : ℝ) (x : ℤ) : ℝ := if 0 ≤ x then 1 else r ^ (-x).toNat

noncomputable def T (p r : ℝ) (c : ℤ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n+1),
    (n.choose k : ℝ) * (p^k * (1-p)^(n-k) * gfun r (c + 2*(k:ℤ) - (n:ℤ)))

lemma pascal_sum (n : ℕ) (F : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n+1+1), ((n+1).choose k : ℝ) * F k
      = ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * F (k+1)
        + ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * F k := by
  rw [Finset.sum_range_succ' _ (n+1)]
  have h1 : ∑ k ∈ Finset.range (n+1), ((n+1).choose (k+1) : ℝ) * F (k+1)
      = ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * F (k+1)
        + ∑ k ∈ Finset.range (n+1), (n.choose (k+1) : ℝ) * F (k+1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  have h2 : ∑ k ∈ Finset.range (n+1), (n.choose (k+1) : ℝ) * F (k+1)
      = ∑ k ∈ Finset.range n, (n.choose (k+1) : ℝ) * F (k+1) := by
    rw [Finset.sum_range_succ]
    simp
  have h3 : ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * F k
      = ∑ k ∈ Finset.range n, (n.choose (k+1) : ℝ) * F (k+1) + F 0 := by
    rw [Finset.sum_range_succ']
    simp
  rw [h1, h2, h3]
  simp
  ring

lemma T_succ (p r : ℝ) (c : ℤ) (n : ℕ) :
    T p r c (n+1) = p * T p r (c+1) n + (1-p) * T p r (c-1) n := by
  unfold T
  refine (pascal_sum n _).trans ?_
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have e1 : n + 1 - (k+1) = n - k := by omega
    have e2 : c + 2 * ((k+1 : ℕ) : ℤ) - ((n+1 : ℕ) : ℤ) = c + 1 + 2 * (k : ℤ) - (n : ℤ) := by
      push_cast; ring
    rw [e1, e2, pow_succ]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e1 : n + 1 - k = (n - k) + 1 := by omega
    have e2 : c + 2 * (k : ℤ) - ((n+1 : ℕ) : ℤ) = c - 1 + 2 * (k : ℤ) - (n : ℤ) := by
      push_cast; ring
    rw [e1, e2, pow_succ]
    ring

lemma G_T_bound (p s : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hs : (1-p) * s^2 = p) (m : ℕ) :
    ∀ (n : ℕ) (c : ℤ), |G p c n (n+m) - T p (s^2) c n| ≤ (2*(1-p)*s)^m := by
  have hq : 0 ≤ 1 - p := by linarith
  have hL : 0 ≤ 2*(1-p)*s := by positivity
  intro n
  induction n with
  | zero =>
    intro c
    have hT : T p (s^2) c 0 = gfun (s^2) c := by simp [T]
    rw [hT, Nat.zero_add]
    unfold gfun
    split_ifs with hc
    · rw [G_of_nonneg p c hc]
      simp only [sub_self, abs_zero]
      positivity
    · obtain ⟨a, rfl⟩ : ∃ a : ℕ, c = -(a : ℤ) := ⟨(-c).toNat, by omega⟩
      obtain ⟨l, u⟩ := G_start_bounds p s hp0 hp1 hs0 hs1 hs m a
      simp only [neg_neg, Int.toNat_natCast]
      rw [abs_le]
      have h1 : (2*(1-p)*s)^m * s^a ≤ (2*(1-p)*s)^m :=
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs0 hs1)
      constructor <;> linarith
  | succ n ih =>
    intro c
    have e : n + 1 + m = (n + m) + 1 := by omega
    rw [e, G_peel, T_succ]
    have h1 := ih (c+1)
    have h2 := ih (c-1)
    rw [abs_le] at h1 h2 ⊢
    have a1 := mul_le_mul_of_nonneg_left h1.1 hp0
    have a2 := mul_le_mul_of_nonneg_left h1.2 hp0
    have a3 := mul_le_mul_of_nonneg_left h2.1 hq
    have a4 := mul_le_mul_of_nonneg_left h2.2 hq
    constructor <;> linarith

lemma T_zero_eq (p r : ℝ) (hr : (1-p) * r = p) (n : ℕ) :
    T p r 0 n = endpointExpression p n := by
  unfold T endpointExpression
  have hA : ∀ k ∈ Finset.range (n+1),
      (n.choose k : ℝ) * (p^k * (1-p)^(n-k) * gfun r (0 + 2*(k:ℤ) - (n:ℤ)))
      = (if n ≤ 2*k then (1:ℝ) else 0) * ((n.choose k : ℝ) * p^k * (1-p)^(n-k))
        + (if 2*k < n then (1:ℝ) else 0) * ((n.choose k : ℝ) * p^(n-k) * (1-p)^k) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    unfold gfun
    by_cases h : n ≤ 2*k
    · have h' : ¬ (2*k < n) := by omega
      have h'' : (0:ℤ) ≤ 0 + 2*(k:ℤ) - (n:ℤ) := by omega
      rw [if_pos h'', if_pos h, if_neg h']
      ring
    · have h' : 2*k < n := by omega
      have h'' : ¬ ((0:ℤ) ≤ 0 + 2*(k:ℤ) - (n:ℤ)) := by omega
      rw [if_neg h'', if_neg h, if_pos h']
      have e : (-(0 + 2*(k:ℤ) - (n:ℤ))).toNat = n - 2*k := by omega
      rw [e]
      have e1 : n - k = k + (n - 2*k) := by omega
      have e3 : (1-p)^(n-2*k) * r^(n-2*k) = p^(n-2*k) := by rw [← mul_pow, hr]
      have e4 : p^k * (1-p)^(n-k) * r^(n-2*k) = p^(n-k) * (1-p)^k := by
        rw [e1, pow_add, pow_add, ← e3]
        ring
      rw [e4]
      ring
  rw [Finset.sum_congr rfl hA, Finset.sum_add_distrib]
  have hB : ∑ k ∈ Finset.range (n+1),
        (if 2*k < n then (1:ℝ) else 0) * ((n.choose k : ℝ) * p^(n-k) * (1-p)^k)
      = ∑ k ∈ Finset.range (n+1),
        (if n < 2*k then (1:ℝ) else 0) * ((n.choose k : ℝ) * p^k * (1-p)^(n-k)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e1 : n + 1 - 1 - k = n - k := by omega
    have e2 : n - (n - k) = k := by omega
    rw [e1, e2, Nat.choose_symm hk']
    by_cases h : n < 2*k
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [hB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rcases lt_trichotomy n (2*k) with h | h | h
  · rw [if_pos h.le, if_pos h, if_neg (by omega), if_pos h]
    ring
  · rw [if_pos h.le, if_neg (by omega), if_pos h]
    ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring

end OMA357810

theorem OMA.solution : type_of% @OMA.S_mo_357810.main := by
  intro p t hp0 hp ht0
  have hq : 0 < 1 - p := by linarith
  have hp1 : p ≤ 1 := by linarith
  have hs0 : 0 ≤ Real.sqrt (p / (1-p)) := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt (p / (1-p)))^2 = p/(1-p) := Real.sq_sqrt (div_nonneg hp0 hq.le)
  generalize Real.sqrt (p / (1-p)) = s at hs0 hs2
  have hs : (1-p) * s^2 = p := by
    rw [hs2]
    field_simp
  have hs1 : s ≤ 1 := by
    have h : s^2 ≤ 1 := by
      rw [hs2, div_le_one hq]
      linarith
    nlinarith
  have hL0 : 0 ≤ 2*(1-p)*s := by positivity
  have hL1 : 2*(1-p)*s < 1 := by
    by_contra h
    rw [not_lt] at h
    have h1 : 1 ≤ (2*(1-p)*s)^2 := by nlinarith
    have h2 : (2*(1-p)*s)^2 = 4*(1-p)*p := by linear_combination 4*(1-p)*hs
    nlinarith
  have key : ∀ n m, |OMA.S_mo_357810.finiteHit p n m - OMA.S_mo_357810.endpointExpression p n|
      ≤ (2*(1-p)*s)^m := by
    intro n m
    rw [OMA357810.finiteHit_eq, ← OMA357810.T_zero_eq p (s^2) hs n]
    exact OMA357810.G_T_bound p s hp0 hp1 hs0 hs1 hs m n 0
  have hfh0 : ∀ n m, 0 ≤ OMA.S_mo_357810.finiteHit p n m := by
    intro n m
    rw [OMA357810.finiteHit_eq]
    exact OMA357810.G_nonneg p hp0 hp1 _ _ _
  have hfh1 : ∀ n m, OMA.S_mo_357810.finiteHit p n m ≤ 1 := by
    intro n m
    rw [OMA357810.finiteHit_eq]
    exact OMA357810.G_le_one p hp0 hp1 _ _ _
  have hpm : ∀ n, 0 ≤ OMA.S_mo_357810.poissonMass t n := by
    intro n
    unfold OMA.S_mo_357810.poissonMass
    positivity
  have hsum : Summable (fun n => OMA.S_mo_357810.poissonMass t n) := by
    have h := (Real.summable_pow_div_factorial t).mul_left (Real.exp (-t))
    refine h.congr (fun n => ?_)
    unfold OMA.S_mo_357810.poissonMass
    ring
  refine tendsto_tsum_of_dominated_convergence hsum ?_ ?_
  · intro n
    apply Filter.Tendsto.const_mul
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hL0 hL1)
    rw [Real.dist_eq]
    exact key n m
  · refine Filter.Eventually.of_forall (fun m n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpm n), abs_of_nonneg (hfh0 n m)]
    exact mul_le_of_le_one_right (hpm n) (hfh1 n m)
