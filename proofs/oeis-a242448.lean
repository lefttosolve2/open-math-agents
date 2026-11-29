import OMAStatements.S_oeis_a242448

/-!
Proof of OEIS A242448 conjecture:
  a242448 n = 2 * a242448 (n - 1) - a242448 (n - 3) for all n >= 6.

We give an explicit closed-form BFS distance function D(k, s, b) on the set of
reachable polynomials (b, +- 2^k), prove row n = {toPoly k s b | D k s b = n},
and count the level sets directly to obtain a(n) = a(n - 1) + a(n - 2) + 4 for all n >= 5.
-/

namespace OMA_A242448

open OMA.S_oeis_a242448

/-- Map (k, s, b) to the linear polynomial (b, +- 2^k). -/
def toPoly (k : ℕ) (s : Bool) (b : ℤ) : Poly :=
  (b, (if s then (1 : ℤ) else -1) * (2 : ℤ) ^ k)

lemma toPoly_injective : Function.Injective (fun v : ℕ × Bool × ℤ => toPoly v.1 v.2.1 v.2.2) := by
  rintro ⟨k1, s1, b1⟩ ⟨k2, s2, b2⟩ h
  simp only [toPoly, Prod.mk.injEq] at h
  rcases h with ⟨hb, hc⟩
  have hp1 : (0 : ℤ) < (2 : ℤ) ^ k1 := by positivity
  have hp2 : (0 : ℤ) < (2 : ℤ) ^ k2 := by positivity
  have hs : s1 = s2 := by
    cases s1 <;> cases s2 <;> simp at hc ⊢ <;> omega
  subst hs
  have hk : k1 = k2 := by
    cases s1 <;> simp at hc <;> exact hc
  simp [hb, hk]

lemma f1_toPoly (k : ℕ) (s : Bool) (b : ℤ) :
    f1 (toPoly k s b) = toPoly (k + 1) s (2 * b) := by
  simp only [f1, toPoly, Prod.mk.injEq, true_and]
  cases s <;> simp [pow_succ] <;> ring

lemma f2_toPoly (k : ℕ) (s : Bool) (b : ℤ) :
    f2 (toPoly k s b) = toPoly k (!s) (1 - b) := by
  simp only [f2, toPoly, Prod.mk.injEq, true_and]
  cases s <;> simp

lemma f3_toPoly (k : ℕ) (s : Bool) (b : ℤ) :
    f3 (toPoly k s b) = toPoly k (!s) (2 - b) := by
  simp only [f3, toPoly, Prod.mk.injEq, true_and]
  cases s <;> simp

/-- Exact BFS row index D(k, s, b) of (b, +- 2^k). -/
def D : ℕ → Bool → ℤ → ℕ
  | 0, true, b => 2 * b.natAbs + 1
  | 0, false, b => (2 * b - 3).natAbs + 1
  | k + 1, s, b =>
      if b % 2 = 0 then D k s (b / 2) + 1
      else min (D k (!s) (-((b - 1) / 2)) + 2) (D k s ((b - 1) / 2) + 3)

lemma D_even (k : ℕ) (s : Bool) (q : ℤ) :
    D (k + 1) s (2 * q) = D k s q + 1 := by
  simp [D]

lemma D_odd (k : ℕ) (s : Bool) (q : ℤ) :
    D (k + 1) s (2 * q + 1) = min (D k (!s) (-q) + 2) (D k s q + 3) := by
  have hmod : (2 * q + 1) % 2 ≠ 0 := by omega
  have hdiv : ((2 * q + 1) - 1) / 2 = q := by omega
  conv_lhs => unfold D
  rw [if_neg hmod, hdiv]

lemma D_pos (k : ℕ) (s : Bool) (b : ℤ) : 1 ≤ D k s b := by
  induction k generalizing s b with
  | zero => cases s <;> simp [D]
  | succ k ih =>
    simp only [D]
    split_ifs
    · have := ih s (b / 2); omega
    · have := ih (!s) (-((b - 1) / 2))
      have := ih s ((b - 1) / 2)
      omega

lemma D_gt_k (k : ℕ) (s : Bool) (b : ℤ) : k < D k s b := by
  induction k generalizing s b with
  | zero => exact D_pos 0 s b
  | succ k ih =>
    simp only [D]
    split_ifs
    · have := ih s (b / 2); omega
    · have := ih (!s) (-((b - 1) / 2))
      have := ih s ((b - 1) / 2)
      omega

lemma D_parity (k : ℕ) (s : Bool) (b : ℤ) :
    D k s b % 2 = (k + if s then 1 else 0) % 2 := by
  induction k generalizing s b with
  | zero =>
    cases s
    · simp [D]; omega
    · simp [D]
  | succ k ih =>
    by_cases he : b % 2 = 0
    · obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q := ⟨b / 2, by omega⟩
      rw [D_even]
      have h1 := ih s q
      cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false, add_zero] at h1 ⊢ <;> omega
    · obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q + 1 := ⟨(b - 1) / 2, by omega⟩
      rw [D_odd]
      have h1 := ih (!s) (-q)
      have h2 := ih s q
      cases s <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true,
        ite_false, add_zero] at h1 h2 ⊢ <;> omega

lemma D_b_bound (k : ℕ) (s : Bool) (b : ℤ) : b.natAbs ≤ 2 ^ (D k s b) := by
  induction k generalizing s b with
  | zero =>
    cases s
    · simp only [D]
      have hpow : ∀ m : ℕ, m + 2 ≤ 2 ^ (m + 1) := by
        intro m
        induction m with
        | zero => decide
        | succ m hm => rw [pow_succ]; omega
      have := hpow (2 * b - 3).natAbs
      omega
    · simp only [D]
      have hpow : ∀ m : ℕ, m ≤ 2 ^ (2 * m + 1) := by
        intro m
        induction m with
        | zero => decide
        | succ m hm =>
          have h1 : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_two_pow
          have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
          rw [h2, pow_add]
          omega
      exact hpow b.natAbs
  | succ k ih =>
    by_cases he : b % 2 = 0
    · obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q := ⟨b / 2, by omega⟩
      rw [D_even, pow_succ]
      have hq := ih s q
      omega
    · obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q + 1 := ⟨(b - 1) / 2, by omega⟩
      rw [D_odd]
      have h1 := ih (!s) (-q)
      have h2 := ih s q
      have hmin : min (D k (!s) (-q) + 2) (D k s q + 3) = D k (!s) (-q) + 2 ∨
          min (D k (!s) (-q) + 2) (D k s q + 3) = D k s q + 3 := min_choice _ _
      rcases hmin with h | h <;> rw [h]
      · rw [pow_add]
        have hq : (-q).natAbs = q.natAbs := Int.natAbs_neg q
        rw [hq] at h1
        have hpos : 1 ≤ 2 ^ D k (!s) (-q) := Nat.one_le_two_pow
        omega
      · rw [pow_add]
        have hpos : 1 ≤ 2 ^ D k s q := Nat.one_le_two_pow
        omega

/-- Pure arithmetic core for the odd-branch negation step. -/
lemma aux_min_neg (a b c e : ℕ)
    (hca : Int.natAbs ((a : ℤ) - c) = 1)
    (hcb : Int.natAbs ((c : ℤ) - b) ≤ 2)
    (hea : Int.natAbs ((e : ℤ) - a) ≤ 2)
    (hce : Int.natAbs ((c : ℤ) - e) ≤ 3)
    (hpab : (a + b) % 2 = 1)
    (hpce : (c + e) % 2 = 1)
    (hpac : (a + c) % 2 = 1) :
    Int.natAbs (((min (c + 2) (e + 3) : ℕ) : ℤ) - ((min (a + 2) (b + 3) : ℕ) : ℤ)) = 1 := by
  omega

/-- Core Lipschitz and negation properties of D, proved jointly by induction on k. -/
lemma D_props (k : ℕ) :
    (∀ s b, Int.natAbs ((D k (!s) (1 - b) : ℤ) - D k s b) = 1) ∧
    (∀ s b, Int.natAbs ((D k (!s) (2 - b) : ℤ) - D k s b) = 1) ∧
    (∀ s b, Int.natAbs ((D k (!s) (-b) : ℤ) - D k s b) ≤ 3) ∧
    (∀ s b, 1 ≤ k → b % 2 ≠ 0 → Int.natAbs ((D k (!s) (-b) : ℤ) - D k s b) = 1) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s b
      cases s <;> simp only [D, Bool.not_true, Bool.not_false, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one] <;> omega
    · intro s b
      cases s <;> simp only [D, Bool.not_true, Bool.not_false, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one] <;> omega
    · intro s b
      cases s <;> simp only [D, Bool.not_true, Bool.not_false, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one] <;> omega
    · intro s b h; omega
  | succ k ih =>
    rcases ih with ⟨ih2, ih3, ihneg, _⟩
    have h2_even : ∀ s q, Int.natAbs ((D (k + 1) (!s) (1 - 2 * q) : ℤ) - D (k + 1) s (2 * q)) = 1 := by
      intro s q
      have heq : 1 - 2 * q = 2 * (-q) + 1 := by omega
      rw [heq, D_odd, D_even, Bool.not_not, neg_neg]
      have hn := ihneg s q
      have hp1 := D_parity k s q
      have hp2 := D_parity k (!s) (-q)
      cases s <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, add_zero] at hn hp1 hp2 ⊢ <;> omega
    have h2_all : ∀ s b, Int.natAbs ((D (k + 1) (!s) (1 - b) : ℤ) - D (k + 1) s b) = 1 := by
      intro s b
      by_cases he : b % 2 = 0
      · obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q := ⟨b / 2, by omega⟩
        exact h2_even s q
      · obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q + 1 := ⟨(b - 1) / 2, by omega⟩
        have h := h2_even (!s) (-q)
        have h1 : 1 - 2 * (-q) = 2 * q + 1 := by omega
        have h2 : 1 - (2 * q + 1) = 2 * (-q) := by omega
        rw [Bool.not_not, h1] at h
        rw [h2]
        omega
    have h3_all : ∀ s b, Int.natAbs ((D (k + 1) (!s) (2 - b) : ℤ) - D (k + 1) s b) = 1 := by
      intro s b
      by_cases he : b % 2 = 0
      · obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q := ⟨b / 2, by omega⟩
        have h1 : 2 - 2 * q = 2 * (1 - q) := by omega
        rw [h1, D_even, D_even]
        have := ih2 s q
        omega
      · obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q + 1 := ⟨(b - 1) / 2, by omega⟩
        have h1 : 2 - (2 * q + 1) = 2 * (-q) + 1 := by omega
        rw [h1, D_odd, D_odd, Bool.not_not, neg_neg]
        have hp1 := D_parity k s q
        have hp2 := D_parity k (!s) (-q)
        cases s <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, add_zero] at hp1 hp2 ⊢ <;> omega
    have hneg_odd : ∀ s q,
        Int.natAbs ((D (k + 1) (!s) (-(2 * q + 1)) : ℤ) - D (k + 1) s (2 * q + 1)) = 1 := by
      intro s q
      have h1 : -(2 * q + 1) = 2 * (-q - 1) + 1 := by omega
      rw [h1, D_odd, D_odd, Bool.not_not]
      have hneg1 : -(-q - 1) = q + 1 := by omega
      rw [hneg1]
      have hab : Int.natAbs ((D k (!s) (-q) : ℤ) - D k s q) ≤ 3 := ihneg s q
      have hca : Int.natAbs ((D k (!s) (1 - (q + 1)) : ℤ) - D k s (q + 1)) = 1 := ih2 s (q + 1)
      have h1q : 1 - (q + 1) = -q := by omega
      rw [h1q] at hca
      have hstep1 : Int.natAbs ((D k (!s) (1 - q) : ℤ) - D k s q) = 1 := ih2 s q
      have hstep2 : Int.natAbs ((D k s (2 - (1 - q)) : ℤ) - D k (!s) (1 - q)) = 1 := by
        simpa [Bool.not_not] using ih3 (!s) (1 - q)
      have h21q : 2 - (1 - q) = q + 1 := by omega
      rw [h21q] at hstep2
      have hestep1 : Int.natAbs ((D k s (2 - (-q)) : ℤ) - D k (!s) (-q)) = 1 := by
        simpa [Bool.not_not] using ih3 (!s) (-q)
      have hestep2 : Int.natAbs ((D k (!s) (1 - (2 - (-q))) : ℤ) - D k s (2 - (-q))) = 1 :=
        ih2 s (2 - (-q))
      have h12q : 1 - (2 - (-q)) = -q - 1 := by omega
      rw [h12q] at hestep2
      have hce : Int.natAbs ((D k s (-(-q - 1)) : ℤ) - D k (!s) (-q - 1)) ≤ 3 := by
        simpa [Bool.not_not] using ihneg (!s) (-q - 1)
      rw [hneg1] at hce
      have hcb : Int.natAbs ((D k s (q + 1) : ℤ) - D k s q) ≤ 2 := by omega
      have hea : Int.natAbs ((D k (!s) (-q - 1) : ℤ) - D k (!s) (-q)) ≤ 2 := by omega
      have hp1 := D_parity k s q
      have hp2 := D_parity k (!s) (-q)
      have hp3 := D_parity k s (q + 1)
      have hp4 := D_parity k (!s) (-q - 1)
      have hpab : (D k (!s) (-q) + D k s q) % 2 = 1 := by
        cases s <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, add_zero] at hp1 hp2 ⊢ <;> omega
      have hpce : (D k s (q + 1) + D k (!s) (-q - 1)) % 2 = 1 := by
        cases s <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, add_zero] at hp3 hp4 ⊢ <;> omega
      have hpac : (D k (!s) (-q) + D k s (q + 1)) % 2 = 1 := by
        cases s <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, add_zero] at hp2 hp3 ⊢ <;> omega
      exact aux_min_neg _ _ _ _ hca hcb hea hce hpab hpce hpac
    refine ⟨h2_all, h3_all, ?_, ?_⟩
    · intro s b
      by_cases he : b % 2 = 0
      · obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q := ⟨b / 2, by omega⟩
        have h1 : -(2 * q) = 2 * (-q) := by omega
        rw [h1, D_even, D_even]
        have := ihneg s q
        omega
      · obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q + 1 := ⟨(b - 1) / 2, by omega⟩
        have := hneg_odd s q
        omega
    · intro s b _ hodd
      obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q + 1 := ⟨(b - 1) / 2, by omega⟩
      exact hneg_odd s q

lemma D_f2_le (k : ℕ) (s : Bool) (b : ℤ) : D k (!s) (1 - b) ≤ D k s b + 1 := by
  have := (D_props k).1 s b; omega

lemma D_f3_le (k : ℕ) (s : Bool) (b : ℤ) : D k (!s) (2 - b) ≤ D k s b + 1 := by
  have := (D_props k).2.1 s b; omega

lemma D_eq_one_iff (k : ℕ) (s : Bool) (b : ℤ) :
    D k s b = 1 ↔ k = 0 ∧ s = true ∧ b = 0 := by
  constructor
  · intro h
    have hk : k < 1 := by have := D_gt_k k s b; omega
    have hk0 : k = 0 := by omega
    subst hk0
    cases s
    · simp [D] at h; omega
    · simp [D] at h; exact ⟨rfl, rfl, by omega⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp [D]

/-- Every vertex with D = n + 2 has a predecessor with D = n + 1 under f1, f2, or f3. -/
lemma D_pred (k : ℕ) (s : Bool) (b : ℤ) (n : ℕ) (h : D k s b = n + 2) :
    ∃ k' s' b', D k' s' b' = n + 1 ∧
      (f1 (toPoly k' s' b') = toPoly k s b ∨
       f2 (toPoly k' s' b') = toPoly k s b ∨
       f3 (toPoly k' s' b') = toPoly k s b) := by
  cases k with
  | zero =>
    cases s
    · by_cases hb : b ≤ 1
      · refine ⟨0, true, 1 - b, ?_, Or.inr (Or.inl ?_)⟩
        · simp [D] at h ⊢; omega
        · rw [f2_toPoly]; simp
      · refine ⟨0, true, 2 - b, ?_, Or.inr (Or.inr ?_)⟩
        · simp [D] at h ⊢; omega
        · rw [f3_toPoly]; simp
    · by_cases hb : 0 < b
      · refine ⟨0, false, 2 - b, ?_, Or.inr (Or.inr ?_)⟩
        · simp [D] at h ⊢; omega
        · rw [f3_toPoly]; simp
      · refine ⟨0, false, 1 - b, ?_, Or.inr (Or.inl ?_)⟩
        · simp [D] at h ⊢; omega
        · rw [f2_toPoly]; simp
  | succ k =>
    by_cases he : b % 2 = 0
    · obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q := ⟨b / 2, by omega⟩
      rw [D_even] at h
      exact ⟨k, s, q, by omega, Or.inl (f1_toPoly k s q)⟩
    · obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q + 1 := ⟨(b - 1) / 2, by omega⟩
      rw [D_odd] at h
      by_cases hle : D k (!s) (-q) + 2 ≤ D k s q + 3
      · refine ⟨k + 1, !s, 2 * (-q), ?_, Or.inr (Or.inl ?_)⟩
        · rw [D_even]; omega
        · rw [f2_toPoly, Bool.not_not]; congr 1; omega
      · refine ⟨k + 1, !s, 2 * (-q) + 1, ?_, Or.inr (Or.inr ?_)⟩
        · rw [D_odd, Bool.not_not, neg_neg]; omega
        · rw [f3_toPoly, Bool.not_not]; congr 1; omega

/-- Exact characterization of iterateStep m in terms of D. -/
lemma iterateStep_spec (m : ℕ) :
    (∀ p, p ∈ (iterateStep m).1 ↔ ∃ k s b, toPoly k s b = p ∧ D k s b = m + 1) ∧
    (∀ p, p ∈ (iterateStep m).2 ∪ (iterateStep m).1 ↔
      ∃ k s b, toPoly k s b = p ∧ D k s b ≤ m + 1) := by
  induction m with
  | zero =>
    constructor
    · intro p
      simp only [iterateStep, init, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨0, true, 0, by simp [toPoly], by simp [D]⟩
      · rintro ⟨k, s, b, rfl, hd⟩
        obtain ⟨rfl, rfl, rfl⟩ := (D_eq_one_iff k s b).mp hd
        simp [toPoly]
    · intro p
      simp only [iterateStep, init, Finset.union_idempotent, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨0, true, 0, by simp [toPoly], by simp [D]⟩
      · rintro ⟨k, s, b, rfl, hd⟩
        have hd1 : D k s b = 1 := by have := D_pos k s b; omega
        obtain ⟨rfl, rfl, rfl⟩ := (D_eq_one_iff k s b).mp hd1
        simp [toPoly]
  | succ m ih =>
    rcases ih with ⟨ihg, ihh⟩
    have hg_spec : ∀ p, p ∈ (iterateStep (m + 1)).1 ↔
        ∃ k s b, toPoly k s b = p ∧ D k s b = m + 2 := by
      intro p
      simp only [iterateStep, step, Finset.mem_sdiff]
      constructor
      · rintro ⟨hmem, hnot⟩
        simp only [Finset.mem_union, Finset.mem_image] at hmem
        have hstep : ∃ k s b, toPoly k s b = p ∧ D k s b ≤ m + 2 := by
          rcases hmem with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
          · obtain ⟨k, s, b, rfl, hd⟩ := (ihg q).mp hq
            exact ⟨k + 1, s, 2 * b, (f1_toPoly k s b).symm, by rw [D_even]; omega⟩
          · obtain ⟨k, s, b, rfl, hd⟩ := (ihg q).mp hq
            exact ⟨k, !s, 1 - b, (f2_toPoly k s b).symm, by have := D_f2_le k s b; omega⟩
          · obtain ⟨k, s, b, rfl, hd⟩ := (ihg q).mp hq
            exact ⟨k, !s, 2 - b, (f3_toPoly k s b).symm, by have := D_f3_le k s b; omega⟩
        obtain ⟨k, s, b, rfl, hle⟩ := hstep
        have hgt : ¬ D k s b ≤ m + 1 := fun hle1 =>
          hnot ((ihh (toPoly k s b)).mpr ⟨k, s, b, rfl, hle1⟩)
        exact ⟨k, s, b, rfl, by omega⟩
      · rintro ⟨k, s, b, rfl, hd⟩
        constructor
        · simp only [Finset.mem_union, Finset.mem_image]
          obtain ⟨k', s', b', hd', hf⟩ := D_pred k s b m hd
          have hq : toPoly k' s' b' ∈ (iterateStep m).1 :=
            (ihg _).mpr ⟨k', s', b', rfl, hd'⟩
          rcases hf with h1 | h2 | h3
          · exact Or.inl (Or.inl ⟨_, hq, h1⟩)
          · exact Or.inl (Or.inr ⟨_, hq, h2⟩)
          · exact Or.inr ⟨_, hq, h3⟩
        · intro hmem
          obtain ⟨k', s', b', heq, hle⟩ := (ihh _).mp hmem
          have hveq : (k', s', b') = (k, s, b) := toPoly_injective heq
          cases hveq
          omega
    refine ⟨hg_spec, ?_⟩
    intro p
    have hunion : p ∈ (iterateStep (m + 1)).2 ∪ (iterateStep (m + 1)).1 ↔
        p ∈ (iterateStep m).2 ∪ (iterateStep m).1 ∨ p ∈ (iterateStep (m + 1)).1 := by
      simp only [iterateStep, step, Finset.mem_union]
    rw [hunion, ihh, hg_spec]
    constructor
    · rintro (⟨k, s, b, rfl, hle⟩ | ⟨k, s, b, rfl, heq⟩)
      · exact ⟨k, s, b, rfl, by omega⟩
      · exact ⟨k, s, b, rfl, by omega⟩
    · rintro ⟨k, s, b, rfl, hle⟩
      by_cases heq : D k s b = m + 2
      · exact Or.inr ⟨k, s, b, rfl, heq⟩
      · exact Or.inl ⟨k, s, b, rfl, by omega⟩

/-- Finite bounding box for all triples (k, s, b) with D k s b <= n. -/
noncomputable def box (n : ℕ) : Finset (ℕ × Bool × ℤ) :=
  (Finset.range n) ×ˢ (({true, false} : Finset Bool) ×ˢ Finset.Icc (-(2 : ℤ) ^ n) ((2 : ℤ) ^ n))

lemma mem_box_of_D_le {n k : ℕ} {s : Bool} {b : ℤ} (h : D k s b ≤ n) :
    (k, s, b) ∈ box n := by
  simp only [box, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_Icc]
  refine ⟨?_, by cases s <;> simp, ?_, ?_⟩
  · have := D_gt_k k s b; omega
  · have hb := D_b_bound k s b
    have hp : (2 : ℕ) ^ D k s b ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h
    have : (b.natAbs : ℤ) ≤ (2 : ℤ) ^ n := by exact_mod_cast hb.trans hp
    omega
  · have hb := D_b_bound k s b
    have hp : (2 : ℕ) ^ D k s b ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h
    have : (b.natAbs : ℤ) ≤ (2 : ℤ) ^ n := by exact_mod_cast hb.trans hp
    omega

/-- The n-th level set of triples (k, s, b) with D k s b = n. -/
noncomputable def level (n : ℕ) : Finset (ℕ × Bool × ℤ) :=
  (box n).filter (fun v => D v.1 v.2.1 v.2.2 = n)

lemma mem_level_iff (n : ℕ) (v : ℕ × Bool × ℤ) :
    v ∈ level n ↔ D v.1 v.2.1 v.2.2 = n := by
  simp only [level, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  exact mem_box_of_D_le (le_of_eq h)

lemma card_level_eq_a (n : ℕ) (hn : 1 ≤ n) :
    a242448 n = (level n).card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold a242448 row
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub]
  have heq : (iterateStep m).1 = (level (m + 1)).image (fun v => toPoly v.1 v.2.1 v.2.2) := by
    ext p
    rw [(iterateStep_spec m).1, Finset.mem_image]
    constructor
    · rintro ⟨k, s, b, rfl, hd⟩
      exact ⟨(k, s, b), (mem_level_iff _ _).mpr hd, rfl⟩
    · rintro ⟨⟨k, s, b⟩, hv, rfl⟩
      exact ⟨k, s, b, rfl, (mem_level_iff _ _).mp hv⟩
  rw [heq, Finset.card_image_of_injective _ toPoly_injective]

/-- Exact characterization of when D(k, !s, -b) = D(k, s, b) + 3. -/
lemma D_neg_eq_add_three_iff (k : ℕ) (s : Bool) (b : ℤ) :
    D k (!s) (-b) = D k s b + 3 ↔
      ∃ m : ℤ, b = (2 : ℤ) ^ k * m ∧
        ((s = true ∧ 0 ≤ m) ∨ (s = false ∧ 2 ≤ m)) := by
  induction k generalizing s b with
  | zero =>
    cases s
    · simp only [D, Bool.not_false, pow_zero, one_mul, Bool.false_eq_true, false_and,
        true_and, false_or, exists_eq_left']
      omega
    · simp only [D, Bool.not_true, pow_zero, one_mul, true_and, Bool.true_eq_false,
        false_and, or_false, exists_eq_left']
      omega
  | succ k ih =>
    by_cases he : b % 2 = 0
    · obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q := ⟨b / 2, by omega⟩
      have h1 : -(2 * q) = 2 * (-q) := by omega
      rw [h1, D_even, D_even]
      have hiff : D k (!s) (-q) + 1 = D k s q + 1 + 3 ↔ D k (!s) (-q) = D k s q + 3 := by omega
      rw [hiff, ih]
      constructor
      · rintro ⟨m, hq, hm⟩
        exact ⟨m, by rw [hq, pow_succ']; ring, hm⟩
      · rintro ⟨m, hq, hm⟩
        refine ⟨m, ?_, hm⟩
        rw [pow_succ', mul_assoc] at hq
        linarith
    · have h1 := (D_props (k + 1)).2.2.2 s b (by omega) he
      constructor
      · intro h; omega
      · rintro ⟨m, hm, _⟩
        rw [pow_succ', mul_assoc] at hm
        have : b % 2 = 0 := by omega
        exact False.elim (he this)

/-- Formula for D when b = 2^k * m. -/
lemma D_mul_two_pow (k : ℕ) (s : Bool) (m : ℤ) :
    D k s ((2 : ℤ) ^ k * m) = D 0 s m + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, D_even, ih]
    omega

/-- The set of points at level n where negation jumps by +3. -/
noncomputable def Tset (n : ℕ) : Finset (ℕ × Bool × ℤ) :=
  (level n).filter (fun v => D v.1 (!v.2.1) (-v.2.2) = n + 3)

lemma card_Tset (n : ℕ) : (Tset n).card = n := by
  let f : ℕ → ℕ × Bool × ℤ := fun k =>
    if (n - k) % 2 = 1 then
      (k, true, (2 : ℤ) ^ k * (((n - k - 1) / 2 : ℕ) : ℤ))
    else
      (k, false, (2 : ℤ) ^ k * (((n - k + 2) / 2 : ℕ) : ℤ))
  have hbij : Tset n = (Finset.range n).image f := by
    ext ⟨k, s, b⟩
    simp only [Tset, Finset.mem_filter, mem_level_iff, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hd, hneg⟩
      have hneg' : D k (!s) (-b) = D k s b + 3 := by omega
      obtain ⟨m, rfl, hm⟩ := (D_neg_eq_add_three_iff k s b).mp hneg'
      have hdk : D k s ((2 : ℤ) ^ k * m) = D 0 s m + k := D_mul_two_pow k s m
      have hlt : k < n := by have := D_gt_k k s ((2 : ℤ) ^ k * m); omega
      refine ⟨k, hlt, ?_⟩
      rcases hm with ⟨rfl, hm0⟩ | ⟨rfl, hm2⟩
      · simp only [D] at hdk
        have hpar : (n - k) % 2 = 1 := by omega
        have hval : (((n - k - 1) / 2 : ℕ) : ℤ) = m := by omega
        dsimp only [f]
        rw [if_pos hpar, hval]
      · simp only [D] at hdk
        have hpar : (n - k) % 2 ≠ 1 := by omega
        have hval : (((n - k + 2) / 2 : ℕ) : ℤ) = m := by omega
        dsimp only [f]
        rw [if_neg hpar, hval]
    · rintro ⟨k', hk', heq⟩
      by_cases hpar : (n - k') % 2 = 1
      · dsimp only [f] at heq
        rw [if_pos hpar] at heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        have hd : D k' true ((2 : ℤ) ^ k' * (((n - k' - 1) / 2 : ℕ) : ℤ)) = n := by
          rw [D_mul_two_pow]; simp [D]; omega
        refine ⟨hd, ?_⟩
        have hneg : D k' (!true) (-((2 : ℤ) ^ k' * (((n - k' - 1) / 2 : ℕ) : ℤ))) =
            D k' true ((2 : ℤ) ^ k' * (((n - k' - 1) / 2 : ℕ) : ℤ)) + 3 :=
          (D_neg_eq_add_three_iff k' true _).mpr
            ⟨(((n - k' - 1) / 2 : ℕ) : ℤ), rfl, Or.inl ⟨rfl, by omega⟩⟩
        omega
      · dsimp only [f] at heq
        rw [if_neg hpar] at heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        have hd : D k' false ((2 : ℤ) ^ k' * (((n - k' + 2) / 2 : ℕ) : ℤ)) = n := by
          rw [D_mul_two_pow]; simp [D]; omega
        refine ⟨hd, ?_⟩
        have hneg : D k' (!false) (-((2 : ℤ) ^ k' * (((n - k' + 2) / 2 : ℕ) : ℤ))) =
            D k' false ((2 : ℤ) ^ k' * (((n - k' + 2) / 2 : ℕ) : ℤ)) + 3 :=
          (D_neg_eq_add_three_iff k' false _).mpr
            ⟨(((n - k' + 2) / 2 : ℕ) : ℤ), rfl, Or.inr ⟨rfl, by omega⟩⟩
        omega
  have hinj : Function.Injective f := by
    intro k1 k2 h
    have h1 : (f k1).1 = (f k2).1 := congrArg Prod.fst h
    simp only [f] at h1
    split_ifs at h1 <;> exact h1
  rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- Count of k = 0 elements at level n is 2 for all n >= 2. -/
lemma card_level_zero (n : ℕ) (hn : 2 ≤ n) :
    ((level n).filter (fun v => v.1 = 0)).card = 2 := by
  by_cases hodd : n % 2 = 1
  · let t : ℤ := ((n - 1) / 2 : ℕ)
    have ht : 0 < t := by dsimp [t]; omega
    have hset : (level n).filter (fun v => v.1 = 0) = {(0, true, t), (0, true, -t)} := by
      ext ⟨k, s, b⟩
      simp only [Finset.mem_filter, mem_level_iff, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hd, rfl⟩
        cases s
        · simp [D] at hd; omega
        · simp [D] at hd
          have hb : b = t ∨ b = -t := by dsimp [t]; omega
          rcases hb with rfl | rfl <;> simp
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨by simp [D, t]; omega, rfl⟩
        · exact ⟨by simp [D, t]; omega, rfl⟩
    rw [hset, Finset.card_pair]
    intro h
    simp only [Prod.mk.injEq] at h
    omega
  · let t : ℤ := ((n - 2) / 2 : ℕ)
    have hset : (level n).filter (fun v => v.1 = 0) =
        {(0, false, 1 - t), (0, false, 2 + t)} := by
      ext ⟨k, s, b⟩
      simp only [Finset.mem_filter, mem_level_iff, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hd, rfl⟩
        cases s
        · simp [D] at hd
          have hb : b = 1 - t ∨ b = 2 + t := by dsimp [t]; omega
          rcases hb with rfl | rfl <;> simp
        · simp [D] at hd; omega
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨by simp [D, t]; omega, rfl⟩
        · exact ⟨by simp [D, t]; omega, rfl⟩
    rw [hset, Finset.card_pair]
    intro h
    simp only [Prod.mk.injEq] at h
    dsimp [t] at h
    omega

/-- Count of k >= 1, even-b elements at level n equals (level (n - 1)).card. -/
lemma card_level_even (n : ℕ) (hn : 2 ≤ n) :
    ((level n).filter (fun v => v.1 ≠ 0 ∧ v.2.2 % 2 = 0)).card = (level (n - 1)).card := by
  let g : ℕ × Bool × ℤ → ℕ × Bool × ℤ := fun ⟨k, s, q⟩ => (k + 1, s, 2 * q)
  have hbij : (level n).filter (fun v => v.1 ≠ 0 ∧ v.2.2 % 2 = 0) = (level (n - 1)).image g := by
    ext ⟨k, s, b⟩
    simp only [Finset.mem_filter, mem_level_iff, Finset.mem_image]
    constructor
    · rintro ⟨hd, hk, he⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q := ⟨b / 2, by omega⟩
      rw [D_even] at hd
      refine ⟨(k', s, q), ?_, rfl⟩
      show D k' s q = n - 1
      omega
    · rintro ⟨⟨k', s', q⟩, hd, heq⟩
      change (k' + 1, s', 2 * q) = (k, s, b) at heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      change D k' s' q = n - 1 at hd
      rw [D_even]
      exact ⟨by omega, by omega, by omega⟩
  have hinj : Function.Injective g := by
    rintro ⟨k1, s1, q1⟩ ⟨k2, s2, q2⟩ h
    change (k1 + 1, s1, 2 * q1) = (k2 + 1, s2, 2 * q2) at h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨h1, h2, h3⟩
    have hk : k1 = k2 := by omega
    have hq : q1 = q2 := by omega
    subst hk; subst h2; subst hq; rfl
  rw [hbij, Finset.card_image_of_injective _ hinj]

/-- Helper: splitting a Finset by a decidable predicate. -/
lemma card_filter_split {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p x <;> simp [hp]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Count of k >= 1, odd-b elements at level n equals (level (n - 2)).card + 2 for n >= 5. -/
lemma card_level_odd (n : ℕ) (hn : 5 ≤ n) :
    ((level n).filter (fun v => v.1 ≠ 0 ∧ v.2.2 % 2 ≠ 0)).card = (level (n - 2)).card + 2 := by
  let mapOdd : ℕ × Bool × ℤ → ℕ × Bool × ℤ := fun ⟨k, s, q⟩ => (k + 1, s, 2 * q + 1)
  have hinjOdd : Function.Injective mapOdd := by
    rintro ⟨k1, s1, q1⟩ ⟨k2, s2, q2⟩ h
    change (k1 + 1, s1, 2 * q1 + 1) = (k2 + 1, s2, 2 * q2 + 1) at h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨h1, h2, h3⟩
    have hk : k1 = k2 := by omega
    have hq : q1 = q2 := by omega
    subst hk; subst h2; subst hq; rfl
  let negV : ℕ × Bool × ℤ → ℕ × Bool × ℤ := fun ⟨k, s, q⟩ => (k, !s, -q)
  have hinjNeg : Function.Injective negV := by
    rintro ⟨k1, s1, q1⟩ ⟨k2, s2, q2⟩ h
    change (k1, !s1, -q1) = (k2, !s2, -q2) at h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨h1, h2, h3⟩
    have hs : s1 = s2 := by cases s1 <;> cases s2 <;> simp at h2 ⊢
    have hq : q1 = q2 := by omega
    subst h1; subst hs; subst hq; rfl
  let A : Finset (ℕ × Bool × ℤ) := Tset (n - 3)
  let B0 : Finset (ℕ × Bool × ℤ) :=
    (level (n - 2)).filter (fun w => ¬ D w.1 (!w.2.1) (-w.2.2) = n - 5)
  let B : Finset (ℕ × Bool × ℤ) := B0.image negV
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    simp only [A, Tset, Finset.mem_filter, mem_level_iff] at hvA
    simp only [B, B0, Finset.mem_image, Finset.mem_filter, mem_level_iff] at hvB
    obtain ⟨⟨k, s, q⟩, ⟨hdw, hne⟩, rfl⟩ := hvB
    change D k s q = n - 2 at hdw
    change ¬ D k (!s) (-q) = n - 5 at hne
    change D k (!s) (-q) = n - 3 ∧ D k (!!s) (- -q) = n - 3 + 3 at hvA
    simp only [Bool.not_not, neg_neg] at hvA
    omega
  have hB0_card : B0.card + (Tset (n - 5)).card = (level (n - 2)).card := by
    let C : Finset (ℕ × Bool × ℤ) :=
      (level (n - 2)).filter (fun w => D w.1 (!w.2.1) (-w.2.2) = n - 5)
    have hsplit : C.card + B0.card = (level (n - 2)).card :=
      card_filter_split (level (n - 2)) (fun w => D w.1 (!w.2.1) (-w.2.2) = n - 5)
    have hCeq : C = (Tset (n - 5)).image negV := by
      ext ⟨k, s, q⟩
      simp only [C, Tset, Finset.mem_filter, mem_level_iff, Finset.mem_image]
      constructor
      · rintro ⟨hd1, hd2⟩
        change D k s q = n - 2 at hd1
        change D k (!s) (-q) = n - 5 at hd2
        refine ⟨(k, !s, -q), ⟨hd2, ?_⟩, ?_⟩
        · change D k (!!s) (- -q) = n - 5 + 3
          simp only [Bool.not_not, neg_neg]
          omega
        · change (k, !!s, - -q) = (k, s, q)
          simp only [Bool.not_not, neg_neg]
      · rintro ⟨⟨k', s', q'⟩, ⟨hd1, hd2⟩, heq⟩
        change (k', !s', -q') = (k, s, q) at heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        change D k' s' q' = n - 5 at hd1
        change D k' (!s') (-q') = n - 5 + 3 at hd2
        show D k' (!s') (-q') = n - 2 ∧ D k' (!!s') (- -q') = n - 5
        simp only [Bool.not_not, neg_neg]
        exact ⟨by omega, hd1⟩
    rw [hCeq, Finset.card_image_of_injective _ hinjNeg] at hsplit
    omega
  have hbij : (level n).filter (fun v => v.1 ≠ 0 ∧ v.2.2 % 2 ≠ 0) = (A ∪ B).image mapOdd := by
    ext ⟨k, s, b⟩
    simp only [Finset.mem_filter, mem_level_iff, Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨hd, hk, hodd⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨q, rfl⟩ : ∃ q, b = 2 * q + 1 := ⟨(b - 1) / 2, by omega⟩
      rw [D_odd] at hd
      have hdiff := (D_props k').2.2.1 s q
      have hp1 := D_parity k' s q
      have hp2 := D_parity k' (!s) (-q)
      refine ⟨(k', s, q), ?_, rfl⟩
      by_cases h3 : D k' (!s) (-q) = D k' s q + 3
      · left
        simp only [A, Tset, Finset.mem_filter, mem_level_iff]
        show D k' s q = n - 3 ∧ D k' (!s) (-q) = n - 3 + 3
        omega
      · right
        simp only [B, B0, Finset.mem_image, Finset.mem_filter, mem_level_iff]
        refine ⟨(k', !s, -q), ⟨?_, ?_⟩, ?_⟩
        · show D k' (!s) (-q) = n - 2
          cases s <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, add_zero] at hd hdiff hp1 hp2 h3 ⊢ <;> omega
        · show ¬ D k' (!!s) (- -q) = n - 5
          simp only [Bool.not_not, neg_neg]
          cases s <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, add_zero] at hd hdiff hp1 hp2 h3 ⊢ <;> omega
        · show (k', !!s, - -q) = (k', s, q)
          simp only [Bool.not_not, neg_neg]
    · rintro ⟨⟨k', s', q⟩, hmem, heq⟩
      change (k' + 1, s', 2 * q + 1) = (k, s, b) at heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      refine ⟨?_, by omega, by omega⟩
      show D (k' + 1) s' (2 * q + 1) = n
      rw [D_odd]
      rcases hmem with hA | hB
      · simp only [A, Tset, Finset.mem_filter, mem_level_iff] at hA
        change D k' s' q = n - 3 ∧ D k' (!s') (-q) = n - 3 + 3 at hA
        omega
      · simp only [B, B0, Finset.mem_image, Finset.mem_filter, mem_level_iff] at hB
        obtain ⟨⟨k'', s'', q''⟩, ⟨hdw, hne⟩, heq'⟩ := hB
        change (k'', !s'', -q'') = (k', s', q) at heq'
        simp only [Prod.mk.injEq] at heq'
        rcases heq' with ⟨rfl, rfl, rfl⟩
        change D k'' s'' q'' = n - 2 at hdw
        change ¬ D k'' (!s'') (-q'') = n - 5 at hne
        simp only [Bool.not_not, neg_neg] at hdw hne ⊢
        have hdiff := (D_props k'').2.2.1 (!s'') (-q'')
        simp only [Bool.not_not, neg_neg] at hdiff
        have hp1 := D_parity k'' s'' q''
        have hp2 := D_parity k'' (!s'') (-q'')
        cases s'' <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, add_zero] at hdw hne hdiff hp1 hp2 ⊢ <;> omega
  rw [hbij, Finset.card_image_of_injective _ hinjOdd, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinjNeg]
  have hA : A.card = n - 3 := card_Tset (n - 3)
  have hT5 : (Tset (n - 5)).card = n - 5 := card_Tset (n - 5)
  omega

/-- Stronger Fibonacci-like recurrence: a(n) = a(n - 1) + a(n - 2) + 4 for all n >= 5. -/
lemma level_recurrence (n : ℕ) (hn : 5 ≤ n) :
    (level n).card = (level (n - 1)).card + (level (n - 2)).card + 4 := by
  let L0 := (level n).filter (fun v => v.1 = 0)
  let Lpos := (level n).filter (fun v => v.1 ≠ 0)
  let LE := (level n).filter (fun v => v.1 ≠ 0 ∧ v.2.2 % 2 = 0)
  let LO := (level n).filter (fun v => v.1 ≠ 0 ∧ v.2.2 % 2 ≠ 0)
  have h1 : L0.card + Lpos.card = (level n).card :=
    card_filter_split (level n) (fun v => v.1 = 0)
  have h2 : LE.card + LO.card = Lpos.card := by
    have hsplit := card_filter_split Lpos (fun v => v.2.2 % 2 = 0)
    have hLE : Lpos.filter (fun v => v.2.2 % 2 = 0) = LE := by
      ext v; simp [Lpos, LE, and_assoc]
    have hLO : Lpos.filter (fun v => ¬ v.2.2 % 2 = 0) = LO := by
      ext v; simp [Lpos, LO, and_assoc]
    rw [hLE, hLO] at hsplit
    exact hsplit
  have hL0 : L0.card = 2 := card_level_zero n (by omega)
  have hLE : LE.card = (level (n - 1)).card := card_level_even n (by omega)
  have hLO : LO.card = (level (n - 2)).card + 2 := card_level_odd n hn
  omega

lemma a_recurrence (n : ℕ) (hn : 5 ≤ n) :
    a242448 n = a242448 (n - 1) + a242448 (n - 2) + 4 := by
  rw [card_level_eq_a n (by omega), card_level_eq_a (n - 1) (by omega),
    card_level_eq_a (n - 2) (by omega)]
  exact level_recurrence n hn

end OMA_A242448

theorem OMA.solution : type_of% @OMA.S_oeis_a242448.main := by
  intro n hn
  have h1 := OMA_A242448.a_recurrence n (by omega)
  have h2 := OMA_A242448.a_recurrence (n - 1) (by omega)
  have hsub1 : n - 1 - 1 = n - 2 := by omega
  have hsub2 : n - 1 - 2 = n - 3 := by omega
  rw [hsub1, hsub2] at h2
  omega
