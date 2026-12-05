import OMAStatements.S_arxiv_1909_01306
import Mathlib

/-!
# arXiv 1909.01306: visible points in the lattice parallelograms `P_{a,n}`

A point `(x, y) ∈ ℤ²` is interior to `P_{a,n}` iff `0 < y < n` and `0 < n x - a y < n`, with
`t₂ = y/n` and `t₁ = (n x - a y)/n`.

* **Symmetry.** Let `a b ≡ 1 (mod n)` and `q = (1 - a b)/n`. The map
  `g (x, y) = (b x + q y, n x - a y)` has inverse `(x, y) ↦ (a x + q y, n x - b y)`. It sends the
  interior points of `P_{a,n}` onto those of `P_{b,n}`, because `n (b x + q y) - b (n x - a y) = y`.
  It is unimodular, so it preserves `gcd`, and `V(a,n) = V(b,n)`.
* **Counting.** For `a` coprime to `n` and `0 < y < n`, the only interior `x` is `a y / n + 1`.
  So there are exactly `n - 1` interior points.
  - `a = 1`: every interior point is `(1, y)`, which is visible.
  - `a ≥ 2`: one interior point is invisible. Take `(2, 2)` if `2a > n`, and
    `(2, 2(n/(2a) + 1))` if `2a < n`.
  - `a = n - 1`: the interior points are `(y, y)`, and only `(1, 1)` is visible.
  - `a ≤ n - 2`: both `(1, 1)` and `(y - 1, y)` with `y = n/(n-a) + 1` are visible.
-/

namespace OMA.P1909_01306

open OMA.S_arxiv_1909_01306

lemma q1 {a n : ℕ} (hn : 0 < n) (p : ℤ × ℤ) :
    p ∈ interiorPoints a n ↔
      0 < p.2 ∧ p.2 < n ∧ 0 < n * p.1 - a * p.2 ∧ n * p.1 - a * p.2 < n := by
  have z2 : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rintro ⟨t₁, t₂, h1, h2, h3, h4, e1, e2⟩
    simp only [mul_one, mul_zero, zero_add] at e1 e2
    have z13 : ((n * p.1 - a * p.2 : ℤ) : ℝ) = n * t₁ := by
      push_cast; rw [e1, e2]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : (0 : ℝ) < p.2 := by rw [e2]; positivity
      exact_mod_cast this
    · have : (p.2 : ℝ) < n := by rw [e2]; nlinarith
      exact_mod_cast this
    · have : (0 : ℝ) < ((n * p.1 - a * p.2 : ℤ) : ℝ) := by rw [z13]; positivity
      exact_mod_cast this
    · have : ((n * p.1 - a * p.2 : ℤ) : ℝ) < (n : ℝ) := by rw [z13]; nlinarith
      exact_mod_cast this
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨((n * p.1 - a * p.2 : ℤ) : ℝ) / n, (p.2 : ℝ) / n, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (0 : ℝ) < ((n * p.1 - a * p.2 : ℤ) : ℝ) := by exact_mod_cast h3
      positivity
    · rw [div_lt_one z2]; exact_mod_cast h4
    · have : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast h1
      positivity
    · rw [div_lt_one z2]; exact_mod_cast h2
    · push_cast; field_simp; ring
    · rw [mul_zero, zero_add, div_mul_cancel₀ _ z2.ne']

/-- The set counted by `V`. -/
def S (a n : ℕ) : Set (ℤ × ℤ) := {p | p ∈ interiorPoints a n ∧ Int.gcd p.1 p.2 = 1}

lemma q2 (a n : ℕ) : V a n = (S a n).ncard := rfl

/-- The interior points as an explicit finset. -/
noncomputable def T (a n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ioo (0 : ℤ) n).image (fun y => (a * y / n + 1, y))

lemma q3 {a n : ℕ} (hn : 0 < n) (z1 : Nat.Coprime a n) :
    interiorPoints a n = ↑(T a n) := by
  ext ⟨x, y⟩
  rw [q1 hn]
  simp only [T, Finset.coe_image, Finset.coe_Ioo, Set.mem_image, Set.mem_Ioo, Prod.mk.injEq]
  have z2 : (0 : ℤ) < n := by exact_mod_cast hn
  have hr := Int.mul_ediv_add_emod (a * y) n
  have z27 := Int.emod_nonneg (a * y) z2.ne'
  have z28 := Int.emod_lt_of_pos (a * y) z2
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨y, ⟨h1, h2⟩, ?_, rfl⟩
    set q := a * y / (n : ℤ)
    set r := a * y % (n : ℤ)
    have e1 : 0 < x - q := by
      by_contra h; push Not at h; nlinarith
    have e2 : x - q < 2 := by
      by_contra h; push Not at h; nlinarith
    omega
  · rintro ⟨y', ⟨h1, h2⟩, hx, rfl⟩
    subst hx
    have z26 := Int.mul_ediv_add_emod (a * y') n
    have z17 := Int.emod_nonneg (a * y') z2.ne'
    have z24 := Int.emod_lt_of_pos (a * y') z2
    set q := a * y' / (n : ℤ)
    set r := a * y' % (n : ℤ)
    have z9 : r ≠ 0 := by
      intro h0
      have z3 : (n : ℤ) ∣ a * y' := Int.dvd_of_emod_eq_zero h0
      have z8 : IsCoprime (n : ℤ) (a : ℤ) := Nat.isCoprime_iff_coprime.2 z1.symm
      have := z8.dvd_of_dvd_mul_left z3
      have := Int.le_of_dvd h1 this
      omega
    have z23 : 0 < r := lt_of_le_of_ne z17 (Ne.symm z9)
    refine ⟨h1, h2, ?_, ?_⟩ <;> nlinarith

lemma q4 (a n : ℕ) : (T a n).card = n - 1 := by
  unfold T
  rw [Finset.card_image_of_injective _ (fun y₁ y₂ h => (Prod.mk.inj h).2), Int.card_Ioo]
  omega

lemma q5 {a n : ℕ} (hn : 0 < n) (z1 : Nat.Coprime a n) :
    (interiorPoints a n).Finite := by
  rw [q3 hn z1]; exact Finset.finite_toSet _

lemma q6 {a n : ℕ} (hn : 0 < n) (z1 : Nat.Coprime a n) :
    (interiorPoints a n).ncard = n - 1 := by
  rw [q3 hn z1, Set.ncard_coe_finset, q4]

lemma q7 (a n : ℕ) : S a n ⊆ interiorPoints a n := fun _ hp => hp.1

/-- The unimodular map preserves `gcd`. -/
lemma q8 (a b q n x y : ℤ) (h : a * b + n * q = 1) :
    Int.gcd (b * x + q * y) (n * x - a * y) = Int.gcd x y := by
  apply Nat.dvd_antisymm
  · have h1 : (Int.gcd (b * x + q * y) (n * x - a * y) : ℤ) ∣ x := by
      have e : a * (b * x + q * y) + q * (n * x - a * y) = x := by linear_combination x * h
      have := dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left (b * x + q * y) (n * x - a * y)) a)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right (b * x + q * y) (n * x - a * y)) q)
      rwa [e] at this
    have h2 : (Int.gcd (b * x + q * y) (n * x - a * y) : ℤ) ∣ y := by
      have e : n * (b * x + q * y) - b * (n * x - a * y) = y := by linear_combination y * h
      have := dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left (b * x + q * y) (n * x - a * y)) n)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right (b * x + q * y) (n * x - a * y)) b)
      rwa [e] at this
    exact_mod_cast Int.dvd_gcd h1 h2
  · have h1 : (Int.gcd x y : ℤ) ∣ b * x + q * y :=
      dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
    have h2 : (Int.gcd x y : ℤ) ∣ n * x - a * y :=
      dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
    exact_mod_cast Int.dvd_gcd h1 h2

lemma q9 {a b n : ℕ} (hn : 0 < n) (z4 : a * b ≡ 1 [MOD n]) : V a n = V b n := by
  have z3 : (n : ℤ) ∣ (a : ℤ) * b - 1 := by
    have := (Nat.modEq_iff_dvd.1 z4.symm)
    push_cast at this
    exact this
  obtain ⟨q', hq'⟩ := z3
  set q : ℤ := -q' with hqdef
  have z0 : (a : ℤ) * b + n * q = 1 := by rw [hqdef]; linarith
  rw [q2, q2]
  apply Set.ncard_congr (fun p _ => ((b : ℤ) * p.1 + q * p.2, (n : ℤ) * p.1 - a * p.2))
  · rintro ⟨x, y⟩ ⟨hp, hg⟩
    rw [q1 hn] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    refine ⟨(q1 hn _).2 ⟨h3, h4, ?_, ?_⟩, ?_⟩
    · have : (n : ℤ) * (b * x + q * y) - b * (n * x - a * y) = y := by
        linear_combination y * z0
      simp only; rw [this]; exact h1
    · have : (n : ℤ) * (b * x + q * y) - b * (n * x - a * y) = y := by
        linear_combination y * z0
      simp only; rw [this]; exact h2
    · simp only; rw [q8 a b q n x y z0]; exact hg
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨e1, e2⟩ := h
    have hx : x₁ = x₂ := by
      calc x₁ = a * (b * x₁ + q * y₁) + q * (n * x₁ - a * y₁) := by
            linear_combination (-x₁) * z0
        _ = a * (b * x₂ + q * y₂) + q * (n * x₂ - a * y₂) := by rw [e1, e2]
        _ = x₂ := by linear_combination x₂ * z0
    have hy : y₁ = y₂ := by
      calc y₁ = n * (b * x₁ + q * y₁) - b * (n * x₁ - a * y₁) := by
            linear_combination (-y₁) * z0
        _ = n * (b * x₂ + q * y₂) - b * (n * x₂ - a * y₂) := by rw [e1, e2]
        _ = y₂ := by linear_combination y₂ * z0
    rw [hx, hy]
  · rintro ⟨x', y'⟩ ⟨hp, hg⟩
    rw [q1 hn] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    refine ⟨((a : ℤ) * x' + q * y', (n : ℤ) * x' - b * y'), ⟨?_, ?_⟩, ?_⟩
    · have e : (n : ℤ) * (a * x' + q * y') - a * (n * x' - b * y') = y' := by
        linear_combination y' * z0
      exact (q1 hn _).2 ⟨h3, h4, by simp only; rw [e]; exact h1,
        by simp only; rw [e]; exact h2⟩
    · simp only
      have z10 : (b : ℤ) * a + n * q = 1 := by linarith
      rw [q8 b a q n x' y' z10]; exact hg
    · simp only [Prod.mk.injEq]
      constructor
      · linear_combination x' * z0
      · linear_combination y' * z0

theorem main' : ∀ a n : ℕ, 1 ≤ a → a < n → Nat.Coprime a n →
    (V a n = n - 1 ↔ a = 1) ∧ (V a n = 1 ↔ a = n - 1) ∧
    (∀ b : ℕ, 1 ≤ b → b < n → a * b ≡ 1 [MOD n] → V a n = V b n) := by
  intro a n ha z25 z1
  have hn : 0 < n := by omega
  have z5 := q5 hn z1
  have z7 := q6 hn z1
  have z6 : (S a n).Finite := z5.subset (q7 a n)
  refine ⟨⟨fun hV => ?_, fun h1 => ?_⟩, ⟨fun hV => ?_, fun h1 => ?_⟩,
    fun b _ _ z4 => q9 hn z4⟩
  · -- `V = n - 1` forces `a = 1`
    by_contra hne
    have z11 : 2 ≤ a := by omega
    -- an invisible interior point
    obtain ⟨p, hp, z19⟩ : ∃ p ∈ interiorPoints a n, Int.gcd p.1 p.2 ≠ 1 := by
      rcases lt_or_gt_of_ne (show 2 * a ≠ n by
        intro h; have := Nat.Coprime.coprime_dvd_right (show a ∣ n from ⟨2, by omega⟩) z1
        rw [Nat.coprime_self] at this; omega) with hlt | hgt
      · refine ⟨(2, 2 * ((n / (2 * a) : ℕ) + 1)), ?_, ?_⟩
        · rw [q1 hn]
          have h1 := Nat.div_mul_le_self n (2 * a)
          have h2 := Nat.lt_div_mul_add (a := n) (b := 2 * a) (by omega)
          have h3 : n / (2 * a) * 2 ≤ n / a := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            nlinarith [Nat.div_mul_le_self n (2 * a)]
          have h4 : n / a * a ≤ n := Nat.div_mul_le_self n a
          have h5 : n / a ≤ n / 2 := Nat.div_le_div_left z11 (by norm_num)
          have h6 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
          refine ⟨by positivity, ?_, ?_, ?_⟩ <;> push_cast <;> nlinarith
        · simp
      · refine ⟨(2, 2), ?_, by simp⟩
        rw [q1 hn]
        refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> push_cast <;> omega
    have z18 : S a n ⊂ interiorPoints a n :=
      Set.ssubset_iff_subset_ne.2 ⟨q7 a n, fun h => z19 (h ▸ hp : p ∈ S a n).2⟩
    have := Set.ncard_lt_ncard z18 z5
    rw [q2] at hV
    omega
  · -- `a = 1`: all interior points `(1, y)` are visible
    subst h1
    rw [q2, ← z7]
    congr 1
    ext ⟨x, y⟩
    constructor
    · exact fun h => h.1
    · intro hp
      refine ⟨hp, ?_⟩
      rw [q1 hn] at hp
      obtain ⟨h1, h2, h3, h4⟩ := hp
      have hx : x = 1 := by
        push_cast at h3 h4
        have e1 : 0 < x := by by_contra h; push Not at h; nlinarith
        have e2 : x < 2 := by by_contra h; push Not at h; nlinarith
        omega
      simp [hx]
  · -- `V = 1` forces `a = n - 1`
    by_contra hne
    have z11 : a ≤ n - 2 := by omega
    obtain ⟨m, hm⟩ : ∃ m, n / (n - a) = m := ⟨_, rfl⟩
    have z21 : m * (n - a) ≤ n := hm ▸ Nat.div_mul_le_self n (n - a)
    have z22 : n < m * (n - a) + (n - a) := hm ▸ Nat.lt_div_mul_add (by omega)
    have z29 : m ≤ n / 2 := hm ▸ Nat.div_le_div_left (by omega) (by norm_num)
    have z30 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
    have z12 : ((n - a : ℕ) : ℤ) = (n : ℤ) - a := by push_cast [show a ≤ n by omega]; ring
    have c1 : (m : ℤ) * ((n : ℤ) - a) ≤ n := by
      rw [← z12]; exact_mod_cast z21
    have c2 : (n : ℤ) < (m : ℤ) * ((n : ℤ) - a) + ((n : ℤ) - a) := by
      rw [← z12]; exact_mod_cast z22
    set y : ℕ := m + 1 with hy
    have z15 : ((1 : ℤ), (1 : ℤ)) ∈ S a n :=
      ⟨(q1 hn _).2 ⟨by norm_num, by show (1 : ℤ) < n; omega,
        by show (0 : ℤ) < n * 1 - a * 1; omega, by show (n : ℤ) * 1 - a * 1 < n; omega⟩,
        by simp⟩
    have z16 : (((y : ℤ) - 1), (y : ℤ)) ∈ S a n := by
      refine ⟨(q1 hn _).2 ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · show (0 : ℤ) < y; omega
      · show (y : ℤ) < n; omega
      · show (0 : ℤ) < n * ((y : ℤ) - 1) - a * y
        rw [hy]; push_cast; nlinarith
      · show (n : ℤ) * ((y : ℤ) - 1) - a * y < n
        rw [hy]; push_cast; nlinarith
      · simp only
        have hc : IsCoprime ((y : ℤ) - 1) (y : ℤ) := ⟨-1, 1, by ring⟩
        exact Int.isCoprime_iff_gcd_eq_one.1 hc
    have z14 : ((1 : ℤ), (1 : ℤ)) ≠ (((y : ℤ) - 1), (y : ℤ)) := by
      simp only [ne_eq, Prod.mk.injEq, not_and]
      intro _; omega
    have h2 : 2 ≤ (S a n).ncard := by
      rw [← Set.ncard_pair z14]
      exact Set.ncard_le_ncard (by
        intro p hp
        rcases hp with rfl | rfl
        · exact z15
        · exact z16) z6
    rw [q2] at hV
    omega
  · -- `a = n - 1`: the interior points are `(y, y)`; only `(1, 1)` is visible
    subst h1
    rw [q2]
    have : S (n - 1) n = {((1 : ℤ), (1 : ℤ))} := by
      ext ⟨x, y⟩
      simp only [Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hp, hg⟩
        rw [q1 hn] at hp
        obtain ⟨h1, h2, h3, h4⟩ := hp
        push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h3 h4
        have z20 : x = y := by
          have e1 : 0 ≤ x - y := by by_contra h; push Not at h; nlinarith
          have e2 : x - y < 1 := by by_contra h; push Not at h; nlinarith
          omega
        subst z20
        rw [Int.gcd_self] at hg
        have : x = 1 := by omega
        exact ⟨this, this⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨(q1 hn _).2 ⟨by norm_num, ?_, ?_, ?_⟩, by simp⟩ <;>
          push_cast [Nat.cast_sub (show 1 ≤ n by omega)] <;> omega
    rw [this, Set.ncard_singleton]

end OMA.P1909_01306

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_01306.main := OMA.P1909_01306.main'
