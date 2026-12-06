import OMAStatements.S_oeis_a324252
import Mathlib

open OMA.S_oeis_a324252

namespace OMA.P_oeis_a324252

lemma flipRep (u v c n : ℤ) (hn : u ^ 2 - 2 * v ^ 2 = n) (hd : n ∣ u - c * v)
    (hc : n ∣ c ^ 2 - 2) :
    (u + 2 * v) ^ 2 - 2 * (u + v) ^ 2 = -n ∧ -n ∣ (u + 2 * v) - c * (u + v) := by
  refine ⟨by linear_combination -hn, ?_⟩
  rw [neg_dvd]
  have : (u + 2 * v) - c * (u + v) = (1 - c) * (u - c * v) - (c ^ 2 - 2) * v := by ring
  rw [this]
  exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left hc _)

lemma descent : ∀ k : ℕ, 0 < k → ∀ c : ℤ, (k : ℤ) ∣ c ^ 2 - 2 →
    ∃ x y : ℤ, IsCoprime x y ∧ x ^ 2 - 2 * y ^ 2 = k ∧ (k : ℤ) ∣ x - c * y := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk c hc
  rcases Nat.lt_or_ge k 2 with h1 | h2
  · have : k = 1 := by omega
    subst this
    exact ⟨1, 0, isCoprime_one_left, by norm_num, by simp⟩
  · have hkz : (2 : ℤ) ≤ k := by exact_mod_cast h2
    set c₀ := c % (k : ℤ) with hc₀
    have h0 : 0 ≤ c₀ := Int.emod_nonneg _ (by omega)
    have h1 : c₀ < k := Int.emod_lt_of_pos _ (by omega)
    have hcc : (k : ℤ) ∣ c - c₀ := (Int.mod_modEq c k).dvd
    have hd0 : (k : ℤ) ∣ c₀ ^ 2 - 2 := by
      have : c₀ ^ 2 - 2 = (c ^ 2 - 2) - (c - c₀) * (c + c₀) := by ring
      rw [this]
      exact dvd_sub hc (dvd_mul_of_dvd_left hcc _)
    obtain ⟨m, hm⟩ := hd0
    have hm0 : m ≠ 0 := by
      rintro rfl
      have : c₀ ^ 2 = 2 := by linarith
      rcases Int.lt_or_le c₀ 2 with h | h
      · have : c₀ ≤ 1 := by omega
        nlinarith
      · nlinarith
    have hmlt : m < k := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hmgt : -(k : ℤ) < m := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hlt : m.natAbs < k := by omega
    have hpos : 0 < m.natAbs := Int.natAbs_pos.mpr hm0
    have hdm : ((m.natAbs : ℕ) : ℤ) ∣ c₀ ^ 2 - 2 := by
      rw [Int.natCast_natAbs, abs_dvd, hm]
      exact dvd_mul_left _ _
    obtain ⟨u₁, v₁, -, hn₁, hd₁⟩ := ih _ hlt hpos c₀ hdm
    -- a representation of m with the right congruence
    have huv : ∃ u v : ℤ, u ^ 2 - 2 * v ^ 2 = m ∧ m ∣ u - c₀ * v := by
      rcases lt_or_gt_of_ne hm0 with hneg | hpos'
      · have hab : ((m.natAbs : ℕ) : ℤ) = -m := by
          rw [Int.natCast_natAbs, abs_of_neg hneg]
        rw [hab] at hn₁ hd₁ hdm
        obtain ⟨e1, e2⟩ := flipRep u₁ v₁ c₀ (-m) hn₁ hd₁ hdm
        exact ⟨u₁ + 2 * v₁, u₁ + v₁, by linear_combination e1, by simpa using e2⟩
      · have hab : ((m.natAbs : ℕ) : ℤ) = m := by
          rw [Int.natCast_natAbs, abs_of_pos hpos']
        rw [hab] at hn₁ hd₁
        exact ⟨u₁, v₁, hn₁, hd₁⟩
    obtain ⟨u, v, hn, ⟨t, ht⟩⟩ := huv
    have key : (k : ℤ) * v ^ 2 + 2 * c₀ * t * v + m * t ^ 2 = 1 := by
      have hu : u = c₀ * v + m * t := by linarith
      have : m * ((k : ℤ) * v ^ 2 + 2 * c₀ * t * v + m * t ^ 2) = m * 1 := by
        rw [hu] at hn
        linear_combination hn - v ^ 2 * hm
      exact mul_left_cancel₀ hm0 this
    refine ⟨c₀ * t + k * v, t, ⟨v, u, ?_⟩, ?_, ?_⟩
    · linear_combination key + t * ht
    · linear_combination t ^ 2 * hm + (k : ℤ) * key
    · have : c₀ * t + k * v - c * t = (k : ℤ) * v - (c - c₀) * t := by ring
      rw [this]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hcc _)

end OMA.P_oeis_a324252

theorem OMA.solution : type_of% @OMA.S_oeis_a324252.main := by
  intro k hk
  constructor
  · rintro ⟨x, y, hg, hxy⟩
    have hco : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr hg
    have hyk : IsCoprime y (k : ℤ) := by
      rw [← hxy]
      have : IsCoprime y (x ^ 2) := (hco.symm).pow_right
      have h2 : x ^ 2 - 2 * y ^ 2 = x ^ 2 + y * (-2 * y) := by ring
      rw [h2]
      exact this.add_mul_left_right _
    obtain ⟨a, b, hab⟩ := hyk
    have e1 := congrArg (Int.cast : ℤ → ZMod k) hab
    have e2 := congrArg (Int.cast : ℤ → ZMod k) hxy
    push_cast at e1 e2
    rw [ZMod.natCast_self] at e1 e2
    refine ⟨(x : ZMod k) * a, ?_⟩
    linear_combination (-(a : ZMod k) ^ 2) * e2 + (-(2 : ZMod k) * (a * y + 1)) * e1
  · rintro ⟨r, hr⟩
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective r
    have hdiv : (k : ℤ) ∣ c ^ 2 - 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      linear_combination -hr
    obtain ⟨x, y, hco, hxy, -⟩ := OMA.P_oeis_a324252.descent k hk c hdiv
    exact ⟨x, y, Int.isCoprime_iff_gcd_eq_one.mp hco, hxy⟩

