import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R31
import Mathlib
/-!
Erdős 142, step lower.R3.H2.R4.H1.R31.H1: for a nonnegative monotone g and bases a, b ≥ 2,
summability of g(a^j) / a^j implies summability of g(b^j) / b^j.

Put m(j) = Nat.clog a (b^j). Then b^j ≤ a^m(j) (Nat.le_pow_clog) and a^m(j) < a b^j (at j = 0
both sides are 1 < a; otherwise Nat.pow_pred_clog_lt_self). Monotonicity of g gives the term
bound g(b^j) / b^j ≤ a · g(a^m(j)) / a^m(j). Since a < b^a, we get
a^m(j) < a b^j ≤ b^(j + a) ≤ a^m(j + a), so m(j) < m(j + a): on each residue class j = a i + r
the map i ↦ m(a i + r) is strictly increasing, hence injective, and the comparison series is a
subseries of the a-adic series. The b-adic series is summable on every residue class modulo a,
hence summable (Finset.sum_indicator_mod and summable_indicator_mod_iff_summable).
-/

namespace OMA.Erdos142_R3_H2_R4_H1_R31_H1

/-- A real sequence that is summable on every residue class modulo C is summable. -/
lemma summable_of_residues (C : ℕ) [NeZero C] (h : ℕ → ℝ)
    (hr : ∀ r < C, Summable (fun i : ℕ ↦ h (C * i + r))) : Summable h := by
  have hs : Summable (fun n : ℕ ↦ ∑ u : ZMod C, {n : ℕ | (n : ZMod C) = u}.indicator h n) := by
    refine summable_sum (fun u _ ↦ ?_)
    rw [← ZMod.natCast_zmod_val u, summable_indicator_mod_iff_summable]
    exact hr u.val (ZMod.val_lt u)
  refine hs.congr (fun n ↦ ?_)
  have := congrFun (Finset.sum_indicator_mod C h) n
  rw [Finset.sum_apply] at this
  exact this.symm

/-- The ceiling logarithm overshoots by less than one factor of the base. -/
lemma pow_clog_lt {a : ℕ} (ha : 1 < a) (x : ℕ) (hx : 1 ≤ x) : a ^ Nat.clog a x < a * x := by
  rcases Nat.lt_or_ge 1 x with h | h
  · have hpos : 0 < Nat.clog a x := Nat.clog_pos ha h
    have hlt := Nat.pow_pred_clog_lt_self ha h
    have he : a ^ Nat.clog a x = a * a ^ (Nat.clog a x).pred := by
      rw [← pow_succ']
      congr 1
      exact (Nat.succ_pred_eq_of_pos hpos).symm
    rw [he]
    exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
  · have hx1 : x = 1 := by omega
    subst hx1
    rw [Nat.clog_one_right]
    simpa using ha

/-- The term bound g(b^j) / b^j ≤ a · g(a^m) / a^m when b^j ≤ a^m < a b^j. -/
lemma term_le (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n) (hg : Monotone g) (a x y : ℕ) (hx : 0 < x)
    (hxy : x ≤ y) (hya : y < a * x) :
    g x / (x : ℝ) ≤ (a : ℝ) * (g y / (y : ℝ)) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hyR : (0 : ℝ) < y := by exact_mod_cast (lt_of_lt_of_le hx hxy)
  have hyaR : (y : ℝ) ≤ (a : ℝ) * x := by exact_mod_cast hya.le
  have hgv : g x ≤ g y := hg hxy
  have hv : 0 ≤ g y := hg0 y
  calc g x / (x : ℝ) ≤ g y / (x : ℝ) := div_le_div_of_nonneg_right hgv hxR.le
    _ ≤ (a : ℝ) * (g y / (y : ℝ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hxR hyR]
      nlinarith [mul_le_mul_of_nonneg_left hyaR hv]

theorem base_change (g : ℕ → ℝ) (a b : ℕ) (hg0 : ∀ n, 0 ≤ g n) (hg : Monotone g)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hF : Summable (fun j : ℕ ↦ g (a ^ j) / (a : ℝ) ^ j)) :
    Summable (fun j : ℕ ↦ g (b ^ j) / (b : ℝ) ^ j) := by
  have ha1 : 1 < a := by omega
  have hb1 : 1 < b := by omega
  set m : ℕ → ℕ := fun j ↦ Nat.clog a (b ^ j) with hm
  have hbpos : ∀ j, 1 ≤ b ^ j := fun j ↦ Nat.one_le_pow _ _ (by omega)
  have hle : ∀ j, b ^ j ≤ a ^ m j := fun j ↦ Nat.le_pow_clog ha1 _
  have hlt : ∀ j, a ^ m j < a * b ^ j := fun j ↦ pow_clog_lt ha1 _ (hbpos j)
  have hab : a ≤ b ^ a := (Nat.lt_pow_self hb1).le
  have hstep : ∀ j, m j < m (j + a) := by
    intro j
    have h1 : a ^ m j < a ^ m (j + a) := by
      calc a ^ m j < a * b ^ j := hlt j
        _ ≤ b ^ a * b ^ j := Nat.mul_le_mul_right _ hab
        _ = b ^ (j + a) := by rw [pow_add, mul_comm]
        _ ≤ a ^ m (j + a) := hle (j + a)
    exact (Nat.pow_lt_pow_iff_right (by omega)).mp h1
  have : NeZero a := ⟨by omega⟩
  apply summable_of_residues a
  intro r _
  have hmono : StrictMono (fun i : ℕ ↦ m (a * i + r)) := by
    apply strictMono_nat_of_lt_succ
    intro i
    have := hstep (a * i + r)
    rwa [show a * i + r + a = a * (i + 1) + r by ring] at this
  have hsub := (hF.comp_injective hmono.injective).mul_left (a : ℝ)
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hsub
  · exact div_nonneg (hg0 _) (by positivity)
  · have key := term_le g hg0 hg a (b ^ (a * i + r)) (a ^ m (a * i + r))
      (by have := hbpos (a * i + r); omega) (hle _) (hlt _)
    simp only [Function.comp_apply]
    push_cast at key
    exact key

end OMA.Erdos142_R3_H2_R4_H1_R31_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R31.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R31.H1
  intro g a b hg0 hg ha hb hF
  exact OMA.Erdos142_R3_H2_R4_H1_R31_H1.base_change g a b hg0 hg ha hb hF
