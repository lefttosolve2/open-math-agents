import OMAReductions.R_OeisA262813_conjecture_1_R2
import Mathlib.Tactic
-- Step OeisA262813.conjecture_1.R2.H2: hypothesis H2 of reduction OeisA262813.conjecture_1.R2
-- Credit: @ehsanmok

namespace OMA.Step_OeisA262813_conjecture_1_R2_H2

-- Thue lemma and the representation of p as a^2 + 2 b^2 are adapted from
-- proofs/oeis-a141170.lean (by schulzee).

lemma even_of_sq (a : ℤ) (h : a ^ 2 % 2 = 0) : ∃ c, a = 2 * c := by
  have h2 : a % 2 = 0 := by
    by_contra hc
    have h1 : a % 2 = 1 := by omega
    have : a ^ 2 % 2 = 1 := by simp [pow_two, Int.mul_emod, h1]
    omega
  exact ⟨a / 2, by omega⟩


section
variable {p : ℕ} [hp : Fact p.Prime]

/-- Thue's lemma. -/
lemma thue (t : ℤ) : ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a ^ 2 < p ∧ b ^ 2 < p ∧ (p : ℤ) ∣ a - t * b := by
  have hne : NeZero p := ⟨hp.out.ne_zero⟩
  set s := Nat.sqrt p with hs
  have hs2 : s * s < p := by
    have h1 : s * s ≤ p := Nat.sqrt_le p
    rcases Nat.lt_or_ge (s * s) p with h | h
    · exact h
    · exfalso
      have he : p = s * s := le_antisymm h h1
      have hd : s ∣ p := ⟨s, he⟩
      rcases (Nat.dvd_prime hp.out).mp hd with h1' | h1'
      · rw [h1'] at he
        exact hp.out.one_lt.ne' (by omega)
      · rw [h1'] at he
        have := hp.out.two_le
        nlinarith
  let f : Fin (s + 1) × Fin (s + 1) → ZMod p :=
    fun x => (((x.1 : ℕ) : ℤ) - t * ((x.2 : ℕ) : ℤ) : ℤ)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (s + 1) × Fin (s + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ), ((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ), ?_, ?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    apply hxy
    have h1 : (x.1 : ℕ) = (y.1 : ℕ) := by omega
    have h2 : (x.2 : ℕ) = (y.2 : ℕ) := by omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · have h1 : (x.1 : ℕ) ≤ s := Nat.lt_succ_iff.mp x.1.isLt
    have h2 : (y.1 : ℕ) ≤ s := Nat.lt_succ_iff.mp y.1.isLt
    have h3 : (((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ)) ^ 2 ≤ (s : ℤ) * s := by
      have ha : -(s : ℤ) ≤ ((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ) := by omega
      have hb : ((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ) ≤ (s : ℤ) := by omega
      nlinarith
    have h4 : (s : ℤ) * s < p := by exact_mod_cast hs2
    omega
  · have h1 : (x.2 : ℕ) ≤ s := Nat.lt_succ_iff.mp x.2.isLt
    have h2 : (y.2 : ℕ) ≤ s := Nat.lt_succ_iff.mp y.2.isLt
    have h3 : (((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ)) ^ 2 ≤ (s : ℤ) * s := by
      have ha : -(s : ℤ) ≤ ((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ) := by omega
      have hb : ((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ) ≤ (s : ℤ) := by omega
      nlinarith
    have h4 : (s : ℤ) * s < p := by exact_mod_cast hs2
    omega
  · have h1 : ((((x.1 : ℕ) : ℤ) - t * ((x.2 : ℕ) : ℤ) : ℤ) : ZMod p)
        = ((((y.1 : ℕ) : ℤ) - t * ((y.2 : ℕ) : ℤ) : ℤ) : ZMod p) := hf
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    have h2 : ((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ) - t * (((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ))
        = -(((y.1 : ℕ) : ℤ) - t * ((y.2 : ℕ) : ℤ) - (((x.1 : ℕ) : ℤ) - t * ((x.2 : ℕ) : ℤ))) := by
      ring
    rw [h2]
    exact (dvd_neg).mpr h1

/-- Thue's lemma applied to a square root `t` of `-k` modulo `p`: a small pair `(a, b)` with
`p ∣ a^2 + k b^2`. -/
lemma thue_form (k : ℤ) (h : ∃ t : ZMod p, t ^ 2 = ((-k : ℤ) : ZMod p)) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a ^ 2 < p ∧ b ^ 2 < p ∧ (p : ℤ) ∣ a ^ 2 + k * b ^ 2 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨tz, rfl⟩ := ZMod.intCast_surjective t
  have h1 : (p : ℤ) ∣ tz ^ 2 + k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at ht ⊢
    rw [ht]
    ring
  obtain ⟨a, b, hne, ha, hb, hd⟩ := thue (p := p) tz
  refine ⟨a, b, hne, ha, hb, ?_⟩
  have e : a ^ 2 + k * b ^ 2 = (a - tz * b) * (a + tz * b) + b ^ 2 * (tz ^ 2 + k) := by ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_right hd _) (Dvd.dvd.mul_left h1 _)


lemma rep2 (h : ∃ t : ZMod p, t ^ 2 = ((-2 : ℤ) : ZMod p)) :
    ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  obtain ⟨a, b, hne, ha, hb, k, hk⟩ := thue_form (p := p) 2 (by simpa using h)
  have hppos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hpos : 0 < a ^ 2 + 2 * b ^ 2 := by
    rcases hne with h0 | h0
    · have := sq_nonneg b; have := pow_pos (abs_pos.mpr h0) 2; rw [sq_abs] at this; linarith
    · have := sq_nonneg a; have := pow_pos (abs_pos.mpr h0) 2; rw [sq_abs] at this; linarith
  have hk1 : 0 < k := by nlinarith
  have hk3 : k < 3 := by nlinarith
  have hk12 : k = 1 ∨ k = 2 := by omega
  rcases hk12 with rfl | rfl
  · exact ⟨a, b, by linarith⟩
  · obtain ⟨c, rfl⟩ := even_of_sq a (by omega)
    exact ⟨b, c, by nlinarith⟩

end

end OMA.Step_OeisA262813_conjecture_1_R2_H2

open OMA.Step_OeisA262813_conjecture_1_R2_H2 in
theorem OMA.solution : OMA.R_OeisA262813_conjecture_1_R2.H2 := by
  intro p hp h8
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; omega
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr h8
  exact rep2 (p := p) ⟨r, by push_cast; rw [hr]; ring⟩
