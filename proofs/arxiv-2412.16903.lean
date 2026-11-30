import OMAStatements.S_arxiv_2412_16903
import Mathlib

-- Proposition basevRing of arXiv:2412.16903. The product is a bilinear map B, symmetric on the basis,
-- so associativity reduces to basis triples (x_a x_b) x_c = x_a (x_b x_c). For a ≠ b ≠ c both sides
-- are 2 x_min(a,b) x_c = 2 x_a x_min(b,c); for a = b ≠ c one computes with x_{a-1}, x_{a+1} ∉ S when
-- a ∈ S (no two consecutive elements); a ≠ b = c follows by symmetry, a = b = c by commutativity.

namespace OMA.Proof_arxiv_2412_16903

open OMA.S_arxiv_2412_16903 Classical

abbrev R := ℕ+ →₀ ℤ

lemma toPNat'_coe_pos {n : ℕ} (h : 0 < n) : (n.toPNat' : ℕ) = n := by
  rw [Nat.toPNat'_coe, if_pos h]

lemma x_apply (n : ℕ) (r : ℕ+) : x n r = if n = (r : ℕ) then 1 else 0 := by
  unfold x
  by_cases h1 : 0 < n
  · rw [if_pos h1, Finsupp.single_apply]
    have : (n.toPNat' = r) ↔ n = (r : ℕ) := by rw [← PNat.coe_inj, toPNat'_coe_pos h1]
    simp only [this]
  · rw [if_neg h1, if_neg (by have := r.pos; omega)]; rfl

lemma x_coe (s : ℕ+) : x s = Finsupp.single s 1 := by
  unfold x; rw [if_pos s.pos, PNat.coe_toPNat']

lemma bp_apply (S : Set ℕ) (s t r : ℕ+) : bp S s t r =
    if (s : ℕ) = t then (if (s : ℕ) ∈ S then x (s - 1) r + x (s + 1) r else 2 * x s r)
    else 2 * x (min (s : ℕ) t) r := by
  unfold bp; split_ifs <;> simp

lemma bp_comm (S : Set ℕ) (s t : ℕ+) : bp S s t = bp S t s := by
  unfold bp
  by_cases h : (s : ℕ) = t
  · rw [if_pos h, if_pos h.symm, PNat.coe_inj.1 h]
  · rw [if_neg h, if_neg (Ne.symm h), min_comm]

/-- The multiplication as a bilinear map. -/
noncomputable def H (S : Set ℕ) (s : ℕ+) : R →ₗ[ℤ] R :=
  Finsupp.lsum ℤ fun t => LinearMap.toSpanSingleton ℤ R (bp S s t)

noncomputable def B (S : Set ℕ) : R →ₗ[ℤ] R →ₗ[ℤ] R :=
  Finsupp.lsum ℤ fun s => LinearMap.toSpanSingleton ℤ (R →ₗ[ℤ] R) (H S s)

lemma mul_eq (S : Set ℕ) (u v : R) : mul S u v = B S u v := by
  simp only [mul, B, H, Finsupp.lsum_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.toSpanSingleton_apply, Finset.smul_sum, smul_smul]

lemma B_single (S : Set ℕ) (s t : ℕ+) (a b : ℤ) :
    B S (Finsupp.single s a) (Finsupp.single t b) = (a * b) • bp S s t := by
  simp [B, H, smul_smul, mul_comm]

lemma B_comm (S : Set ℕ) (u v : R) : B S u v = B S v u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp [h₁, h₂]
  | single s a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp [h₁, h₂]
    | single t b => rw [B_single, B_single, bp_comm, mul_comm]

lemma B_x_left (S : Set ℕ) (n : ℕ) (c : ℕ+) :
    B S (x n) (Finsupp.single c 1) = if 0 < n then bp S n.toPNat' c else 0 := by
  unfold x; split_ifs <;> simp [B_single]

lemma B_x_right (S : Set ℕ) (n : ℕ) (c : ℕ+) :
    B S (Finsupp.single c 1) (x n) = if 0 < n then bp S c n.toPNat' else 0 := by
  unfold x; split_ifs <;> simp [B_single]

section core
variable (S : Set ℕ) (hS : ∀ n, n ∈ S → n + 1 ∉ S)
include hS

/-- Case `a = b ≠ c`. -/
lemma core_eq (a c : ℕ+) (hac : (a : ℕ) ≠ c) :
    B S (bp S a a) (Finsupp.single c 1) = B S (Finsupp.single a 1) (bp S a c) := by
  have hA := a.pos
  have hC := c.pos
  have hm : 0 < min (a : ℕ) c := lt_min hA hC
  have hp : 0 < (a : ℕ) + 1 := by omega
  conv_rhs => rw [bp, if_neg hac, map_nsmul, B_x_right, if_pos hm]
  by_cases ha : (a : ℕ) ∈ S
  · have ha1 : (a : ℕ) + 1 ∉ S := hS _ ha
    have ha0 : (a : ℕ) - 1 ∉ S := by
      intro h; have := hS _ h; rw [show (a : ℕ) - 1 + 1 = a by omega] at this; exact this ha
    rw [bp, if_pos rfl, if_pos ha, map_add, LinearMap.add_apply, B_x_left, B_x_left, if_pos hp]
    ext r
    have hr := r.pos
    by_cases h1 : 0 < (a : ℕ) - 1
    · rw [if_pos h1]
      simp only [Finsupp.add_apply, Finsupp.smul_apply, bp_apply, x_apply, toPNat'_coe_pos h1,
        toPNat'_coe_pos hp, toPNat'_coe_pos hm, ha, ha0, ha1, if_true, if_false, smul_eq_mul,
        nsmul_eq_mul]
      split_ifs <;> push_cast <;> omega
    · rw [if_neg h1]
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, bp_apply,
        x_apply, toPNat'_coe_pos hp, toPNat'_coe_pos hm, ha, ha0, ha1, if_true, if_false,
        smul_eq_mul, nsmul_eq_mul]
      split_ifs <;> push_cast <;> omega
  · rw [bp, if_pos rfl, if_neg ha, map_nsmul, LinearMap.smul_apply, B_x_left, if_pos hA]
    ext r
    have hr := r.pos
    simp only [Finsupp.smul_apply, bp_apply, x_apply, toPNat'_coe_pos hA, toPNat'_coe_pos hm, ha,
      if_false, smul_eq_mul, nsmul_eq_mul]
    split_ifs <;> push_cast <;> omega

/-- Case `a ≠ b`, `b ≠ c`. -/
lemma core_ne (a b c : ℕ+) (hab : (a : ℕ) ≠ b) (hbc : (b : ℕ) ≠ c) :
    B S (bp S a b) (Finsupp.single c 1) = B S (Finsupp.single a 1) (bp S b c) := by
  have hA := a.pos
  have hB := b.pos
  have hC := c.pos
  have hm1 : 0 < min (a : ℕ) b := lt_min hA hB
  have hm2 : 0 < min (b : ℕ) c := lt_min hB hC
  conv_rhs => rw [bp, if_neg hbc, map_nsmul, B_x_right, if_pos hm2]
  conv_lhs => rw [bp, if_neg hab, map_nsmul, LinearMap.smul_apply, B_x_left, if_pos hm1]
  by_cases hd : (a : ℕ) = c ∧ (a : ℕ) < b
  · have e1 : (min (a : ℕ) b).toPNat' = a := PNat.eq (by rw [toPNat'_coe_pos hm1]; omega)
    have e2 : (min (b : ℕ) c).toPNat' = c := PNat.eq (by rw [toPNat'_coe_pos hm2]; omega)
    rw [e1, e2, PNat.eq hd.1]
  · ext r
    simp only [Finsupp.smul_apply, bp_apply, x_apply, toPNat'_coe_pos hm1, toPNat'_coe_pos hm2,
      smul_eq_mul, nsmul_eq_mul]
    split_ifs <;> push_cast <;> omega

lemma core (a b c : ℕ+) :
    B S (bp S a b) (Finsupp.single c 1) = B S (Finsupp.single a 1) (bp S b c) := by
  by_cases hab : (a : ℕ) = b
  · have := PNat.eq hab; subst this
    by_cases hac : (a : ℕ) = c
    · have := PNat.eq hac; subst this
      exact B_comm S _ _
    · exact core_eq S hS a c hac
  · by_cases hbc : (b : ℕ) = c
    · have := PNat.eq hbc; subst this
      -- a ≠ b = c: use the case b = b ≠ a and symmetry
      have h := core_eq S hS b a (Ne.symm hab)
      rw [B_comm S (Finsupp.single a 1), h, B_comm S (Finsupp.single b 1), bp_comm]
    · exact core_ne S hS a b c hab hbc

end core

lemma B_assoc (S : Set ℕ) (hS : ∀ n, n ∈ S → n + 1 ∉ S) (u v w : R) :
    B S (B S u v) w = B S u (B S v w) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp [h₁, h₂]
  | single a α =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp [h₁, h₂]
    | single b β =>
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]
      | single c γ =>
        rw [B_single, B_single]
        have hc : Finsupp.single c γ = γ • Finsupp.single c (1 : ℤ) := by simp
        have ha : Finsupp.single a α = α • Finsupp.single a (1 : ℤ) := by simp
        rw [hc, ha]
        simp only [map_smul, LinearMap.smul_apply, core S hS a b c, smul_smul]
        ring_nf

lemma f_add (u v : R) : f (u + v) = f u + f v := by
  unfold f
  exact Finsupp.sum_add_index' (by simp) (fun _ _ _ => by ring)

lemma f_x (n : ℕ) : f (x n) = n := by
  unfold f x
  split_ifs with h
  · rw [Finsupp.sum_single_index (by simp), one_mul, toPNat'_coe_pos h]
  · simp; omega

lemma f_nsmul (u : R) : f (2 • u) = 2 * f u := by
  rw [two_nsmul, f_add]; ring

theorem main_proof : ∀ S : Set ℕ, (∀ n, n ∈ S → n + 1 ∉ S) →
    (∀ u v w, mul S (mul S u v) w = mul S u (mul S v w)) ∧
    (∀ u v, mul S u v = mul S v u) ∧
    (∀ s t r : ℕ+, 0 ≤ mul S (Finsupp.single s 1) (Finsupp.single t 1) r) ∧
    mul S (Finsupp.single 1 1) (Finsupp.single 2 1) = 2 • Finsupp.single 1 1 ∧
    (∀ s t : ℕ+, f (mul S (Finsupp.single s 1) (Finsupp.single t 1)) = 2 * min (s : ℤ) t) := by
  intro S hS
  refine ⟨fun u v w => by simp only [mul_eq]; exact B_assoc S hS u v w,
    fun u v => by simp only [mul_eq]; exact B_comm S u v, ?_, ?_, ?_⟩
  · intro s t r
    rw [mul_eq, B_single, one_mul, one_smul, bp_apply]
    simp only [x_apply]
    split_ifs <;> omega
  · rw [mul_eq, B_single, one_mul, one_smul, bp, if_neg (by decide)]
    rw [show min ((1 : ℕ+) : ℕ) ((2 : ℕ+) : ℕ) = ((1 : ℕ+) : ℕ) by decide, x_coe]
  · intro s t
    rw [mul_eq, B_single, one_mul, one_smul, bp]
    split_ifs with h1 h2
    · rw [f_add, f_x, f_x, PNat.coe_inj.1 h1, min_self]
      have := s.pos
      push_cast [Nat.cast_sub (by omega : 1 ≤ (t : ℕ))]
      ring
    · rw [f_nsmul, f_x, PNat.coe_inj.1 h1, min_self]
    · rw [f_nsmul, f_x]
      push_cast; rfl

end OMA.Proof_arxiv_2412_16903

open OMA.Proof_arxiv_2412_16903 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16903.main := main_proof
