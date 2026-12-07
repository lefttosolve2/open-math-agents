import OMAReductions.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1
import Mathlib

/-!
# Prime-coordinate classification for two simultaneous maximizers

Local maximizer and boundary lemmas by Sky (@ChironTheCentaur), ported to the
project by @senamakel. This file extracts the arithmetic part of that port and
applies it to the two-sided definition with the competitor one excluded.
Original work: https://github.com/ChironTheCentaur/rh-lab-ca-maximizers/tree/eabb6173b6271ce4b6ca91c92caab5adb5d44060
-/
-- Credit: @magnusbjorklof
/-
NOTICE of the original package (retained as required by Apache-2.0, section 4(d)):

ColossallyAbundantMaximizers (standalone package)
Copyright 2026 Sky (GitHub: ChironTheCentaur)

The original work in this package (CARatiosFC/, LeanClassics/, ColossallyAbundantMaximizers.lean, check.py,
AxiomAudit.lean, PlantedSorry.lean, controls/) is licensed under the Apache License, Version 2.0 (see LICENSE).

SixExponentials.lean and SixExponentials/Basic/*.lean are copied byte for byte from carlok/six-exponentials-lean,
commit b42d65be65fc4e4a7cea3ba965aabea8f1df8028, Copyright (c) 2026 Carlo Perassi, licensed under the Apache License,
Version 2.0 (see LICENSE.six-exponentials; provenance in vendor/SOURCE.txt, hashes in vendor/SHA256SUMS).

The definitions in CARatiosFC/Defs.lean and the statements of encard_colossallyAbundant_maximizers_le_four
(CARatiosFC/Maximizers.lean) and alaoglu_erdos_prime_or_semiprime_ratio (CARatiosFC/Ratio.lean) are copied verbatim
from google-deepmind/formal-conjectures (FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean, commit ea8e3e19),
Copyright The Formal Conjectures Authors, licensed under the Apache License, Version 2.0.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f6b6d66c11fd7cc6ca3084ed885d0a7c6b89ddd/proofs/ColossallyAbundantNumber.encard_colossallyAbundant_maximizers_le_four.lean#L1522-L1775 (via LTS Wiki)
open scoped ArithmeticFunction.sigma
open Real

namespace CARatiosFC

/-- `g ε n = σ(n) / n^(1+ε)`, the quantity in formal-conjectures' colossally abundant definitions. -/
noncomputable def gEps (ε : ℝ) (n : ℕ) : ℝ := (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε)

lemma gEps_one (ε : ℝ) : gEps ε 1 = 1 := by simp [gEps]

lemma gEps_mul_of_coprime (ε : ℝ) {m n : ℕ} (h : m.Coprime n) :
    gEps ε (m * n) = gEps ε m * gEps ε n := by
  unfold gEps
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]
  push_cast
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_div_mul_comm]

lemma gEps_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ gEps ε n := by
  unfold gEps; positivity

lemma gEps_pos (ε : ℝ) {n : ℕ} (hn : n ≠ 0) : 0 < gEps ε n := by
  unfold gEps
  have h1 : 0 < σ 1 n := ArithmeticFunction.sigma_pos 1 n hn
  have h1' : (0 : ℝ) < σ 1 n := by exact_mod_cast h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have := Real.rpow_pos_of_pos hn' (1 + ε)
  positivity

/-- Euler product of `g ε` over any finite set of primes containing the prime factors. -/
lemma gEps_eq_prod (ε : ℝ) {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ} (hP : n.primeFactors ⊆ P) :
    gEps ε n = ∏ p ∈ P, gEps ε (p ^ n.factorization p) := by
  rw [Nat.multiplicative_factorization (gEps ε) (fun x y h => gEps_mul_of_coprime ε h) (gEps_one ε) hn]
  exact Finsupp.prod_of_support_subset _ (by rwa [Nat.support_factorization]) _
    (fun p _ => by simp [gEps_one])

/- ## One prime -/

/-- `σ(p^a)` as a real number. -/
noncomputable def sig (p a : ℕ) : ℝ := (σ 1 (p ^ a) : ℝ)

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    σ 1 (p ^ (a + 1)) = p * σ 1 (p ^ a) + 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, ArithmeticFunction.sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm]

lemma sig_zero (p : ℕ) : sig p 0 = 1 := by simp [sig]

lemma sig_succ {p : ℕ} (hp : p.Prime) (a : ℕ) : sig p (a + 1) = p * sig p a + 1 := by
  unfold sig; rw [sigma_prime_pow_succ hp]; push_cast; ring

lemma sig_nonneg (p a : ℕ) : 0 ≤ sig p a := by unfold sig; positivity

lemma sig_ge {p : ℕ} (hp : p.Prime) : ∀ a : ℕ, (a : ℝ) + 1 ≤ sig p a
  | 0 => by simp [sig_zero]
  | a + 1 => by
    have ih := sig_ge hp a
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    rw [sig_succ hp]; push_cast
    nlinarith [sig_nonneg p a]

lemma sig_pos {p : ℕ} (hp : p.Prime) (a : ℕ) : 0 < sig p a := by
  have := sig_ge hp a; have : (0 : ℝ) ≤ a := Nat.cast_nonneg a; linarith

lemma sig_strictMono {p : ℕ} (hp : p.Prime) : StrictMono (sig p) := by
  refine strictMono_nat_of_lt_succ fun a => ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rw [sig_succ hp]; nlinarith [sig_nonneg p a]

lemma gEps_prime_pow (ε : ℝ) (p a : ℕ) : gEps ε (p ^ a) = sig p a / ((p : ℝ) ^ (1 + ε)) ^ a := by
  unfold gEps sig
  push_cast
  rw [Real.rpow_pow_comm (Nat.cast_nonneg p)]

/-- `c = p^(1+ε)` and `δ = c - p`. -/
noncomputable def delta (ε : ℝ) (p : ℕ) : ℝ := (p : ℝ) ^ (1 + ε) - p

lemma delta_pos {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) : 0 < delta ε p := by
  unfold delta
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have := Real.rpow_lt_rpow_of_exponent_lt hp1 (show (1 : ℝ) < 1 + ε by linarith)
  rw [Real.rpow_one] at this
  linarith

lemma gEps_succ_sub (ε : ℝ) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    gEps ε (p ^ (a + 1)) - gEps ε (p ^ a) =
      (1 - delta ε p * sig p a) / ((p : ℝ) ^ (1 + ε)) ^ (a + 1) := by
  rw [gEps_prime_pow, gEps_prime_pow, sig_succ hp]
  have hc : 0 < (p : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  unfold delta
  field_simp
  ring

/-- The largest exponent at which `a ↦ g ε (p^a)` is still rising: `min {a | 1 ≤ δ σ(p^a)}`. -/
noncomputable def topExp (ε : ℝ) (p : ℕ) : ℕ := sInf {a : ℕ | 1 ≤ delta ε p * sig p a}

/-- `p` ties: two consecutive exponents both maximize `g ε (p^·)`. -/
def Tie (ε : ℝ) (p : ℕ) : Prop := delta ε p * sig p (topExp ε p) = 1

lemma topExp_set_nonempty {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) :
    {a : ℕ | 1 ≤ delta ε p * sig p a}.Nonempty := by
  have hδ := delta_pos hε hp
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / delta ε p)
  refine ⟨n, ?_⟩
  have h1 : 1 < n * delta ε p := (div_lt_iff₀ hδ).mp hn
  have h2 := sig_ge hp n
  show 1 ≤ delta ε p * sig p n
  nlinarith

lemma one_le_topExp {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) :
    1 ≤ delta ε p * sig p (topExp ε p) :=
  Nat.sInf_mem (topExp_set_nonempty hε hp)

lemma lt_one_of_lt_topExp {ε : ℝ} {p a : ℕ} (h : a < topExp ε p) : delta ε p * sig p a < 1 :=
  not_le.mp (Nat.notMem_of_lt_sInf h)

/-- Exponents maximizing `g ε (p^·)`. -/
def IsMaxExp (ε : ℝ) (p a : ℕ) : Prop := ∀ b : ℕ, gEps ε (p ^ b) ≤ gEps ε (p ^ a)

/-- Per-prime argmax: `{A}` or, exactly when `p` ties, `{A, A + 1}`. -/
theorem isMaxExp_iff {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    IsMaxExp ε p a ↔ a = topExp ε p ∨ (Tie ε p ∧ a = topExp ε p + 1) := by
  set A := topExp ε p with hAdef
  set f : ℕ → ℝ := fun b => gEps ε (p ^ b) with hf
  have hδ := delta_pos hε hp
  have hc : 0 < (p : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hden : ∀ k : ℕ, 0 < ((p : ℝ) ^ (1 + ε)) ^ (k + 1) := fun k => pow_pos hc _
  have hdiff : ∀ k, f (k + 1) - f k = (1 - delta ε p * sig p k) / ((p : ℝ) ^ (1 + ε)) ^ (k + 1) :=
    fun k => gEps_succ_sub ε hp k
  have up : ∀ k, k < A → f k < f (k + 1) := by
    intro k hk
    have h1 := lt_one_of_lt_topExp hk
    have : 0 < f (k + 1) - f k := by rw [hdiff]; exact div_pos (by linarith) (hden k)
    linarith
  have down : ∀ k, A + 1 ≤ k → f (k + 1) < f k := by
    intro k hk
    have h1 := one_le_topExp hε hp
    have h2 : sig p A < sig p k := sig_strictMono hp (by omega)
    have h3 : 1 < delta ε p * sig p k := by nlinarith
    have : f (k + 1) - f k < 0 := by rw [hdiff]; exact div_neg_of_neg_of_pos (by linarith) (hden k)
    linarith
  have step_le : f (A + 1) ≤ f A := by
    have h1 := one_le_topExp hε hp
    have : f (A + 1) - f A ≤ 0 := by rw [hdiff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hden A).le
    linarith
  have step_eq : f (A + 1) = f A ↔ Tie ε p := by
    have e := hdiff A
    constructor
    · intro h
      rw [h, sub_self] at e
      have := (div_eq_zero_iff.mp e.symm).resolve_right (hden A).ne'
      show delta ε p * sig p A = 1
      linarith
    · intro h
      have h' : delta ε p * sig p A = 1 := h
      rw [h', sub_self, zero_div, sub_eq_zero] at e
      exact e
  have up_chain : ∀ d b, b + d < A → f b < f (b + d + 1) := by
    intro d
    induction d with
    | zero => intro b hb; simpa using up b (by omega)
    | succ d ih =>
      intro b hb
      have h1 := ih b (by omega)
      have h2 := up (b + d + 1) (by omega)
      have e : b + (d + 1) + 1 = b + d + 1 + 1 := by ring
      rw [e]; linarith
  have below : ∀ b, b < A → f b < f A := by
    intro b hb
    have := up_chain (A - b - 1) b (by omega)
    have e : b + (A - b - 1) + 1 = A := by omega
    rwa [e] at this
  have down_chain : ∀ d, f (A + 1 + d + 1) < f (A + 1) := by
    intro d
    induction d with
    | zero => simpa using down (A + 1) le_rfl
    | succ d ih =>
      have h2 := down (A + 1 + d + 1) (by omega)
      have e : A + 1 + (d + 1) + 1 = A + 1 + d + 1 + 1 := by ring
      rw [e]; linarith
  have above : ∀ b, A + 1 < b → f b < f (A + 1) := by
    intro b hb
    have := down_chain (b - A - 2)
    have e : A + 1 + (b - A - 2) + 1 = b := by omega
    rwa [e] at this
  have hAmax : ∀ b, f b ≤ f A := by
    intro b
    rcases lt_trichotomy b A with h | h | h
    · exact (below b h).le
    · rw [h]
    · rcases Nat.lt_or_ge (A + 1) b with h' | h'
      · linarith [above b h']
      · have : b = A + 1 := by omega
        rw [this]; exact step_le
  constructor
  · intro hmax
    have hmax' : ∀ b, f b ≤ f a := hmax
    rcases lt_trichotomy a A with h | h | h
    · linarith [below a h, hmax' A]
    · exact Or.inl h
    · rcases Nat.lt_or_ge (A + 1) a with h' | h'
      · linarith [above a h', hmax' A]
      · have ha : a = A + 1 := by omega
        refine Or.inr ⟨step_eq.mp ?_, ha⟩
        rw [ha] at hmax'
        exact le_antisymm step_le (hmax' A)
  · rintro (h | ⟨ht, h⟩)
    · intro b; rw [h]; exact hAmax b
    · intro b
      show f b ≤ f a
      rw [h, step_eq.mpr ht]; exact hAmax b

/-- Large primes (`p^(1+ε) > p + 1`): the only maximizing exponent is `0`. -/
theorem isMaxExp_iff_of_large {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime)
    (hlarge : (p : ℝ) + 1 < (p : ℝ) ^ (1 + ε)) (a : ℕ) : IsMaxExp ε p a ↔ a = 0 := by
  have hδ : 1 < delta ε p := by unfold delta; linarith
  have h0 : topExp ε p = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Nat.sInf_le (show 1 ≤ delta ε p * sig p 0 by rw [sig_zero, mul_one]; exact hδ.le)
  have hnt : ¬ Tie ε p := by
    unfold Tie; rw [h0, sig_zero, mul_one]; exact hδ.ne'
  rw [isMaxExp_iff hε hp, h0]
  simp [hnt]

lemma tie_delta {ε : ℝ} {p : ℕ} (ht : Tie ε p) : (p : ℝ) ^ (1 + ε) = p + 1 / sig p (topExp ε p) := by
  have h : delta ε p * sig p (topExp ε p) = 1 := ht
  unfold delta at h
  have hs : sig p (topExp ε p) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h; exact zero_ne_one h
  field_simp
  linarith

/-- A tie makes `p^ε` rational. -/
theorem tie_rpow_rat {ε : ℝ} {p : ℕ} (hp : p.Prime) (ht : Tie ε p) : ∃ x : ℚ, (p : ℝ) ^ ε = x := by
  have h := tie_delta ht
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [Real.rpow_add hp0, Real.rpow_one] at h
  refine ⟨((p : ℚ) + 1 / (σ 1 (p ^ topExp ε p) : ℚ)) / p, ?_⟩
  push_cast
  unfold sig at h
  field_simp
  linarith

/-- A tie forces `ε < 1`. -/
theorem tie_lt_one {ε : ℝ} {p : ℕ} (hp : p.Prime) (ht : Tie ε p) : ε < 1 := by
  have h := tie_delta ht
  have hs1 : 1 ≤ sig p (topExp ε p) := by have := sig_ge hp (topExp ε p); have := Nat.cast_nonneg (α := ℝ) (topExp ε p); linarith
  have hinv : 1 / sig p (topExp ε p) ≤ 1 := by rw [div_le_one (by linarith)]; exact hs1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) < p := by linarith
  have hlt : (p : ℝ) ^ (1 + ε) < (p : ℝ) ^ (2 : ℝ) := by
    rw [h, Real.rpow_two]; nlinarith
  have := (Real.rpow_lt_rpow_left_iff hp1).mp hlt
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f6b6d66c11fd7cc6ca3084ed885d0a7c6b89ddd/proofs/ColossallyAbundantNumber.encard_colossallyAbundant_maximizers_le_four.lean#L1804-L1836 (via LTS Wiki)
/- ## Global maximizers -/

/-- `n ≥ 1` maximizes `g ε` over all `m ≥ 1`. -/
def IsMaxG (ε : ℝ) (n : ℕ) : Prop := 1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → gEps ε m ≤ gEps ε n

/-- Global argmax = product of the per-prime argmaxes. -/
theorem isMaxG_iff (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    IsMaxG ε n ↔ ∀ p, p.Prime → IsMaxExp ε p (n.factorization p) := by
  have hn0 : n ≠ 0 := by omega
  constructor
  · rintro ⟨-, hmax⟩ p hp b
    by_contra hlt
    push Not at hlt
    set a := n.factorization p
    set k := n / p ^ a with hk
    have hnk : p ^ a * k = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hk0 : k ≠ 0 := (Nat.ordCompl_pos p hn0).ne'
    have hcop : (p ^ b).Coprime k := (Nat.coprime_ordCompl hp hn0).pow_left b
    have hcop' : (p ^ a).Coprime k := (Nat.coprime_ordCompl hp hn0).pow_left a
    have hm : 1 ≤ p ^ b * k := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hk0)
    have h1 := hmax _ hm
    rw [gEps_mul_of_coprime ε hcop, ← hnk, gEps_mul_of_coprime ε hcop'] at h1
    have := gEps_pos ε hk0
    nlinarith
  · intro h
    refine ⟨hn, fun m hm => ?_⟩
    have hm0 : m ≠ 0 := by omega
    rw [gEps_eq_prod ε hm0 (Finset.subset_union_left (s₂ := n.primeFactors)),
      gEps_eq_prod ε hn0 (Finset.subset_union_right (s₁ := m.primeFactors))]
    refine Finset.prod_le_prod (fun _ _ => gEps_nonneg _ _) fun p hp => ?_
    have hpp : p.Prime := by
      rcases Finset.mem_union.mp hp with h' | h' <;> exact Nat.prime_of_mem_primeFactors h'
    exact h p hpp _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f6b6d66c11fd7cc6ca3084ed885d0a7c6b89ddd/proofs/ColossallyAbundantNumber.encard_colossallyAbundant_maximizers_le_four.lean#L1896-L2023 (via LTS Wiki)
/-- `g ε (p^1) = (p + 1) / p^(1+ε)`, and for primes `p ≥ 3` this is `< g ε 2` (for any `ε ≥ 0`). -/
lemma gEps_prime_lt_two {ε : ℝ} (hε : 0 ≤ ε) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    gEps ε p < gEps ε 2 := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (Nat.succ_le_of_lt (lt_of_le_of_ne hp.two_le (Ne.symm hp2)))
  have hs' : σ 1 p = p + 1 := by
    have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
    simpa [Finset.sum_range_succ, add_comm] using this
  have hs2 : σ 1 2 = 3 := by
    have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) Nat.prime_two
    simpa [Finset.sum_range_succ] using this
  unfold gEps
  rw [hs', hs2]
  push_cast
  have hp0 : (0 : ℝ) < p := by linarith
  rw [Real.rpow_add hp0, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_one]
  have hpe : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) (by linarith) hε
  have h2e : (0 : ℝ) < 2 ^ ε := Real.rpow_pos_of_pos (by norm_num) _
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- A large prime (`p + 1 < p^(1+ε)`) has `a ↦ g ε (p^a)` strictly decreasing. -/
lemma gEps_pow_strictAnti {ε : ℝ} {p : ℕ} (hp : p.Prime)
    (hlarge : (p : ℝ) + 1 < (p : ℝ) ^ (1 + ε)) : StrictAnti fun a : ℕ => gEps ε (p ^ a) := by
  apply strictAnti_nat_of_succ_lt
  intro a
  have hδ : 1 < delta ε p := by unfold delta; linarith
  have hsig : 1 ≤ sig p a := by have := sig_ge hp a; have : (0 : ℝ) ≤ a := a.cast_nonneg; linarith
  have hc : 0 < ((p : ℝ) ^ (1 + ε)) ^ (a + 1) :=
    pow_pos (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _) _
  have hsub := gEps_succ_sub ε hp a
  have hneg : (1 - delta ε p * sig p a) / ((p : ℝ) ^ (1 + ε)) ^ (a + 1) < 0 :=
    div_neg_of_neg_of_pos (by nlinarith) hc
  linarith

/-- If `g ε 2 < 1` then every prime is large: `p + 1 < p^(1+ε)`. -/
lemma large_of_gEps_two_lt_one {ε : ℝ} (hε : 0 < ε) (h2 : gEps ε 2 < 1) {p : ℕ} (hp : p.Prime) :
    (p : ℝ) + 1 < (p : ℝ) ^ (1 + ε) := by
  have hle : gEps ε p ≤ gEps ε 2 := by
    rcases eq_or_ne p 2 with rfl | hp2
    · exact le_rfl
    · exact (gEps_prime_lt_two hε.le hp hp2).le
  have hs' : σ 1 p = p + 1 := by
    have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
    simpa [Finset.sum_range_succ, add_comm] using this
  have hlt : gEps ε p < 1 := lt_of_le_of_lt hle h2
  unfold gEps at hlt
  rw [hs'] at hlt
  push_cast at hlt
  have hc : 0 < (p : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  rwa [div_lt_one hc] at hlt

/-- If `g ε 2 < 1`, then `g ε k ≤ 1` for every `k ≥ 1` (so `1` is the global maximizer). -/
lemma gEps_le_one_of_two {ε : ℝ} (hε : 0 < ε) (h2 : gEps ε 2 < 1) {k : ℕ} (hk : 1 ≤ k) : gEps ε k ≤ 1 := by
  have h1 : IsMaxG ε 1 := (isMaxG_iff ε le_rfl).mpr fun p hp =>
    (isMaxExp_iff_of_large hε hp (large_of_gEps_two_lt_one hε h2 hp) _).mpr (by simp)
  have := h1.2 k hk
  rwa [gEps_one] at this

/-- Split `n` at a prime `p`: `g ε n = g ε (p^v_p(n)) * g ε (n / p^v_p(n))`. -/
lemma gEps_split (ε : ℝ) {n p : ℕ} (hp : p.Prime) (hn0 : n ≠ 0) :
    gEps ε n = gEps ε (p ^ n.factorization p) * gEps ε (n / p ^ n.factorization p) := by
  have hcop : (p ^ n.factorization p).Coprime (n / p ^ n.factorization p) :=
    (Nat.coprime_ordCompl hp hn0).pow_left _
  rw [← gEps_mul_of_coprime ε hcop, Nat.ordProj_mul_ordCompl_eq_self n p]

/-- If `g ε 2 < 1`, every `n > 1` has `g ε n < 1`. -/
lemma gEps_lt_one_of_two {ε : ℝ} (hε : 0 < ε) (h2 : gEps ε 2 < 1) {n : ℕ} (hn : 1 < n) : gEps ε n < 1 := by
  have hn0 : n ≠ 0 := by omega
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have ha : 1 ≤ n.factorization p :=
    (hp.dvd_iff_one_le_factorization hn0).mp (Nat.minFac_dvd n)
  have hanti := gEps_pow_strictAnti hp (large_of_gEps_two_lt_one hε h2 hp)
  have hpa : gEps ε (p ^ n.factorization p) < 1 := by
    have := hanti (show 0 < n.factorization p by omega)
    simpa [gEps_one] using this
  have hk : 1 ≤ n / p ^ n.factorization p := Nat.ordCompl_pos p hn0
  have hk1 := gEps_le_one_of_two hε h2 hk
  rw [gEps_split ε hp hn0]
  have := gEps_nonneg ε (p ^ n.factorization p)
  have := gEps_nonneg ε (n / p ^ n.factorization p)
  nlinarith

/-- If `g ε 2 < 1`, every `n > 1` other than `2` has `g ε n < g ε 2`. -/
theorem gEps_lt_gEps_two {ε : ℝ} (hε : 0 < ε) (h2 : gEps ε 2 < 1) {n : ℕ} (hn : 1 < n) (hn2 : n ≠ 2) :
    gEps ε n < gEps ε 2 := by
  have hn0 : n ≠ 0 := by omega
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  set a := n.factorization p
  have ha : 1 ≤ a := (hp.dvd_iff_one_le_factorization hn0).mp (Nat.minFac_dvd n)
  set k := n / p ^ a
  have hk : 1 ≤ k := Nat.ordCompl_pos p hn0
  have hanti := gEps_pow_strictAnti hp (large_of_gEps_two_lt_one hε h2 hp)
  have hsplit : gEps ε n = gEps ε (p ^ a) * gEps ε k := gEps_split ε hp hn0
  have hpa0 := gEps_nonneg ε (p ^ a)
  have hk0 := gEps_nonneg ε k
  have hk1 := gEps_le_one_of_two hε h2 hk
  -- `g ε (p^a) ≤ g ε p ≤ g ε 2`
  have hpa_le : gEps ε (p ^ a) ≤ gEps ε p := by
    have := hanti.antitone ha; simpa using this
  have hp_le : gEps ε p ≤ gEps ε 2 := by
    rcases eq_or_ne p 2 with h | h
    · rw [h]
    · exact (gEps_prime_lt_two hε.le hp h).le
  by_cases hstrict : gEps ε (p ^ a) < gEps ε 2
  · rw [hsplit]; nlinarith
  · -- equality forces `p = 2` and `a = 1`, so `k > 1` and `g ε k < 1`
    have hp2 : p = 2 := by
      by_contra h
      have := gEps_prime_lt_two hε.le hp h
      exact hstrict (lt_of_le_of_lt hpa_le this)
    have ha1 : a = 1 := by
      by_contra h
      have := hanti (show 1 < a by omega)
      simp only [pow_one] at this
      exact hstrict (lt_of_lt_of_le this hp_le)
    have hk2 : 1 < k := by
      by_contra h
      have hk1' : k = 1 := by omega
      apply hn2
      have := Nat.ordProj_mul_ordCompl_eq_self n p
      rw [show n / p ^ n.factorization p = k from rfl, hk1', show n.factorization p = a from rfl, ha1, hp2] at this
      omega
    have hklt := gEps_lt_one_of_two hε h2 hk2
    have hpa_pos : 0 < gEps ε (p ^ a) := gEps_pos ε (pow_ne_zero _ hp.ne_zero)
    rw [hsplit]
    nlinarith

end CARatiosFC

open CARatiosFC

theorem OMA.solution : OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1.H1 := by
  intro m n e hm hmn he both p hp ne
  have hn : 1 < n := by omega
  have maxm (k : ℕ) (hk : 1 < k) : gEps e k ≤ gEps e m := (both k hk).1
  have maxn (k : ℕ) (hk : 1 < k) : gEps e k ≤ gEps e n := (both k hk).2
  have two : 1 ≤ gEps e 2 := by
    by_contra! h2
    exact (gEps_lt_gEps_two he h2 hn (by omega)).not_ge (maxn 2 (by decide))
  have liftMax {v : ℕ} (hv : 1 < v) (best : ∀ k : ℕ, 1 < k → gEps e k ≤ gEps e v) :
      IsMaxG e v := by
    refine ⟨hv.le, fun k hk => ?_⟩
    rcases eq_or_lt_of_le hk with rfl | hk'
    · simpa only [gEps_one] using two.trans (best 2 (by decide))
    · exact best k hk'
  have localm := (isMaxExp_iff he hp _).mp ((isMaxG_iff e hm.le).mp (liftMax hm maxm) p hp)
  have localn := (isMaxExp_iff he hp _).mp ((isMaxG_iff e hn.le).mp (liftMax hn maxn) p hp)
  have tie : Tie e p := by
    rcases localm with eq | ⟨tie,_⟩ <;> rcases localn with eq' | ⟨tie',_⟩
    · exact (ne (eq.trans eq'.symm)).elim
    all_goals assumption
  refine ⟨?_,tie_lt_one hp tie,tie_rpow_rat hp tie⟩
  rcases localm with eq | ⟨_,eq⟩ <;> rcases localn with eq' | ⟨_,eq'⟩ <;> omega
