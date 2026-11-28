import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R3 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1
-- Credit: @bigdegenenergy

/-!
# Density doubling with an additive logarithmic loss

The target asks for a stretched-exponential density threshold for k-term progressions in
`[1, M]`, uniformly for `M ≥ 2`. This reduction isolates the density-increment step and proves
the iteration and the inversion here.

Hypotheses (split as k = 4 and k ≥ 5): for some `A ≥ 1`, a nonempty k-AP-free `S ⊆ [1, N]`
with `A (2 + log (N / |S|))^A < log N` has a progression `a + (i - 1) q`, `1 ≤ i ≤ M`, on which
the relative density of `S` at least doubles, while `log M` loses at most `A (2 + log (N / |S|))^A`.

Proved here: at most `log₂ (N / |S|) + 1` doubling steps occur, so
`log N ≤ (n + 1) A (2 + n)^A` whenever `N ≤ 2^n |S|`; inverting with
`ε = 1 / (A + 1)` gives `|S| ≤ 8 M exp (-(log 2) A^{-ε} (log M)^ε)` for k-AP-free `S ⊆ [1, M]`.
The final threshold form is the shape of Theorem 1.1 / (1.2) in OpenAI, Quasipolynomial Bounds
for Arithmetic Progressions (2026), where density increments of this kind are iterated.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3

def H1 : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N → 0 < S.card →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S) →
    A * (2 + Real.log ((N : ℝ) / S.card)) ^ A < Real.log (N : ℝ) →
    ∃ a q M : ℕ, 0 < q ∧
      0 < ((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)).card ∧
      2 * (S.card : ℝ) * M ≤ (((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)).card : ℝ) * N ∧
      Real.log (N : ℝ) - A * (2 + Real.log ((N : ℝ) / S.card)) ^ A ≤ Real.log (M : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A : ℝ, 1 ≤ A ∧ ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N → 0 < S.card →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    A * (2 + Real.log ((N : ℝ) / S.card)) ^ A < Real.log (N : ℝ) →
    ∃ a q M : ℕ, 0 < q ∧
      0 < ((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)).card ∧
      2 * (S.card : ℝ) * M ≤ (((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)).card : ℝ) * N ∧
      Real.log (N : ℝ) - A * (2 + Real.log ((N : ℝ) / S.card)) ^ A ≤ Real.log (M : ℝ)

lemma card_le_of_sub {S : Finset ℕ} {N : ℕ} (hS : S ⊆ Finset.Icc 1 N) :
    (S.card : ℝ) ≤ N := by
  have h := Finset.card_le_card hS
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact_mod_cast h

lemma log_ratio_bounds {S : Finset ℕ} {N n : ℕ} (hS : S ⊆ Finset.Icc 1 N) (hpos : 0 < S.card)
    (hN : (N : ℝ) ≤ 2 ^ n * S.card) :
    0 ≤ Real.log ((N : ℝ) / S.card) ∧ Real.log ((N : ℝ) / S.card) ≤ n := by
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hpos
  have hsN := card_le_of_sub hS
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hs hsN
  constructor
  · apply Real.log_nonneg
    rw [le_div_iff₀ hs]
    linarith
  · have h1 : (N : ℝ) / S.card ≤ 2 ^ n := by
      rw [div_le_iff₀ hs]
      linarith
    have h2 : Real.log ((N : ℝ) / S.card) ≤ Real.log ((2 : ℝ) ^ n) :=
      Real.log_le_log (div_pos hNpos hs) h1
    rw [Real.log_pow] at h2
    have h3 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h5 : (n : ℝ) * Real.log 2 ≤ n * 1 := mul_le_mul_of_nonneg_left h3.le h4
    linarith

lemma ap_lift {S : Finset ℕ} {a q M k : ℕ} (hk : 0 < k) (hq : 0 < q)
    (h : ∃ b d : ℕ, 0 < d ∧ ∀ i < k,
      b + i * d ∈ (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)) :
    ∃ a' d' : ℕ, 0 < d' ∧ ∀ i < k, a' + i * d' ∈ S := by
  obtain ⟨b, d, hd, hb⟩ := h
  have hb1 : 1 ≤ b := by
    have h0 : 1 ≤ b + 0 * d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hb 0 hk)).1).1
    omega
  refine ⟨a + (b - 1) * q, d * q, Nat.mul_pos hd hq, fun i hi => ?_⟩
  have hmem := (Finset.mem_filter.mp (hb i hi)).2
  have heq : b + i * d - 1 = (b - 1) + i * d := by omega
  have e : a + (b - 1) * q + i * (d * q) = a + (b + i * d - 1) * q := by
    rw [heq]
    ring
  rw [e]
  exact hmem

lemma iter (k : ℕ) (hk : 0 < k) (A : ℝ) (hA : 1 ≤ A)
    (h : ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N → 0 < S.card →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      A * (2 + Real.log ((N : ℝ) / S.card)) ^ A < Real.log (N : ℝ) →
      ∃ a q M : ℕ, 0 < q ∧
        0 < ((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)).card ∧
        2 * (S.card : ℝ) * M ≤ (((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)).card : ℝ) * N ∧
        Real.log (N : ℝ) - A * (2 + Real.log ((N : ℝ) / S.card)) ^ A ≤ Real.log (M : ℝ)) :
    ∀ n : ℕ, ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N → 0 < S.card →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) → (N : ℝ) ≤ 2 ^ n * S.card →
      Real.log (N : ℝ) ≤ ((n : ℝ) + 1) * (A * (2 + (n : ℝ)) ^ A) := by
  have hA0 : 0 ≤ A := by linarith
  have mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → A * (2 + x) ^ A ≤ A * (2 + y) ^ A := by
    intro x y hx hxy
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hA0) hA0
  have pos : ∀ y : ℝ, 0 ≤ y → 0 ≤ A * (2 + y) ^ A := by
    intro y hy
    exact mul_nonneg hA0 (Real.rpow_nonneg (by linarith) _)
  intro n
  induction n with
  | zero =>
    intro N S hS hpos hfree hN
    obtain ⟨hL0, hLn⟩ := log_ratio_bounds hS hpos hN
    by_contra hlt
    push_neg at hlt
    have hm := mono _ _ hL0 hLn
    have hthr : A * (2 + Real.log ((N : ℝ) / S.card)) ^ A < Real.log (N : ℝ) :=
      lt_of_le_of_lt hm (by simpa using hlt)
    obtain ⟨a, q, M, hq, hU, hdbl, -⟩ := h N S hS hpos hfree hthr
    have hUM := card_le_of_sub
      (S := (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)) (N := M)
      (Finset.filter_subset _ _)
    have hs : (0 : ℝ) < S.card := by exact_mod_cast hpos
    have hu : (0 : ℝ) < ((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)).card := by
      exact_mod_cast hU
    simp only [pow_zero, one_mul] at hN
    nlinarith [mul_le_mul_of_nonneg_left hN hu.le, mul_le_mul_of_nonneg_right hUM hs.le,
      mul_pos hs hu]
  | succ n ih =>
    intro N S hS hpos hfree hN
    obtain ⟨hL0, hLn⟩ := log_ratio_bounds hS hpos hN
    have hmono := mono _ _ hL0 hLn
    have hposn := pos ((n + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)
    by_cases hcase : Real.log (N : ℝ) ≤ A * (2 + Real.log ((N : ℝ) / S.card)) ^ A
    · have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
        have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hposn
      rw [one_mul] at h2
      linarith
    · push_neg at hcase
      obtain ⟨a, q, M, hq, hU, hdbl, hlog⟩ := h N S hS hpos hfree hcase
      have hUsub : (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S) ⊆ Finset.Icc 1 M :=
        Finset.filter_subset _ _
      have hUfree : ¬ ∃ a' d : ℕ, 0 < d ∧ ∀ i < k,
          a' + i * d ∈ (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S) :=
        fun hap => hfree (ap_lift hk hq hap)
      have hs : (0 : ℝ) < S.card := by exact_mod_cast hpos
      have hu : (0 : ℝ) < ((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)).card := by
        exact_mod_cast hU
      have hM : (M : ℝ) ≤ 2 ^ n * ((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)).card := by
        by_contra hc
        push_neg at hc
        have e1 := mul_lt_mul_of_pos_left hc (by positivity : (0 : ℝ) < 2 * (S.card : ℝ))
        have e2 := mul_le_mul_of_nonneg_left hN hu.le
        rw [pow_succ] at e2
        nlinarith
      have ihM := ih M _ hUsub hU hUfree hM
      have hmono' : A * (2 + (n : ℝ)) ^ A ≤ A * (2 + ((n + 1 : ℕ) : ℝ)) ^ A :=
        mono _ _ (Nat.cast_nonneg _) (by push_cast; linarith)
      have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      have e3 := mul_le_mul_of_nonneg_left hmono' hn0
      have e4 : (((n + 1 : ℕ) : ℝ) + 1) * (A * (2 + ((n + 1 : ℕ) : ℝ)) ^ A)
          = ((n : ℝ) + 1) * (A * (2 + ((n + 1 : ℕ) : ℝ)) ^ A)
            + A * (2 + ((n + 1 : ℕ) : ℝ)) ^ A := by
        push_cast
        ring
      rw [e4]
      linarith

lemma final (k : ℕ) (A : ℝ) (hA : 1 ≤ A)
    (hP : ∀ n : ℕ, ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N → 0 < S.card →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) → (N : ℝ) ≤ 2 ^ n * S.card →
      Real.log (N : ℝ) ≤ ((n : ℝ) + 1) * (A * (2 + (n : ℝ)) ^ A)) :
    ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
      ∀ (M : ℕ) (S : Finset ℕ), 2 ≤ M → S ⊆ Finset.Icc 1 M →
        C * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε) < (S.card : ℝ) →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  have hA0 : 0 < A := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ε : ℝ := 1 / (A + 1) with hε
  have hεpos : 0 < ε := by
    rw [hε]
    exact one_div_pos.mpr (by linarith)
  have hiA : 0 < 1 / A := one_div_pos.mpr hA0
  refine ⟨8, Real.log 2 * (1 / A) ^ ε, ε, by norm_num,
    mul_pos hl2 (Real.rpow_pos_of_pos hiA _), hεpos, ?_⟩
  intro M S hM hS hbig
  by_contra hfree
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hpos : 0 < S.card := by
    rcases Nat.eq_zero_or_pos S.card with h0 | h0
    · exfalso
      rw [h0] at hbig
      have : (0 : ℝ) ≤ 8 * (M : ℝ) *
          Real.exp (-(Real.log 2 * (1 / A) ^ ε) * Real.log (M : ℝ) ^ ε) := by positivity
      push_cast at hbig
      linarith
    · exact h0
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hpos
  have hex : ∃ n : ℕ, (M : ℝ) ≤ 2 ^ n * S.card := by
    refine ⟨M, ?_⟩
    have h0 : M < 2 ^ M := by
      first
        | exact Nat.lt_two_pow_self
        | exact Nat.lt_two_pow_self M
        | exact Nat.lt_two_pow M
    have h1 : (M : ℝ) ≤ 2 ^ M := by exact_mod_cast h0.le
    have h2 : (1 : ℝ) ≤ S.card := by exact_mod_cast hpos
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_pos (by norm_num : (0 : ℝ) < 2) M).le
    linarith
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n : ℕ, (M : ℝ) ≤ 2 ^ n * S.card ∧
      ∀ m < n, ¬ (M : ℝ) ≤ 2 ^ m * S.card :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hlogM := hP n M S hS hpos hfree hn
  have hL0 : 0 ≤ Real.log ((M : ℝ) / S.card) := (log_ratio_bounds hS hpos hn).1
  have hny : Real.log 2 * ((n : ℝ) + 2) ≤ Real.log ((M : ℝ) / S.card) + 3 * Real.log 2 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      push_cast
      linarith
    · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hlt := hmin m (by omega)
      push_neg at hlt
      have h1 : (2 : ℝ) ^ m < (M : ℝ) / S.card := by
        rw [lt_div_iff₀ hs]
        exact hlt
      have h2 : Real.log ((2 : ℝ) ^ m) < Real.log ((M : ℝ) / S.card) :=
        Real.log_lt_log (by positivity) h1
      rw [Real.log_pow] at h2
      subst hm
      push_cast
      linarith
  have hy0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlogM' : Real.log (M : ℝ) ≤ A * ((n : ℝ) + 2) ^ (A + 1) := by
    have e0 : (2 + (n : ℝ)) = (n : ℝ) + 2 := by ring
    have e1 : ((n : ℝ) + 1) * (A * (2 + (n : ℝ)) ^ A) ≤ ((n : ℝ) + 2) * (A * ((n : ℝ) + 2) ^ A) := by
      rw [e0]
      apply mul_le_mul_of_nonneg_right (by linarith)
      exact mul_nonneg hA0.le (Real.rpow_nonneg hy0.le _)
    have e2 : ((n : ℝ) + 2) * (A * ((n : ℝ) + 2) ^ A) = A * ((n : ℝ) + 2) ^ (A + 1) := by
      rw [Real.rpow_add_one hy0.ne']
      ring
    linarith
  have hlogM0 : 0 ≤ Real.log (M : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  have key : (Real.log (M : ℝ) / A) ^ ε ≤ (n : ℝ) + 2 := by
    have h1 : Real.log (M : ℝ) / A ≤ ((n : ℝ) + 2) ^ (A + 1) := by
      rw [div_le_iff₀ hA0]
      linarith
    have h2 := Real.rpow_le_rpow (div_nonneg hlogM0 hA0.le) h1 hεpos.le
    have h3 : (((n : ℝ) + 2) ^ (A + 1)) ^ ε = (n : ℝ) + 2 := by
      rw [← Real.rpow_mul hy0.le, hε]
      have hA1 : (0 : ℝ) < A + 1 := by linarith
      rw [mul_one_div_cancel hA1.ne', Real.rpow_one]
    linarith
  have hc_eq : Real.log 2 * (1 / A) ^ ε * Real.log (M : ℝ) ^ ε
      = Real.log 2 * (Real.log (M : ℝ) / A) ^ ε := by
    rw [Real.div_rpow hlogM0 hA0.le, Real.div_rpow zero_le_one hA0.le, Real.one_rpow]
    ring
  have hexp : Real.exp (-(Real.log ((M : ℝ) / S.card) + 3 * Real.log 2))
      ≤ Real.exp (-(Real.log 2 * (1 / A) ^ ε) * Real.log (M : ℝ) ^ ε) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul, hc_eq]
    have := mul_le_mul_of_nonneg_left key hl2.le
    linarith
  have h8 : Real.exp (3 * Real.log 2) = 8 := by
    rw [show (3 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 3) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by norm_num)]
    norm_num
  have hval : 8 * (M : ℝ) * Real.exp (-(Real.log ((M : ℝ) / S.card) + 3 * Real.log 2))
      = S.card := by
    have hMne := hMpos.ne'
    have hsne := hs.ne'
    rw [Real.exp_neg, Real.exp_add, h8, Real.exp_log (div_pos hMpos hs)]
    field_simp <;> ring
  have hm8 := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 8 * (M : ℝ))
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge k 5 with hk5 | hk5
  · obtain rfl : k = 4 := by omega
    obtain ⟨A, hA, h⟩ := h1
    exact final 4 A hA (iter 4 (by norm_num) A hA h)
  · obtain ⟨A, hA, h⟩ := h2 k hk5
    exact final k A hA (iter k (by omega) A hA h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3
