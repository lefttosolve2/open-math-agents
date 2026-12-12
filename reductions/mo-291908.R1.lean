import OMAStatements.S_mo_291908

/-!
# Reduction of `mo-291908` (Erdős 1951, squarefree gaps)

Reduces Erdős's lower bound on maximal gaps between consecutive squarefree numbers to:
1. `H1`: the Euler-product limit `∏_{p ≤ z} (1 - 1/p²) → 6 / π²`.
2. `H2`: the prime-square covering + Chebyshev `θ(y)` bound producing a finite set of primes
   `P`, a block length `k`, and shifts `r : ℕ → ℕ` such that every `j ∈ [1, k]` is divisible by
   `p²` after shifting by `r p` for some `p ∈ P`, with `k + 1` exceeding
   `(1 - ε) * (π² / 6) * log(2 * ∏_{p ∈ P} p²) / log log(2 * ∏_{p ∈ P} p²)`.

The CRT realization of the non-squarefree block `[m₀ + 1, m₀ + k]` above any `N`, extraction
of the bracketing squarefree numbers `a ≤ m₀` and `b ≥ m₀ + k + 1`, and monotonicity of
`x ↦ log x / log log x` for `x ≥ 16` are proved here in Lean.
-/

namespace OMA.R_mo_291908_R1

open Filter Real Finset

/-- `t ↦ t / log t` is monotone on `[exp 1, ∞)`. -/
private lemma id_div_log_mono {u v : ℝ} (hu : Real.exp 1 ≤ u) (huv : u ≤ v) :
    u / Real.log u ≤ v / Real.log v := by
  have hmono : MonotoneOn (fun t : ℝ => t / Real.log t) (Set.Ici (Real.exp 1)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp 1))
    · intro t ht
      have htp : 0 < t := (Real.exp_pos 1).trans_le ht
      have hlt : 1 ≤ Real.log t := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) ht
      exact (ContinuousAt.div continuousAt_id (Real.continuousAt_log htp.ne') (by linarith)).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have htp : 0 < t := (Real.exp_pos 1).trans ht
      have hlt : 1 < Real.log t := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) ht
      exact (DifferentiableAt.div differentiableAt_id (Real.differentiableAt_log htp.ne') (by linarith)).differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have htp : 0 < t := (Real.exp_pos 1).trans ht
      have hlt : 1 < Real.log t := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) ht
      have hderiv : HasDerivAt (fun s : ℝ => s / Real.log s)
          ((1 * Real.log t - t * t⁻¹) / (Real.log t) ^ 2) t :=
        (hasDerivAt_id t).div (Real.hasDerivAt_log htp.ne') (by linarith)
      rw [hderiv.deriv]
      have hmul : t * t⁻¹ = 1 := mul_inv_cancel₀ htp.ne'
      rw [one_mul, hmul]
      exact div_nonneg (by linarith) (sq_nonneg _)
  exact hmono hu (hu.trans huv) huv

/-- `x ↦ log x / log (log x)` is monotone on `[16, ∞)`. -/
private lemma log_div_log_log_mono {x y : ℝ} (hx : 16 ≤ x) (hxy : x ≤ y) :
    Real.log x / Real.log (Real.log x) ≤ Real.log y / Real.log (Real.log y) := by
  have hexp_lt_log16 : Real.exp 1 ≤ Real.log 16 := by
    have h1 : Real.exp 1 < 4 * Real.log 2 := by
      linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]
    push_cast
    linarith
  have hlogx : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlogy : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
  exact id_div_log_mono (hexp_lt_log16.trans hlogx) hlogy

/-- CRT over a finite set of primes `P` for moduli `p ^ 2`. -/
private lemma crt_prime_sq (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (r : ℕ → ℕ) :
    ∃ x : ℕ, ∀ p ∈ P, x ≡ r p [MOD p ^ 2] := by
  classical
  induction P using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert q S hqS ih =>
    have hS : ∀ p ∈ S, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    obtain ⟨x₀, hx₀⟩ := ih hS
    have hq : q.Prime := hP q (mem_insert_self q S)
    have hcop : Nat.Coprime (q ^ 2) (∏ p ∈ S, p ^ 2) := by
      refine Nat.Coprime.pow_left 2 ?_
      refine Nat.Coprime.prod_right fun p hp => ?_
      refine Nat.Coprime.pow_right 2 ?_
      have hne : q ≠ p := fun h => hqS (h ▸ hp)
      exact (Nat.coprime_primes hq (hS p hp)).mpr hne
    obtain ⟨x, hxq, hxS⟩ := Nat.chineseRemainder hcop (r q) x₀
    refine ⟨x, fun p hp => ?_⟩
    rcases mem_insert.mp hp with rfl | hpS
    · exact hxq
    · have hdvd : p ^ 2 ∣ ∏ t ∈ S, t ^ 2 := Finset.dvd_prod_of_mem _ hpS
      exact (hxS.of_dvd hdvd).trans (hx₀ p hpS)

/-- Euler-product limit for `ζ(2)⁻¹ = 6 / π²`. -/
def H1 : Prop :=
  Filter.Tendsto
    (fun z : ℕ => ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ) ^ 2))
    Filter.atTop (nhds (6 / Real.pi ^ 2))

/-- Prime-square covering + Chebyshev `θ(y)` bound (conditional on the Euler-product limit). -/
def H2 : Prop :=
  Filter.Tendsto
    (fun z : ℕ => ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ) ^ 2))
    Filter.atTop (nhds (6 / Real.pi ^ 2)) →
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ,
    ∃ (P : Finset ℕ) (k : ℕ) (r : ℕ → ℕ),
      B ≤ ∏ p ∈ P, p ^ 2 ∧
      (∀ p ∈ P, p.Prime) ∧
      (∀ j ∈ Finset.Icc 1 k, ∃ p ∈ P, p ^ 2 ∣ j + r p) ∧
      (1 - ε) * (Real.pi ^ 2 / 6) *
        (Real.log (2 * (∏ p ∈ P, p ^ 2 : ℕ) : ℝ) /
          Real.log (Real.log (2 * (∏ p ∈ P, p ^ 2 : ℕ) : ℝ))) < (k : ℝ) + 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_291908.main := by
  classical
  intro h1 h2 ε hε N
  obtain ⟨s, hsN, hsp⟩ := Nat.exists_infinite_primes (max N 16)
  have hs16 : 16 ≤ s := le_trans (le_max_right N 16) hsN
  have hsN' : N ≤ s := le_trans (le_max_left N 16) hsN
  have hsq_s : Squarefree s := hsp.squarefree
  obtain ⟨P, k, r, hBM, hP, hcov, hkbound⟩ := h2 h1 ε hε s
  let M : ℕ := ∏ p ∈ P, p ^ 2
  have hMpos : 0 < M := Finset.prod_pos fun p hp => pow_pos (hP p hp).pos 2
  obtain ⟨x, hx⟩ := crt_prime_sq P hP r
  let m₀ : ℕ := if s % M ≤ x % M then (s / M) * M + x % M else (s / M + 1) * M + x % M
  have hdiv : (s / M) * M + s % M = s := by
    rw [mul_comm]
    exact Nat.div_add_mod s M
  have hmul : (s / M + 1) * M = (s / M) * M + M := Nat.add_one_mul (s / M) M
  have hm₀_ge : s ≤ m₀ := by
    dsimp [m₀]
    split_ifs with h
    · omega
    · have := Nat.mod_lt s hMpos
      omega
  have hm₀_lt : m₀ < s + M := by
    dsimp [m₀]
    split_ifs with h
    · have := Nat.mod_lt x hMpos
      omega
    · omega
  have hm₀_lt2M : m₀ < 2 * M := by omega
  have hm₀_mod : m₀ % M = x % M := by
    dsimp [m₀]
    split_ifs <;> rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt x hMpos)]
  have hm₀_not_sq : ∀ j ∈ Finset.Icc 1 k, ¬ Squarefree (m₀ + j) := by
    intro j hj hsq
    obtain ⟨p, hpP, hdvd⟩ := hcov j hj
    have hp : p.Prime := hP p hpP
    have hp2M : p ^ 2 ∣ M := Finset.dvd_prod_of_mem _ hpP
    have hxm₀ : m₀ ≡ x [MOD p ^ 2] := by
      have : m₀ ≡ x [MOD M] := hm₀_mod
      exact this.of_dvd hp2M
    have hmr : m₀ ≡ r p [MOD p ^ 2] := hxm₀.trans (hx p hpP)
    have hsum : p ^ 2 ∣ m₀ + j := by
      have h1' : (m₀ + j) % p ^ 2 = (r p + j) % p ^ 2 := by
        rw [Nat.add_mod, hmr, ← Nat.add_mod]
      rw [Nat.dvd_iff_mod_eq_zero, h1', add_comm, ← Nat.dvd_iff_mod_eq_zero]
      exact hdvd
    exact hp.ne_one (Nat.isUnit_iff.mp (hsq p (pow_two p ▸ hsum)))
  let S_sq := (Finset.Icc s m₀).filter Squarefree
  have hS_ne : S_sq.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hm₀_ge⟩, hsq_s⟩⟩
  let a : ℕ := S_sq.max' hS_ne
  have ha_mem : a ∈ S_sq := Finset.max'_mem S_sq hS_ne
  have ha_ge : s ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha_mem).1).1
  have ha_le : a ≤ m₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha_mem).1).2
  have ha_sq : Squarefree a := (Finset.mem_filter.mp ha_mem).2
  have hb_ex : ∃ b : ℕ, m₀ + k + 1 ≤ b ∧ Squarefree b := by
    obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (m₀ + k + 1)
    exact ⟨q, hq, hqp.squarefree⟩
  let b : ℕ := Nat.find hb_ex
  have hb_spec := Nat.find_spec hb_ex
  have hb_ge : m₀ + k + 1 ≤ b := hb_spec.1
  have hb_sq : Squarefree b := hb_spec.2
  refine ⟨a, b, by omega, by omega, by omega, ha_sq, hb_sq, ?_, ?_⟩
  · intro m ham hmb
    by_cases hmm₀ : m ≤ m₀
    · intro hmsq
      have hm_mem : m ∈ S_sq := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmm₀⟩, hmsq⟩
      have := Finset.le_max' S_sq m hm_mem
      omega
    · by_cases hm_blk : m ≤ m₀ + k
      · intro hmsq
        exact hm₀_not_sq (m - m₀) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by
          rw [Nat.add_sub_cancel' (by omega)]; exact hmsq)
      · have hmlt : m < b := hmb
        intro hmsq
        exact Nat.find_min hb_ex hmlt ⟨by omega, hmsq⟩
  · have ha16 : (16 : ℝ) ≤ (a : ℝ) := by exact_mod_cast le_trans hs16 ha_ge
    have ha_lt_2M : (a : ℝ) ≤ (2 * M : ℕ) := by exact_mod_cast le_trans ha_le hm₀_lt2M.le
    have hmono := log_div_log_log_mono ha16 ha_lt_2M
    have hpos_coeff : 0 ≤ (1 - ε) * (Real.pi ^ 2 / 6) ∨ (1 - ε) * (Real.pi ^ 2 / 6) < 0 := le_or_gt _ _
    have hgap : (k : ℝ) + 1 ≤ (b : ℝ) - (a : ℝ) := by
      have : a + (k + 1) ≤ b := by omega
      have hcast : ((a + (k + 1) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
      push_cast at hcast
      linarith
    rcases hpos_coeff with hnonneg | hneg
    · have hmul : (1 - ε) * (Real.pi ^ 2 / 6) * (Real.log (a : ℝ) / Real.log (Real.log (a : ℝ))) ≤
          (1 - ε) * (Real.pi ^ 2 / 6) * (Real.log (2 * M : ℕ) / Real.log (Real.log (2 * M : ℕ))) :=
        mul_le_mul_of_nonneg_left hmono hnonneg
      have hkbound' : (1 - ε) * (Real.pi ^ 2 / 6) *
          (Real.log (2 * M : ℕ) / Real.log (Real.log (2 * M : ℕ))) < (k : ℝ) + 1 := by
        simpa [M] using hkbound
      linarith
    · have hlog_pos : 0 < Real.log (a : ℝ) / Real.log (Real.log (a : ℝ)) := by
        have ha_gt_exp : Real.exp 1 < (a : ℝ) := by linarith [Real.exp_one_lt_d9]
        have hla : 1 < Real.log (a : ℝ) := by
          rw [← Real.log_exp 1]
          exact Real.log_lt_log (Real.exp_pos 1) ha_gt_exp
        exact div_pos (by linarith) (Real.log_pos hla)
      have hneg_lhs : (1 - ε) * (Real.pi ^ 2 / 6) * (Real.log (a : ℝ) / Real.log (Real.log (a : ℝ))) < 0 :=
        mul_neg_of_neg_of_pos hneg hlog_pos
      have hpos_rhs : (0 : ℝ) < (b : ℝ) - (a : ℝ) := by linarith [show (0 : ℝ) < (k : ℝ) + 1 by positivity]
      linarith

end OMA.R_mo_291908_R1
