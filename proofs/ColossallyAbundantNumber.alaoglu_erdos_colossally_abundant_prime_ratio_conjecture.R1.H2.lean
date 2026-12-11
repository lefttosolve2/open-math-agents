import OMAReductions.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1
import Mathlib

/-!
# Proof of `ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture.R1.H2`

We prove unconditionally that if `m < n` are consecutive Alaoglu–Erdős colossally abundant
integers (`AreConsecutiveAlaogluErdosColossallyAbundant m n`), then `n = p * m` for a prime `p`
or `n = p * q * m` for two distinct primes `p ≠ q` (Alaoglu–Erdős 1944, Theorem 10, combined with
the Six-Exponentials Theorem of Lang 1966 / Ramachandra 1968 / Siegel).

Structure of the proof:
1. Self-contained proof of the Six-Exponentials Theorem for three distinct primes `p, q, r` and
   irrational `ε > 0` with `p ^ ε, q ^ ε, r ^ ε ∈ ℚ`, using Siegel's lemma (finite pigeonhole),
   exponential dominance, Liouville integrality lower bound, iterated `dslope` zero removal, and
   the Maximum Modulus Principle (`Complex.norm_le_of_forall_mem_frontier_norm_le`).
2. Prime-exponent threshold `crit p a = log(σ(p^a) / (p * σ(p^(a-1)))) / log p` and exact
   least-maximizer characterization `n = Nmin ε`.
3. Consecutive jump analysis at `ε* = max { crit p a | ε₂ < crit p a ≤ ε₁ }`: stepping just below
   `ε*` forces `n = m * ∏_{p ∈ T} p`, where every `p ∈ T` satisfies `p ^ ε* ∈ ℚ` and `ε* ∉ ℚ`.
   By the Six-Exponentials Theorem, `T.card ≤ 2`, giving `n = p * m` or `n = p * q * m`.
-/

-- Step ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture.R1.H2
-- Credit: @josephabickel

namespace ColossallyAbundantH2Proof

open ColossallyAbundantNumber Finset Filter
open scoped ArithmeticFunction.sigma Topology

noncomputable section

/- ### Section 1: Self-contained Six-Exponentials Theorem for three distinct primes -/

/-- Repeatedly divide an entire function `F : ℂ → ℂ` by `(z - w)` over a finite set `W` of zeros. -/
private lemma exists_entire_div_prod (F : ℂ → ℂ) (hF : Differentiable ℂ F) (W : Finset ℂ)
    (hW : ∀ w ∈ W, F w = 0) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z : ℂ, F z = G z * ∏ w ∈ W, (z - w) := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    exact ⟨F, hF, fun z => by simp⟩
  | @insert w₀ W' hw₀ ih =>
    obtain ⟨G', hG'_diff, hG'_eq⟩ := ih (fun w hw => hW w (mem_insert_of_mem hw))
    have hG'w₀ : G' w₀ = 0 := by
      have h0 : F w₀ = 0 := hW w₀ (mem_insert_self w₀ W')
      rw [hG'_eq w₀] at h0
      have hprod_ne : (∏ w ∈ W', (w₀ - w)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro w hw hsub
        exact hw₀ (sub_eq_zero.mp hsub ▸ hw)
      exact (mul_eq_zero.mp h0).resolve_right hprod_ne
    refine ⟨dslope G' w₀, ?_, ?_⟩
    · rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hG'_diff.differentiableOn
    · intro z
      have hd : (z - w₀) * dslope G' w₀ z = G' z := by
        have h := sub_smul_dslope G' w₀ z
        rw [smul_eq_mul, hG'w₀, sub_zero] at h
        exact h
      rw [Finset.prod_insert hw₀, hG'_eq z, ← hd]
      ring

set_option maxHeartbeats 800000 in
/-- Six-Exponentials Theorem specialized to three distinct primes `p, q, r` and irrational `ε > 0`
with `p ^ ε, q ^ ε, r ^ ε ∈ ℚ`. -/
private theorem six_exponentials_primes
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {ε : ℝ} (hε : 0 < ε) (hirr : ∀ u v : ℕ, 0 < v → ε ≠ (u : ℝ) / v)
    {rp rq rr : ℚ}
    (hpe : (p : ℝ) ^ ε = (rp : ℝ))
    (hqe : (q : ℝ) ^ ε = (rq : ℝ))
    (hre : (r : ℝ) ^ ε = (rr : ℝ)) : False := by
  classical
  -- Step 1: Common positive denominator D and positive integer numerators Ap, Aq, Ar
  have hrp_pos : (0 : ℝ) < (rp : ℝ) := hpe ▸ Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) ε
  have hrq_pos : (0 : ℝ) < (rq : ℝ) := hqe ▸ Real.rpow_pos_of_pos (by exact_mod_cast hq.pos) ε
  have hrr_pos : (0 : ℝ) < (rr : ℝ) := hre ▸ Real.rpow_pos_of_pos (by exact_mod_cast hr.pos) ε
  have hrp_num_pos : 0 < rp.num := Rat.num_pos.mpr (by exact_mod_cast hrp_pos)
  have hrq_num_pos : 0 < rq.num := Rat.num_pos.mpr (by exact_mod_cast hrq_pos)
  have hrr_num_pos : 0 < rr.num := Rat.num_pos.mpr (by exact_mod_cast hrr_pos)
  let D : ℕ := rp.den * rq.den * rr.den
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos rp.den_pos rq.den_pos) rr.den_pos
  let Ap : ℕ := rp.num.natAbs * (rq.den * rr.den)
  let Aq : ℕ := rq.num.natAbs * (rp.den * rr.den)
  let Ar : ℕ := rr.num.natAbs * (rp.den * rq.den)
  have hD_rp : (D : ℝ) * (rp : ℝ) = (Ap : ℝ) := by
    have hnum : (rp.num : ℝ) = (rp.num.natAbs : ℝ) := by
      simpa only [Int.cast_natCast] using
        congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg hrp_num_pos.le).symm
    have hden : (rp.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr rp.den_ne_zero
    rw [Rat.cast_def, hnum]
    dsimp only [D, Ap]
    push_cast
    field_simp
  have hD_rq : (D : ℝ) * (rq : ℝ) = (Aq : ℝ) := by
    have hnum : (rq.num : ℝ) = (rq.num.natAbs : ℝ) := by
      simpa only [Int.cast_natCast] using
        congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg hrq_num_pos.le).symm
    have hden : (rq.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr rq.den_ne_zero
    rw [Rat.cast_def, hnum]
    dsimp only [D, Aq]
    push_cast
    field_simp
  have hD_rr : (D : ℝ) * (rr : ℝ) = (Ar : ℝ) := by
    have hnum : (rr.num : ℝ) = (rr.num.natAbs : ℝ) := by
      simpa only [Int.cast_natCast] using
        congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg hrr_num_pos.le).symm
    have hden : (rr.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr rr.den_ne_zero
    rw [Rat.cast_def, hnum]
    dsimp only [D, Ar]
    push_cast
    field_simp
  let B : ℕ := max (max p (max q r)) (max D (max Ap (max Aq Ar))) + 2
  have hB2 : 2 ≤ B := by omega
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hB_gt1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos hB_gt1
  have hpB : p ≤ B := by omega
  have hqB : q ≤ B := by omega
  have hrB : r ≤ B := by omega
  have hDB : D ≤ B := by omega
  have hApB : Ap ≤ B := by omega
  have hAqB : Aq ≤ B := by omega
  have hArB : Ar ≤ B := by omega
  -- Step 2: Choose large integer parameter K, setting L = 4 K^2, M = 4 K^3
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (((23 + 12 * ε) * Real.log (B : ℝ)) / Real.log (3 / 2 : ℝ) + 1)
  have hK_pos : 1 ≤ K := by
    have h0 : (0 : ℝ) < ((23 + 12 * ε) * Real.log (B : ℝ)) / Real.log (3 / 2 : ℝ) := by
      positivity
    have : (1 : ℝ) < (K : ℝ) := by linarith
    exact_mod_cast this.le
  let L : ℕ := 4 * K ^ 2
  let M : ℕ := 4 * K ^ 3
  have hL_ge4 : 4 ≤ L := by
    have : 1 ≤ K ^ 2 := one_le_pow₀ hK_pos
    dsimp only [L]; omega
  have hM_ge4 : 4 ≤ M := by
    have : 1 ≤ K ^ 3 := one_le_pow₀ hK_pos
    dsimp only [M]; omega
  let U : ℕ := L ^ 3
  let E : ℕ := M ^ 2
  have hUE : U = 4 * E := by dsimp only [U, E, L, M]; ring
  have hE_pos : 0 < E := by dsimp only [E]; positivity
  have hU_ge64 : 64 ≤ U := by
    have : 4 ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hL_ge4 3
    simpa [U] using this
  let H : ℕ := U * B ^ (2 * L * M)
  have hH_pos : 1 ≤ H := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  -- Step 3: Siegel's lemma via finite pigeonhole
  let base (α : Fin L × Fin L × Fin L) : ℕ :=
    p ^ α.1.1 * q ^ α.2.1.1 * r ^ α.2.2.1
  have hbase_pos : ∀ α, 0 < base α := fun α =>
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos)) (Nat.pow_pos hr.pos)
  have hbase_le : ∀ α, base α ≤ B ^ (3 * L) := fun α => by
    have h1 : p ^ α.1.1 ≤ B ^ α.1.1 := Nat.pow_le_pow_left hpB _
    have h2 : q ^ α.2.1.1 ≤ B ^ α.2.1.1 := Nat.pow_le_pow_left hqB _
    have h3 : r ^ α.2.2.1 ≤ B ^ α.2.2.1 := Nat.pow_le_pow_left hrB _
    have hmul : base α ≤ B ^ (α.1.1 + α.2.1.1 + α.2.2.1) := by
      calc base α = p ^ α.1.1 * q ^ α.2.1.1 * r ^ α.2.2.1 := rfl
        _ ≤ B ^ α.1.1 * B ^ α.2.1.1 * B ^ α.2.2.1 :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        _ = B ^ (α.1.1 + α.2.1.1 + α.2.2.1) := by rw [← pow_add, ← pow_add]
    exact hmul.trans (Nat.pow_le_pow_right (by omega) (by omega))
  let mat (β : Fin M × Fin M) (α : Fin L × Fin L × Fin L) : ℕ :=
    (base α) ^ β.1.1 *
    (Ap ^ α.1.1 * Aq ^ α.2.1.1 * Ar ^ α.2.2.1) ^ β.2.1 *
    D ^ (3 * L * M - (α.1.1 + α.2.1.1 + α.2.2.1) * β.2.1)
  have hmat_le : ∀ β α, mat β α ≤ B ^ (6 * L * M) := fun β α => by
    have h1 : (base α) ^ β.1.1 ≤ B ^ (3 * L * M) := by
      calc (base α) ^ β.1.1 ≤ (B ^ (3 * L)) ^ β.1.1 := Nat.pow_le_pow_left (hbase_le α) _
        _ = B ^ (3 * L * β.1.1) := (pow_mul B (3 * L) β.1.1).symm
        _ ≤ B ^ (3 * L * M) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ β.1.2.le)
    have hdeg : (α.1.1 + α.2.1.1 + α.2.2.1) * β.2.1 ≤ 3 * L * M := by
      have hsum : α.1.1 + α.2.1.1 + α.2.2.1 ≤ 3 * L := by omega
      exact Nat.mul_le_mul hsum β.2.2.le
    have h2 : (Ap ^ α.1.1 * Aq ^ α.2.1.1 * Ar ^ α.2.2.1) ^ β.2.1 ≤
        B ^ ((α.1.1 + α.2.1.1 + α.2.2.1) * β.2.1) := by
      have ha : Ap ^ α.1.1 * Aq ^ α.2.1.1 * Ar ^ α.2.2.1 ≤ B ^ (α.1.1 + α.2.1.1 + α.2.2.1) := by
        calc Ap ^ α.1.1 * Aq ^ α.2.1.1 * Ar ^ α.2.2.1
            ≤ B ^ α.1.1 * B ^ α.2.1.1 * B ^ α.2.2.1 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hApB _)
                (Nat.pow_le_pow_left hAqB _)) (Nat.pow_le_pow_left hArB _)
          _ = B ^ (α.1.1 + α.2.1.1 + α.2.2.1) := by rw [← pow_add, ← pow_add]
      calc (Ap ^ α.1.1 * Aq ^ α.2.1.1 * Ar ^ α.2.2.1) ^ β.2.1
          ≤ (B ^ (α.1.1 + α.2.1.1 + α.2.2.1)) ^ β.2.1 := Nat.pow_le_pow_left ha _
        _ = B ^ ((α.1.1 + α.2.1.1 + α.2.2.1) * β.2.1) := (pow_mul _ _ _).symm
    have h3 : D ^ (3 * L * M - (α.1.1 + α.2.1.1 + α.2.2.1) * β.2.1) ≤
        B ^ (3 * L * M - (α.1.1 + α.2.1.1 + α.2.2.1) * β.2.1) :=
      Nat.pow_le_pow_left hDB _
    have h23 : (Ap ^ α.1.1 * Aq ^ α.2.1.1 * Ar ^ α.2.2.1) ^ β.2.1 *
        D ^ (3 * L * M - (α.1.1 + α.2.1.1 + α.2.2.1) * β.2.1) ≤ B ^ (3 * L * M) := by
      calc _ ≤ B ^ ((α.1.1 + α.2.1.1 + α.2.2.1) * β.2.1) *
              B ^ (3 * L * M - (α.1.1 + α.2.1.1 + α.2.2.1) * β.2.1) := Nat.mul_le_mul h2 h3
        _ = B ^ ((α.1.1 + α.2.1.1 + α.2.2.1) * β.2.1 +
              (3 * L * M - (α.1.1 + α.2.1.1 + α.2.2.1) * β.2.1)) := (pow_add _ _ _).symm
        _ = B ^ (3 * L * M) := by rw [Nat.add_sub_of_le hdeg]
    calc mat β α = (base α) ^ β.1.1 *
            ((Ap ^ α.1.1 * Aq ^ α.2.1.1 * Ar ^ α.2.2.1) ^ β.2.1 *
              D ^ (3 * L * M - (α.1.1 + α.2.1.1 + α.2.2.1) * β.2.1)) := by
            dsimp only [mat]; ring
      _ ≤ B ^ (3 * L * M) * B ^ (3 * L * M) := Nat.mul_le_mul h1 h23
      _ = B ^ (6 * L * M) := by rw [← pow_add]; congr 1; ring
  let Φ : (Fin L × Fin L × Fin L → Fin (H + 1)) →
      (Fin M × Fin M → Fin (U * H * B ^ (6 * L * M) + 1)) :=
    fun x β => ⟨∑ α : Fin L × Fin L × Fin L, (x α).1 * mat β α, by
      have hcard : (Finset.univ : Finset (Fin L × Fin L × Fin L)).card = U := by
        simp [U, pow_succ, mul_assoc]
      have hsum : ∑ α : Fin L × Fin L × Fin L, (x α).1 * mat β α ≤
          ∑ _α : Fin L × Fin L × Fin L, H * B ^ (6 * L * M) := by
        apply Finset.sum_le_sum
        intro α _
        exact Nat.mul_le_mul (Nat.lt_succ_iff.mp (x α).2) (hmat_le β α)
      rw [Finset.sum_const, hcard, smul_eq_mul, ← mul_assoc] at hsum
      omega⟩
  have hcard_lt : Fintype.card (Fin M × Fin M → Fin (U * H * B ^ (6 * L * M) + 1)) <
      Fintype.card (Fin L × Fin L × Fin L → Fin (H + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hcard_dom : L * (L * L) = 4 * (M * M) := by
      have : L * (L * L) = U := by dsimp only [U]; ring
      have : M * M = E := by dsimp only [E]; ring
      omega
    rw [hcard_dom, pow_mul (H + 1) 4 (M * M)]
    have hbase_lt : U * H * B ^ (6 * L * M) + 1 < (H + 1) ^ 4 := by
      have hH3 : U * B ^ (6 * L * M) ≤ H ^ 3 := by
        have h1 : H ^ 3 = U ^ 3 * B ^ (6 * L * M) := by
          dsimp only [H]
          rw [mul_pow, ← pow_mul B, show 2 * L * M * 3 = 6 * L * M by ring]
        have hU3 : U ≤ U ^ 3 := by
          calc U = U * 1 := (mul_one U).symm
            _ ≤ U * U ^ 2 := Nat.mul_le_mul_left U (one_le_pow₀ (by omega))
            _ = U ^ 3 := by ring
        rw [h1]; exact Nat.mul_le_mul_right _ hU3
      have hH4 : U * H * B ^ (6 * L * M) ≤ H ^ 4 := by
        calc U * H * B ^ (6 * L * M) = H * (U * B ^ (6 * L * M)) := by ring
          _ ≤ H * H ^ 3 := Nat.mul_le_mul_left H hH3
          _ = H ^ 4 := by ring
      have h4 : H ^ 4 + 1 < (H + 1) ^ 4 := by
        have hbin : (H + 1) ^ 4 = H ^ 4 + 4 * H ^ 3 + 6 * H ^ 2 + 4 * H + 1 := by ring
        omega
      omega
    have hM2_ne : M * M ≠ 0 := (Nat.mul_pos (by omega) (by omega)).ne'
    exact Nat.pow_lt_pow_left hbase_lt hM2_ne
  obtain ⟨x₁, x₂, hxne, hΦeq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard_lt
  let c : Fin L × Fin L × Fin L → ℤ := fun α => (x₁ α : ℤ) - (x₂ α : ℤ)
  have hc_nz : ∃ α, c α ≠ 0 := by
    by_contra! hall
    apply hxne
    ext α
    have := hall α
    dsimp only [c] at this
    omega
  have hc_bd : ∀ α, |c α| ≤ (H : ℤ) := fun α => by
    have h1 : (x₁ α).1 ≤ H := Nat.lt_succ_iff.mp (x₁ α).2
    have h2 : (x₂ α).1 ≤ H := Nat.lt_succ_iff.mp (x₂ α).2
    dsimp only [c]
    rw [abs_le]
    omega
  have hc_zero_mat : ∀ β : Fin M × Fin M, ∑ α, c α * (mat β α : ℤ) = 0 := fun β => by
    have hval := congrArg Fin.val (congrFun hΦeq β)
    dsimp only [Φ] at hval
    have hZ : (∑ α, ((x₁ α).1 : ℤ) * (mat β α : ℤ)) = ∑ α, ((x₂ α).1 : ℤ) * (mat β α : ℤ) := by
      exact_mod_cast hval
    have hsub : (∑ α, c α * (mat β α : ℤ)) =
        (∑ α, ((x₁ α).1 : ℤ) * (mat β α : ℤ)) - ∑ α, ((x₂ α).1 : ℤ) * (mat β α : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro α _
      dsimp only [c]; ring
    rw [hsub, hZ, sub_self]
  -- Step 4: Entire exponential polynomial F and cleared-denominator identity
  let F : ℂ → ℂ := fun z => ∑ α, (c α : ℂ) * Complex.exp (z * (Real.log (base α) : ℂ))
  have hF_diff : Differentiable ℂ F := by
    refine Differentiable.fun_sum fun α _ => ?_
    exact (Complex.differentiable_exp.comp (differentiable_id.mul_const _)).const_mul _
  have hbase_rpow : ∀ α, ((base α : ℝ) ^ ε) =
      (rp : ℝ) ^ α.1.1 * (rq : ℝ) ^ α.2.1.1 * (rr : ℝ) ^ α.2.2.1 := fun α => by
    dsimp only [base]
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by positivity),
      ← Real.rpow_natCast_mul (by positivity),
      ← Real.rpow_natCast_mul (by positivity),
      mul_comm (α.1.1 : ℝ) ε, mul_comm (α.2.1.1 : ℝ) ε, mul_comm (α.2.2.1 : ℝ) ε,
      Real.rpow_mul (by positivity), Real.rpow_mul (by positivity), Real.rpow_mul (by positivity),
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, hpe, hqe, hre]
  have hF_eval_real : ∀ n m : ℕ,
      F ((n : ℂ) + (m : ℂ) * (ε : ℂ)) =
        ((∑ α, (c α : ℝ) * ((base α : ℝ) ^ n) *
          ((rp : ℝ) ^ α.1.1 * (rq : ℝ) ^ α.2.1.1 * (rr : ℝ) ^ α.2.2.1) ^ m : ℝ) : ℂ) := by
    intro n m
    dsimp only [F]
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro α _
    have hre_arg : ((n : ℂ) + (m : ℂ) * (ε : ℂ)) * (Real.log (base α) : ℂ) =
        ((((n : ℝ) + (m : ℝ) * ε) * Real.log (base α) : ℝ) : ℂ) := by push_cast; ring
    rw [hre_arg, ← Complex.ofReal_exp]
    have hexp_real : Real.exp (((n : ℝ) + (m : ℝ) * ε) * Real.log (base α)) =
        (base α : ℝ) ^ n * ((rp : ℝ) ^ α.1.1 * (rq : ℝ) ^ α.2.1.1 * (rr : ℝ) ^ α.2.2.1) ^ m := by
      have hbpos : (0 : ℝ) < (base α : ℝ) := by exact_mod_cast hbase_pos α
      rw [add_mul, Real.exp_add, Real.exp_nat_mul, Real.exp_log hbpos, mul_assoc,
        Real.exp_nat_mul, mul_comm ε (Real.log (base α)), ← Real.rpow_def_of_pos hbpos,
        hbase_rpow α]
    rw [hexp_real]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_intCast,
      Complex.ofReal_natCast, Complex.ofReal_ratCast]
    ring
  have hF_cleared : ∀ (Tcap n m : ℕ), n ≤ Tcap → m ≤ Tcap →
      ((D : ℂ) ^ (3 * L * Tcap)) * F ((n : ℂ) + (m : ℂ) * (ε : ℂ)) =
        ((∑ α, c α * ((base α : ℤ) ^ n *
          ((Ap : ℤ) ^ α.1.1 * (Aq : ℤ) ^ α.2.1.1 * (Ar : ℤ) ^ α.2.2.1) ^ m *
          (D : ℤ) ^ (3 * L * Tcap - (α.1.1 + α.2.1.1 + α.2.2.1) * m)) : ℤ) : ℂ) := by
    intro Tcap n m _ hm
    rw [hF_eval_real n m]
    have hR : (D : ℝ) ^ (3 * L * Tcap) *
        (∑ α, (c α : ℝ) * ((base α : ℝ) ^ n) *
          ((rp : ℝ) ^ α.1.1 * (rq : ℝ) ^ α.2.1.1 * (rr : ℝ) ^ α.2.2.1) ^ m) =
        ((∑ α, c α * ((base α : ℤ) ^ n *
          ((Ap : ℤ) ^ α.1.1 * (Aq : ℤ) ^ α.2.1.1 * (Ar : ℤ) ^ α.2.2.1) ^ m *
          (D : ℤ) ^ (3 * L * Tcap - (α.1.1 + α.2.1.1 + α.2.2.1) * m)) : ℤ) : ℝ) := by
      rw [Finset.mul_sum]
      push_cast
      apply Finset.sum_congr rfl
      intro α _
      have hdeg : (α.1.1 + α.2.1.1 + α.2.2.1) * m ≤ 3 * L * Tcap :=
        Nat.mul_le_mul (by omega) hm
      have hD_split : (D : ℝ) ^ (3 * L * Tcap) =
          (D : ℝ) ^ ((α.1.1 + α.2.1.1 + α.2.2.1) * m) *
          (D : ℝ) ^ (3 * L * Tcap - (α.1.1 + α.2.1.1 + α.2.2.1) * m) := by
        rw [← pow_add, Nat.add_sub_of_le hdeg]
      have hDm : (D : ℝ) ^ ((α.1.1 + α.2.1.1 + α.2.2.1) * m) *
          ((rp : ℝ) ^ α.1.1 * (rq : ℝ) ^ α.2.1.1 * (rr : ℝ) ^ α.2.2.1) ^ m =
          ((Ap : ℝ) ^ α.1.1 * (Aq : ℝ) ^ α.2.1.1 * (Ar : ℝ) ^ α.2.2.1) ^ m := by
        rw [pow_mul, ← mul_pow]
        congr 1
        rw [pow_add, pow_add]
        calc (D : ℝ) ^ α.1.1 * (D : ℝ) ^ α.2.1.1 * (D : ℝ) ^ α.2.2.1 *
              ((rp : ℝ) ^ α.1.1 * (rq : ℝ) ^ α.2.1.1 * (rr : ℝ) ^ α.2.2.1)
            = ((D : ℝ) * (rp : ℝ)) ^ α.1.1 * ((D : ℝ) * (rq : ℝ)) ^ α.2.1.1 *
              ((D : ℝ) * (rr : ℝ)) ^ α.2.2.1 := by rw [mul_pow, mul_pow, mul_pow]; ring
          _ = (Ap : ℝ) ^ α.1.1 * (Aq : ℝ) ^ α.2.1.1 * (Ar : ℝ) ^ α.2.2.1 := by
              rw [hD_rp, hD_rq, hD_rr]
      calc (D : ℝ) ^ (3 * L * Tcap) *
            ((c α : ℝ) * (base α : ℝ) ^ n *
              ((rp : ℝ) ^ α.1.1 * (rq : ℝ) ^ α.2.1.1 * (rr : ℝ) ^ α.2.2.1) ^ m)
          = (c α : ℝ) * (base α : ℝ) ^ n *
              ((D : ℝ) ^ ((α.1.1 + α.2.1.1 + α.2.2.1) * m) *
                ((rp : ℝ) ^ α.1.1 * (rq : ℝ) ^ α.2.1.1 * (rr : ℝ) ^ α.2.2.1) ^ m) *
              (D : ℝ) ^ (3 * L * Tcap - (α.1.1 + α.2.1.1 + α.2.2.1) * m) := by
              rw [hD_split]; ring
        _ = (c α : ℝ) * ((base α : ℝ) ^ n *
              ((Ap : ℝ) ^ α.1.1 * (Aq : ℝ) ^ α.2.1.1 * (Ar : ℝ) ^ α.2.2.1) ^ m *
              (D : ℝ) ^ (3 * L * Tcap - (α.1.1 + α.2.1.1 + α.2.2.1) * m)) := by
              rw [hDm]; ring
    have hC := congrArg (Complex.ofReal) hR
    simpa using hC
  have hF_zero_M : ∀ n < M, ∀ m < M, F ((n : ℂ) + (m : ℂ) * (ε : ℂ)) = 0 := by
    intro n hn m hm
    have hcl := hF_cleared M n m hn.le hm.le
    have hz := hc_zero_mat (⟨n, hn⟩, ⟨m, hm⟩)
    have hsum_eq : (∑ α, c α * ((base α : ℤ) ^ n *
        ((Ap : ℤ) ^ α.1.1 * (Aq : ℤ) ^ α.2.1.1 * (Ar : ℤ) ^ α.2.2.1) ^ m *
        (D : ℤ) ^ (3 * L * M - (α.1.1 + α.2.1.1 + α.2.2.1) * m))) = 0 := by
      convert hz using 1
      apply Finset.sum_congr rfl
      intro α _
      dsimp only [mat]
      push_cast
      ring
    rw [hsum_eq, Int.cast_zero] at hcl
    have hDne : ((D : ℂ) ^ (3 * L * M)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hD_pos.ne')
    exact (mul_eq_zero.mp hcl).resolve_left hDne
  -- Step 5: Nonvanishing of F at some natural number n via dominant base term
  have hbase_inj : Function.Injective base := by
    intro α₁ α₂ heq
    have h1 : (base α₁).factorization p = (base α₂).factorization p := congrArg (fun x => x.factorization p) heq
    have h2 : (base α₁).factorization q = (base α₂).factorization q := congrArg (fun x => x.factorization q) heq
    have h3 : (base α₁).factorization r = (base α₂).factorization r := congrArg (fun x => x.factorization r) heq
    have hfac : ∀ α (s : ℕ), (base α).factorization s =
        (if s = p then α.1.1 else 0) + (if s = q then α.2.1.1 else 0) + (if s = r then α.2.2.1 else 0) := by
      intro α s
      dsimp only [base]
      rw [Nat.factorization_mul (Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos)).ne'
          (Nat.pow_pos hr.pos).ne',
        Nat.factorization_mul (Nat.pow_pos hp.pos).ne' (Nat.pow_pos hq.pos).ne',
        Finsupp.add_apply, Finsupp.add_apply,
        hp.factorization_pow, hq.factorization_pow, hr.factorization_pow,
        Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
      simp [eq_comm]
    rw [hfac, hfac] at h1 h2 h3
    simp only [hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm, ↓reduceIte, add_zero, zero_add] at h1 h2 h3
    exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))
  have hF_not_all_zero : ∃ n : ℕ, F (n : ℂ) ≠ 0 := by
    let Snz := Finset.univ.filter (fun α => c α ≠ 0)
    have hSnz : Snz.Nonempty := by
      obtain ⟨α, hα⟩ := hc_nz
      exact ⟨α, mem_filter.mpr ⟨mem_univ α, hα⟩⟩
    obtain ⟨α₀, hα₀_mem, hα₀_max⟩ := Finset.exists_max_image Snz base hSnz
    have hcα₀ : c α₀ ≠ 0 := (mem_filter.mp hα₀_mem).2
    let g : ℕ → ℝ := fun n => ∑ α ∈ Snz, (c α : ℝ) * ((base α : ℝ) / (base α₀ : ℝ)) ^ n
    have hg_tend : Tendsto g atTop (𝓝 (c α₀ : ℝ)) := by
      have hsplit : ∀ n, g n = (c α₀ : ℝ) +
          ∑ α ∈ Snz.erase α₀, (c α : ℝ) * ((base α : ℝ) / (base α₀ : ℝ)) ^ n := by
        intro n
        dsimp only [g]
        rw [← Finset.add_sum_erase Snz _ hα₀_mem, div_self (Nat.cast_ne_zero.mpr (hbase_pos α₀).ne'),
          one_pow, mul_one]
      change Tendsto (fun n => g n) atTop (𝓝 (c α₀ : ℝ))
      simp_rw [hsplit]
      have hrest : Tendsto (fun n => ∑ α ∈ Snz.erase α₀,
          (c α : ℝ) * ((base α : ℝ) / (base α₀ : ℝ)) ^ n) atTop (𝓝 0) := by
        have h0 : (0 : ℝ) = ∑ _α ∈ Snz.erase α₀, (0 : ℝ) := by simp
        rw [h0]
        refine tendsto_finsetSum _ fun α hα => ?_
        obtain ⟨hne, hmem⟩ := mem_erase.mp hα
        have hlt_nat : base α < base α₀ :=
          lt_of_le_of_ne (hα₀_max α hmem) (fun h => hne (hbase_inj h))
        have hratio_nn : 0 ≤ (base α : ℝ) / (base α₀ : ℝ) := by positivity
        have hratio_lt1 : (base α : ℝ) / (base α₀ : ℝ) < 1 :=
          (div_lt_one (by exact_mod_cast hbase_pos α₀)).mpr (by exact_mod_cast hlt_nat)
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt1).const_mul (c α : ℝ)
      simpa using hrest.const_add (c α₀ : ℝ)
    have hne_ev : ∀ᶠ n in atTop, g n ≠ 0 :=
      hg_tend.eventually_ne (Int.cast_ne_zero.mpr hcα₀)
    obtain ⟨n, hn⟩ := hne_ev.exists
    refine ⟨n, ?_⟩
    have hFn : F (n : ℂ) = (((base α₀ : ℝ) ^ n * g n : ℝ) : ℂ) := by
      have hev := hF_eval_real n 0
      simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one] at hev
      rw [hev]
      congr 1
      dsimp only [g]
      rw [Finset.mul_sum]
      have hsub : ∑ α, (c α : ℝ) * (base α : ℝ) ^ n = ∑ α ∈ Snz, (c α : ℝ) * (base α : ℝ) ^ n := by
        symm
        apply Finset.sum_subset (subset_univ Snz)
        intro α _ hnot
        have hcz : c α = 0 := by
          by_contra h
          exact hnot (mem_filter.mpr ⟨mem_univ α, h⟩)
        simp [hcz]
      rw [hsub]
      apply Finset.sum_congr rfl
      intro α _
      have hb0 : (base α₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hbase_pos α₀).ne'
      rw [div_pow]
      field_simp
    rw [hFn]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hbase_pos α₀).ne')) hn)
  -- Step 6: Minimal shell T >= M with a nonzero value F(z₀)
  have hex : ∃ t : ℕ, ∃ n ≤ t, ∃ m ≤ t, F ((n : ℂ) + (m : ℂ) * (ε : ℂ)) ≠ 0 := by
    obtain ⟨n, hn⟩ := hF_not_all_zero
    exact ⟨n, n, le_rfl, 0, Nat.zero_le _, by simpa using hn⟩
  let T : ℕ := Nat.find hex
  obtain ⟨n₀, hn₀_le, m₀, hm₀_le, hFz₀_ne⟩ := Nat.find_spec hex
  have hT_ge_M : M ≤ T := by
    by_contra! hlt
    exact hFz₀_ne (hF_zero_M n₀ (lt_of_le_of_lt hn₀_le hlt) m₀ (lt_of_le_of_lt hm₀_le hlt))
  have hT_pos : 0 < T := lt_of_lt_of_le (by omega : 0 < M) hT_ge_M
  have hT_zero : ∀ n < T, ∀ m < T, F ((n : ℂ) + (m : ℂ) * (ε : ℂ)) = 0 := by
    intro n hn m hm
    by_contra hne
    exact Nat.find_min hex (max_lt hn hm) ⟨n, le_max_left n m, m, le_max_right n m, hne⟩
  let z₀ : ℂ := (n₀ : ℂ) + (m₀ : ℂ) * (ε : ℂ)
  -- Step 7: Liouville integrality lower bound: 1 <= B^(3*L*T) * ‖F z₀‖
  have hlow : (1 : ℝ) ≤ (B : ℝ) ^ (3 * L * T) * ‖F z₀‖ := by
    have hcl := hF_cleared T n₀ m₀ hn₀_le hm₀_le
    set intSum : ℤ := ∑ α, c α * ((base α : ℤ) ^ n₀ *
      ((Ap : ℤ) ^ α.1.1 * (Aq : ℤ) ^ α.2.1.1 * (Ar : ℤ) ^ α.2.2.1) ^ m₀ *
      (D : ℤ) ^ (3 * L * T - (α.1.1 + α.2.1.1 + α.2.2.1) * m₀))
    have hint_ne : intSum ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero] at hcl
      have hDne : ((D : ℂ) ^ (3 * L * T)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hD_pos.ne')
      exact hFz₀_ne ((mul_eq_zero.mp hcl).resolve_left hDne)
    have h1 : (1 : ℝ) ≤ ‖(intSum : ℂ)‖ := by
      rw [Complex.norm_intCast]
      have : (1 : ℤ) ≤ |intSum| := Int.one_le_abs hint_ne
      exact_mod_cast this
    rw [← hcl, norm_mul, norm_pow, Complex.norm_natCast] at h1
    have hDB_pow : (D : ℝ) ^ (3 * L * T) ≤ (B : ℝ) ^ (3 * L * T) :=
      pow_le_pow_left₀ (Nat.cast_nonneg D) (by exact_mod_cast hDB) _
    exact h1.trans (mul_le_mul_of_nonneg_right hDB_pow (norm_nonneg _))
  -- Step 8: Maximum Modulus Principle upper bound using T^2 distinct zeros
  let pt : ℕ × ℕ → ℂ := fun nm => (nm.1 : ℂ) + (nm.2 : ℂ) * (ε : ℂ)
  have hpt_inj : Function.Injective pt := by
    rintro ⟨n₁, m₁⟩ ⟨n₂, m₂⟩ heq
    have hre_eq : (n₁ : ℝ) + (m₁ : ℝ) * ε = (n₂ : ℝ) + (m₂ : ℝ) * ε := by
      have := congrArg Complex.re heq
      simpa [pt] using this
    by_cases hm : m₁ = m₂
    · subst hm
      have hn : (n₁ : ℝ) = (n₂ : ℝ) := by linarith
      exact Prod.ext (by exact_mod_cast hn) rfl
    · exfalso
      rcases lt_or_gt_of_ne hm with hlt | hlt
      · have hmR : (m₁ : ℝ) < (m₂ : ℝ) := by exact_mod_cast hlt
        have hn_le : n₂ ≤ n₁ := by
          have : (n₂ : ℝ) < (n₁ : ℝ) := by nlinarith only [hre_eq, hmR, hε]
          exact_mod_cast this.le
        have hdiv : ε = ((n₁ - n₂ : ℕ) : ℝ) / ((m₂ - m₁ : ℕ) : ℝ) := by
          rw [Nat.cast_sub hn_le, Nat.cast_sub hlt.le]
          have hpos : (0 : ℝ) < (m₂ : ℝ) - (m₁ : ℝ) := by linarith
          rw [eq_div_iff hpos.ne']
          linarith
        exact hirr (n₁ - n₂) (m₂ - m₁) (by omega) hdiv
      · have hmR : (m₂ : ℝ) < (m₁ : ℝ) := by exact_mod_cast hlt
        have hn_le : n₁ ≤ n₂ := by
          have : (n₁ : ℝ) < (n₂ : ℝ) := by nlinarith only [hre_eq, hmR, hε]
          exact_mod_cast this.le
        have hdiv : ε = ((n₂ - n₁ : ℕ) : ℝ) / ((m₁ - m₂ : ℕ) : ℝ) := by
          rw [Nat.cast_sub hn_le, Nat.cast_sub hlt.le]
          have hpos : (0 : ℝ) < (m₁ : ℝ) - (m₂ : ℝ) := by linarith
          rw [eq_div_iff hpos.ne']
          linarith
        exact hirr (n₂ - n₁) (m₁ - m₂) (by omega) hdiv
  let W : Finset ℂ := (Finset.range T ×ˢ Finset.range T).image pt
  have hW_card : W.card = T ^ 2 := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_product, Finset.card_range, sq]
  have hW_zero : ∀ w ∈ W, F w = 0 := by
    intro w hw
    obtain ⟨⟨n, m⟩, hnm, rfl⟩ := mem_image.mp hw
    obtain ⟨hn, hm⟩ := mem_product.mp hnm
    exact hT_zero n (mem_range.mp hn) m (mem_range.mp hm)
  obtain ⟨G, hG_diff, hFG⟩ := exists_entire_div_prod F hF_diff W hW_zero
  let R : ℝ := 4 * (1 + ε) * (T : ℝ)
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hnorm_pt : ∀ n m : ℕ, n ≤ T → m ≤ T → ‖pt (n, m)‖ ≤ R / 4 := by
    intro n m hn hm
    have hnR : (n : ℝ) ≤ (T : ℝ) := by exact_mod_cast hn
    have hmR : (m : ℝ) ≤ (T : ℝ) := by exact_mod_cast hm
    have htri : ‖pt (n, m)‖ ≤ (n : ℝ) + (m : ℝ) * ε := by
      dsimp only [pt]
      calc ‖(n : ℂ) + (m : ℂ) * (ε : ℂ)‖ ≤ ‖(n : ℂ)‖ + ‖(m : ℂ) * (ε : ℂ)‖ := norm_add_le _ _
        _ = (n : ℝ) + (m : ℝ) * ε := by
          rw [Complex.norm_natCast, norm_mul, Complex.norm_natCast, Complex.norm_real,
            Real.norm_of_nonneg hε.le]
    have : (n : ℝ) + (m : ℝ) * ε ≤ (1 + ε) * (T : ℝ) := by nlinarith
    dsimp only [R]; linarith
  have hW_norm : ∀ w ∈ W, ‖w‖ ≤ R / 4 := by
    intro w hw
    obtain ⟨⟨n, m⟩, hnm, rfl⟩ := mem_image.mp hw
    obtain ⟨hn, hm⟩ := mem_product.mp hnm
    exact hnorm_pt n m (mem_range.mp hn).le (mem_range.mp hm).le
  have hz₀_norm : ‖z₀‖ ≤ R / 4 := hnorm_pt n₀ m₀ hn₀_le hm₀_le
  -- Bound ‖F z‖ on the circle ‖z‖ = R
  have hF_sphere_bd : ∀ z : ℂ, ‖z‖ = R →
      ‖F z‖ ≤ (L : ℝ) ^ 3 * (H : ℝ) * (B : ℝ) ^ (3 * (L : ℝ) * R) := by
    intro z hz
    dsimp only [F]
    calc ‖∑ α, (c α : ℂ) * Complex.exp (z * (Real.log (base α) : ℂ))‖
        ≤ ∑ α, ‖(c α : ℂ) * Complex.exp (z * (Real.log (base α) : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _α : Fin L × Fin L × Fin L, (H : ℝ) * (B : ℝ) ^ (3 * (L : ℝ) * R) := by
          apply Finset.sum_le_sum
          intro α _
          rw [norm_mul, Complex.norm_intCast, Complex.norm_exp]
          have hc_le : |(c α : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hc_bd α
          have hlog_nn : 0 ≤ Real.log (base α : ℝ) :=
            Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (hbase_pos α))
          have hlog_le : Real.log (base α : ℝ) ≤ 3 * (L : ℝ) * Real.log (B : ℝ) := by
            have hb_leR : (base α : ℝ) ≤ (B : ℝ) ^ (3 * L) := by exact_mod_cast hbase_le α
            calc Real.log (base α : ℝ) ≤ Real.log ((B : ℝ) ^ (3 * L)) :=
                  Real.log_le_log (by exact_mod_cast hbase_pos α) hb_leR
              _ = ((3 * L : ℕ) : ℝ) * Real.log (B : ℝ) := Real.log_pow _ _
              _ = 3 * (L : ℝ) * Real.log (B : ℝ) := by push_cast; ring
          have hre_le : (z * (Real.log (base α) : ℂ)).re ≤ 3 * (L : ℝ) * R * Real.log (B : ℝ) := by
            have hre_eq : (z * (Real.log (base α) : ℂ)).re = z.re * Real.log (base α : ℝ) := by
              rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
            rw [hre_eq]
            have hzre : z.re ≤ R := (Complex.re_le_norm z).trans hz.le
            calc z.re * Real.log (base α : ℝ) ≤ R * Real.log (base α : ℝ) :=
                  mul_le_mul_of_nonneg_right hzre hlog_nn
              _ ≤ R * (3 * (L : ℝ) * Real.log (B : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlog_le hR_pos.le
              _ = 3 * (L : ℝ) * R * Real.log (B : ℝ) := by ring
          have hexp_le : Real.exp (z * (Real.log (base α) : ℂ)).re ≤ (B : ℝ) ^ (3 * (L : ℝ) * R) := by
            rw [Real.rpow_def_of_pos hB_pos, mul_comm (Real.log (B : ℝ))]
            exact Real.exp_le_exp.mpr hre_le
          exact mul_le_mul hc_le hexp_le (Real.exp_nonneg _) (Nat.cast_nonneg H)
      _ = (L : ℝ) ^ 3 * (H : ℝ) * (B : ℝ) ^ (3 * (L : ℝ) * R) := by
          have hcard : (Finset.univ : Finset (Fin L × Fin L × Fin L)).card = L ^ 3 := by
            simp [pow_succ, mul_assoc]
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          push_cast; ring
  -- Maximum Modulus Principle on Metric.ball 0 R
  let C_bd : ℝ := ((L : ℝ) ^ 3 * (H : ℝ) * (B : ℝ) ^ (3 * (L : ℝ) * R)) / ((3 / 4 * R) ^ (T ^ 2))
  have hG_z₀_le : ‖G z₀‖ ≤ C_bd := by
    have hz₀_cl : z₀ ∈ closure (Metric.ball (0 : ℂ) R) := by
      rw [closure_ball (0 : ℂ) hR_pos.ne', Metric.mem_closedBall, dist_zero_right]
      linarith
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hG_diff.diffContOnCl (fun z hz => ?_) hz₀_cl
    have hzs : ‖z‖ = R := by
      have hz' : z ∈ Metric.closedBall (0 : ℂ) R \ Metric.ball (0 : ℂ) R := by
        simpa only [frontier, closure_ball (0 : ℂ) hR_pos.ne', Metric.isOpen_ball.interior_eq] using hz
      simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt] at hz'
      linarith
    have hprod_lb : ((3 / 4) * R) ^ (T ^ 2) ≤ ‖∏ w ∈ W, (z - w)‖ := by
      rw [norm_prod, ← hW_card, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => by positivity) (fun w hw => ?_)
      have hwR := hW_norm w hw
      have hsub : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le z w
      linarith
    have hprod_pos : 0 < ‖∏ w ∈ W, (z - w)‖ := lt_of_lt_of_le (by positivity) hprod_lb
    have hGz_eq : ‖G z‖ = ‖F z‖ / ‖∏ w ∈ W, (z - w)‖ := by
      have h := congrArg norm (hFG z)
      rw [norm_mul] at h
      exact eq_div_of_mul_eq hprod_pos.ne' h.symm
    rw [hGz_eq]
    dsimp only [C_bd]
    exact div_le_div₀ (by positivity) (hF_sphere_bd z hzs) (by positivity) hprod_lb
  -- Combine with product at z₀
  have hprod_z₀_ub : ‖∏ w ∈ W, (z₀ - w)‖ ≤ (R / 2) ^ (T ^ 2) := by
    rw [norm_prod, ← hW_card, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun w hw => ?_)
    have hwR := hW_norm w hw
    have hadd := norm_sub_le z₀ w
    linarith
  have hF_z₀_ub : ‖F z₀‖ ≤ (2 / 3 : ℝ) ^ (T ^ 2) *
      ((L : ℝ) ^ 3 * (H : ℝ) * (B : ℝ) ^ (3 * (L : ℝ) * R)) := by
    have h := congrArg norm (hFG z₀)
    rw [norm_mul] at h
    rw [h]
    have h1 := mul_le_mul hG_z₀_le hprod_z₀_ub (norm_nonneg _)
      (by dsimp only [C_bd]; positivity)
    have hsimp : C_bd * (R / 2) ^ (T ^ 2) =
        (2 / 3 : ℝ) ^ (T ^ 2) * ((L : ℝ) ^ 3 * (H : ℝ) * (B : ℝ) ^ (3 * (L : ℝ) * R)) := by
      dsimp only [C_bd]
      have hRne : R ≠ 0 := hR_pos.ne'
      have hfrac : (R / 2) / (3 / 4 * R) = (2 / 3 : ℝ) := by field_simp; ring
      calc ((L : ℝ) ^ 3 * (H : ℝ) * (B : ℝ) ^ (3 * (L : ℝ) * R)) / ((3 / 4 * R) ^ (T ^ 2)) * (R / 2) ^ (T ^ 2)
          = ((R / 2) ^ (T ^ 2) / (3 / 4 * R) ^ (T ^ 2)) *
              ((L : ℝ) ^ 3 * (H : ℝ) * (B : ℝ) ^ (3 * (L : ℝ) * R)) := by ring
        _ = ((R / 2) / (3 / 4 * R)) ^ (T ^ 2) *
              ((L : ℝ) ^ 3 * (H : ℝ) * (B : ℝ) ^ (3 * (L : ℝ) * R)) := by rw [← div_pow]
        _ = (2 / 3 : ℝ) ^ (T ^ 2) *
              ((L : ℝ) ^ 3 * (H : ℝ) * (B : ℝ) ^ (3 * (L : ℝ) * R)) := by rw [hfrac]
    linarith
  -- Step 9: Final contradiction via logarithms
  have hcomb : (3 / 2 : ℝ) ^ (T ^ 2) ≤
      (B : ℝ) ^ (3 * L * T) * ((L : ℝ) ^ 3 * (H : ℝ) * (B : ℝ) ^ (3 * (L : ℝ) * R)) := by
    have hmul := mul_le_mul_of_nonneg_left hF_z₀_ub (show (0 : ℝ) ≤ (B : ℝ) ^ (3 * L * T) by positivity)
    have hle1 := hlow.trans hmul
    have h32_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ (T ^ 2) := by positivity
    have hcancel : (3 / 2 : ℝ) ^ (T ^ 2) * (2 / 3 : ℝ) ^ (T ^ 2) = 1 := by
      rw [← mul_pow]; norm_num
    have h2 := mul_le_mul_of_nonneg_left hle1 h32_pos.le
    calc (3 / 2 : ℝ) ^ (T ^ 2) = (3 / 2 : ℝ) ^ (T ^ 2) * 1 := (mul_one _).symm
      _ ≤ (3 / 2 : ℝ) ^ (T ^ 2) *
          ((B : ℝ) ^ (3 * L * T) *
            ((2 / 3 : ℝ) ^ (T ^ 2) * ((L : ℝ) ^ 3 * (H : ℝ) * (B : ℝ) ^ (3 * (L : ℝ) * R)))) := h2
      _ = ((3 / 2 : ℝ) ^ (T ^ 2) * (2 / 3 : ℝ) ^ (T ^ 2)) *
          ((B : ℝ) ^ (3 * L * T) * ((L : ℝ) ^ 3 * (H : ℝ) * (B : ℝ) ^ (3 * (L : ℝ) * R))) := by ring
      _ = _ := by rw [hcancel, one_mul]
  -- Simplify RHS into a single power of B
  have hL_le_B : (L : ℝ) ≤ (B : ℝ) ^ L := by
    have h1 : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
    have h2 : 2 ^ L ≤ B ^ L := Nat.pow_le_pow_left hB2 L
    exact_mod_cast h1.trans h2
  have hL6_le : (L : ℝ) ^ 6 ≤ (B : ℝ) ^ (6 * (L : ℝ) * (T : ℝ)) := by
    have h1 : (L : ℝ) ^ 6 ≤ ((B : ℝ) ^ L) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le_B 6
    have h2 : ((B : ℝ) ^ L) ^ 6 = (B : ℝ) ^ ((6 * L : ℕ) : ℝ) := by
      rw [← pow_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring
    have h3 : ((6 * L : ℕ) : ℝ) ≤ 6 * (L : ℝ) * (T : ℝ) := by
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos
      push_cast; nlinarith
    exact h1.trans (h2 ▸ Real.rpow_le_rpow_of_exponent_le hB_gt1.le h3)
  have hH_le : (H : ℝ) ≤ (L : ℝ) ^ 3 * (B : ℝ) ^ (2 * (L : ℝ) * (T : ℝ)) := by
    dsimp only [H, U]
    push_cast
    rw [← Real.rpow_natCast (B : ℝ)]
    have hexp : ((2 * L * M : ℕ) : ℝ) ≤ 2 * (L : ℝ) * (T : ℝ) := by
      have hMT : (M : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge_M
      push_cast; nlinarith
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB_gt1.le hexp) (by positivity)
  have hRHS_le : (B : ℝ) ^ (3 * L * T) * ((L : ℝ) ^ 3 * (H : ℝ) * (B : ℝ) ^ (3 * (L : ℝ) * R)) ≤
      (B : ℝ) ^ ((23 + 12 * ε) * (L : ℝ) * (T : ℝ)) := by
    have hB3LT : (B : ℝ) ^ (3 * L * T) = (B : ℝ) ^ (3 * (L : ℝ) * (T : ℝ)) := by
      rw [← Real.rpow_natCast]; congr 1; push_cast; ring
    have hstep1 : (B : ℝ) ^ (3 * L * T) * ((L : ℝ) ^ 3 * (H : ℝ) * (B : ℝ) ^ (3 * (L : ℝ) * R)) ≤
        (B : ℝ) ^ (3 * (L : ℝ) * (T : ℝ)) *
          ((L : ℝ) ^ 6 * (B : ℝ) ^ (2 * (L : ℝ) * (T : ℝ)) * (B : ℝ) ^ (3 * (L : ℝ) * R)) := by
      rw [hB3LT]
      have h1 : (L : ℝ) ^ 3 * (H : ℝ) ≤ (L : ℝ) ^ 6 * (B : ℝ) ^ (2 * (L : ℝ) * (T : ℝ)) := by
        calc (L : ℝ) ^ 3 * (H : ℝ)
            ≤ (L : ℝ) ^ 3 * ((L : ℝ) ^ 3 * (B : ℝ) ^ (2 * (L : ℝ) * (T : ℝ))) :=
              mul_le_mul_of_nonneg_left hH_le (by positivity)
          _ = (L : ℝ) ^ 6 * (B : ℝ) ^ (2 * (L : ℝ) * (T : ℝ)) := by ring
      gcongr
    have hstep2 : (B : ℝ) ^ (3 * (L : ℝ) * (T : ℝ)) *
          ((L : ℝ) ^ 6 * (B : ℝ) ^ (2 * (L : ℝ) * (T : ℝ)) * (B : ℝ) ^ (3 * (L : ℝ) * R)) ≤
        (B : ℝ) ^ (3 * (L : ℝ) * (T : ℝ)) *
          ((B : ℝ) ^ (6 * (L : ℝ) * (T : ℝ)) * (B : ℝ) ^ (2 * (L : ℝ) * (T : ℝ)) *
            (B : ℝ) ^ (3 * (L : ℝ) * R)) := by
      gcongr
    have hstep3 : (B : ℝ) ^ (3 * (L : ℝ) * (T : ℝ)) *
          ((B : ℝ) ^ (6 * (L : ℝ) * (T : ℝ)) * (B : ℝ) ^ (2 * (L : ℝ) * (T : ℝ)) *
            (B : ℝ) ^ (3 * (L : ℝ) * R)) =
        (B : ℝ) ^ ((23 + 12 * ε) * (L : ℝ) * (T : ℝ)) := by
      rw [← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos]
      congr 1
      dsimp only [R]
      ring
    exact (hstep1.trans hstep2).trans hstep3.le
  have hlog_ineq : ((T ^ 2 : ℕ) : ℝ) * Real.log (3 / 2 : ℝ) ≤
      (23 + 12 * ε) * (L : ℝ) * (T : ℝ) * Real.log (B : ℝ) := by
    have h := Real.log_le_log (by positivity) (hcomb.trans hRHS_le)
    rw [Real.log_pow, Real.log_rpow hB_pos] at h
    exact h
  have hTL : (K : ℝ) * (L : ℝ) ≤ (T : ℝ) := by
    have h1 : K * L = M := by dsimp only [L, M]; ring
    exact_mod_cast (h1.symm ▸ hT_ge_M)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have hdiv : (K : ℝ) * Real.log (3 / 2 : ℝ) ≤ (23 + 12 * ε) * Real.log (B : ℝ) := by
    have h1 : (K : ℝ) * (L : ℝ) * (T : ℝ) * Real.log (3 / 2 : ℝ) ≤
        ((T ^ 2 : ℕ) : ℝ) * Real.log (3 / 2 : ℝ) := by
      have hTsq : ((T ^ 2 : ℕ) : ℝ) = (T : ℝ) * (T : ℝ) := by push_cast; ring
      rw [hTsq]
      have hmul1 : (K : ℝ) * (L : ℝ) * (T : ℝ) ≤ (T : ℝ) * (T : ℝ) :=
        mul_le_mul_of_nonneg_right hTL hTpos.le
      exact mul_le_mul_of_nonneg_right hmul1 hlog32_pos.le
    have h2 : (K : ℝ) * (L : ℝ) * (T : ℝ) * Real.log (3 / 2 : ℝ) ≤
        (23 + 12 * ε) * (L : ℝ) * (T : ℝ) * Real.log (B : ℝ) := h1.trans hlog_ineq
    have hLT_pos : (0 : ℝ) < (L : ℝ) * (T : ℝ) := mul_pos hLpos hTpos
    have h2' : ((K : ℝ) * Real.log (3 / 2 : ℝ)) * ((L : ℝ) * (T : ℝ)) ≤
        ((23 + 12 * ε) * Real.log (B : ℝ)) * ((L : ℝ) * (T : ℝ)) := by
      linarith [show ((K : ℝ) * Real.log (3 / 2 : ℝ)) * ((L : ℝ) * (T : ℝ)) =
          (K : ℝ) * (L : ℝ) * (T : ℝ) * Real.log (3 / 2 : ℝ) by ring,
        show ((23 + 12 * ε) * Real.log (B : ℝ)) * ((L : ℝ) * (T : ℝ)) =
          (23 + 12 * ε) * (L : ℝ) * (T : ℝ) * Real.log (B : ℝ) by ring]
    exact le_of_mul_le_mul_right h2' hLT_pos
  have hcontra : (23 + 12 * ε) * Real.log (B : ℝ) < (K : ℝ) * Real.log (3 / 2 : ℝ) := by
    have h1 : ((23 + 12 * ε) * Real.log (B : ℝ)) / Real.log (3 / 2 : ℝ) < (K : ℝ) := by linarith
    exact (div_lt_iff₀ hlog32_pos).mp h1
  linarith

/- ### Section 2: Prime-exponent threshold `crit p a` and least maximizer `Nmin ε` -/

/-- Recurrence `σ(p ^ (a + 1)) = 1 + p * σ(p ^ a)` for prime `p`. -/
private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    σ 1 (p ^ (a + 1)) = 1 + p * σ 1 (p ^ a) := by
  have hsum : ∀ k, σ 1 (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := fun k => by
    rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hp,
      Finset.sum_map]
    simp [pow_one]
  rw [hsum (a + 1), hsum a, Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, pow_succ', add_comm 1]

private lemma sigma_prime_pow_pos {p : ℕ} (hp : p.Prime) (a : ℕ) : 0 < σ 1 (p ^ a) := by
  rw [ArithmeticFunction.sigma_apply]
  exact Finset.sum_pos (fun d hd => by
    have hdvd := Nat.dvd_of_mem_divisors hd
    exact pow_pos (Nat.pos_of_dvd_of_pos hdvd (Nat.pow_pos hp.pos)) 1)
    ⟨1, Nat.one_mem_divisors.mpr (Nat.pow_pos hp.pos).ne'⟩

private lemma sigma_prime_pow_ge_pow {p : ℕ} (hp : p.Prime) (a : ℕ) : p ^ a ≤ σ 1 (p ^ a) := by
  rw [ArithmeticFunction.sigma_apply]
  have hmem : p ^ a ∈ (p ^ a).divisors := Nat.mem_divisors_self _ (Nat.pow_pos hp.pos).ne'
  have h := Finset.single_le_sum (f := fun d => d ^ 1) (fun _ _ => Nat.zero_le _) hmem
  simpa [pow_one] using h

private lemma sigma_prime_pow_strictMono {p : ℕ} (hp : p.Prime) :
    StrictMono (fun a => σ 1 (p ^ a)) := by
  refine strictMono_nat_of_lt_succ fun a => ?_
  rw [sigma_prime_pow_succ hp a]
  have hpos := sigma_prime_pow_pos hp a
  have hp2 := hp.two_le
  nlinarith

/-- Critical exponent `crit p a` where increasing `v_p` from `a - 1` to `a` breaks even. -/
private def crit (p a : ℕ) : ℝ :=
  Real.log ((σ 1 (p ^ a) : ℝ) / ((p : ℝ) * (σ 1 (p ^ (a - 1)) : ℝ))) / Real.log (p : ℝ)

private lemma crit_ratio_eq {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    (σ 1 (p ^ a) : ℝ) / ((p : ℝ) * (σ 1 (p ^ (a - 1)) : ℝ)) =
      1 + 1 / ((p : ℝ) * (σ 1 (p ^ (a - 1)) : ℝ)) := by
  have hrec : σ 1 (p ^ a) = 1 + p * σ 1 (p ^ (a - 1)) := by
    have h := sigma_prime_pow_succ hp (a - 1)
    rwa [Nat.sub_add_cancel ha] at h
  have hden : (p : ℝ) * (σ 1 (p ^ (a - 1)) : ℝ) ≠ 0 := by
    have := hp.pos; have := sigma_prime_pow_pos hp (a - 1); positivity
  rw [hrec]
  push_cast
  rw [add_div, div_self hden, add_comm]

private lemma crit_pos {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) : 0 < crit p a := by
  dsimp only [crit]
  rw [crit_ratio_eq hp ha]
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have h1 : (0 : ℝ) < 1 / ((p : ℝ) * (σ 1 (p ^ (a - 1)) : ℝ)) := by
    have := hp.pos; have := sigma_prime_pow_pos hp (a - 1); positivity
  exact div_pos (Real.log_pos (by linarith)) hlogp

private lemma crit_strictAnti {p a b : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hab : a < b) :
    crit p b < crit p a := by
  dsimp only [crit]
  rw [crit_ratio_eq hp ha, crit_ratio_eq hp (by omega)]
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  refine div_lt_div_of_pos_right (Real.log_lt_log (by positivity) ?_) hlogp
  have hsig : σ 1 (p ^ (a - 1)) < σ 1 (p ^ (b - 1)) :=
    sigma_prime_pow_strictMono hp (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have ha_pos : (0 : ℝ) < (p : ℝ) * (σ 1 (p ^ (a - 1)) : ℝ) := by
    have := sigma_prime_pow_pos hp (a - 1); positivity
  have hden_lt : (p : ℝ) * (σ 1 (p ^ (a - 1)) : ℝ) < (p : ℝ) * (σ 1 (p ^ (b - 1)) : ℝ) :=
    mul_lt_mul_of_pos_left (by exact_mod_cast hsig) hp_pos
  linarith [one_div_lt_one_div_of_lt ha_pos hden_lt]

private lemma crit_le_inv_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    crit p a ≤ 1 / ((p ^ a : ℕ) * Real.log 2) := by
  dsimp only [crit]
  rw [crit_ratio_eq hp ha]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp_ge : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hlogp : 0 < Real.log (p : ℝ) := lt_of_lt_of_le hlog2 hlogp_ge
  have hpa_le : (p ^ a : ℕ) ≤ p * σ 1 (p ^ (a - 1)) := by
    have h1 := sigma_prime_pow_ge_pow hp (a - 1)
    have h2 : p ^ a = p * p ^ (a - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
    rw [h2]
    exact Nat.mul_le_mul_left p h1
  have hpa_pos : (0 : ℝ) < (p ^ a : ℕ) := by exact_mod_cast Nat.pow_pos hp.pos
  have hlog_le : Real.log (1 + 1 / ((p : ℝ) * (σ 1 (p ^ (a - 1)) : ℝ))) ≤
      1 / ((p ^ a : ℕ) : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 1 + 1 / ((p : ℝ) * (σ 1 (p ^ (a - 1)) : ℝ)) by
        have := hp.pos; have := sigma_prime_pow_pos hp (a - 1); positivity)
    have h2 : 1 / ((p : ℝ) * (σ 1 (p ^ (a - 1)) : ℝ)) ≤ 1 / ((p ^ a : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hpa_pos (by exact_mod_cast hpa_le)
    linarith
  calc Real.log (1 + 1 / ((p : ℝ) * (σ 1 (p ^ (a - 1)) : ℝ))) / Real.log (p : ℝ)
      ≤ (1 / ((p ^ a : ℕ) : ℝ)) / Real.log (p : ℝ) :=
        div_le_div_of_nonneg_right hlog_le hlogp.le
    _ ≤ (1 / ((p ^ a : ℕ) : ℝ)) / Real.log 2 :=
        div_le_div_of_nonneg_left (by positivity) hlog2 hlogp_ge
    _ = 1 / ((p ^ a : ℕ) * Real.log 2) := by ring

private lemma rpow_crit_eq {p a : ℕ} (hp : p.Prime) (_ha : 1 ≤ a) :
    (p : ℝ) ^ crit p a = (σ 1 (p ^ a) : ℝ) / ((p : ℝ) * (σ 1 (p ^ (a - 1)) : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hrat_pos : (0 : ℝ) < (σ 1 (p ^ a) : ℝ) / ((p : ℝ) * (σ 1 (p ^ (a - 1)) : ℝ)) := by
    have := sigma_prime_pow_pos hp a; have := sigma_prime_pow_pos hp (a - 1); positivity
  rw [Real.rpow_def_of_pos hp_pos, crit, mul_div_cancel₀ _ hlogp, Real.exp_log hrat_pos]

private lemma crit_irrational {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    ∀ u v : ℕ, 0 < v → crit p a ≠ (u : ℝ) / v := by
  intro u v hv heq
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hu_pos : 0 < u := by
    have hpos := crit_pos hp ha
    rw [heq] at hpos
    have : (0 : ℝ) < (u : ℝ) := (div_pos_iff_of_pos_right (by exact_mod_cast hv)).mp hpos
    exact_mod_cast this
  have hpow : ((p : ℝ) ^ crit p a) ^ v = (p : ℝ) ^ u := by
    rw [heq, ← Real.rpow_natCast ((p : ℝ) ^ ((u : ℝ) / v)) v,
      ← Real.rpow_mul hp_pos.le, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hv.ne'),
      Real.rpow_natCast]
  rw [rpow_crit_eq hp ha, div_pow, mul_pow] at hpow
  have hden : (p : ℝ) ^ v * (σ 1 (p ^ (a - 1)) : ℝ) ^ v ≠ 0 := by
    have := sigma_prime_pow_pos hp (a - 1); positivity
  have hR : (σ 1 (p ^ a) : ℝ) ^ v = (p : ℝ) ^ (u + v) * (σ 1 (p ^ (a - 1)) : ℝ) ^ v := by
    have h1 := (div_eq_iff hden).mp hpow
    rw [pow_add]; linarith
  have hN : (σ 1 (p ^ a)) ^ v = p ^ (u + v) * (σ 1 (p ^ (a - 1))) ^ v := by exact_mod_cast hR
  have hdvd_rhs : p ∣ (σ 1 (p ^ a)) ^ v := by
    rw [hN]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hdvd_sig : p ∣ σ 1 (p ^ a) := hp.dvd_of_dvd_pow hdvd_rhs
  have hrec : σ 1 (p ^ a) = 1 + p * σ 1 (p ^ (a - 1)) := by
    have h := sigma_prime_pow_succ hp (a - 1)
    rwa [Nat.sub_add_cancel ha] at h
  rw [hrec] at hdvd_sig
  have hdvd1 : p ∣ 1 := (Nat.dvd_add_left (dvd_mul_right p _)).mp hdvd_sig
  exact hp.not_dvd_one hdvd1

/-- Upper bound `Nbound ε` on `p ^ a` whenever `ε < crit p a`. -/
private def Nbound (ε : ℝ) : ℕ :=
  Nat.ceil (1 / (ε * Real.log 2)) + 2

private lemma pow_le_Nbound {ε : ℝ} (hε : 0 < ε) {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (h : ε < crit p a) : p ^ a ≤ Nbound ε := by
  have h1 := h.le.trans (crit_le_inv_pow hp ha)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpa_pos : (0 : ℝ) < ((p ^ a : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hp.pos
  have hmul : ε * (((p ^ a : ℕ) : ℝ) * Real.log 2) ≤ 1 :=
    (le_div_iff₀ (mul_pos hpa_pos hlog2)).mp h1
  have hleR : ((p ^ a : ℕ) : ℝ) ≤ 1 / (ε * Real.log 2) := by
    rw [le_div_iff₀ (mul_pos hε hlog2)]
    linarith
  have hceil : p ^ a ≤ Nat.ceil (1 / (ε * Real.log 2)) := Nat.le_ceil _ |>.trans' (by exact_mod_cast hleR) |> fun _ =>
    Nat.cast_le.mp (hleR.trans (Nat.le_ceil _))
  dsimp only [Nbound]; omega

private lemma prime_le_Nbound {ε : ℝ} (hε : 0 < ε) {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (h : ε < crit p a) : p ≤ Nbound ε :=
  (Nat.le_self_pow (by omega) p).trans (pow_le_Nbound hε hp ha h)

private lemma exp_le_Nbound {ε : ℝ} (hε : 0 < ε) {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (h : ε < crit p a) : a ≤ Nbound ε := by
  have h1 : a ≤ 2 ^ a := Nat.lt_two_pow_self.le
  have h2 : 2 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp.two_le a
  exact (h1.trans h2).trans (pow_le_Nbound hε hp ha h)

/-- The least-maximizer prime exponent `expMin ε p` and least maximizer `Nmin ε`. -/
private def expMin (ε : ℝ) (p : ℕ) : ℕ :=
  ((Finset.Icc 1 (Nbound ε)).filter (fun a => ε < crit p a)).card

private lemma le_expMin_iff {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : 1 ≤ a) :
    a ≤ expMin ε p ↔ ε < crit p a := by
  dsimp only [expMin]
  set S := (Finset.Icc 1 (Nbound ε)).filter (fun b => ε < crit p b)
  constructor
  · intro hle
    by_contra! hge
    have hsub : S ⊆ Finset.Icc 1 (a - 1) := by
      intro b hb
      obtain ⟨hb_icc, hb_gt⟩ := mem_filter.mp hb
      obtain ⟨hb1, _⟩ := mem_Icc.mp hb_icc
      refine mem_Icc.mpr ⟨hb1, ?_⟩
      by_contra! hba
      have : crit p b ≤ crit p a := by
        rcases eq_or_lt_of_le (show a ≤ b by omega) with rfl | hlt
        · exact le_rfl
        · exact (crit_strictAnti hp ha hlt).le
      linarith
    have hcard : S.card ≤ a - 1 := by
      simpa using Finset.card_le_card hsub
    omega
  · intro hgt
    have ha_le : a ≤ Nbound ε := exp_le_Nbound hε hp ha hgt
    have hsub : Finset.Icc 1 a ⊆ S := by
      intro b hb
      obtain ⟨hb1, hba⟩ := mem_Icc.mp hb
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hb1, hba.trans ha_le⟩, ?_⟩
      rcases eq_or_lt_of_le hba with rfl | hlt
      · exact hgt
      · exact hgt.trans (crit_strictAnti hp hb1 hlt)
    have hcard := Finset.card_le_card hsub
    simpa using hcard

private def Nmin (ε : ℝ) : ℕ :=
  ∏ p ∈ (Finset.Icc 2 (Nbound ε)).filter Nat.Prime, p ^ expMin ε p

private lemma Nmin_pos (ε : ℝ) : 0 < Nmin ε :=
  Finset.prod_pos fun _p hp => Nat.pow_pos (mem_filter.mp hp).2.pos

private lemma factorization_Nmin {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) :
    (Nmin ε).factorization p = expMin ε p := by
  dsimp only [Nmin]
  rw [Nat.factorization_prod (fun q hq => (Nat.pow_pos (mem_filter.mp hq).2.pos).ne'),
    Finsupp.finsetSum_apply]
  have hterm : ∀ q ∈ (Finset.Icc 2 (Nbound ε)).filter Nat.Prime,
      (q ^ expMin ε q).factorization p = if q = p then expMin ε p else 0 := by
    intro q hq
    have hqp := (mem_filter.mp hq).2
    rw [hqp.factorization_pow, Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · symm
    by_contra hne
    have h1 : 1 ≤ expMin ε p := by omega
    have hgt := (le_expMin_iff hε hp (le_refl 1)).mp h1
    have hp_le := prime_le_Nbound hε hp (le_refl 1) hgt
    exact hmem (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hp_le⟩, hp⟩)

/-- Local factor `g_ε(p ^ e) = σ(p ^ e) / (p ^ e) ^ (1 + ε)`. -/
private def localG (ε : ℝ) (p e : ℕ) : ℝ :=
  (σ 1 (p ^ e) : ℝ) / ((p ^ e : ℕ) : ℝ) ^ (1 + ε)

private lemma localG_pos {ε : ℝ} {p : ℕ} (hp : p.Prime) (e : ℕ) : 0 < localG ε p e := by
  dsimp only [localG]
  have := sigma_prime_pow_pos hp e
  have := Nat.pow_pos hp.pos (n := e)
  positivity

private lemma localG_step_gt {ε : ℝ} {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (h : ε < crit p a) :
    localG ε p (a - 1) < localG ε p a := by
  dsimp only [localG]
  have hpa_pos : (0 : ℝ) < ((p ^ a : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hp.pos
  have hpa1_pos : (0 : ℝ) < ((p ^ (a - 1) : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hp.pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpow_rel : ((p ^ a : ℕ) : ℝ) ^ (1 + ε) =
      ((p ^ (a - 1) : ℕ) : ℝ) ^ (1 + ε) * (p : ℝ) ^ (1 + ε) := by
    have hnat : p ^ a = p ^ (a - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ]
    rw [hnat, Nat.cast_mul, Real.mul_rpow hpa1_pos.le hp_pos.le]
  rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos hpa1_pos _) (Real.rpow_pos_of_pos hpa_pos _), hpow_rel]
  have hlt : (p : ℝ) ^ ε < (p : ℝ) ^ crit p a :=
    Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hp.one_lt) h
  rw [rpow_crit_eq hp ha] at hlt
  have hden_pos : (0 : ℝ) < (p : ℝ) * (σ 1 (p ^ (a - 1)) : ℝ) := by
    have := sigma_prime_pow_pos hp (a - 1); positivity
  have hmul : (p : ℝ) ^ ε * ((p : ℝ) * (σ 1 (p ^ (a - 1)) : ℝ)) < (σ 1 (p ^ a) : ℝ) :=
    (lt_div_iff₀ hden_pos).mp hlt
  have hp1e : (p : ℝ) ^ (1 + ε) = (p : ℝ) * (p : ℝ) ^ ε := by
    rw [Real.rpow_add hp_pos, Real.rpow_one]
  rw [hp1e]
  have hbase_pos : (0 : ℝ) < ((p ^ (a - 1) : ℕ) : ℝ) ^ (1 + ε) :=
    Real.rpow_pos_of_pos hpa1_pos _
  nlinarith

private lemma localG_step_le {ε : ℝ} {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (h : crit p a ≤ ε) :
    localG ε p a ≤ localG ε p (a - 1) := by
  dsimp only [localG]
  have hpa_pos : (0 : ℝ) < ((p ^ a : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hp.pos
  have hpa1_pos : (0 : ℝ) < ((p ^ (a - 1) : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hp.pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpow_rel : ((p ^ a : ℕ) : ℝ) ^ (1 + ε) =
      ((p ^ (a - 1) : ℕ) : ℝ) ^ (1 + ε) * (p : ℝ) ^ (1 + ε) := by
    have hnat : p ^ a = p ^ (a - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ]
    rw [hnat, Nat.cast_mul, Real.mul_rpow hpa1_pos.le hp_pos.le]
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hpa_pos _) (Real.rpow_pos_of_pos hpa1_pos _), hpow_rel]
  have hle : (p : ℝ) ^ crit p a ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) h
  rw [rpow_crit_eq hp ha] at hle
  have hden_pos : (0 : ℝ) < (p : ℝ) * (σ 1 (p ^ (a - 1)) : ℝ) := by
    have := sigma_prime_pow_pos hp (a - 1); positivity
  have hmul : (σ 1 (p ^ a) : ℝ) ≤ (p : ℝ) ^ ε * ((p : ℝ) * (σ 1 (p ^ (a - 1)) : ℝ)) :=
    (div_le_iff₀ hden_pos).mp hle
  have hp1e : (p : ℝ) ^ (1 + ε) = (p : ℝ) * (p : ℝ) ^ ε := by
    rw [Real.rpow_add hp_pos, Real.rpow_one]
  rw [hp1e]
  have hbase_pos : (0 : ℝ) < ((p ^ (a - 1) : ℕ) : ℝ) ^ (1 + ε) :=
    Real.rpow_pos_of_pos hpa1_pos _
  nlinarith

/-- Multiplicative factorization of `σ(k) / k ^ (1 + ε)` over any prime `Finset` containing `k.primeFactors`. -/
private lemma globalG_eq_prod {ε : ℝ} {k : ℕ} (hk : 0 < k) {S : Finset ℕ}
    (hS : k.primeFactors ⊆ S) (hS_prime : ∀ p ∈ S, p.Prime) :
    (σ 1 k : ℝ) / (k : ℝ) ^ (1 + ε) = ∏ p ∈ S, localG ε p (k.factorization p) := by
  have hprod_k : ∏ p ∈ S, p ^ k.factorization p = k := by
    rw [← Finset.prod_subset hS (fun p _ hp => by
      have h0 : k.factorization p = 0 := by
        by_contra hne
        exact hp (Nat.mem_primeFactors.mpr ⟨(Nat.prime_of_mem_primeFactors
          (Nat.support_factorization k ▸ Finsupp.mem_support_iff.mpr hne)),
          Nat.dvd_of_factorization_pos hne, hk.ne'⟩)
      simp [h0])]
    have hfac := Nat.prod_factorization_pow_eq_self hk.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using hfac
  have hcop : (S : Set ℕ).Pairwise fun p q => Nat.Coprime (p ^ k.factorization p) (q ^ k.factorization q) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (hS_prime p hp) (hS_prime q hq)).mpr hpq).pow _ _
  have hsig_prod : σ 1 k = ∏ p ∈ S, σ 1 (p ^ k.factorization p) := by
    conv_lhs => rw [← hprod_k]
    exact ArithmeticFunction.isMultiplicative_sigma.map_prod (fun p => p ^ k.factorization p) S hcop
  have hk_rpow : (k : ℝ) ^ (1 + ε) = ∏ p ∈ S, ((p ^ k.factorization p : ℕ) : ℝ) ^ (1 + ε) := by
    conv_lhs => rw [← hprod_k]
    rw [Nat.cast_prod, Real.finsetProd_rpow S _ (fun p _ => Nat.cast_nonneg _)]
  rw [hsig_prod, Nat.cast_prod, hk_rpow, ← Finset.prod_div_distrib]
  rfl

private lemma localG_le_expMin {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    localG ε p e ≤ localG ε p (expMin ε p) := by
  rcases le_total e (expMin ε p) with hle | hge
  · have hup : ∀ d, e + d ≤ expMin ε p → localG ε p e ≤ localG ε p (e + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hgt : ε < crit p (e + d + 1) := (le_expMin_iff hε hp (by omega)).mp hd
        have hstep : localG ε p (e + d) < localG ε p (e + d + 1) := by
          simpa using localG_step_gt hp (by omega : 1 ≤ e + d + 1) hgt
        exact (ih (by omega)).trans hstep.le
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd]
    exact hup d hd.symm.le
  · have hdn : ∀ d, localG ε p (expMin ε p + d) ≤ localG ε p (expMin ε p) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hnot : ¬ (expMin ε p + d + 1 ≤ expMin ε p) := by omega
        have hle' : crit p (expMin ε p + d + 1) ≤ ε :=
          not_lt.mp (fun h => hnot ((le_expMin_iff hε hp (by omega)).mpr h))
        have hstep : localG ε p (expMin ε p + d + 1) ≤ localG ε p (expMin ε p + d) := by
          simpa using localG_step_le hp (by omega : 1 ≤ expMin ε p + d + 1) hle'
        exact hstep.trans ih
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
    rw [hd]
    exact hdn d

private lemma localG_lt_expMin {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) {e : ℕ}
    (hlt : e < expMin ε p) :
    localG ε p e < localG ε p (expMin ε p) := by
  have hgt : ε < crit p (e + 1) := (le_expMin_iff hε hp (by omega)).mp hlt
  have hstep_gt : localG ε p e < localG ε p (e + 1) := by
    simpa using localG_step_gt hp (by omega : 1 ≤ e + 1) hgt
  exact lt_of_lt_of_le hstep_gt (localG_le_expMin hε hp (e + 1))

/-- For any `ε > 0` with `1 < Nmin ε`, `Nmin ε` is Alaoglu–Erdős colossally abundant (witnessed at `ε`). -/
private lemma isAlaogluErdos_Nmin {ε : ℝ} (hε : 0 < ε) (hgt1 : 1 < Nmin ε) :
    IsAlaogluErdosColossallyAbundant (Nmin ε) := by
  refine ⟨hgt1, ε, hε, ?_, ?_⟩
  · intro m hm1 hmlt
    let S := m.primeFactors ∪ (Nmin ε).primeFactors
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => by
      rcases mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
    rw [globalG_eq_prod (by omega) subset_union_left hS_prime,
      globalG_eq_prod (Nmin_pos ε) subset_union_right hS_prime]
    have hex_lt : ∃ p ∈ S, m.factorization p < (Nmin ε).factorization p := by
      by_contra! hall
      have hdvd : Nmin ε ∣ m := by
        rw [← Nat.factorization_le_iff_dvd (Nmin_pos ε).ne' (by omega)]
        intro p
        by_cases hp : p ∈ (Nmin ε).primeFactors
        · exact hall p (mem_union_right _ hp)
        · have h0 : (Nmin ε).factorization p = 0 := by
            by_contra hne
            exact hp (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors
              (Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr hne),
              Nat.dvd_of_factorization_pos hne, (Nmin_pos ε).ne'⟩)
          rw [h0]; exact Nat.zero_le _
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    obtain ⟨p₀, hp₀S, hp₀lt⟩ := hex_lt
    have hfac_eq : ∀ p ∈ S, (Nmin ε).factorization p = expMin ε p := fun p hp =>
      factorization_Nmin hε (hS_prime p hp)
    rw [← Finset.mul_prod_erase S _ hp₀S, ← Finset.mul_prod_erase S _ hp₀S]
    calc localG ε p₀ (m.factorization p₀) * ∏ p ∈ S.erase p₀, localG ε p (m.factorization p)
        < localG ε p₀ ((Nmin ε).factorization p₀) * ∏ p ∈ S.erase p₀, localG ε p (m.factorization p) :=
          mul_lt_mul_of_pos_right (by rw [hfac_eq p₀ hp₀S] at hp₀lt ⊢; exact localG_lt_expMin hε (hS_prime p₀ hp₀S) hp₀lt)
            (Finset.prod_pos fun p hp => localG_pos (hS_prime p (mem_of_mem_erase hp)) _)
      _ ≤ localG ε p₀ ((Nmin ε).factorization p₀) * ∏ p ∈ S.erase p₀, localG ε p ((Nmin ε).factorization p) :=
          mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod (fun p hp => (localG_pos (hS_prime p (mem_of_mem_erase hp)) _).le) fun p hp => by
              have hpS := mem_of_mem_erase hp
              rw [hfac_eq p hpS]
              exact localG_le_expMin hε (hS_prime p hpS) _)
            (localG_pos (hS_prime p₀ hp₀S) _).le
  · intro m hmg
    let S := m.primeFactors ∪ (Nmin ε).primeFactors
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => by
      rcases mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
    rw [globalG_eq_prod (by omega) subset_union_left hS_prime,
      globalG_eq_prod (Nmin_pos ε) subset_union_right hS_prime]
    refine Finset.prod_le_prod (fun p hp => (localG_pos (hS_prime p hp) _).le) fun p hp => ?_
    rw [factorization_Nmin hε (hS_prime p hp)]
    exact localG_le_expMin hε (hS_prime p hp) _

/-- Exact characterization: if `n` satisfies the Alaoglu–Erdős maximizer inequalities at `ε > 0`,
then `n = Nmin ε`. -/
private lemma eq_Nmin_of_witness {n : ℕ} (hn : 1 < n) {ε : ℝ} (hε : 0 < ε)
    (hlt : ∀ m : ℕ, 1 ≤ m → m < n →
      (σ 1 m : ℝ) / (m : ℝ) ^ (1 + ε) < (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε))
    (hge : ∀ m : ℕ, n < m →
      (σ 1 m : ℝ) / (m : ℝ) ^ (1 + ε) ≤ (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε)) :
    n = Nmin ε := by
  have hn_pos : 0 < n := by omega
  apply Nat.eq_of_factorization_eq hn_pos.ne' (Nmin_pos ε).ne'
  intro p
  by_cases hp : p.Prime
  · rw [factorization_Nmin hε hp]
    set a := n.factorization p
    have hle_exp : a ≤ expMin ε p := by
      by_cases ha0 : a = 0
      · rw [ha0]; exact Nat.zero_le _
      · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
        have hp_dvd : p ∣ n := Nat.dvd_of_factorization_pos ha0
        have hlt_np : n / p < n := Nat.div_lt_self hn_pos hp.one_lt
        have hnp_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn_pos hp_dvd) hp.pos
        have hineq := hlt (n / p) hnp_pos hlt_np
        let S := n.primeFactors
        have hS_prime : ∀ q ∈ S, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
        have hsub : (n / p).primeFactors ⊆ S :=
          Nat.primeFactors_mono (Nat.div_dvd_of_dvd hp_dvd) hn_pos.ne'
        rw [globalG_eq_prod (by omega) hsub hS_prime,
          globalG_eq_prod hn_pos subset_rfl hS_prime] at hineq
        have hpS : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hn_pos.ne'⟩
        have hfac_div : ∀ q ∈ S, (n / p).factorization q =
            if q = p then a - 1 else n.factorization q := by
          intro q _
          have hmul_eq : (n / p) * p = n := Nat.div_mul_cancel hp_dvd
          have hfac := congrArg (fun x => x.factorization q) hmul_eq
          rw [Nat.factorization_mul (by omega) hp.ne_zero, Finsupp.add_apply,
            hp.factorization, Finsupp.single_apply] at hfac
          split_ifs with hqp
          · subst hqp; simp at hfac; omega
          · rw [if_neg (Ne.symm hqp), add_zero] at hfac; exact hfac
        rw [← Finset.mul_prod_erase S _ hpS, ← Finset.mul_prod_erase S _ hpS] at hineq
        have hrest_eq : ∏ q ∈ S.erase p, localG ε q ((n / p).factorization q) =
            ∏ q ∈ S.erase p, localG ε q (n.factorization q) := by
          apply Finset.prod_congr rfl
          intro q hq
          rw [hfac_div q (mem_of_mem_erase hq), if_neg (mem_erase.mp hq).1]
        rw [hrest_eq, hfac_div p hpS, if_pos rfl] at hineq
        have hprod_pos : 0 < ∏ q ∈ S.erase p, localG ε q (n.factorization q) :=
          Finset.prod_pos fun q hq => localG_pos (hS_prime q (mem_of_mem_erase hq)) _
        have hloc_lt : localG ε p (a - 1) < localG ε p a :=
          lt_of_mul_lt_mul_right hineq hprod_pos.le
        have hcrit_gt : ε < crit p a := by
          by_contra! hle_c
          exact not_lt_of_ge (localG_step_le hp ha1 hle_c) hloc_lt
        exact (le_expMin_iff hε hp ha1).mpr hcrit_gt
    have hexp_le : expMin ε p ≤ a := by
      have hgt_np : n < n * p := lt_mul_of_one_lt_right hn_pos hp.one_lt
      have hineq := hge (n * p) hgt_np
      let S := insert p n.primeFactors
      have hS_prime : ∀ q ∈ S, q.Prime := fun q hq => by
        rcases mem_insert.mp hq with rfl | h
        · exact hp
        · exact Nat.prime_of_mem_primeFactors h
      have hsub_n : n.primeFactors ⊆ S := subset_insert p _
      have hsub_np : (n * p).primeFactors ⊆ S := by
        intro q hq
        rw [Nat.primeFactors_mul hn_pos.ne' hp.ne_zero, hp.primeFactors] at hq
        rcases mem_union.mp hq with h | h
        · exact mem_insert_of_mem h
        · rw [mem_singleton.mp h]; exact mem_insert_self p _
      rw [globalG_eq_prod (Nat.mul_pos hn_pos hp.pos) hsub_np hS_prime,
        globalG_eq_prod hn_pos hsub_n hS_prime] at hineq
      have hpS : p ∈ S := mem_insert_self p _
      have hfac_mul : ∀ q ∈ S, (n * p).factorization q =
          if q = p then a + 1 else n.factorization q := by
        intro q _
        rw [Nat.factorization_mul hn_pos.ne' hp.ne_zero, Finsupp.add_apply,
          hp.factorization, Finsupp.single_apply]
        by_cases hqp : q = p
        · subst hqp; simp [a]
        · simp [hqp, Ne.symm hqp]
      rw [← Finset.mul_prod_erase S _ hpS, ← Finset.mul_prod_erase S _ hpS] at hineq
      have hrest_eq : ∏ q ∈ S.erase p, localG ε q ((n * p).factorization q) =
          ∏ q ∈ S.erase p, localG ε q (n.factorization q) := by
        apply Finset.prod_congr rfl
        intro q hq
        rw [hfac_mul q (mem_of_mem_erase hq), if_neg (mem_erase.mp hq).1]
      rw [hrest_eq, hfac_mul p hpS, if_pos rfl] at hineq
      have hprod_pos : 0 < ∏ q ∈ S.erase p, localG ε q (n.factorization q) :=
        Finset.prod_pos fun q hq => localG_pos (hS_prime q (mem_of_mem_erase hq)) _
      have hloc_le : localG ε p (a + 1) ≤ localG ε p a :=
        le_of_mul_le_mul_right hineq hprod_pos
      have hcrit_le : crit p (a + 1) ≤ ε := by
        by_contra! hgt_c
        exact not_le_of_gt (localG_step_gt hp (by omega) hgt_c) hloc_le
      by_contra! hgt_exp
      have : ε < crit p (a + 1) := (le_expMin_iff hε hp (by omega)).mp hgt_exp
      linarith
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime n hp,
      Nat.factorization_eq_zero_of_not_prime (Nmin ε) hp]

private lemma Nmin_dvd_of_le {ε₁ ε₂ : ℝ} (hε₂ : 0 < ε₂) (hle : ε₂ ≤ ε₁) :
    Nmin ε₁ ∣ Nmin ε₂ := by
  have hε₁ : 0 < ε₁ := lt_of_lt_of_le hε₂ hle
  rw [← Nat.factorization_le_iff_dvd (Nmin_pos ε₁).ne' (Nmin_pos ε₂).ne']
  intro p
  by_cases hp : p.Prime
  · rw [factorization_Nmin hε₁ hp, factorization_Nmin hε₂ hp]
    by_cases h0 : expMin ε₁ p = 0
    · rw [h0]; exact Nat.zero_le _
    · have h1 : 1 ≤ expMin ε₁ p := Nat.pos_of_ne_zero h0
      have hgt₁ := (le_expMin_iff hε₁ hp h1).mp le_rfl
      exact (le_expMin_iff hε₂ hp h1).mpr (lt_of_le_of_lt hle hgt₁)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/- ### Section 3: Consecutive jump analysis and main theorem -/

private theorem h2_proof :
    OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1.H2 := by
  classical
  intro m n ⟨hmn, ⟨hm1, ε₁, hε₁, hm_lt, hm_ge⟩, ⟨hn1, ε₂, hε₂, hn_lt, hn_ge⟩, hmid⟩
  have hm_eq : m = Nmin ε₁ := eq_Nmin_of_witness hm1 hε₁ hm_lt hm_ge
  have hn_eq : n = Nmin ε₂ := eq_Nmin_of_witness hn1 hε₂ hn_lt hn_ge
  have hε₂_lt_ε₁ : ε₂ < ε₁ := by
    by_contra! hle
    have hdvd : Nmin ε₂ ∣ Nmin ε₁ := Nmin_dvd_of_le hε₁ hle
    have := Nat.le_of_dvd (Nmin_pos ε₁) hdvd
    omega
  -- Finite set of critical exponents strictly above ε₂ and at most ε₁
  let Pset := (Finset.Icc 2 (Nbound ε₂)).filter Nat.Prime
  let Aset := Finset.Icc 1 (Nbound ε₂)
  let pairs := (Pset ×ˢ Aset).filter (fun pa => ε₂ < crit pa.1 pa.2 ∧ crit pa.1 pa.2 ≤ ε₁)
  let S : Finset ℝ := pairs.image (fun pa => crit pa.1 pa.2)
  have hS_ne : S.Nonempty := by
    have hex_p : ∃ p : ℕ, p.Prime ∧ expMin ε₁ p < expMin ε₂ p := by
      by_contra! hall
      have hdvd : Nmin ε₂ ∣ Nmin ε₁ := by
        rw [← Nat.factorization_le_iff_dvd (Nmin_pos ε₂).ne' (Nmin_pos ε₁).ne']
        intro p
        by_cases hp : p.Prime
        · rw [factorization_Nmin hε₂ hp, factorization_Nmin hε₁ hp]
          exact hall p hp
        · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
      have := Nat.le_of_dvd (Nmin_pos ε₁) hdvd
      omega
    obtain ⟨p, hp, hlt_exp⟩ := hex_p
    let a := expMin ε₁ p + 1
    have ha1 : 1 ≤ a := by omega
    have hgt₂ : ε₂ < crit p a := (le_expMin_iff hε₂ hp ha1).mp hlt_exp
    have hle₁ : crit p a ≤ ε₁ := by
      by_contra! hgt₁
      have := (le_expMin_iff hε₁ hp ha1).mpr hgt₁
      omega
    have hp_mem : p ∈ Pset := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, prime_le_Nbound hε₂ hp ha1 hgt₂⟩, hp⟩
    have ha_mem : a ∈ Aset := mem_Icc.mpr ⟨ha1, exp_le_Nbound hε₂ hp ha1 hgt₂⟩
    exact ⟨crit p a, mem_image.mpr ⟨(p, a), mem_filter.mpr ⟨mem_product.mpr ⟨hp_mem, ha_mem⟩, hgt₂, hle₁⟩, rfl⟩⟩
  let εstar : ℝ := S.max' hS_ne
  have hεstar_mem : εstar ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨⟨p₀, a₀⟩, hpa₀_mem, hpa₀_eq⟩ := mem_image.mp hεstar_mem
  obtain ⟨hpa₀_prod, hεstar_gt₂, hεstar_le₁⟩ := mem_filter.mp hpa₀_mem
  rw [hpa₀_eq] at hεstar_gt₂ hεstar_le₁
  have hp₀ : p₀.Prime := (mem_filter.mp (mem_product.mp hpa₀_prod).1).2
  have ha₀ : 1 ≤ a₀ := (mem_Icc.mp (mem_product.mp hpa₀_prod).2).1
  have hεstar_pos : 0 < εstar := hε₂.trans hεstar_gt₂
  -- Pick ε' just below εstar (and >= ε₂) so no other critical value lies in (ε', εstar)
  have hε'_ex : ∃ ε' : ℝ, ε₂ ≤ ε' ∧ ε' < εstar ∧ ∀ x ∈ S, x < εstar → x < ε' := by
    let S' := S.erase εstar
    by_cases hS' : S'.Nonempty
    · let m' := S'.max' hS'
      have hm'_mem : m' ∈ S' := Finset.max'_mem S' hS'
      have hm'_lt : m' < εstar := lt_of_le_of_ne (Finset.le_max' S m' (mem_of_mem_erase hm'_mem))
        (mem_erase.mp hm'_mem).1
      let lo := max ε₂ m'
      have hlo_lt : lo < εstar := max_lt hεstar_gt₂ hm'_lt
      refine ⟨(lo + εstar) / 2, ?_, by linarith, ?_⟩
      · have : ε₂ ≤ lo := le_max_left _ _; linarith
      · intro x hx hxlt
        have hx' : x ∈ S' := mem_erase.mpr ⟨hxlt.ne, hx⟩
        have hxm' : x ≤ m' := Finset.le_max' S' x hx'
        have : m' ≤ lo := le_max_right _ _
        linarith
    · refine ⟨(ε₂ + εstar) / 2, by linarith, by linarith, ?_⟩
      intro x hx hxlt
      exfalso
      exact hS' ⟨x, mem_erase.mpr ⟨hxlt.ne, hx⟩⟩
  obtain ⟨ε', hε₂_le_ε', hε'_lt_star, hε'_gap⟩ := hε'_ex
  have hε'_pos : 0 < ε' := lt_of_lt_of_le hε₂ hε₂_le_ε'
  -- Set T of primes that jump at εstar
  let T : Finset ℕ := Pset.filter (fun p => ∃ a ∈ Aset, crit p a = εstar)
  have hT_prime : ∀ p ∈ T, p.Prime := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2
  have hp₀_mem_T : p₀ ∈ T :=
    mem_filter.mpr ⟨(mem_product.mp hpa₀_prod).1, a₀, (mem_product.mp hpa₀_prod).2, hpa₀_eq⟩
  have hT_ne : T.Nonempty := ⟨p₀, hp₀_mem_T⟩
  -- Prove Nmin ε' = (∏ p ∈ T, p) * m
  have hNmin_ε'_eq : Nmin ε' = (∏ p ∈ T, p) * m := by
    have hprodT_pos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (hT_prime p hp).pos
    have hm_pos : 0 < m := by omega
    apply Nat.eq_of_factorization_eq (Nmin_pos ε').ne' (Nat.mul_pos hprodT_pos hm_pos).ne'
    intro p
    rw [Nat.factorization_mul hprodT_pos.ne' hm_pos.ne', Finsupp.add_apply, hm_eq]
    by_cases hp : p.Prime
    · rw [factorization_Nmin hε'_pos hp, factorization_Nmin hε₁ hp]
      have hfac_prodT : (∏ q ∈ T, q).factorization p = if p ∈ T then 1 else 0 := by
        rw [Nat.factorization_prod (fun q hq => (hT_prime q hq).ne_zero), Finsupp.finsetSum_apply]
        have hterm : ∀ q ∈ T, q.factorization p = if q = p then 1 else 0 := fun q hq => by
          rw [(hT_prime q hq).factorization, Finsupp.single_apply]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      rw [hfac_prodT]
      have hle_exp : expMin ε₁ p ≤ expMin ε' p := by
        have hdvd := Nmin_dvd_of_le hε'_pos (hε'_lt_star.le.trans hεstar_le₁)
        have h := (Nat.factorization_le_iff_dvd (Nmin_pos ε₁).ne' (Nmin_pos ε').ne').mpr hdvd p
        rwa [factorization_Nmin hε₁ hp, factorization_Nmin hε'_pos hp] at h
      -- Every jump a with ε' < crit p a <= ε₁ must have crit p a = εstar
      have hjump_eq : ∀ a : ℕ, 1 ≤ a → ε' < crit p a → crit p a ≤ ε₁ → crit p a = εstar := by
        intro a ha1 hgt' hle1
        have hgt2 : ε₂ < crit p a := lt_of_le_of_lt hε₂_le_ε' hgt'
        have hmemS : crit p a ∈ S := mem_image.mpr ⟨(p, a), mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, prime_le_Nbound hε₂ hp ha1 hgt2⟩, hp⟩,
           mem_Icc.mpr ⟨ha1, exp_le_Nbound hε₂ hp ha1 hgt2⟩⟩, hgt2, hle1⟩, rfl⟩
        have hle_star : crit p a ≤ εstar := Finset.le_max' S _ hmemS
        by_contra hne
        have := hε'_gap (crit p a) hmemS (lt_of_le_of_ne hle_star hne)
        linarith
      split_ifs with hpT
      · -- p ∈ T: expMin ε' p = expMin ε₁ p + 1
        obtain ⟨_, a, ha_mem, ha_eq⟩ := mem_filter.mp hpT
        have ha1 : 1 ≤ a := (mem_Icc.mp ha_mem).1
        have ha_gt' : ε' < crit p a := ha_eq.symm ▸ hε'_lt_star
        have ha_le1 : crit p a ≤ ε₁ := ha_eq.symm ▸ hεstar_le₁
        have ha_le_e' : a ≤ expMin ε' p := (le_expMin_iff hε'_pos hp ha1).mpr ha_gt'
        have ha_gt_e1 : expMin ε₁ p < a := by
          by_contra! hle
          have := (le_expMin_iff hε₁ hp ha1).mp hle
          linarith
        have he'_le_a : expMin ε' p ≤ a := by
          by_contra! hgt
          have h1 : 1 ≤ a + 1 := by omega
          have hgt'_next : ε' < crit p (a + 1) := (le_expMin_iff hε'_pos hp h1).mp hgt
          have hle1_next : crit p (a + 1) ≤ ε₁ :=
            (crit_strictAnti hp ha1 (by omega : a < a + 1)).le.trans ha_le1
          have heq_next := hjump_eq (a + 1) h1 hgt'_next hle1_next
          have hstr := crit_strictAnti hp ha1 (by omega : a < a + 1)
          linarith
        have ha_le_e1p1 : a ≤ expMin ε₁ p + 1 := by
          by_contra! hgt
          have ha1' : 1 ≤ a - 1 := by omega
          have hgt1' : crit p (a - 1) > εstar := ha_eq ▸ crit_strictAnti hp ha1' (by omega)
          have hgt' : ε' < crit p (a - 1) := hε'_lt_star.trans hgt1'
          by_cases hle1' : crit p (a - 1) ≤ ε₁
          · have := hjump_eq (a - 1) ha1' hgt' hle1'
            linarith
          · have hgt1'' : ε₁ < crit p (a - 1) := not_le.mp hle1'
            have := (le_expMin_iff hε₁ hp ha1').mpr hgt1''
            omega
        omega
      · -- p ∉ T: expMin ε' p = expMin ε₁ p
        have heq : expMin ε' p = expMin ε₁ p := by
          by_contra hne
          have hlt : expMin ε₁ p < expMin ε' p := lt_of_le_of_ne hle_exp (Ne.symm hne)
          let a := expMin ε₁ p + 1
          have ha1 : 1 ≤ a := by omega
          have hgt' : ε' < crit p a := (le_expMin_iff hε'_pos hp ha1).mp hlt
          have hle1 : crit p a ≤ ε₁ := by
            by_contra! hgt1
            have := (le_expMin_iff hε₁ hp ha1).mpr hgt1
            omega
          have ha_eq := hjump_eq a ha1 hgt' hle1
          have hgt2 : ε₂ < crit p a := lt_of_le_of_lt hε₂_le_ε' hgt'
          exact hpT (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,
            prime_le_Nbound hε₂ hp ha1 hgt2⟩, hp⟩,
            a, mem_Icc.mpr ⟨ha1, exp_le_Nbound hε₂ hp ha1 hgt2⟩, ha_eq⟩)
        omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp,
        Nat.factorization_eq_zero_of_not_prime _ hp]
  -- Consecutiveness forces Nmin ε' = n!
  have hprodT_gt1 : 1 < ∏ p ∈ T, p := by
    rw [← Finset.mul_prod_erase T _ hp₀_mem_T]
    have hrest_pos : 1 ≤ ∏ p ∈ T.erase p₀, p :=
      Finset.prod_pos fun p hp => (hT_prime p (mem_of_mem_erase hp)).pos
    have := hp₀.one_lt
    nlinarith
  have hm_lt_N' : m < Nmin ε' := by
    rw [hNmin_ε'_eq]
    exact lt_mul_of_one_lt_left (by omega) hprodT_gt1
  have hN'_le_n : Nmin ε' ≤ n := by
    rw [hn_eq]
    exact Nat.le_of_dvd (Nmin_pos ε₂) (Nmin_dvd_of_le hε₂ hε₂_le_ε')
  have hN'_isAE : IsAlaogluErdosColossallyAbundant (Nmin ε') :=
    isAlaogluErdos_Nmin hε'_pos (lt_trans hm1 hm_lt_N')
  have hN'_eq_n : Nmin ε' = n := by
    by_contra hne
    exact hmid (Nmin ε') hm_lt_N' (lt_of_le_of_ne hN'_le_n hne) hN'_isAE
  have hn_prod : n = (∏ p ∈ T, p) * m := hN'_eq_n.symm.trans hNmin_ε'_eq
  -- By the Six-Exponentials Theorem, T.card <= 2!
  have hT_card_le2 : T.card ≤ 2 := by
    by_contra! hgt2
    have h3 : 3 ≤ T.card := hgt2
    obtain ⟨p, hpT, q, hqT, r, hrT, hpq, hpr, hqr⟩ :
        ∃ p ∈ T, ∃ q ∈ T, ∃ r ∈ T, p ≠ q ∧ p ≠ r ∧ q ≠ r := by
      obtain ⟨p, hpT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      have hcard1 : 2 ≤ (T.erase p).card := by rw [Finset.card_erase_of_mem hpT]; omega
      obtain ⟨q, hqT'⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase p).card)
      have hcard2 : 1 ≤ ((T.erase p).erase q).card := by rw [Finset.card_erase_of_mem hqT']; omega
      obtain ⟨r, hrT''⟩ := Finset.card_pos.mp (by omega : 0 < ((T.erase p).erase q).card)
      exact ⟨p, hpT, q, mem_of_mem_erase hqT', r, mem_of_mem_erase (mem_of_mem_erase hrT''),
        (mem_erase.mp hqT').1.symm, (mem_erase.mp (mem_of_mem_erase hrT'')).1.symm,
        (mem_erase.mp hrT'').1.symm⟩
    have hp := hT_prime p hpT
    have hq := hT_prime q hqT
    have hr := hT_prime r hrT
    obtain ⟨_, ap, hap_mem, hap_eq⟩ := mem_filter.mp hpT
    obtain ⟨_, aq, haq_mem, haq_eq⟩ := mem_filter.mp hqT
    obtain ⟨_, ar, har_mem, har_eq⟩ := mem_filter.mp hrT
    have hap1 : 1 ≤ ap := (mem_Icc.mp hap_mem).1
    have haq1 : 1 ≤ aq := (mem_Icc.mp haq_mem).1
    have har1 : 1 ≤ ar := (mem_Icc.mp har_mem).1
    have hirr : ∀ u v : ℕ, 0 < v → εstar ≠ (u : ℝ) / v :=
      hap_eq ▸ crit_irrational hp hap1
    let rp : ℚ := (σ 1 (p ^ ap) : ℚ) / ((p : ℚ) * (σ 1 (p ^ (ap - 1)) : ℚ))
    let rq : ℚ := (σ 1 (q ^ aq) : ℚ) / ((q : ℚ) * (σ 1 (q ^ (aq - 1)) : ℚ))
    let rr : ℚ := (σ 1 (r ^ ar) : ℚ) / ((r : ℚ) * (σ 1 (r ^ (ar - 1)) : ℚ))
    have hpe : (p : ℝ) ^ εstar = (rp : ℝ) := by
      rw [← hap_eq, rpow_crit_eq hp hap1]; dsimp only [rp]; push_cast; rfl
    have hqe : (q : ℝ) ^ εstar = (rq : ℝ) := by
      rw [← haq_eq, rpow_crit_eq hq haq1]; dsimp only [rq]; push_cast; rfl
    have hre : (r : ℝ) ^ εstar = (rr : ℝ) := by
      rw [← har_eq, rpow_crit_eq hr har1]; dsimp only [rr]; push_cast; rfl
    exact six_exponentials_primes hp hq hr hpq hpr hqr hεstar_pos hirr hpe hqe hre
  -- Conclude from 1 <= T.card <= 2
  have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr hT_ne
  rcases (show T.card = 1 ∨ T.card = 2 by omega) with h1 | h2
  · obtain ⟨p, hT1⟩ := Finset.card_eq_one.mp h1
    left
    refine ⟨p, hT_prime p (by rw [hT1]; exact mem_singleton_self p), ?_⟩
    rw [hT1, Finset.prod_singleton] at hn_prod
    exact hn_prod
  · obtain ⟨p, q, hpq, hT2⟩ := Finset.card_eq_two.mp h2
    right
    refine ⟨p, q, hT_prime p (by rw [hT2]; exact mem_insert_self p {q}),
      hT_prime q (by rw [hT2]; exact mem_insert_of_mem (mem_singleton_self q)), hpq, ?_⟩
    rw [hT2, Finset.prod_pair hpq] at hn_prod
    exact hn_prod

end

end ColossallyAbundantH2Proof

theorem OMA.solution :
    OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1.H2 :=
  ColossallyAbundantH2Proof.h2_proof

