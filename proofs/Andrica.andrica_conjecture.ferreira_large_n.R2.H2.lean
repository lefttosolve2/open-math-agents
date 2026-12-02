import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R2
import Mathlib

/-!
# Upper bound for higher prime powers on short intervals

Proof of `Andrica.andrica_conjecture.ferreira_large_n.R2.H2`:
the von Mangoldt sum over proper prime powers in `(p, p + 2 * p.sqrt]` is at most `Real.sqrt p / 2`
for all sufficiently large primes `p = n.nth Nat.Prime`.
-/

-- Step Andrica.andrica_conjecture.ferreira_large_n.R2.H2
-- Credit: @sn31122

namespace OMA_Andrica_R2_H2

open Filter Finset

private lemma pow_succ_ge (a : ℕ) : ∀ e : ℕ, 2 ≤ e → a ^ e + 2 * a ^ (e - 1) ≤ (a + 1) ^ e
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by ring_nf; omega
  | m + 3, _ => by
    have ih := pow_succ_ge a (m + 2) (by omega)
    change a ^ (m + 2) + 2 * a ^ (m + 1) ≤ (a + 1) ^ (m + 2) at ih
    change a ^ (m + 3) + 2 * a ^ (m + 2) ≤ (a + 1) ^ (m + 3)
    have h1 : (a + 1) ^ (m + 3) = (a + 1) * (a + 1) ^ (m + 2) := by rw [pow_succ']
    have h2 : a * (a ^ (m + 2) + 2 * a ^ (m + 1)) ≤ (a + 1) * (a + 1) ^ (m + 2) :=
      Nat.mul_le_mul (Nat.le_succ a) ih
    have h3 : a * (a ^ (m + 2) + 2 * a ^ (m + 1)) = a ^ (m + 3) + 2 * a ^ (m + 2) := by ring
    omega

private lemma pow_unique_in_short_interval {p e a b : ℕ} (hp : 1 ≤ p) (he : 2 ≤ e)
    (ha1 : p < a ^ e) (ha2 : a ^ e ≤ p + 2 * p.sqrt)
    (hb1 : p < b ^ e) (hb2 : b ^ e ≤ p + 2 * p.sqrt) : a = b := by
  suffices h : ∀ x y : ℕ, p < x ^ e → x ^ e ≤ p + 2 * p.sqrt →
      p < y ^ e → y ^ e ≤ p + 2 * p.sqrt → x < y → False by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact (h a b ha1 ha2 hb1 hb2 hlt).elim
    · rfl
    · exact (h b a hb1 hb2 ha1 ha2 hgt).elim
  intro x y hx1 _ _ hy2 hxy
  have hxpos : 1 ≤ x := by
    by_contra h0
    have hx0 : x = 0 := by omega
    rw [hx0, zero_pow (by omega)] at hx1
    omega
  have hsq : p < (x ^ (e - 1)) ^ 2 := by
    have hpow : x ^ e ≤ x ^ (2 * (e - 1)) := Nat.pow_le_pow_right hxpos (by omega)
    calc
      p < x ^ e := hx1
      _ ≤ x ^ (2 * (e - 1)) := hpow
      _ = (x ^ (e - 1)) ^ 2 := by rw [mul_comm, pow_mul]
  have hsqrt : p.sqrt < x ^ (e - 1) := Nat.sqrt_lt'.mpr hsq
  have hstep : x ^ e + 2 * x ^ (e - 1) ≤ (x + 1) ^ e := pow_succ_ge x e he
  have hle : (x + 1) ^ e ≤ y ^ e := Nat.pow_le_pow_left hxy e
  omega

private lemma proper_prime_pow_decomp {k : ℕ} (hnp : ¬ k.Prime)
    (hvm : ArithmeticFunction.vonMangoldt k ≠ 0) :
    ∃ q e : ℕ, q.Prime ∧ 2 ≤ e ∧ q ^ e = k := by
  have hpp : IsPrimePow k := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hvm
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨q, e, hqp, hepos, hqe⟩ := hpp
  refine ⟨q, e, hqp, ?_, hqe⟩
  by_contra hlt
  have he1 : e = 1 := by omega
  rw [he1, pow_one] at hqe
  exact hnp (hqe ▸ hqp)

private lemma card_support_le_log (p : ℕ) (hp : 1 ≤ p) :
    (((Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => ¬ k.Prime)).filter
      (fun k => ArithmeticFunction.vonMangoldt k ≠ 0)).card ≤ Nat.log 2 (3 * p) + 1 := by
  classical
  let T := ((Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => ¬ k.Prime)).filter
    (fun k => ArithmeticFunction.vonMangoldt k ≠ 0)
  have hex : ∀ k ∈ T, ∃ e ≤ Nat.log 2 (3 * p), ∃ q : ℕ, q.Prime ∧ 2 ≤ e ∧ q ^ e = k := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hk'' := Finset.mem_filter.mp hk'.1
    have hIoc := Finset.mem_Ioc.mp hk''.1
    obtain ⟨q, e, hqp, he2, hqe⟩ := proper_prime_pow_decomp hk''.2 hk'.2
    have h2pow : 2 ^ e ≤ 3 * p := by
      have hsqrt_le : p.sqrt ≤ p := Nat.sqrt_le_self p
      calc
        2 ^ e ≤ q ^ e := Nat.pow_le_pow_left hqp.two_le e
        _ = k := hqe
        _ ≤ p + 2 * p.sqrt := hIoc.2
        _ ≤ 3 * p := by omega
    exact ⟨e, Nat.le_log_of_pow_le (by omega) h2pow, q, hqp, he2, hqe⟩
  let f : ℕ → ℕ := fun k =>
    if hk : k ∈ T then Classical.choose (hex k hk) else 0
  have hmaps : Set.MapsTo f (T : Set ℕ) (Finset.range (Nat.log 2 (3 * p) + 1) : Set ℕ) := by
    intro k hk
    have hkT : k ∈ T := Finset.mem_coe.mp hk
    simp only [Finset.mem_coe, Finset.mem_range, f, dif_pos hkT]
    have hspec := Classical.choose_spec (hex k hkT)
    omega
  have hinj : Set.InjOn f (T : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk₁T : k₁ ∈ T := Finset.mem_coe.mp hk₁
    have hk₂T : k₂ ∈ T := Finset.mem_coe.mp hk₂
    simp only [f, dif_pos hk₁T, dif_pos hk₂T] at heq
    obtain ⟨_, q₁, _, he₁, hq₁⟩ := Classical.choose_spec (hex k₁ hk₁T)
    obtain ⟨_, q₂, _, he₂, hq₂⟩ := Classical.choose_spec (hex k₂ hk₂T)
    have hIoc₁ := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk₁T).1).1
    have hIoc₂ := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk₂T).1).1
    rw [heq] at he₁ hq₁
    have hqeq : q₁ = q₂ := pow_unique_in_short_interval hp he₂
      (hq₁.symm ▸ hIoc₁.1) (hq₁.symm ▸ hIoc₁.2)
      (hq₂.symm ▸ hIoc₂.1) (hq₂.symm ▸ hIoc₂.2)
    exact hq₁.symm.trans ((congrArg (· ^ _) hqeq).trans hq₂)
  calc
    T.card ≤ (Finset.range (Nat.log 2 (3 * p) + 1)).card :=
      Finset.card_le_card_of_injOn f hmaps hinj
    _ = Nat.log 2 (3 * p) + 1 := Finset.card_range _

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma log_three_mul_le (p : ℕ) (hp : 1 ≤ p) :
    Real.log (3 * (p : ℝ)) ≤ 8 * Real.sqrt (Real.sqrt (Real.sqrt (3 * (p : ℝ)))) := by
  have hp0 : (0 : ℝ) < 3 * (p : ℝ) := by positivity
  set u := Real.sqrt (Real.sqrt (Real.sqrt (3 * (p : ℝ))))
  have hu : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp0))
  have hu8 : u ^ 8 = 3 * (p : ℝ) := by
    have h1 : u ^ 2 = Real.sqrt (Real.sqrt (3 * (p : ℝ))) := Real.sq_sqrt (by positivity)
    have h2 : (Real.sqrt (Real.sqrt (3 * (p : ℝ)))) ^ 2 = Real.sqrt (3 * (p : ℝ)) :=
      Real.sq_sqrt (by positivity)
    have h3 : (Real.sqrt (3 * (p : ℝ))) ^ 2 = 3 * (p : ℝ) := Real.sq_sqrt (by positivity)
    calc
      u ^ 8 = ((u ^ 2) ^ 2) ^ 2 := by ring
      _ = 3 * (p : ℝ) := by rw [h1, h2, h3]
  have hlog : Real.log (3 * (p : ℝ)) = 8 * Real.log u := by
    rw [← hu8, Real.log_pow]
    norm_num
  have hle : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu
  linarith

private lemma nat_log_two_le (p : ℕ) (hp : 1 ≤ p) :
    (Nat.log 2 (3 * p) : ℝ) ≤ 2 * Real.log (3 * (p : ℝ)) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 (3 * p) ≤ 3 * (p : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : 3 * p ≠ 0)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have h2 := log_two_gt_half
  have hnn : (0 : ℝ) ≤ (Nat.log 2 (3 * p) : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma polylog_le_sqrt_div_two (p : ℕ) (hp : 10 ^ 13 ≤ p) :
    ((Nat.log 2 (3 * p) : ℝ) + 1) * Real.log (3 * (p : ℝ)) ≤ Real.sqrt (p : ℝ) / 2 := by
  have hp1 : 1 ≤ p := by omega
  have hpR : (10 ^ 13 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlog_nn : 0 ≤ Real.log (3 * (p : ℝ)) := Real.log_nonneg (by linarith)
  have hlog_ge_one : 1 ≤ Real.log (3 * (p : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hnat := nat_log_two_le p hp1
  have hprod : ((Nat.log 2 (3 * p) : ℝ) + 1) * Real.log (3 * (p : ℝ)) ≤
      3 * (Real.log (3 * (p : ℝ))) ^ 2 := by nlinarith
  have h8 := log_three_mul_le p hp1
  set u := Real.sqrt (Real.sqrt (Real.sqrt (3 * (p : ℝ))))
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = Real.sqrt (Real.sqrt (3 * (p : ℝ))) := Real.sq_sqrt (by positivity)
  have hsq : 3 * (Real.log (3 * (p : ℝ))) ^ 2 ≤ 192 * Real.sqrt (Real.sqrt (3 * (p : ℝ))) := by
    have hlog2 : (Real.log (3 * (p : ℝ))) ^ 2 ≤ (8 * u) ^ 2 :=
      pow_le_pow_left₀ hlog_nn h8 2
    nlinarith [hu2]
  have hmain : 192 * Real.sqrt (Real.sqrt (3 * (p : ℝ))) ≤ Real.sqrt (p : ℝ) / 2 := by
    have h1 : (384 : ℝ) ^ 4 * (3 * (p : ℝ)) ≤ (p : ℝ) ^ 2 := by
      have hconst : (384 : ℝ) ^ 4 * 3 ≤ (10 ^ 13 : ℝ) := by norm_num
      nlinarith
    have h2 : (384 : ℝ) ^ 2 * Real.sqrt (3 * (p : ℝ)) ≤ (p : ℝ) := by
      have hsq2 : ((384 : ℝ) ^ 2 * Real.sqrt (3 * (p : ℝ))) ^ 2 ≤ (p : ℝ) ^ 2 := by
        calc
          ((384 : ℝ) ^ 2 * Real.sqrt (3 * (p : ℝ))) ^ 2
              = (384 : ℝ) ^ 4 * (Real.sqrt (3 * (p : ℝ))) ^ 2 := by ring
          _ = (384 : ℝ) ^ 4 * (3 * (p : ℝ)) := by rw [Real.sq_sqrt (by positivity)]
          _ ≤ (p : ℝ) ^ 2 := h1
      nlinarith [Real.sqrt_nonneg (3 * (p : ℝ))]
    have h3 : (384 : ℝ) * Real.sqrt (Real.sqrt (3 * (p : ℝ))) ≤ Real.sqrt (p : ℝ) := by
      have hsq3 : ((384 : ℝ) * Real.sqrt (Real.sqrt (3 * (p : ℝ)))) ^ 2 ≤ (Real.sqrt (p : ℝ)) ^ 2 := by
        calc
          ((384 : ℝ) * Real.sqrt (Real.sqrt (3 * (p : ℝ)))) ^ 2
              = (384 : ℝ) ^ 2 * (Real.sqrt (Real.sqrt (3 * (p : ℝ)))) ^ 2 := by ring
          _ = (384 : ℝ) ^ 2 * Real.sqrt (3 * (p : ℝ)) := by rw [Real.sq_sqrt (by positivity)]
          _ ≤ (p : ℝ) := h2
          _ = (Real.sqrt (p : ℝ)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      nlinarith [Real.sqrt_nonneg (Real.sqrt (3 * (p : ℝ))), Real.sqrt_nonneg (p : ℝ)]
    linarith
  linarith

end OMA_Andrica_R2_H2

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R2.H2 := by
  classical
  rw [OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R2.H2]
  filter_upwards [Filter.eventually_ge_atTop (10 ^ 13)] with n hn
  set p := n.nth Nat.Prime
  have hp_ge_n : n ≤ p := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n
  have hp : 10 ^ 13 ≤ p := hn.trans hp_ge_n
  have hp1 : 1 ≤ p := by omega
  let S := (Finset.Ioc p (p + 2 * p.sqrt)).filter (fun k => ¬ k.Prime)
  let T := S.filter (fun k => ArithmeticFunction.vonMangoldt k ≠ 0)
  have hsum_eq : ∑ k ∈ S, ArithmeticFunction.vonMangoldt k =
      ∑ k ∈ T, ArithmeticFunction.vonMangoldt k := by
    symm
    exact Finset.sum_filter_of_ne fun k _ hk => hk
  have hterm : ∀ k ∈ T, ArithmeticFunction.vonMangoldt k ≤ Real.log (3 * (p : ℝ)) := by
    intro k hk
    have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 1 ≤ k := by omega
      exact_mod_cast this
    have hk_le : (k : ℝ) ≤ 3 * (p : ℝ) := by
      have hsqrt_le : p.sqrt ≤ p := Nat.sqrt_le_self p
      have : k ≤ 3 * p := by omega
      exact_mod_cast this
    exact (ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_log hk_pos hk_le)
  have hcard : (T.card : ℝ) ≤ (Nat.log 2 (3 * p) : ℝ) + 1 := by
    exact_mod_cast OMA_Andrica_R2_H2.card_support_le_log p hp1
  have hlog_nn : 0 ≤ Real.log (3 * (p : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    linarith)
  calc
    ∑ k ∈ S, ArithmeticFunction.vonMangoldt k
        = ∑ k ∈ T, ArithmeticFunction.vonMangoldt k := hsum_eq
    _ ≤ ∑ _k ∈ T, Real.log (3 * (p : ℝ)) := Finset.sum_le_sum hterm
    _ = (T.card : ℝ) * Real.log (3 * (p : ℝ)) := by simp
    _ ≤ ((Nat.log 2 (3 * p) : ℝ) + 1) * Real.log (3 * (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard hlog_nn
    _ ≤ Real.sqrt (p : ℝ) / 2 := OMA_Andrica_R2_H2.polylog_le_sqrt_div_two p hp
