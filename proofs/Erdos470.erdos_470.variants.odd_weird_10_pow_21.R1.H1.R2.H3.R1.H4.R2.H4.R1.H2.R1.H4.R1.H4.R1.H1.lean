import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-!
# Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H1

We prove vacuously that no odd primitive abundant number `n < 10 ^ 21` has 9 distinct prime factors,
`3 ^ 17 ‖ n`, `¬ 5 ∣ n`, and `7 ∣ n`. Write `n = 3 ^ 17 * 7 ^ b * q` with `q` having 7 odd prime
factors `11 ≤ p1 < p2 < ... < p7` (none divisible by 3, 5, or 7), so `7 ^ b * q ≤ MAX_M = 7743524375139`.
Every proper prefix divisor is deficient, `n` is abundant, and `(n / 3)` is deficient.
Combining weighted AM-GM (`amgm_tail_bound`) from `(n / 3).Deficient`, the `B / A` jump, and the
tight leaf interval `[lhsPrev / dPrev + 1, B / A + 1]` at `rem = 1`, a 2014-node certified kernel
branch-and-bound refutes all candidates.
-/

namespace OMA.E470C9N5P7A17

open Finset

private abbrev sigma (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

private def P3 : ℕ := 129140163            -- 3 ^ 17
private def SIG3 : ℕ := 193710244          -- (3 ^ 18 - 1) / 2
private def P3_PREV : ℕ := 43046721        -- 3 ^ 16
private def SIG3_PREV : ℕ := 64570081      -- (3 ^ 17 - 1) / 2
private def MAX_M : ℕ := 7743524375139     -- (10 ^ 21 - 1) / 3 ^ 17

private def sigPow (p e : ℕ) : ℕ := ∑ i ∈ range (e + 1), p ^ i

private def listProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => p ^ e * listProd xs

private def listSig : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => sigPow p e * listSig xs

private def TailValid : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | nextP, (p, e) :: xs =>
    nextP ≤ p ∧ p.Prime ∧ Odd p ∧ 0 < e ∧ TailValid (p + 2) xs

private lemma sigma_eq_sum_divisors (n : ℕ) : sigma n = ∑ d ∈ n.divisors, d := by
  simp [sigma, ArithmeticFunction.sigma_apply]

private lemma sigma_abundant_iff {n : ℕ} : n.Abundant ↔ 2 * n < sigma n := by
  rw [Nat.Abundant, sigma_eq_sum_divisors, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma sigma_deficient_iff {n : ℕ} : n.Deficient ↔ sigma n < 2 * n := by
  rw [Nat.Deficient, sigma_eq_sum_divisors, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma sigma_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma (a * b) = sigma a * sigma b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma sigma_prime_pow_eq {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma (p ^ e) = sigPow p e := by
  simp [sigma, sigPow, ArithmeticFunction.sigma_apply_prime_pow hp]

private lemma sigPow_succ (p e : ℕ) : sigPow p (e + 1) = sigPow p e + p ^ (e + 1) := by
  simp [sigPow, Finset.sum_range_succ]

private lemma sigPow_one (p : ℕ) : sigPow p 1 = 1 + p := by
  simp [sigPow, Finset.sum_range_succ]

private lemma sigPow_ge_two_terms {p e : ℕ} (he : 1 ≤ e) :
    p ^ (e - 1) + p ^ e ≤ sigPow p e := by
  have heq : e = (e - 1) + 1 := by omega
  conv_rhs => rw [heq, sigPow_succ, ← heq]
  have h1 : p ^ (e - 1) ≤ sigPow p (e - 1) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  omega

private lemma sigPow_mul_pred (p e : ℕ) (hp : 1 ≤ p) :
    sigPow p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigPow]; omega
  | succ e ih =>
    rw [sigPow_succ, add_mul]
    have h1 : p ^ (e + 1) * (p - 1) + p ^ (e + 1) = p ^ (e + 2) := by
      have : p ^ (e + 1) * (p - 1 + 1) = p ^ (e + 2) := by
        rw [Nat.sub_add_cancel hp]; ring
      linarith
    linarith

private lemma two_mul_sigma_three_pow (a : ℕ) :
    2 * sigma (3 ^ a) + 1 = 3 ^ (a + 1) := by
  rw [sigma_prime_pow_eq (by decide : Nat.Prime 3)]
  have h := sigPow_mul_pred 3 a (by decide)
  linarith

private lemma sigma_three_pow_17 : sigma (3 ^ 17) = SIG3 := by
  have h := two_mul_sigma_three_pow 17
  have hval : 2 * SIG3 + 1 = 3 ^ 18 := by norm_num [SIG3]
  omega

private lemma sigma_three_pow_16 : sigma (3 ^ 16) = SIG3_PREV := by
  have h := two_mul_sigma_three_pow 16
  have hval : 2 * SIG3_PREV + 1 = 3 ^ 17 := by norm_num [SIG3_PREV]
  omega

private lemma sigPow_mul_pred_lt {p q e : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) :
    sigPow p e * (q - 1) < p ^ e * q := by
  have h1 := sigPow_mul_pred p e (by omega)
  have h2 : sigPow p e * (p - 1) < p ^ e * p := by rw [← pow_succ]; omega
  have h3 : (q - 1) * p ≤ q * (p - 1) := by
    have : (q - 1) * p + p = q * p := by rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    have : q * (p - 1) + q = q * p := by rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hp0 : 0 < p := by omega
  nlinarith

/- ### Weighted AM-GM tail bound from `(n / 3).Deficient` -/

private lemma one_add_sum_le_prod_one_add :
    ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x) → 1 + l.sum ≤ (l.map (fun x => 1 + x)).prod
  | [], _ => by simp
  | x :: xs, h => by
    have hx : 0 ≤ x := h x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, 0 ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have ih := one_add_sum_le_prod_one_add xs hxs
    have hsum : 0 ≤ xs.sum := List.sum_nonneg hxs
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    nlinarith

private lemma one_add_inv_prod_le_sig_div_prod :
    ∀ (xs : List (ℕ × ℕ)), (∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2) →
      (xs.map (fun x => (1 : ℝ) + 1 / (x.1 : ℝ))).prod ≤ (listSig xs : ℝ) / (listProd xs : ℝ)
  | [], _ => by simp [listSig, listProd]
  | (p, e) :: xs, h => by
    obtain ⟨hp, he⟩ := h (p, e) (List.mem_cons_self ..)
    dsimp only at hp he
    have hxs : ∀ y ∈ xs, 0 < y.1 ∧ 0 < y.2 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have ih := one_add_inv_prod_le_sig_div_prod xs hxs
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hpeR : (0 : ℝ) < (p ^ e : ℕ) := Nat.cast_pos.mpr (pow_pos hp e)
    have hstep : (1 : ℝ) + 1 / (p : ℝ) ≤ (sigPow p e : ℝ) / (p ^ e : ℕ) := by
      have hnat : p ^ e + p ^ (e - 1) ≤ sigPow p e := by
        have := sigPow_ge_two_terms (p := p) (e := e) he; omega
      have hmul : p ^ e * p + p ^ e ≤ sigPow p e * p := by
        have hpe_eq : p ^ (e - 1) * p = p ^ e := by rw [← pow_succ, Nat.sub_add_cancel he]
        calc p ^ e * p + p ^ e = (p ^ e + p ^ (e - 1)) * p := by rw [add_mul, hpe_eq]
          _ ≤ sigPow p e * p := Nat.mul_le_mul_right p hnat
      have hmulR : ((p ^ e : ℕ) : ℝ) * (p : ℝ) + ((p ^ e : ℕ) : ℝ) ≤ (sigPow p e : ℝ) * (p : ℝ) := by
        exact_mod_cast hmul
      rw [one_add_div hpR.ne', div_le_div_iff₀ hpR hpeR]
      linarith
    have hnonneg : 0 ≤ (xs.map (fun x => (1 : ℝ) + 1 / (x.1 : ℝ))).prod := by
      apply List.prod_nonneg
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨z, _, rfl⟩ := hy; positivity
    simp only [List.map_cons, List.prod_cons, listSig, listProd, Nat.cast_mul]
    rw [mul_div_mul_comm]
    exact mul_le_mul hstep ih hnonneg (by positivity)

private lemma list_prod_le_listProd :
    ∀ (xs : List (ℕ × ℕ)), (∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2) →
      (xs.map (fun x => x.1)).prod ≤ listProd xs
  | [], _ => by simp [listProd]
  | (p, e) :: xs, h => by
    obtain ⟨hp, he⟩ := h (p, e) (List.mem_cons_self ..)
    dsimp only at hp he
    have ih := list_prod_le_listProd xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.prod_cons, listProd]
    exact Nat.mul_le_mul (Nat.le_self_pow he.ne' p) ih

private lemma listProd_le_listSig :
    ∀ (xs : List (ℕ × ℕ)), (∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2) → listProd xs ≤ listSig xs
  | [], _ => by simp [listProd, listSig]
  | (p, e) :: xs, h => by
    obtain ⟨hp, he⟩ := h (p, e) (List.mem_cons_self ..)
    dsimp only at hp he
    have h1 := sigPow_ge_two_terms (p := p) (e := e) he
    have ih := listProd_le_listSig xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [listProd, listSig]
    exact Nat.mul_le_mul (by omega) ih

private lemma listProd_pos_of_pos :
    ∀ (xs : List (ℕ × ℕ)), (∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2) → 0 < listProd xs
  | [], _ => by simp [listProd]
  | (p, e) :: xs, h => by
    obtain ⟨hp, _⟩ := h (p, e) (List.mem_cons_self ..)
    dsimp only at hp
    simp only [listProd]
    exact Nat.mul_pos (pow_pos hp e) (listProd_pos_of_pos xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private lemma listProd_lt_listSig :
    ∀ {xs : List (ℕ × ℕ)}, xs ≠ [] → (∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2) → listProd xs < listSig xs
  | [], hne, _ => (hne rfl).elim
  | (p, e) :: xs, _, h => by
    obtain ⟨hp, he⟩ := h (p, e) (List.mem_cons_self ..)
    dsimp only at hp he
    have hxs : ∀ y ∈ xs, 0 < y.1 ∧ 0 < y.2 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hpe_lt : p ^ e < sigPow p e := by
      have h1 := sigPow_ge_two_terms (p := p) (e := e) he
      have h2 := pow_pos hp (e - 1)
      omega
    have hrest : listProd xs ≤ listSig xs := listProd_le_listSig xs hxs
    have hpos : 0 < listProd xs := listProd_pos_of_pos xs hxs
    simp only [listProd, listSig]
    calc p ^ e * listProd xs < sigPow p e * listProd xs := Nat.mul_lt_mul_of_pos_right hpe_lt hpos
      _ ≤ sigPow p e * listSig xs := Nat.mul_le_mul_left _ hrest

private lemma list_prod_inv_eq :
    ∀ (xs : List (ℕ × ℕ)),
      (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).prod = 1 / (((xs.map (fun x => x.1)).prod : ℕ) : ℝ)
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [list_prod_inv_eq xs]
    ring

private lemma amgm_tail_bound {curM curSig : ℕ} {xs : List (ℕ × ℕ)}
    (hcurM : 0 < curM) (hcurSig : 0 < curSig)
    (hne : xs ≠ [])
    (hpos : ∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2)
    (hprev : SIG3_PREV * (curSig * listSig xs) < 2 * P3_PREV * (curM * listProd xs))
    (hmax : curM * listProd xs ≤ MAX_M) :
    SIG3_PREV * curSig < 2 * P3_PREV * curM ∧
    curM * (xs.length * (SIG3_PREV * curSig)) ^ xs.length <
      (2 * P3_PREV * curM - SIG3_PREV * curSig) ^ xs.length * MAX_M := by
  have hP_pos : 0 < listProd xs := listProd_pos_of_pos xs hpos
  have hPS_lt : listProd xs < listSig xs := listProd_lt_listSig hne hpos
  set L := SIG3_PREV * curSig
  set R := 2 * P3_PREV * curM
  have hL_pos : 0 < L := Nat.mul_pos (by norm_num [SIG3_PREV]) hcurSig
  have hL_lt_R : L < R := by
    have h1 : L * listProd xs < L * listSig xs := Nat.mul_lt_mul_of_pos_left hPS_lt hL_pos
    have h2 : L * listSig xs < R * listProd xs := by
      calc L * listSig xs = SIG3_PREV * (curSig * listSig xs) := by dsimp [L]; ring
        _ < 2 * P3_PREV * (curM * listProd xs) := hprev
        _ = R * listProd xs := by dsimp [R]; ring
    exact Nat.lt_of_mul_lt_mul_right (h1.trans h2)
  refine ⟨hL_lt_R, ?_⟩
  set k := xs.length
  have hk_pos : 0 < k := List.length_pos_iff.mpr hne
  set d := R - L
  have hd_pos : 0 < d := by omega
  have hsum_lt : (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).sum < (d : ℝ) / (L : ℝ) := by
    have h1 := one_add_sum_le_prod_one_add (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))) (by
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨z, _, rfl⟩ := hy; positivity)
    rw [List.map_map] at h1
    have h2 := one_add_inv_prod_le_sig_div_prod xs hpos
    have h3 : (listSig xs : ℝ) / (listProd xs : ℝ) < (R : ℝ) / (L : ℝ) := by
      rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hP_pos) (Nat.cast_pos.mpr hL_pos)]
      have hnat : listSig xs * L < R * listProd xs := by
        calc listSig xs * L = SIG3_PREV * (curSig * listSig xs) := by dsimp [L]; ring
          _ < 2 * P3_PREV * (curM * listProd xs) := hprev
          _ = R * listProd xs := by dsimp [R]; ring
      exact_mod_cast hnat
    have hR_eq : (R : ℝ) = (L : ℝ) + (d : ℝ) := by exact_mod_cast (by omega : R = L + d)
    have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL_pos).ne'
    have hRL : (R : ℝ) / (L : ℝ) = 1 + (d : ℝ) / (L : ℝ) := by rw [hR_eq, add_div, div_self hL_ne]
    have hchain : 1 + (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).sum < 1 + (d : ℝ) / (L : ℝ) := by
      calc 1 + (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).sum
          ≤ (xs.map (fun x => (1 : ℝ) + 1 / (x.1 : ℝ))).prod := h1
        _ ≤ (listSig xs : ℝ) / (listProd xs : ℝ) := h2
        _ < (R : ℝ) / (L : ℝ) := h3
        _ = 1 + (d : ℝ) / (L : ℝ) := hRL
    linarith
  let f : Fin k → ℝ := fun i => (1 : ℝ) / ((xs.get i).1 : ℝ)
  have hf_nn : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ f i := fun i _ => by dsimp [f]; positivity
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ ((1 : ℝ) / (k : ℝ)) := fun _ _ => by positivity
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin k)), ((1 : ℝ) / (k : ℝ)) = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr hk_pos).ne'
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / (k : ℝ)) f hw_nn hw_sum hf_nn
  have hsum_fin : ∑ i : Fin k, f i = (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).sum := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_get (by simp [k]) (fun i h1 h2 => by simp [f])
  have hprod_fin : ∏ i : Fin k, f i = (1 : ℝ) / (((xs.map (fun x => x.1)).prod : ℕ) : ℝ) := by
    have h1 : ∏ i : Fin k, f i = (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).prod := by
      rw [← List.prod_ofFn]
      congr 1
      exact List.ext_get (by simp [k]) (fun i h1 h2 => by simp [f])
    rw [h1, list_prod_inv_eq]
  have hgm_pow : (∏ i : Fin k, f i ^ ((1 : ℝ) / (k : ℝ))) ^ k = ∏ i : Fin k, f i := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf_nn i (Finset.mem_univ i))]
    have : (1 : ℝ) / (k : ℝ) * (k : ℝ) = 1 := div_mul_cancel₀ 1 (Nat.cast_pos.mpr hk_pos).ne'
    rw [this, Real.rpow_one]
  have ham_lt : ∑ i : Fin k, (1 : ℝ) / (k : ℝ) * f i < (d : ℝ) / ((k : ℝ) * (L : ℝ)) := by
    rw [← Finset.mul_sum, hsum_fin]
    calc (1 : ℝ) / (k : ℝ) * (xs.map (fun x => (1 : ℝ) / (x.1 : ℝ))).sum
        < (1 : ℝ) / (k : ℝ) * ((d : ℝ) / (L : ℝ)) := mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = (d : ℝ) / ((k : ℝ) * (L : ℝ)) := by ring
  have hlt_pow : ∏ i : Fin k, f i < ((d : ℝ) / ((k : ℝ) * (L : ℝ))) ^ k := by
    rw [← hgm_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_lt hamgm ham_lt)
      (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hf_nn i (Finset.mem_univ i)) _)) hk_pos.ne'
  rw [hprod_fin, div_pow] at hlt_pow
  have hprod_pos : 0 < (xs.map (fun x => x.1)).prod := by
    apply List.prod_pos
    intro y hy; simp only [List.mem_map] at hy; obtain ⟨z, hz, rfl⟩ := hy; exact (hpos z hz).1
  have hden_pos : (0 : ℝ) < ((k : ℝ) * (L : ℝ)) ^ k := by positivity
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hprod_pos) hden_pos] at hlt_pow
  have hnat_core : (k * L) ^ k < d ^ k * (xs.map (fun x => x.1)).prod := by
    have hlt_cast : (((k * L) ^ k : ℕ) : ℝ) < ((d ^ k * (xs.map (fun x => x.1)).prod : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, one_mul] using hlt_pow
    exact_mod_cast hlt_cast
  have hnat_P : (k * L) ^ k < d ^ k * listProd xs :=
    lt_of_lt_of_le hnat_core (Nat.mul_le_mul_left _ (list_prod_le_listProd xs hpos))
  calc curM * (k * L) ^ k < curM * (d ^ k * listProd xs) := Nat.mul_lt_mul_of_pos_left hnat_P hcurM
    _ = d ^ k * (curM * listProd xs) := by ring
    _ ≤ d ^ k * MAX_M := Nat.mul_le_mul_left _ hmax

private lemma tailValid_pos :
    ∀ {b : ℕ} {xs : List (ℕ × ℕ)}, TailValid b xs → ∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2
  | _, [], _, _, hx => by simp at hx
  | _, (p, e) :: xs, ⟨_, hp, _, he, htail⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨hp.pos, he⟩
    · exact tailValid_pos htail x hx'

private lemma listProd_pos : ∀ {b : ℕ} {xs : List (ℕ × ℕ)}, TailValid b xs → 0 < listProd xs
  | _, [], _ => by simp [listProd]
  | _, (p, e) :: xs, ⟨_, hp, _, _, htail⟩ => by
    simp only [listProd]
    exact Nat.mul_pos (pow_pos hp.pos e) (listProd_pos htail)

private lemma tailValid_mono {a b : ℕ} {xs : List (ℕ × ℕ)} (hab : a ≤ b) (hv : TailValid b xs) :
    TailValid a xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨p, e⟩ := x
    exact ⟨hab.trans hv.1, hv.2⟩

private lemma not_dvd_listProd_of_lt :
    ∀ {b p : ℕ} {xs : List (ℕ × ℕ)}, TailValid b xs → p.Prime → p < b → ¬ p ∣ listProd xs
  | _, _, [], _, hp, _ => by simp [listProd]; exact hp.ne_one
  | _, p, (q, e) :: xs, ⟨hbq, hq, _, _, htail⟩, hp, hpb => by
    simp only [listProd]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h1); omega
    · exact not_dvd_listProd_of_lt htail hp (by omega) h2

private lemma sigma_listProd_eq_listSig :
    ∀ {b : ℕ} {xs : List (ℕ × ℕ)}, TailValid b xs → sigma (listProd xs) = listSig xs
  | _, [], _ => by simp [sigma, listProd, listSig]
  | _, (p, e) :: xs, ⟨_, hp, _, _, htail⟩ => by
    simp only [listProd, listSig]
    have hndvd : ¬ p ∣ listProd xs := not_dvd_listProd_of_lt htail hp (by omega)
    have hcop : Nat.Coprime (p ^ e) (listProd xs) :=
      (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
    rw [sigma_mul_of_coprime hcop, sigma_prime_pow_eq hp e, sigma_listProd_eq_listSig htail]

private lemma tailValid_append {b : ℕ} {xs ys : List (ℕ × ℕ)} (hv : TailValid b (xs ++ ys)) :
    TailValid b xs ∧ ∃ c, TailValid c ys := by
  induction xs generalizing b with
  | nil => exact ⟨trivial, b, hv⟩
  | cons x xs ih =>
    obtain ⟨p, e⟩ := x
    obtain ⟨h1, h2, h3, h4, htail⟩ := hv
    obtain ⟨hxs, c, hys⟩ := ih htail
    exact ⟨⟨h1, h2, h3, h4, hxs⟩, c, hys⟩

private lemma listProd_append (xs ys : List (ℕ × ℕ)) :
    listProd (xs ++ ys) = listProd xs * listProd ys := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs ih => obtain ⟨p, e⟩ := x; simp [listProd, ih, mul_assoc]

private lemma listSig_append (xs ys : List (ℕ × ℕ)) :
    listSig (xs ++ ys) = listSig xs * listSig ys := by
  induction xs with
  | nil => simp [listSig]
  | cons x xs ih => obtain ⟨p, e⟩ := x; simp [listSig, ih, mul_assoc]

private lemma listProd_gt_one {b : ℕ} {xs : List (ℕ × ℕ)} (hv : TailValid b xs) (hne : xs ≠ []) :
    1 < listProd xs := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x xs =>
    obtain ⟨p, e⟩ := x
    obtain ⟨_, hp, _, he, htail⟩ := hv
    have hpe : 1 < p ^ e := one_lt_pow₀ hp.one_lt he.ne'
    have hpos : 0 < listProd xs := listProd_pos htail
    simp only [listProd]
    nlinarith

private lemma tailValid_of_sorted :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)},
      (∀ x ∈ xs, nextP ≤ x.1) →
      (∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2) →
      xs.Pairwise (fun a b => a.1 < b.1) →
      TailValid nextP xs
  | _, [], _, _, _ => trivial
  | nextP, (p, e) :: xs, hge, hprop, hpw => by
    obtain ⟨hp, hodd, he⟩ := hprop (p, e) (List.mem_cons_self ..)
    obtain ⟨hhead, htail_pw⟩ := List.pairwise_cons.mp hpw
    refine ⟨hge (p, e) (List.mem_cons_self ..), hp, hodd, he, ?_⟩
    apply tailValid_of_sorted
    · intro x hx
      have hlt : p < x.1 := hhead x hx
      have hxo : Odd x.1 := (hprop x (List.mem_cons_of_mem _ hx)).2.1
      obtain ⟨k1, hk1⟩ := hodd; obtain ⟨k2, hk2⟩ := hxo; omega
    · intro x hx; exact hprop x (List.mem_cons_of_mem _ hx)
    · exact htail_pw

/- ### Certified kernel branch-and-bound checker -/

private def nextNo3 (p : ℕ) : ℕ := if p % 3 == 0 then p + 2 else p

private def tailMinProd (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let c := nextNo3 p
    c * tailMinProd (c + 2) k

private def tailUbNum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let c := nextNo3 p
    c * tailUbNum (c + 2) k

private def tailUbDen (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let c := nextNo3 p
    (c - 1) * tailUbDen (c + 2) k

private def quickOk (p : ℕ) : Bool :=
  p % 3 != 0 && p % 5 != 0 && p % 7 != 0

private lemma quickOk_of_prime_ge11 {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) :
    quickOk p = true := by
  unfold quickOk
  have hne : ∀ q, q.Prime → q ≠ p → p % q ≠ 0 := by
    intro q hq hqp hmod
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero hmod))
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨hne 3 (by decide) (by omega), hne 5 (by decide) (by omega)⟩, hne 7 (by decide) (by omega)⟩

private lemma nextNo3_le_of_prime {nextP p : ℕ} (hodd : Odd nextP) (hge5 : 5 ≤ nextP)
    (hnp : nextP ≤ p) (hp : p.Prime) (hp_odd : Odd p) : nextNo3 nextP ≤ p := by
  unfold nextNo3
  split_ifs with h3
  · simp only [beq_iff_eq] at h3
    have hne : p ≠ nextP := by
      rintro rfl
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero h3)
      omega
    obtain ⟨t1, ht1⟩ := hodd; obtain ⟨t2, ht2⟩ := hp_odd; omega
  · exact hnp

private lemma odd_nextNo3 {p : ℕ} (hodd : Odd p) : Odd (nextNo3 p) := by
  unfold nextNo3
  split_ifs
  · obtain ⟨t, rfl⟩ := hodd; exact ⟨t + 1, by ring⟩
  · exact hodd

private lemma tailMinProd_le_listProd :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)},
      Odd nextP → 5 ≤ nextP → TailValid nextP xs →
      tailMinProd nextP xs.length ≤ listProd xs
  | _, [], _, _, _ => by simp [tailMinProd, listProd]
  | nextP, (p, e) :: xs, hodd, h5, ⟨hnp, hp, hp_odd, he, htail⟩ => by
    simp only [List.length_cons, tailMinProd, listProd]
    have hc_le : nextNo3 nextP ≤ p := nextNo3_le_of_prime hodd h5 hnp hp hp_odd
    have hpe : nextNo3 nextP ≤ p ^ e := hc_le.trans (Nat.le_self_pow he.ne' p)
    have hc_odd : Odd (nextNo3 nextP + 2) := by
      obtain ⟨t, ht⟩ := odd_nextNo3 hodd; exact ⟨t + 1, by omega⟩
    have hc_ge5 : 5 ≤ nextNo3 nextP + 2 := by unfold nextNo3; split_ifs <;> omega
    have hrest : tailMinProd (nextNo3 nextP + 2) xs.length ≤ listProd xs :=
      tailMinProd_le_listProd hc_odd hc_ge5 (tailValid_mono (by omega) htail)
    exact Nat.mul_le_mul hpe hrest

private lemma tailUbDen_pos (a k : ℕ) (ha : 2 ≤ a) : 0 < tailUbDen a k := by
  induction k generalizing a with
  | zero => simp [tailUbDen]
  | succ k ih =>
    simp only [tailUbDen]
    have hc : 2 ≤ nextNo3 a := by unfold nextNo3; split_ifs <;> omega
    exact Nat.mul_pos (by omega) (ih (nextNo3 a + 2) (by omega))

private lemma tailUb_sound :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)},
      Odd nextP → 5 ≤ nextP → TailValid nextP xs →
      listSig xs * tailUbDen nextP xs.length ≤ listProd xs * tailUbNum nextP xs.length
  | _, [], _, _, _ => by simp [listSig, listProd, tailUbDen, tailUbNum]
  | nextP, (p, e) :: xs, hodd, h5, ⟨hnp, hp, hp_odd, he, htail⟩ => by
    simp only [List.length_cons, listSig, listProd, tailUbDen, tailUbNum]
    have hc_le : nextNo3 nextP ≤ p := nextNo3_le_of_prime hodd h5 hnp hp hp_odd
    have hc2 : 2 ≤ nextNo3 nextP := by unfold nextNo3; split_ifs <;> omega
    have h1 : sigPow p e * (nextNo3 nextP - 1) ≤ p ^ e * nextNo3 nextP :=
      (sigPow_mul_pred_lt hc2 hc_le).le
    have hc_odd : Odd (nextNo3 nextP + 2) := by
      obtain ⟨t, ht⟩ := odd_nextNo3 hodd; exact ⟨t + 1, by omega⟩
    have hc_ge5 : 5 ≤ nextNo3 nextP + 2 := by unfold nextNo3; split_ifs <;> omega
    have h2 : listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length ≤
        listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length :=
      tailUb_sound hc_odd hc_ge5 (tailValid_mono (by omega) htail)
    have hmul := Nat.mul_le_mul h1 h2
    calc sigPow p e * listSig xs * ((nextNo3 nextP - 1) * tailUbDen (nextNo3 nextP + 2) xs.length)
        = (sigPow p e * (nextNo3 nextP - 1)) * (listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length) := by ring
      _ ≤ (p ^ e * nextNo3 nextP) * (listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length) := hmul
      _ = p ^ e * listProd xs * (nextNo3 nextP * tailUbNum (nextNo3 nextP + 2) xs.length) := by ring

private lemma tailUb_strict :
    ∀ {nextP : ℕ} {xs : List (ℕ × ℕ)},
      Odd nextP → 5 ≤ nextP → TailValid nextP xs → xs ≠ [] →
      listSig xs * tailUbDen nextP xs.length < listProd xs * tailUbNum nextP xs.length
  | _, [], _, _, _, hne => (hne rfl).elim
  | nextP, (p, e) :: xs, hodd, h5, ⟨hnp, hp, hp_odd, he, htail⟩, _ => by
    simp only [List.length_cons, listSig, listProd, tailUbDen, tailUbNum]
    have hc_le : nextNo3 nextP ≤ p := nextNo3_le_of_prime hodd h5 hnp hp hp_odd
    have hc2 : 2 ≤ nextNo3 nextP := by unfold nextNo3; split_ifs <;> omega
    have h1 : sigPow p e * (nextNo3 nextP - 1) < p ^ e * nextNo3 nextP :=
      sigPow_mul_pred_lt hc2 hc_le
    have hc_odd : Odd (nextNo3 nextP + 2) := by
      obtain ⟨t, ht⟩ := odd_nextNo3 hodd; exact ⟨t + 1, by omega⟩
    have hc_ge5 : 5 ≤ nextNo3 nextP + 2 := by unfold nextNo3; split_ifs <;> omega
    have h2 : listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length ≤
        listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length :=
      tailUb_sound hc_odd hc_ge5 (tailValid_mono (by omega) htail)
    have hpos : 0 < listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length := by
      apply Nat.mul_pos (listProd_pos htail)
      have : ∀ a k, 2 ≤ a → 0 < tailUbNum a k := by
        intro a k
        induction k generalizing a with
        | zero => intro _; simp [tailUbNum]
        | succ k ih =>
          intro ha; simp only [tailUbNum]
          have hca : 2 ≤ nextNo3 a := by unfold nextNo3; split_ifs <;> omega
          exact Nat.mul_pos (by omega) (ih (nextNo3 a + 2) (by omega))
      exact this _ _ (by omega)
    have hmul : (sigPow p e * (nextNo3 nextP - 1)) * (listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length) <
        (p ^ e * nextNo3 nextP) * (listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length) := by
      calc (sigPow p e * (nextNo3 nextP - 1)) * (listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length)
          ≤ (sigPow p e * (nextNo3 nextP - 1)) * (listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length) :=
            Nat.mul_le_mul_left _ h2
        _ < (p ^ e * nextNo3 nextP) * (listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length) :=
            Nat.mul_lt_mul_of_pos_right h1 hpos
    calc sigPow p e * listSig xs * ((nextNo3 nextP - 1) * tailUbDen (nextNo3 nextP + 2) xs.length)
        = (sigPow p e * (nextNo3 nextP - 1)) * (listSig xs * tailUbDen (nextNo3 nextP + 2) xs.length) := by ring
      _ < (p ^ e * nextNo3 nextP) * (listProd xs * tailUbNum (nextNo3 nextP + 2) xs.length) := hmul
      _ = p ^ e * listProd xs * (nextNo3 nextP * tailUbNum (nextNo3 nextP + 2) xs.length) := by ring

private def checkAmgm (rem curM curSig : ℕ) : Bool :=
  let lhsPrev := SIG3_PREV * curSig
  let rhsPrev := 2 * P3_PREV * curM
  if rhsPrev <= lhsPrev then true
  else
    let dPrev := rhsPrev - lhsPrev
    if curM * (rem * lhsPrev) ^ rem < dPrev ^ rem * MAX_M then false else true

private def checkLeafPow (curM curSig p pe sp : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if curM * pe > MAX_M then true
    else
      let ok :=
        if 2 * P3 * (curM * pe) < SIG3 * (curSig * sp) then
          if SIG3_PREV * (curSig * sp) < 2 * P3_PREV * (curM * pe) then false else true
        else true
      ok && checkLeafPow curM curSig p (pe * p) (sp + pe * p) fuel

private def checkLeaf (curM curSig p pHi : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if p > pHi then true
    else if curM * p > MAX_M then true
    else
      let ok := if quickOk p then checkLeafPow curM curSig p p (1 + p) 8 else true
      ok && checkLeaf curM curSig (p + 2) pHi fuel

private def checkPow (rem p curM curSig pe sp : ℕ) (f : ℕ → ℕ → Bool) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if curM * pe * tailMinProd (p + 2) (rem - 1) > MAX_M then true
    else
      f (curM * pe) (curSig * sp) && checkPow rem p curM curSig (pe * p) (sp + pe * p) f fuel

private def checkLoop (rem p curM curSig lhs rhs : ℕ) (f : ℕ → ℕ → ℕ → Bool) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if curM * tailMinProd p rem > MAX_M then true
    else if lhs * tailUbNum p rem <= rhs * tailUbDen p rem then true
    else
      let ok := if quickOk p then checkPow rem p curM curSig p (1 + p) (f (p + 2)) 8 else true
      ok && checkLoop rem (p + 2) curM curSig lhs rhs f fuel

private def checkBox : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, pMin, curM, curSig =>
    let B := SIG3 * curSig
    let rhs := 2 * P3 * curM
    if rhs <= B then true
    else if checkAmgm 1 curM curSig then true
    else
      let A := rhs - B
      let lhsPrev := SIG3_PREV * curSig
      let dPrev := 2 * P3_PREV * curM - lhsPrev
      let pj := lhsPrev / dPrev + 1
      let pjOdd := if pj % 2 == 0 then pj + 1 else pj
      let pLo := max pMin pjOdd
      let pHi := B / A + 1
      checkLeaf curM curSig pLo pHi 4
  | rem + 2, pMin, curM, curSig =>
    let B := SIG3 * curSig
    let rhs := 2 * P3 * curM
    if rhs <= B then true
    else if checkAmgm (rem + 2) curM curSig then true
    else
      let A := rhs - B
      let pj := B / A + 1
      let pjOdd := if pj % 2 == 0 then pj + 1 else pj
      let pStart := max pMin pjOdd
      checkLoop (rem + 2) pStart curM curSig B rhs (fun np nm ns => checkBox (rem + 1) np nm ns) 50

private def checkSeven (f : ℕ → ℕ → Bool) (pe7 sp7 : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if pe7 * tailMinProd 11 7 > MAX_M then true
    else f pe7 sp7 && checkSeven f (pe7 * 7) (sp7 + pe7 * 7) fuel

private theorem checkAll_ok : checkSeven (checkBox 7 11) 7 8 8 = true := by decide +kernel

private lemma checkAmgm_eq_false {rem curM curSig : ℕ} {xs : List (ℕ × ℕ)}
    (hcurM : 0 < curM) (hcurSig : 0 < curSig)
    (hlen : xs.length = rem) (hne : xs ≠ [])
    (hpos : ∀ x ∈ xs, 0 < x.1 ∧ 0 < x.2)
    (hprev : SIG3_PREV * (curSig * listSig xs) < 2 * P3_PREV * (curM * listProd xs))
    (hmax : curM * listProd xs ≤ MAX_M) :
    checkAmgm rem curM curSig = false := by
  obtain ⟨hlt, hamgm⟩ := amgm_tail_bound hcurM hcurSig hne hpos hprev hmax
  rw [hlen] at hamgm
  unfold checkAmgm
  have h1 : ¬ (2 * P3_PREV * curM ≤ SIG3_PREV * curSig) := Nat.not_le_of_gt hlt
  simp only [h1, ite_false, hamgm, ite_true]

private lemma pJump_le_head_gen {P S curM curSig p e : ℕ}
    (hp_odd : Odd p) (he : 0 < e)
    (hpref0 : S * curSig < 2 * P * curM)
    (hpref1 : S * (curSig * sigPow p e) < 2 * P * (curM * p ^ e)) :
    let B := S * curSig
    let A := 2 * P * curM - B
    let pj := B / A + 1
    (if pj % 2 == 0 then pj + 1 else pj) ≤ p ∧
    Odd (if pj % 2 == 0 then pj + 1 else pj) := by
  set B := S * curSig
  set A := 2 * P * curM - B
  have hA_pos : 0 < A := by omega
  have hAB : A + B = 2 * P * curM := by omega
  have htwo := sigPow_ge_two_terms (p := p) (e := e) he
  have h1 : B * (p ^ (e - 1) + p ^ e) < (A + B) * p ^ e := by
    have hmul : B * (p ^ (e - 1) + p ^ e) ≤ B * sigPow p e := Nat.mul_le_mul_left B htwo
    have hl : B * sigPow p e = S * (curSig * sigPow p e) := by dsimp [B]; ring
    have hr : (A + B) * p ^ e = 2 * P * (curM * p ^ e) := by rw [hAB]; ring
    omega
  have h2 : B * p ^ (e - 1) < A * p ^ e := by
    have : B * (p ^ (e - 1) + p ^ e) = B * p ^ (e - 1) + B * p ^ e := by ring
    have : (A + B) * p ^ e = A * p ^ e + B * p ^ e := by ring
    omega
  have hpe : p ^ e = p * p ^ (e - 1) := by
    have : e = (e - 1) + 1 := by omega
    conv_lhs => rw [this]; rw [pow_succ, mul_comm]
  rw [hpe] at h2
  have h4 : B < A * p := Nat.lt_of_mul_lt_mul_right (by simpa [mul_assoc] using h2)
  have h5 : B / A + 1 ≤ p := by
    have := (Nat.div_lt_iff_lt_mul hA_pos).mpr (by rw [mul_comm]; exact h4)
    omega
  change (if ((B / A + 1) % 2 == 0) = true then (B / A + 1) + 1 else (B / A + 1)) ≤ p ∧
    Odd (if ((B / A + 1) % 2 == 0) = true then (B / A + 1) + 1 else (B / A + 1))
  split_ifs with hev
  · simp only [beq_iff_eq] at hev
    obtain ⟨t, ht⟩ := hp_odd
    exact ⟨by omega, ⟨(B / A + 1) / 2, by omega⟩⟩
  · simp only [beq_iff_eq] at hev
    exact ⟨h5, ⟨(B / A + 1) / 2, by omega⟩⟩

private lemma leaf_p_le_pHi {curM curSig p e : ℕ}
    (hp2 : 2 ≤ p) (hpref0 : SIG3 * curSig < 2 * P3 * curM)
    (hab : 2 * P3 * (curM * p ^ e) < SIG3 * (curSig * sigPow p e)) :
    p ≤ (SIG3 * curSig) / (2 * P3 * curM - SIG3 * curSig) + 1 := by
  set B := SIG3 * curSig
  set A := 2 * P3 * curM - B
  have hA_pos : 0 < A := by omega
  have hAB : A + B = 2 * P3 * curM := by omega
  have hpred : sigPow p e * (p - 1) < p ^ e * p := sigPow_mul_pred_lt hp2 (le_refl p)
  have h1 : (A + B) * p ^ e * (p - 1) < B * sigPow p e * (p - 1) := by
    have hl : (A + B) * p ^ e = 2 * P3 * (curM * p ^ e) := by rw [hAB]; ring
    have hr : B * sigPow p e = SIG3 * (curSig * sigPow p e) := by dsimp [B]; ring
    rw [hl, hr]
    exact Nat.mul_lt_mul_of_pos_right hab (by omega)
  have h2 : B * (sigPow p e * (p - 1)) ≤ B * (p ^ e * p) := Nat.mul_le_mul_left B hpred.le
  have h3 : p ^ e * ((A + B) * (p - 1)) < p ^ e * (B * p) := by
    calc p ^ e * ((A + B) * (p - 1)) = (A + B) * p ^ e * (p - 1) := by ring
      _ < B * sigPow p e * (p - 1) := h1
      _ = B * (sigPow p e * (p - 1)) := by ring
      _ ≤ B * (p ^ e * p) := h2
      _ = p ^ e * (B * p) := by ring
  have h4 : (A + B) * (p - 1) < B * p := Nat.lt_of_mul_lt_mul_left h3
  have h5 : A * (p - 1) < B := by
    have : B * (p - 1) + B = B * p := by rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    have : (A + B) * (p - 1) = A * (p - 1) + B * (p - 1) := by ring
    omega
  have h6 : p - 1 ≤ B / A := (Nat.le_div_iff_mul_le hA_pos).mpr (by rw [mul_comm]; omega)
  omega

private lemma checkLeafPow_sound {curM curSig p e : ℕ}
    (hp1 : 1 ≤ p) (hmax : curM * p ^ e ≤ MAX_M)
    (hab : 2 * P3 * (curM * p ^ e) < SIG3 * (curSig * sigPow p e))
    (hprev : SIG3_PREV * (curSig * sigPow p e) < 2 * P3_PREV * (curM * p ^ e)) :
    ∀ fuel j, 1 ≤ j → j ≤ e →
      checkLeafPow curM curSig p (p ^ j) (sigPow p j) fuel = true → False
  | 0, _, _, _, hchk => by simp [checkLeafPow] at hchk
  | fuel + 1, j, hj1, hje, hchk => by
    unfold checkLeafPow at hchk
    have hpow_le : p ^ j ≤ p ^ e := Nat.pow_le_pow_right hp1 hje
    have hle : curM * p ^ j ≤ MAX_M := (Nat.mul_le_mul_left curM hpow_le).trans hmax
    have hnot : ¬ (curM * p ^ j > MAX_M) := by omega
    simp only [hnot, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hjeq : j = e
    · subst hjeq
      simp only [hab, hprev, ite_true, Bool.false_eq_true] at hok
    · have hnext_pe : p ^ j * p = p ^ (j + 1) := by rw [pow_succ]
      have hnext_sp : sigPow p j + p ^ j * p = sigPow p (j + 1) := by
        rw [hnext_pe, sigPow_succ]
      rw [hnext_sp, hnext_pe] at hrec
      exact checkLeafPow_sound hp1 hmax hab hprev fuel (j + 1) (by omega) (by omega) hrec

private lemma checkLeaf_sound {curM curSig p e pHi : ℕ}
    (hp_pr : p.Prime) (hp11 : 11 ≤ p) (hp_odd : Odd p) (he : 0 < e) (hp_hi : p ≤ pHi)
    (hmax : curM * p ^ e ≤ MAX_M)
    (hab : 2 * P3 * (curM * p ^ e) < SIG3 * (curSig * sigPow p e))
    (hprev : SIG3_PREV * (curSig * sigPow p e) < 2 * P3_PREV * (curM * p ^ e)) :
    ∀ fuel q, Odd q → q ≤ p → checkLeaf curM curSig q pHi fuel = true → False
  | 0, _, _, _, hchk => by simp [checkLeaf] at hchk
  | fuel + 1, q, hq_odd, hqp, hchk => by
    unfold checkLeaf at hchk
    have hnot1 : ¬ (q > pHi) := by omega
    have hq_le : curM * q ≤ MAX_M :=
      (Nat.mul_le_mul_left curM (hqp.trans (Nat.le_self_pow he.ne' p))).trans hmax
    have hnot2 : ¬ (curM * q > MAX_M) := by omega
    simp only [hnot1, hnot2, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hqp_eq : q = p
    · subst hqp_eq
      have hqk : quickOk q = true := quickOk_of_prime_ge11 hp_pr hp11
      simp only [hqk, ite_true] at hok
      have hchk_pow : checkLeafPow curM curSig q (q ^ 1) (sigPow q 1) 8 = true := by
        simpa [pow_one, sigPow_one] using hok
      exact checkLeafPow_sound hp_pr.pos hmax hab hprev 8 1 (by decide) he hchk_pow
    · have hq2_le : q + 2 ≤ p := by obtain ⟨t1, ht1⟩ := hq_odd; obtain ⟨t2, ht2⟩ := hp_odd; omega
      have hq2_odd : Odd (q + 2) := by obtain ⟨t1, rfl⟩ := hq_odd; exact ⟨t1 + 1, by ring⟩
      exact checkLeaf_sound hp_pr hp11 hp_odd he hp_hi hmax hab hprev fuel (q + 2) hq2_odd hq2_le hrec

private lemma checkPow_sound {rem p curM curSig e : ℕ} {f : ℕ → ℕ → Bool}
    {xs : List (ℕ × ℕ)}
    (hp1 : 1 ≤ p) (hp_odd : Odd p) (hp5 : 5 ≤ p)
    (hlen : xs.length = rem - 1) (htv : TailValid (p + 2) xs)
    (hmax : curM * p ^ e * listProd xs ≤ MAX_M)
    (hf : f (curM * p ^ e) (curSig * sigPow p e) = true → False) :
    ∀ fuel j, 1 ≤ j → j ≤ e →
      checkPow rem p curM curSig (p ^ j) (sigPow p j) f fuel = true → False
  | 0, _, _, _, hchk => by simp [checkPow] at hchk
  | fuel + 1, j, hj1, hje, hchk => by
    unfold checkPow at hchk
    have hpow_le : p ^ j ≤ p ^ e := Nat.pow_le_pow_right hp1 hje
    have hmin : tailMinProd (p + 2) (rem - 1) ≤ listProd xs := by
      rw [← hlen]
      have hodd2 : Odd (p + 2) := by obtain ⟨t, rfl⟩ := hp_odd; exact ⟨t + 1, by ring⟩
      exact tailMinProd_le_listProd hodd2 (by omega) htv
    have hle : curM * p ^ j * tailMinProd (p + 2) (rem - 1) ≤ MAX_M :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left curM hpow_le) hmin).trans hmax
    have hnot : ¬ (curM * p ^ j * tailMinProd (p + 2) (rem - 1) > MAX_M) := by omega
    simp only [hnot, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hjeq : j = e
    · subst hjeq; exact hf hok
    · have hnext_pe : p ^ j * p = p ^ (j + 1) := by rw [pow_succ]
      have hnext_sp : sigPow p j + p ^ j * p = sigPow p (j + 1) := by
        rw [hnext_pe, sigPow_succ]
      rw [hnext_sp, hnext_pe] at hrec
      exact checkPow_sound hp1 hp_odd hp5 hlen htv hmax hf fuel (j + 1) (by omega) (by omega) hrec

private lemma checkLoop_sound {rem curM curSig p e : ℕ} {xs : List (ℕ × ℕ)}
    {f : ℕ → ℕ → ℕ → Bool}
    (hrem : 1 ≤ rem) (hlen : xs.length = rem - 1)
    (hp_pr : p.Prime) (hp11 : 11 ≤ p) (hp_odd : Odd p) (he : 0 < e)
    (htv : TailValid (p + 2) xs)
    (hmax : curM * (p ^ e * listProd xs) ≤ MAX_M)
    (hab : 2 * P3 * (curM * (p ^ e * listProd xs)) < SIG3 * (curSig * (sigPow p e * listSig xs)))
    (hf : f (p + 2) (curM * p ^ e) (curSig * sigPow p e) = true → False) :
    ∀ fuel q, Odd q → 5 ≤ q → q ≤ p →
      checkLoop rem q curM curSig (SIG3 * curSig) (2 * P3 * curM) f fuel = true → False
  | 0, _, _, _, _, hchk => by simp [checkLoop] at hchk
  | fuel + 1, q, hq_odd, hq5, hqp, hchk => by
    unfold checkLoop at hchk
    have htv_q : TailValid q ((p, e) :: xs) := ⟨hqp, hp_pr, hp_odd, he, htv⟩
    have hlen_full : ((p, e) :: xs).length = rem := by simp [hlen]; omega
    have hmin_le : tailMinProd q rem ≤ p ^ e * listProd xs := by
      rw [← hlen_full]; exact tailMinProd_le_listProd hq_odd hq5 htv_q
    have hle : curM * tailMinProd q rem ≤ MAX_M := (Nat.mul_le_mul_left curM hmin_le).trans hmax
    have hnot1 : ¬ (curM * tailMinProd q rem > MAX_M) := by omega
    have hub : (sigPow p e * listSig xs) * tailUbDen q rem <
        (p ^ e * listProd xs) * tailUbNum q rem := by
      rw [← hlen_full]; exact tailUb_strict hq_odd hq5 htv_q (by simp)
    have hub_gt : (2 * P3 * curM) * tailUbDen q rem < (SIG3 * curSig) * tailUbNum q rem := by
      have hden_pos : 0 < tailUbDen q rem := tailUbDen_pos q rem (by omega)
      have h1 : (2 * P3 * curM) * (p ^ e * listProd xs) * tailUbDen q rem <
          (SIG3 * curSig) * (sigPow p e * listSig xs) * tailUbDen q rem := by
        have : 2 * P3 * (curM * (p ^ e * listProd xs)) = (2 * P3 * curM) * (p ^ e * listProd xs) := by ring
        have : SIG3 * (curSig * (sigPow p e * listSig xs)) = (SIG3 * curSig) * (sigPow p e * listSig xs) := by ring
        nlinarith
      have h2 : (SIG3 * curSig) * ((sigPow p e * listSig xs) * tailUbDen q rem) ≤
          (SIG3 * curSig) * ((p ^ e * listProd xs) * tailUbNum q rem) :=
        Nat.mul_le_mul_left _ hub.le
      have h3 : (p ^ e * listProd xs) * ((2 * P3 * curM) * tailUbDen q rem) <
          (p ^ e * listProd xs) * ((SIG3 * curSig) * tailUbNum q rem) := by
        calc (p ^ e * listProd xs) * ((2 * P3 * curM) * tailUbDen q rem)
            = (2 * P3 * curM) * (p ^ e * listProd xs) * tailUbDen q rem := by ring
          _ < (SIG3 * curSig) * (sigPow p e * listSig xs) * tailUbDen q rem := h1
          _ = (SIG3 * curSig) * ((sigPow p e * listSig xs) * tailUbDen q rem) := by ring
          _ ≤ (SIG3 * curSig) * ((p ^ e * listProd xs) * tailUbNum q rem) := h2
          _ = (p ^ e * listProd xs) * ((SIG3 * curSig) * tailUbNum q rem) := by ring
      exact Nat.lt_of_mul_lt_mul_left h3
    have hnot2 : ¬ ((SIG3 * curSig) * tailUbNum q rem ≤ (2 * P3 * curM) * tailUbDen q rem) := by omega
    simp only [hnot1, hnot2, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hqp_eq : q = p
    · subst hqp_eq
      have hqk : quickOk q = true := quickOk_of_prime_ge11 hp_pr hp11
      simp only [hqk, ite_true] at hok
      have hchk_pow : checkPow rem q curM curSig (q ^ 1) (sigPow q 1) (f (q + 2)) 8 = true := by
        simpa [pow_one, sigPow_one] using hok
      have hmax' : curM * q ^ e * listProd xs ≤ MAX_M := by rwa [mul_assoc]
      exact checkPow_sound hp_pr.pos hp_odd (by omega) hlen htv hmax' hf 8 1 (by decide) he hchk_pow
    · have hq2_le : q + 2 ≤ p := by obtain ⟨t1, ht1⟩ := hq_odd; obtain ⟨t2, ht2⟩ := hp_odd; omega
      have hq2_odd : Odd (q + 2) := by obtain ⟨t1, rfl⟩ := hq_odd; exact ⟨t1 + 1, by ring⟩
      exact checkLoop_sound hrem hlen hp_pr hp11 hp_odd he htv hmax hab hf
        fuel (q + 2) hq2_odd (by omega) hq2_le hrec

private lemma checkBox_sound :
    ∀ rem pMin curM curSig (xs : List (ℕ × ℕ)),
      checkBox rem pMin curM curSig = true →
      0 < curM → 0 < curSig → Odd pMin → 11 ≤ pMin → xs.length = rem → TailValid pMin xs →
      curM * listProd xs ≤ MAX_M →
      SIG3_PREV * (curSig * listSig xs) < 2 * P3_PREV * (curM * listProd xs) →
      2 * P3 * (curM * listProd xs) < SIG3 * (curSig * listSig xs) →
      (∀ pref suf, xs = pref ++ suf → suf ≠ [] →
        SIG3 * (curSig * listSig pref) < 2 * P3 * (curM * listProd pref)) →
      False
  | 0, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _ => by simp [checkBox] at hchk
  | 1, pMin, curM, curSig, xs, hchk, hcm_pos, hcs_pos, hodd, h11, hlen, htv, hmax, hprev, hab, hpref_all => by
    rcases xs with _ | ⟨⟨p, e⟩, _ | _⟩
    · simp at hlen
    · have hamgm_f : checkAmgm 1 curM curSig = false :=
        checkAmgm_eq_false hcm_pos hcs_pos hlen (by simp) (tailValid_pos htv) hprev hmax
      obtain ⟨hprev0, _⟩ := amgm_tail_bound hcm_pos hcs_pos (by simp) (tailValid_pos htv) hprev hmax
      obtain ⟨hp_ge, hp_pr, hp_odd, he_pos, _⟩ := htv
      have hpref0 : SIG3 * curSig < 2 * P3 * curM := by
        have h := hpref_all [] [(p, e)] rfl (by simp)
        simpa [listProd, listSig] using h
      simp only [listProd, listSig, mul_one] at hmax hprev hab
      have hnot_rhs : ¬ (2 * P3 * curM ≤ SIG3 * curSig) := by omega
      obtain ⟨hpj_le, hpj_odd⟩ := pJump_le_head_gen (P := P3_PREV) (S := SIG3_PREV) hp_odd he_pos hprev0 hprev
      set lhsPrev := SIG3_PREV * curSig
      set dPrev := 2 * P3_PREV * curM - lhsPrev
      set pj := lhsPrev / dPrev + 1
      set pjOdd := if pj % 2 == 0 then pj + 1 else pj
      set pLo := max pMin pjOdd
      have hpLo_le : pLo ≤ p := max_le hp_ge hpj_le
      have hpLo_odd : Odd pLo := by
        dsimp [pLo]
        rcases le_total pMin pjOdd with hle | hle
        · rw [max_eq_right hle]; exact hpj_odd
        · rw [max_eq_left hle]; exact hodd
      have hp_hi : p ≤ (SIG3 * curSig) / (2 * P3 * curM - SIG3 * curSig) + 1 :=
        leaf_p_le_pHi (by omega) hpref0 hab
      unfold checkBox at hchk
      change (if 2 * P3 * curM ≤ SIG3 * curSig then true
        else if checkAmgm 1 curM curSig = true then true
        else checkLeaf curM curSig pLo ((SIG3 * curSig) / (2 * P3 * curM - SIG3 * curSig) + 1) 4) = true at hchk
      simp only [hnot_rhs, hamgm_f, Bool.false_eq_true, ite_false] at hchk
      exact checkLeaf_sound hp_pr (by omega) hp_odd he_pos hp_hi hmax hab hprev 4 pLo hpLo_odd hpLo_le hchk
    · simp at hlen
  | rem + 2, pMin, curM, curSig, xs, hchk, hcm_pos, hcs_pos, hodd, h11, hlen, htv, hmax, hprev, hab, hpref_all => by
    rcases xs with _ | ⟨⟨p, e⟩, ys⟩
    · simp at hlen
    · have hamgm_f : checkAmgm (rem + 2) curM curSig = false :=
        checkAmgm_eq_false hcm_pos hcs_pos hlen (by simp) (tailValid_pos htv) hprev hmax
      obtain ⟨hp_ge, hp_pr, hp_odd, he_pos, htv_ys⟩ := htv
      have hys_len : ys.length = rem + 1 := by simp at hlen; omega
      have hys_ne : ys ≠ [] := by intro h; simp [h] at hys_len
      have hpref0 : SIG3 * curSig < 2 * P3 * curM := by
        have h := hpref_all [] ((p, e) :: ys) rfl (by simp)
        simpa [listProd, listSig] using h
      have hpref1 : SIG3 * (curSig * sigPow p e) < 2 * P3 * (curM * p ^ e) := by
        have h := hpref_all [(p, e)] ys rfl hys_ne
        simpa [listProd, listSig] using h
      have hnot_rhs : ¬ (2 * P3 * curM ≤ SIG3 * curSig) := by omega
      obtain ⟨hpj_le, hpj_odd⟩ := pJump_le_head_gen (P := P3) (S := SIG3) hp_odd he_pos hpref0 hpref1
      set B := SIG3 * curSig
      set rhs := 2 * P3 * curM
      set A := rhs - B
      set pj := B / A + 1
      set pjOdd := if pj % 2 == 0 then pj + 1 else pj
      set pStart := max pMin pjOdd
      have hpStart_le : pStart ≤ p := max_le hp_ge hpj_le
      have hpStart_odd : Odd pStart := by
        dsimp [pStart]
        rcases le_total pMin pjOdd with hle | hle
        · rw [max_eq_right hle]; exact hpj_odd
        · rw [max_eq_left hle]; exact hodd
      have hpStart_11 : 11 ≤ pStart := le_max_left _ _ |>.trans' h11
      unfold checkBox at hchk
      change (if rhs ≤ B then true
        else if checkAmgm (rem + 2) curM curSig = true then true
        else checkLoop (rem + 2) pStart curM curSig B rhs (fun np nm ns => checkBox (rem + 1) np nm ns) 50) = true at hchk
      simp only [hnot_rhs, hamgm_f, Bool.false_eq_true, ite_false] at hchk
      refine checkLoop_sound (by omega) (by omega) hp_pr (by omega) hp_odd he_pos htv_ys
        hmax hab ?_ 50 pStart hpStart_odd (by omega) hpStart_le hchk
      intro hsub_chk
      have hodd2 : Odd (p + 2) := by obtain ⟨t, rfl⟩ := hp_odd; exact ⟨t + 1, by ring⟩
      have hnm_pos : 0 < curM * p ^ e := Nat.mul_pos hcm_pos (pow_pos hp_pr.pos e)
      have hns_pos : 0 < curSig * sigPow p e := by
        have : 0 < sigPow p e := by
          have h1 := sigPow_ge_two_terms (p := p) (e := e) he_pos
          have h2 := pow_pos hp_pr.pos e
          omega
        exact Nat.mul_pos hcs_pos this
      have hmax' : curM * p ^ e * listProd ys ≤ MAX_M := by simpa [listProd, mul_assoc] using hmax
      have hprev' : SIG3_PREV * (curSig * sigPow p e * listSig ys) < 2 * P3_PREV * (curM * p ^ e * listProd ys) := by
        simpa [listProd, listSig, mul_assoc] using hprev
      have hab' : 2 * P3 * (curM * p ^ e * listProd ys) < SIG3 * (curSig * sigPow p e * listSig ys) := by
        simpa [listProd, listSig, mul_assoc] using hab
      refine checkBox_sound (rem + 1) (p + 2) (curM * p ^ e) (curSig * sigPow p e) ys
        hsub_chk hnm_pos hns_pos hodd2 (by omega) hys_len htv_ys hmax' hprev' hab' ?_
      intro pref suf hsplit hsuf
      have h := hpref_all ((p, e) :: pref) suf (by simp [hsplit]) hsuf
      simpa [listProd, listSig, mul_assoc] using h

private lemma checkSeven_sound {f : ℕ → ℕ → Bool} {b : ℕ} {xs : List (ℕ × ℕ)}
    (hlen : xs.length = 7) (htv : TailValid 11 xs)
    (hmax : 7 ^ b * listProd xs ≤ MAX_M)
    (hf : f (7 ^ b) (sigPow 7 b) = true → False) :
    ∀ fuel k, 1 ≤ k → k ≤ b →
      checkSeven f (7 ^ k) (sigPow 7 k) fuel = true → False
  | 0, _, _, _, hchk => by simp [checkSeven] at hchk
  | fuel + 1, k, hk1, hkb, hchk => by
    unfold checkSeven at hchk
    have hpow_le : 7 ^ k ≤ 7 ^ b := Nat.pow_le_pow_right (by decide) hkb
    have hmin : tailMinProd 11 7 ≤ listProd xs := by
      rw [← hlen]; exact tailMinProd_le_listProd ⟨5, rfl⟩ (by decide) htv
    have hle : 7 ^ k * tailMinProd 11 7 ≤ MAX_M := (Nat.mul_le_mul hpow_le hmin).trans hmax
    have hnot : ¬ (7 ^ k * tailMinProd 11 7 > MAX_M) := by omega
    simp only [hnot, ite_false, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hok, hrec⟩
    by_cases hkeq : k = b
    · subst hkeq; exact hf hok
    · have hpe_next : 7 ^ k * 7 = 7 ^ (k + 1) := by rw [pow_succ]
      have hsp_next : sigPow 7 k + 7 ^ k * 7 = sigPow 7 (k + 1) := by
        rw [hpe_next, sigPow_succ]
      rw [hsp_next, hpe_next] at hrec
      exact checkSeven_sound hlen htv hmax hf fuel (k + 1) (by omega) (by omega) hrec

theorem main_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro n hn_lt hodd habund hdef h3dvd hcard h5ndvd h7dvd ha17
  exfalso
  have hn_pos : 0 < n := hodd.pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  set a := n.factorization 3 with ha_def
  set m := n / 3 ^ a with hm_def
  have h3a_dvd : 3 ^ a ∣ n := Nat.ordProj_dvd n 3
  have hnm : n = 3 ^ a * m := (Nat.mul_div_cancel' h3a_dvd).symm
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0; rw [hm0, mul_zero] at hnm; exact hn_ne hnm
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hm_not3 : ¬ 3 ∣ m := Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) hn_ne
  have hcop3m : Nat.Coprime (3 ^ a) m :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hm_not3).pow_left a
  have hm_odd : Odd m := hodd.of_dvd_nat ⟨3 ^ a, by rw [mul_comm]; exact hnm⟩
  have h5m : ¬ 5 ∣ m := fun h => h5ndvd (h.trans ⟨3 ^ a, by rw [mul_comm]; exact hnm⟩)
  have h7m : 7 ∣ m := by
    have hcop73 : Nat.Coprime 7 (3 ^ a) :=
      ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow_right a
    rw [hnm] at h7dvd
    exact hcop73.dvd_mul_left.mp h7dvd
  have h3a_eq : 3 ^ a = P3 := by rw [ha17]; norm_num [P3]
  have h3am_eq : 3 ^ (a - 1) = P3_PREV := by rw [ha17]; norm_num [P3_PREV]
  have hsig3a_eq : sigma (3 ^ a) = SIG3 := by rw [ha17]; exact sigma_three_pow_17
  have hsig3am_eq : sigma (3 ^ (a - 1)) = SIG3_PREV := by rw [ha17]; exact sigma_three_pow_16
  have hm_le : m ≤ MAX_M := by
    by_contra hgt
    have hval : 10 ^ 21 ≤ P3 * (MAX_M + 1) := by norm_num [P3, MAX_M]
    have h1 : P3 * (MAX_M + 1) ≤ P3 * m := Nat.mul_le_mul_left _ (Nat.lt_of_not_ge hgt)
    have h2 : 10 ^ 21 ≤ n := by rw [hnm, h3a_eq]; exact hval.trans h1
    exact not_le_of_gt hn_lt h2
  have hm_pf : m.primeFactors = n.primeFactors.erase 3 := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hpm, _⟩
      refine ⟨?_, hp, hpm.trans ⟨3 ^ a, by rw [mul_comm]; exact hnm⟩, hn_ne⟩
      rintro rfl; exact hm_not3 hpm
    · rintro ⟨hp3, hp, hpn, _⟩
      refine ⟨hp, ?_, hm_ne⟩
      rw [hnm] at hpn
      have hcop3p : Nat.Coprime p (3 ^ a) :=
        ((Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr hp3).pow_right a
      exact hcop3p.dvd_mul_left.mp hpn
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3dvd, hn_ne⟩
  have hm_card : m.primeFactors.card = 8 := by rw [hm_pf, Finset.card_erase_of_mem h3_mem, hcard]
  set b := m.factorization 7 with hb_def
  set q := m / 7 ^ b with hq_def
  have h7b_dvd : 7 ^ b ∣ m := Nat.ordProj_dvd m 7
  have hmq : m = 7 ^ b * q := (Nat.mul_div_cancel' h7b_dvd).symm
  have hb_pos : 1 ≤ b := (by decide : Nat.Prime 7).factorization_pos_of_dvd hm_ne h7m
  have hq_pos : 0 < q := by
    by_contra h0; have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0; rw [hq0, mul_zero] at hmq; exact hm_ne hmq
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hq_not7 : ¬ 7 ∣ q := Nat.not_dvd_ordCompl (by decide : Nat.Prime 7) hm_ne
  have hq_not3 : ¬ 3 ∣ q := fun h => hm_not3 (h.trans ⟨7 ^ b, by rw [mul_comm]; exact hmq⟩)
  have hq_not5 : ¬ 5 ∣ q := fun h => h5m (h.trans ⟨7 ^ b, by rw [mul_comm]; exact hmq⟩)
  have hq_odd : Odd q := hm_odd.of_dvd_nat ⟨7 ^ b, by rw [mul_comm]; exact hmq⟩
  have hcop7q : Nat.Coprime (7 ^ b) q :=
    ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hq_not7).pow_left b
  have hq_pf : q.primeFactors = m.primeFactors.erase 7 := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hpq, _⟩
      refine ⟨?_, hp, hpq.trans ⟨7 ^ b, by rw [mul_comm]; exact hmq⟩, hm_ne⟩
      rintro rfl; exact hq_not7 hpq
    · rintro ⟨hp7, hp, hpm, _⟩
      refine ⟨hp, ?_, hq_ne⟩
      rw [hmq] at hpm
      have hcop7p : Nat.Coprime p (7 ^ b) :=
        ((Nat.coprime_primes hp (by decide : Nat.Prime 7)).mpr hp7).pow_right b
      exact hcop7p.dvd_mul_left.mp hpm
  have h7_mem : 7 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7m, hm_ne⟩
  have hq_card : q.primeFactors.card = 7 := by rw [hq_pf, Finset.card_erase_of_mem h7_mem, hm_card]
  have hq_ge11 : ∀ p ∈ q.primeFactors, 11 ≤ p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpo := hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hne3 : p ≠ 3 := by rintro rfl; exact hq_not3 (Nat.dvd_of_mem_primeFactors hp)
    have hne5 : p ≠ 5 := by rintro rfl; exact hq_not5 (Nat.dvd_of_mem_primeFactors hp)
    have hne7 : p ≠ 7 := by rintro rfl; exact hq_not7 (Nat.dvd_of_mem_primeFactors hp)
    have hne9 : p ≠ 9 := by rintro rfl; norm_num at hpr
    have := hpr.two_le
    obtain ⟨t, ht⟩ := hpo
    omega
  have hsig_n : sigma n = sigma (3 ^ a) * sigma m := by rw [hnm, sigma_mul_of_coprime hcop3m]
  have hab_ineq : 2 * n < sigma n := sigma_abundant_iff.mp habund
  have hd_eq : 3 ^ (a - 1) * m * 3 = n := by
    rw [hnm]
    have : 3 ^ (a - 1) * 3 = 3 ^ a := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
    calc 3 ^ (a - 1) * m * 3 = (3 ^ (a - 1) * 3) * m := by ring
      _ = 3 ^ a * m := by rw [this]
  have hd_mem : 3 ^ (a - 1) * m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨3, hd_eq.symm⟩, ?_⟩
    have hpos3 : 0 < 3 ^ (a - 1) * m := Nat.mul_pos (pow_pos (by decide : 0 < 3) (a - 1)) hm_pos
    rw [← hd_eq]; exact lt_mul_of_one_lt_right hpos3 (by decide)
  have hd_def : sigma (3 ^ (a - 1) * m) < 2 * (3 ^ (a - 1) * m) := sigma_deficient_iff.mp (hdef _ hd_mem)
  have hcop3am : Nat.Coprime (3 ^ (a - 1)) m :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hm_not3).pow_left (a - 1)
  rw [sigma_mul_of_coprime hcop3am] at hd_def
  let xs : List (ℕ × ℕ) := (q.primeFactors.sort (· ≤ ·)).map (fun p => (p, q.factorization p))
  have hxs_len : xs.length = 7 := by simp [xs, Finset.length_sort, hq_card]
  have hxs_tv : TailValid 11 xs := by
    apply tailValid_of_sorted
    · intro x hx
      simp only [xs, List.mem_map, Finset.mem_sort] at hx
      obtain ⟨p, hp, rfl⟩ := hx; exact hq_ge11 p hp
    · intro x hx
      simp only [xs, List.mem_map, Finset.mem_sort] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨Nat.prime_of_mem_primeFactors hp,
        hq_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp),
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp))⟩
    · simpa [xs, List.pairwise_map] using q.primeFactors.sortedLT_sort.pairwise
  have hxs_prod : listProd xs = q := by
    have haux : ∀ L0 : List ℕ, listProd (L0.map (fun p => (p, q.factorization p))) =
        (L0.map (fun p => p ^ q.factorization p)).prod := by
      intro L0
      induction L0 with
      | nil => simp [listProd]
      | cons p ps ih => simp [listProd, ih]
    rw [haux, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    exact (Nat.prod_primeFactors_pow_factorization hq_ne).symm
  have hxs_sig : listSig xs = sigma q := by rw [← sigma_listProd_eq_listSig hxs_tv, hxs_prod]
  have hsig_m : sigma m = sigPow 7 b * sigma q := by
    rw [hmq, sigma_mul_of_coprime hcop7q, sigma_prime_pow_eq (by decide : Nat.Prime 7)]
  have hmax_xs : 7 ^ b * listProd xs ≤ MAX_M := by rw [hxs_prod, ← hmq]; exact hm_le
  have hprev_xs : SIG3_PREV * (sigPow 7 b * listSig xs) < 2 * P3_PREV * (7 ^ b * listProd xs) := by
    rw [hsig3am_eq, h3am_eq, hsig_m, hmq] at hd_def
    simpa [hxs_prod, hxs_sig, mul_assoc] using hd_def
  have hab_xs : 2 * P3 * (7 ^ b * listProd xs) < SIG3 * (sigPow 7 b * listSig xs) := by
    rw [hsig_n, hnm, hsig3a_eq, h3a_eq, hsig_m, hmq] at hab_ineq
    simpa [hxs_prod, hxs_sig, mul_assoc] using hab_ineq
  have hchk7 : checkSeven (checkBox 7 11) (7 ^ 1) (sigPow 7 1) 8 = true := by
    simpa [pow_one, sigPow_one] using checkAll_ok
  refine checkSeven_sound hxs_len hxs_tv hmax_xs ?_ 8 1 (by decide) hb_pos hchk7
  intro hbox_ok
  have hsig7_pos : 0 < sigPow 7 b :=
    lt_of_lt_of_le (pow_pos (by decide : 0 < 7) b)
      ((Nat.le_add_left (7 ^ b) (7 ^ (b - 1))).trans (sigPow_ge_two_terms (p := 7) (e := b) hb_pos))
  refine checkBox_sound 7 11 (7 ^ b) (sigPow 7 b) xs hbox_ok (pow_pos (by decide : 0 < 7) b) hsig7_pos
    ⟨5, rfl⟩ (by decide) hxs_len hxs_tv hmax_xs hprev_xs hab_xs ?_
  intro pref suf hsplit hsuf
  obtain ⟨hpref_tv, c, hsuf_tv⟩ := tailValid_append (hsplit ▸ hxs_tv)
  have hprod_split : listProd pref * listProd suf = q := by
    rw [← listProd_append, ← hsplit, hxs_prod]
  have hsuf_gt1 : 1 < listProd suf := listProd_gt_one hsuf_tv hsuf
  have hpref_pos : 0 < listProd pref := listProd_pos hpref_tv
  have hpref_lt_q : listProd pref < q := by
    rw [← hprod_split]; exact lt_mul_of_one_lt_right hpref_pos hsuf_gt1
  have hpref_dvd_q : listProd pref ∣ q := ⟨listProd suf, hprod_split.symm⟩
  have hpref_sig : listSig pref = sigma (listProd pref) := (sigma_listProd_eq_listSig hpref_tv).symm
  set d := 7 ^ b * listProd pref
  have hd_dvd_m : d ∣ m := by rw [hmq]; exact Nat.mul_dvd_mul_left (7 ^ b) hpref_dvd_q
  have hd_lt_m : d < m := by rw [hmq]; exact Nat.mul_lt_mul_of_pos_left hpref_lt_q (by positivity)
  have h3d_mem : 3 ^ a * d ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hnm]
    exact ⟨Nat.mul_dvd_mul_left (3 ^ a) hd_dvd_m, Nat.mul_lt_mul_of_pos_left hd_lt_m (by positivity)⟩
  have h3d_def : sigma (3 ^ a * d) < 2 * (3 ^ a * d) := sigma_deficient_iff.mp (hdef _ h3d_mem)
  have hcop3ad : Nat.Coprime (3 ^ a) d := hcop3m.coprime_dvd_right hd_dvd_m
  have hcop7pref : Nat.Coprime (7 ^ b) (listProd pref) := hcop7q.coprime_dvd_right hpref_dvd_q
  rw [sigma_mul_of_coprime hcop3ad, hsig3a_eq, h3a_eq,
    show d = 7 ^ b * listProd pref from rfl, sigma_mul_of_coprime hcop7pref,
    sigma_prime_pow_eq (by decide : Nat.Prime 7), ← hpref_sig] at h3d_def
  simpa [d, mul_assoc] using h3d_def

end OMA.E470C9N5P7A17

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1.H1 :=
  OMA.E470C9N5P7A17.main_proof
