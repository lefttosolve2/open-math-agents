import OMAStatements.S_oeis_a343829
import Mathlib

namespace OMA.P_oeis_a343829
open Finset

variable (p : ℕ) [hp : Fact p.Prime]

private lemma norm_inv_prime (q : ℕ) (hq : q.Prime) (h : q ≠ p) :
    ‖(1 : ℚ_[p]) / (q : ℚ_[p])‖ ≤ 1 := by
  rw [norm_div, norm_one, Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes hp.out hq).mpr (Ne.symm h))]; simp

private lemma bern_norm_le (n : ℕ) : ‖((bernoulli n : ℚ) : ℚ_[p])‖ ≤ (p : ℝ) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | h
  · rw [← two_mul]
    obtain ⟨N, hN⟩ := Bernoulli.vonStaudt_clausen k
    have h1 : ((bernoulli (2 * k) : ℚ) : ℚ_[p]) = (N : ℚ_[p]) -
        ∑ q ∈ range (2 * k + 2) with q.Prime ∧ (q - 1) ∣ 2 * k, (1 : ℚ_[p]) / (q : ℚ_[p]) := by
      have : bernoulli (2 * k) = (N : ℚ) -
        ∑ q ∈ range (2 * k + 2) with q.Prime ∧ (q - 1) ∣ 2 * k, (1 : ℚ) / q := by rw [hN]; ring
      rw [this]; push_cast; rfl
    rw [h1, sub_eq_add_neg]
    refine (Padic.nonarchimedean _ _).trans (max_le ((Padic.norm_int_le_one N).trans hp1) ?_)
    rw [norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q hq ↦ ?_
    by_cases he : q = p
    · subst he; rw [norm_div, norm_one, Padic.norm_p]; simp
    · exact (norm_inv_prime p q (mem_filter.mp hq).2.1 he).trans hp1
  · by_cases h1 : n = 1
    · subst h1; rw [bernoulli_one, show ((-1 / 2 : ℚ) : ℚ_[p]) = -((1 : ℚ_[p]) / ((2 : ℕ) : ℚ_[p])) by push_cast; ring, norm_neg]
      by_cases h2 : 2 = p
      · subst h2; rw [norm_div, norm_one, Padic.norm_p]; simp
      · exact (norm_inv_prime p 2 Nat.prime_two h2).trans hp1
    · rw [bernoulli_eq_zero_of_odd h (by have := h.pos; omega)]; simp

lemma bern_norm_gt (k : ℕ) (hk : 1 ≤ k) (hd : (p - 1) ∣ 2 * k) :
    1 < ‖((bernoulli (2 * k) : ℚ) : ℚ_[p])‖ := by
  obtain ⟨N, hN⟩ := Bernoulli.vonStaudt_clausen k
  let S := (range (2 * k + 2)).filter fun q ↦ q.Prime ∧ (q - 1) ∣ 2 * k
  have hpm : p ∈ S := mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_of_dvd (by omega) hd; omega), hp.out, hd⟩
  have h1 : (1 : ℚ_[p]) / (p : ℚ_[p]) = (N : ℚ_[p]) - ((bernoulli (2 * k) : ℚ) : ℚ_[p]) -
      ∑ q ∈ S.erase p, (1 : ℚ_[p]) / (q : ℚ_[p]) := by
    have h2 := congrArg (fun x : ℚ ↦ (x : ℚ_[p])) (show (N : ℚ) = bernoulli (2 * k) + ((1 : ℚ) / p +
      ∑ q ∈ S.erase p, (1 : ℚ) / q) by rw [hN, add_sum_erase _ (fun q : ℕ ↦ (1 : ℚ) / q) hpm])
    push_cast at h2; rw [h2]; ring
  by_contra! hcon
  have h4 : ‖(1 : ℚ_[p]) / (p : ℚ_[p])‖ ≤ 1 := by
    rw [h1, sub_eq_add_neg, sub_eq_add_neg]
    refine (Padic.nonarchimedean _ _).trans (max_le ((Padic.nonarchimedean _ _).trans
      (max_le (Padic.norm_int_le_one N) (by rwa [norm_neg]))) ?_)
    rw [norm_neg]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun q hq ↦ by
      rw [mem_erase, mem_filter] at hq; exact norm_inv_prime p q hq.2.2.1 hq.1
  rw [norm_div, norm_one, Padic.norm_p] at h4; simp at h4
  exact absurd hp.out.one_lt (by omega)

lemma num_dvd_iff (q : ℚ) : (p : ℤ) ∣ q.num ↔ ‖(q : ℚ_[p])‖ < 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hden : ¬ p ∣ q.den := fun h2 ↦
      hp.out.one_lt.ne' (Nat.dvd_one.mp (q.reduced ▸ Nat.dvd_gcd (Int.natCast_dvd.mp h) h2))
    have hq : (q : ℚ_[p]) = (q.num : ℚ_[p]) / (q.den : ℚ_[p]) := by
      conv_lhs => rw [← Rat.num_div_den q]
      push_cast; rfl
    rw [hq, norm_div, Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hden), div_one]
    exact Padic.norm_intCast_lt_one_iff.mpr h
  · by_contra hn
    have h1 : ‖((q.num : ℤ) : ℚ_[p])‖ = 1 := le_antisymm (Padic.norm_int_le_one q.num)
      (not_lt.mp ((Padic.norm_intCast_lt_one_iff (p := p) (k := q.num)).not.mpr hn))
    have hq : (q.num : ℚ_[p]) = (q : ℚ_[p]) * (q.den : ℚ_[p]) := by
      have h2 := congrArg (fun x : ℚ ↦ (x : ℚ_[p])) (Rat.mul_den_eq_num q); push_cast at h2; rw [h2]
    rw [hq, norm_mul] at h1
    have h3 : ‖((q.den : ℕ) : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) (q.den : ℤ)
    have : ‖(q : ℚ_[p])‖ * ‖((q.den : ℕ) : ℚ_[p])‖ < 1 := (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans_lt (by simpa using h)
    linarith

private lemma norm_ppow_div (k : ℕ) (hk : 3 ≤ k) (h5 : 5 ≤ p) :
    ‖(p : ℚ_[p]) ^ k / (k : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ 3 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hnd : ¬ p ^ (k - 3 + 1) ∣ k := by
    have hlt : ∀ t, t + 3 < p ^ (t + 1) := fun t ↦ by
      induction t with
      | zero => simp; omega
      | succ t ih => rw [pow_succ]; nlinarith
    intro h; have := Nat.le_of_dvd (by omega) h
    have := hlt (k - 3); rw [show k - 3 + 3 = k by omega] at this; omega
  have hlb : ((p : ℝ)⁻¹) ^ (k - 3) ≤ ‖(k : ℚ_[p])‖ := by
    by_contra! hc
    have h1 : ‖((k : ℤ) : ℚ_[p])‖ < (p : ℝ) ^ (-((k - 3 + 1 : ℕ) : ℤ) + 1) := by
      have : (p : ℝ) ^ (-((k - 3 + 1 : ℕ) : ℤ) + 1) = ((p : ℝ)⁻¹) ^ (k - 3) := by
        push_cast; rw [show -(((k - 3 : ℕ) : ℤ) + 1) + 1 = -((k - 3 : ℕ) : ℤ) by ring, zpow_neg, zpow_natCast, inv_pow]
      rw [this]; simpa using hc
    rw [← Padic.norm_le_pow_iff_norm_lt_pow_add_one, Padic.norm_int_le_pow_iff_dvd] at h1
    exact hnd (by exact_mod_cast h1)
  have hpos : 0 < ‖(k : ℚ_[p])‖ := lt_of_lt_of_le (by positivity) hlb
  rw [norm_div, norm_pow, Padic.norm_p, div_le_iff₀ hpos]
  calc ((p : ℝ)⁻¹) ^ k = ((p : ℝ)⁻¹) ^ 3 * ((p : ℝ)⁻¹) ^ (k - 3) := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := by gcongr

private lemma faul (m : ℕ) (hm : 2 ≤ m) (he : Even m) (h5 : 5 ≤ p) :
    ‖((∑ a ∈ range p, (a : ℚ) ^ m : ℚ) : ℚ_[p]) - (p : ℚ_[p]) * ((bernoulli m : ℚ) : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h1 : (∑ a ∈ range p, (a : ℚ) ^ m : ℚ) = (∑ i ∈ range m,
      bernoulli i * ((m.choose i : ℕ) : ℚ) * ((p : ℚ) ^ (m + 1 - i) / ((m + 1 - i : ℕ) : ℚ)))
      + (p : ℚ) * bernoulli m := by
    rw [sum_range_pow, sum_range_succ]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i hi ↦ ?_) ?_
    · have hi' := mem_range.mp hi
      have hk : ((m + 1 - i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show m + 1 - i ≠ 0 by omega)
      have hm0 : ((m : ℚ) + 1) ≠ 0 := by positivity
      have h' : ((m.choose i : ℕ) : ℚ) * ((m : ℚ) + 1) = ((m + 1).choose i : ℚ) * ((m + 1 - i : ℕ) : ℚ) := by
        exact_mod_cast Nat.choose_mul_succ_eq m i
      rw [← mul_div_assoc, div_eq_div_iff hm0 hk]
      calc bernoulli i * ((m + 1).choose i : ℚ) * (p : ℚ) ^ (m + 1 - i) * ((m + 1 - i : ℕ) : ℚ)
          = bernoulli i * (p : ℚ) ^ (m + 1 - i) * (((m + 1).choose i : ℚ) * ((m + 1 - i : ℕ) : ℚ)) := by ring
        _ = bernoulli i * (p : ℚ) ^ (m + 1 - i) * ((m.choose i : ℚ) * ((m : ℚ) + 1)) := by rw [← h']
        _ = bernoulli i * (m.choose i : ℚ) * (p : ℚ) ^ (m + 1 - i) * ((m : ℚ) + 1) := by ring
    · have hm0 : ((m : ℚ) + 1) ≠ 0 := by positivity
      rw [Nat.choose_succ_self_right, show m + 1 - m = 1 by omega]; push_cast; field_simp
  rw [h1]; push_cast; rw [add_sub_cancel_right]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  have hC : ‖((m.choose i : ℕ) : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) (m.choose i : ℤ)
  rw [norm_mul, norm_mul]
  rcases Nat.lt_or_ge (m + 1 - i) 3 with h3 | h3
  · have hk : m + 1 - i = 2 := by omega
    have hodd : Odd i := by obtain ⟨t, ht⟩ := he; exact ⟨t - 1, by omega⟩
    have hB : ‖((bernoulli i : ℚ) : ℚ_[p])‖ ≤ 1 := by
      by_cases h1 : i = 1
      · subst h1; rw [bernoulli_one, show ((-1 / 2 : ℚ) : ℚ_[p]) = -((1 : ℚ_[p]) / ((2 : ℕ) : ℚ_[p])) by push_cast; ring, norm_neg]
        exact norm_inv_prime p 2 Nat.prime_two (by omega)
      · rw [bernoulli_eq_zero_of_odd hodd (by have := hodd.pos; omega)]; simp
    have h2 : ‖(p : ℚ_[p]) ^ (m + 1 - i) / ((m + 1 - i : ℕ) : ℚ_[p])‖ = ((p : ℝ)⁻¹) ^ 2 := by
      rw [hk, norm_div, norm_pow, Padic.norm_p,
        Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes hp.out Nat.prime_two).mpr (by omega)), div_one]
    rw [h2]; calc _ ≤ 1 * 1 * ((p : ℝ)⁻¹) ^ 2 := by gcongr
      _ = _ := by ring
  · have hB := bern_norm_le p i
    have h2 := norm_ppow_div p (m + 1 - i) h3 h5
    calc _ ≤ (p : ℝ) * 1 * ((p : ℝ)⁻¹) ^ 3 := by gcongr
      _ = _ := by field_simp

private def T (c n : ℕ) : ℕ := ∑ a ∈ range p, (c * a % p) ^ n * (c * a / p)

private lemma comb (c m n : ℕ) (hmn : m = n + 1) (hm : 2 ≤ m) (he : Even m) (h5 : 5 ≤ p) (hc : ¬ p ∣ c) :
    ‖((c : ℚ_[p]) ^ m - 1) * ((bernoulli m : ℚ) : ℚ_[p]) - (m : ℚ_[p]) * ((T p c n : ℕ) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  subst hmn
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hbm : ∀ d r z, ∃ w : ℕ, (r + z) ^ (d + 1) = r ^ (d + 1) + (d + 1) * r ^ d * z + z ^ 2 * w := fun d r z ↦ by
    induction d with
    | zero => exact ⟨0, by ring⟩
    | succ k ih => obtain ⟨w, hw⟩ := ih; exact ⟨r * w + (k + 1) * r ^ k + z * w, by rw [pow_succ, hw]; ring⟩
  choose w hw using fun a : ℕ ↦ hbm n (c * a % p) (p * (c * a / p))
  have hperm : ∑ a ∈ range p, (c * a % p) ^ (n + 1) = ∑ a ∈ range p, a ^ (n + 1) := by
    have hinj : Set.InjOn (fun a ↦ c * a % p) (range p : Set ℕ) := fun a ha b hb hab ↦ by
      simp only [coe_range, Set.mem_Iio] at ha hb
      exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime
        (by rwa [← Nat.coprime_iff_gcd_eq_one, Nat.Prime.coprime_iff_not_dvd hp.out]) hab) ha hb
    have himg : (range p).image (fun a ↦ c * a % p) = range p :=
      eq_of_subset_of_card_le (fun x hx ↦ by obtain ⟨a, _, rfl⟩ := mem_image.mp hx; exact mem_range.mpr (Nat.mod_lt _ hp.out.pos))
        (by rw [card_image_of_injOn hinj])
    conv_rhs => rw [← himg]
    rw [sum_image hinj]
  let W := ∑ a ∈ range p, (c * a / p) ^ 2 * w a
  have hW : c ^ (n + 1) * ∑ a ∈ range p, a ^ (n + 1) =
      ∑ a ∈ range p, a ^ (n + 1) + (n + 1) * p * T p c n + p ^ 2 * W := by
    conv_rhs => rw [← hperm]
    rw [T, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    have h := hw a; rw [Nat.mod_add_div] at h; rw [← mul_pow, h]; ring
  have hW' := congrArg (Nat.cast : ℕ → ℚ_[p]) hW; push_cast at hW'
  have hf := faul p (n + 1) hm he h5; push_cast at hf
  have hcp : ‖(c : ℚ_[p]) ^ (n + 1) - 1‖ ≤ 1 := by
    rw [show (c : ℚ_[p]) ^ (n + 1) - 1 = (((c : ℤ) ^ (n + 1) - 1 : ℤ) : ℚ_[p]) by push_cast; ring]
    exact Padic.norm_int_le_one _
  have key : (p : ℚ_[p]) * (((c : ℚ_[p]) ^ (n + 1) - 1) * ((bernoulli (n + 1) : ℚ) : ℚ_[p])
      - ((n : ℚ_[p]) + 1) * ((T p c n : ℕ) : ℚ_[p])) =
      ((c : ℚ_[p]) ^ (n + 1) - 1) * -(∑ a ∈ range p, (a : ℚ_[p]) ^ (n + 1)
        - (p : ℚ_[p]) * ((bernoulli (n + 1) : ℚ) : ℚ_[p])) + (p : ℚ_[p]) ^ 2 * (W : ℚ_[p]) := by
    linear_combination hW'
  have hn : ‖(p : ℚ_[p]) * (((c : ℚ_[p]) ^ (n + 1) - 1) * ((bernoulli (n + 1) : ℚ) : ℚ_[p])
      - ((n : ℚ_[p]) + 1) * ((T p c n : ℕ) : ℚ_[p]))‖ ≤ ((p : ℝ)⁻¹) ^ 2 := by
    rw [key]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_neg]; calc _ ≤ 1 * ((p : ℝ)⁻¹) ^ 2 := by gcongr
        _ = _ := one_mul _
    · rw [norm_mul, norm_pow, Padic.norm_p]
      have hWn : ‖((W : ℕ) : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) (W : ℤ)
      calc _ ≤ ((p : ℝ)⁻¹) ^ 2 * 1 := by gcongr
        _ = _ := mul_one _
  rw [norm_mul, Padic.norm_p] at hn; push_cast
  exact le_of_mul_le_mul_left (by rwa [← sq]) (by positivity : (0 : ℝ) < (p : ℝ)⁻¹)

lemma irr (m : ℕ) (hm2 : 2 ≤ m) (he : Even m) (h5 : 5 ≤ p) (hd : ¬ (p - 1) ∣ m) (hpm : ¬ p ∣ m)
    (hB : ‖((bernoulli m : ℚ) : ℚ_[p])‖ < 1) :
    ∃ k : ℕ, 2 ≤ k ∧ k + 3 ≤ p ∧ Even k ∧ (p : ℤ) ∣ (bernoulli k).num := by
  have hx1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  let c : ℕ := (g : ZMod p).val
  have hcg : (c : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val _
  have hc : ¬ p ∣ c := fun h ↦ g.ne_zero (hcg ▸ (ZMod.natCast_eq_zero_iff _ _).mpr h)
  have hprim : ∀ r : ℕ, (p : ℤ) ∣ (c : ℤ) ^ r - 1 → (p - 1) ∣ r := fun r h ↦ by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h; push_cast at h0; rw [hcg, sub_eq_zero] at h0
    rw [← hord]; exact orderOf_dvd_of_pow_eq_one (Units.ext (by push_cast; exact h0))
  have hpe : Even (p - 1) := by obtain ⟨u, hu⟩ := hp.out.odd_of_ne_two (by omega); exact ⟨u, by omega⟩
  set r := m % (p - 1); set t := m / (p - 1)
  have hre : Even r := Even.mod_even he hpe
  have hr0 : r ≠ 0 := fun h ↦ hd (Nat.dvd_of_mod_eq_zero h)
  have hrlt : r < p - 1 := Nat.mod_lt _ (by omega)
  obtain ⟨s, hs⟩ : ∃ s, r = s + 2 := by obtain ⟨u, hu⟩ := hre; exact ⟨r - 2, by omega⟩
  have hm_eq : m = (s + 1 + t * (p - 1)) + 1 := by
    have h1 := Nat.mod_add_div m (p - 1); change r + (p - 1) * t = m at h1; rw [← h1, hs]; ring
  have hcp : ∀ k, ‖(c : ℚ_[p]) ^ k - 1‖ ≤ 1 := fun k ↦ by
    rw [show (c : ℚ_[p]) ^ k - 1 = (((c : ℤ) ^ k - 1 : ℤ) : ℚ_[p]) by push_cast; ring]; exact Padic.norm_int_le_one _
  have A1 := comb p c m (s + 1 + t * (p - 1)) hm_eq hm2 he h5 hc
  have h1 : ‖((c : ℚ_[p]) ^ m - 1) * ((bernoulli m : ℚ) : ℚ_[p])‖ < 1 := by
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (hcp m) (norm_nonneg _)).trans_lt (by simpa using hB)
  have h2 : ‖((m * T p c (s + 1 + t * (p - 1)) : ℕ) : ℚ_[p])‖ < 1 := by
    rw [show ((m * T p c (s + 1 + t * (p - 1)) : ℕ) : ℚ_[p]) =
      ((c : ℚ_[p]) ^ m - 1) * ((bernoulli m : ℚ) : ℚ_[p]) +
      -(((c : ℚ_[p]) ^ m - 1) * ((bernoulli m : ℚ) : ℚ_[p]) -
        (m : ℚ_[p]) * ((T p c (s + 1 + t * (p - 1)) : ℕ) : ℚ_[p])) by push_cast; ring]
    exact (Padic.nonarchimedean _ _).trans_lt (max_lt h1 (by rw [norm_neg]; exact A1.trans_lt hx1))
  have h3 : p ∣ T p c (s + 1 + t * (p - 1)) :=
    (hp.out.dvd_mul.mp (Padic.norm_natCast_lt_one_iff.mp h2)).resolve_left hpm
  have h4 : p ∣ T p c (s + 1) := by
    rw [← ZMod.natCast_eq_zero_iff] at h3 ⊢
    rw [← h3]; unfold T; push_cast
    refine sum_congr rfl fun a _ ↦ congrArg (· * _) ?_
    by_cases hx : ((c * a % p : ℕ) : ZMod p) = 0
    · rw [hx, zero_pow (by omega), zero_pow (by omega)]
    · conv_rhs => rw [pow_add, pow_mul', ZMod.pow_card_sub_one_eq_one hx, one_pow, mul_one]
  have A2 := comb p c r (s + 1) (by omega) (by omega) hre h5 hc
  have h6 : ‖((c : ℚ_[p]) ^ r - 1) * ((bernoulli r : ℚ) : ℚ_[p])‖ < 1 := by
    rw [show ((c : ℚ_[p]) ^ r - 1) * ((bernoulli r : ℚ) : ℚ_[p]) =
      (((c : ℚ_[p]) ^ r - 1) * ((bernoulli r : ℚ) : ℚ_[p]) - (r : ℚ_[p]) * ((T p c (s + 1) : ℕ) : ℚ_[p]))
      + ((r * T p c (s + 1) : ℕ) : ℚ_[p]) by push_cast; ring]
    exact (Padic.nonarchimedean _ _).trans_lt
      (max_lt (A2.trans_lt hx1) (Padic.norm_natCast_lt_one_iff.mpr (Dvd.dvd.mul_left h4 r)))
  have h7 : ‖(c : ℚ_[p]) ^ r - 1‖ = 1 := le_antisymm (hcp r) <| by
    by_contra! hlt
    rw [show (c : ℚ_[p]) ^ r - 1 = (((c : ℤ) ^ r - 1 : ℤ) : ℚ_[p]) by push_cast; ring,
      Padic.norm_intCast_lt_one_iff] at hlt
    have := Nat.le_of_dvd (by omega) (hprim r hlt); omega
  rw [norm_mul, h7, one_mul] at h6
  refine ⟨r, by omega, ?_, hre, (num_dvd_iff p _).mpr h6⟩
  obtain ⟨u, hu⟩ := hre; obtain ⟨v, hv⟩ := hpe; omega

end OMA.P_oeis_a343829

theorem OMA.solution : type_of% @OMA.S_oeis_a343829.main := fun j hj q hq hdvd ↦ by
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨hq, ?_⟩
  have hg : (q : ℤ) ∣ ((Int.gcd (bernoulli (2 * j)).num (bernoulli (2 * j + 2)).num : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr hdvd
  have n1 := (OMA.P_oeis_a343829.num_dvd_iff q _).mp (hg.trans (Int.gcd_dvd_left _ _))
  have n2 := (OMA.P_oeis_a343829.num_dvd_iff q _).mp (hg.trans (Int.gcd_dvd_right _ _))
  have hd1 : ¬ (q - 1) ∣ 2 * j := fun h ↦ absurd (OMA.P_oeis_a343829.bern_norm_gt q j hj h) (not_lt.mpr n1.le)
  have hd2 : ¬ (q - 1) ∣ 2 * j + 2 := fun h ↦ by
    have := OMA.P_oeis_a343829.bern_norm_gt q (j + 1) (by omega) (by rwa [mul_add, mul_one])
    rw [mul_add, mul_one] at this; exact absurd this (not_lt.mpr n2.le)
  have h5 : 5 ≤ q := by
    by_contra hlt; have := hq.two_le
    rcases (show q = 2 ∨ q = 3 ∨ q = 4 by omega) with rfl | rfl | rfl
    · exact hd1 (by simp)
    · exact hd1 (by simp)
    · exact absurd hq (by norm_num)
  by_cases hq1 : q ∣ 2 * j
  · have hq2 : ¬ q ∣ 2 * j + 2 := fun h ↦ by have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right hq1).mp h); omega
    exact OMA.P_oeis_a343829.irr q (2 * j + 2) (by omega) ⟨j + 1, by ring⟩ h5 hd2 hq2 n2
  · exact OMA.P_oeis_a343829.irr q (2 * j) (by omega) ⟨j, by ring⟩ h5 hd1 hq1 n1
