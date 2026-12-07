import FormalConjectures.GreensOpenProblems.«43»

namespace OMAGreen43

open Finset Filter Real

lemma small_part (n : ℕ) (hn : 2 < n) :
    ∏ x ∈ range (2 * n / 3 + 1), x ^ n.centralBinom.factorization x ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  let S := {p ∈ range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have hS : ∏ x ∈ S, f x = ∏ x ∈ range (2 * n / 3 + 1), f x :=
    prod_filter_of_ne fun p _ h => by
      contrapose h; dsimp [f]; rw [Nat.factorization_eq_zero_of_not_prime _ h, pow_zero]
  show ∏ x ∈ range (2 * n / 3 + 1), f x ≤ _
  rw [← hS, ← prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
  refine mul_le_mul' ?_ ?_
  · refine (prod_le_prod' fun p _ => (Nat.pow_factorization_choose_le (by omega) : f p ≤ 2 * n)).trans ?_
    rw [prod_const]
    refine pow_right_mono₀ (by omega) ((card_le_card (t := Icc 1 (Nat.sqrt (2 * n))) fun x hx => ?_).trans (by rw [Nat.card_Icc]; omega))
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact mem_Icc.2 ⟨(mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (prod_le_prod' fun p hp => ?_).trans (prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
      fun p hp _ => (mem_filter.1 hp).2.one_lt.le)
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact (pow_right_mono₀ (mem_filter.1 h1).2.one_lt.le
      (Nat.factorization_choose_le_one (Nat.sqrt_lt'.1 (not_le.1 h2)))).trans (pow_one p).le

def K (m : ℕ) := ((Ioc m (2 * m)).filter Nat.Prime).card

lemma cb_le (m : ℕ) (hm : 2 < m) :
    m.centralBinom ≤ (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ K m := by
  let f x := x ^ m.centralBinom.factorization x
  rw [← Nat.prod_pow_factorization_centralBinom m, ← prod_filter_mul_prod_filter_not (range (2 * m + 1)) (· ≤ 2 * m / 3)]
  rw [show (range (2 * m + 1)).filter (· ≤ 2 * m / 3) = range (2 * m / 3 + 1) by ext x; simp; omega]
  refine mul_le_mul' (small_part m hm) ?_
  set P := (Ioc m (2 * m)).filter Nat.Prime
  set R := (range (2 * m + 1)).filter (fun x => ¬ x ≤ 2 * m / 3)
  calc ∏ x ∈ R, f x ≤ ∏ x ∈ R, (if x ∈ P then 2 * m else 1) := prod_le_prod' fun x hx => by
        obtain ⟨h1, h2⟩ := mem_filter.1 hx
        have hx2 : x ≤ 2 * m := Nat.lt_succ_iff.1 (mem_range.1 h1)
        have hx3 : 2 * m < 3 * x := by rw [not_le, Nat.div_lt_iff_lt_mul (by norm_num)] at h2; omega
        split_ifs with hxP
        · exact Nat.pow_factorization_choose_le (by omega)
        · by_cases hpr : x.Prime
          · have hxm : x ≤ m := by by_contra hc; exact hxP (mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, hx2⟩, hpr⟩)
            dsimp [f]; rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hm hxm hx3, pow_zero]
          · dsimp [f]; rw [Nat.factorization_eq_zero_of_not_prime _ hpr, pow_zero]
    _ = (2 * m) ^ (R ∩ P).card := by rw [prod_ite_mem, prod_const]
    _ ≤ (2 * m) ^ K m := pow_le_pow_right₀ (by omega) (card_le_card inter_subset_right)

lemma K_low (m : ℕ) (hm : 4 ≤ m) :
    (m : ℝ) * log 4 / (3 * log (2 * m)) - 1 - √(2 * m) ≤ K m := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h4 : (4 : ℝ) ^ m < m * ((2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ K m) := by
    exact_mod_cast (Nat.four_pow_lt_mul_centralBinom m hm).trans_le (Nat.mul_le_mul_left _ (cb_le m (by omega)))
  have h5 := log_lt_log (by positivity) h4
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow] at h5
  set L := log (2 * m)
  have hL : 0 < L := log_pos (by linarith)
  have hlm : log m ≤ L := log_le_log (by linarith) (by linarith)
  have hs : (Nat.sqrt (2 * m) : ℝ) ≤ √(2 * m) := by simpa using Real.nat_sqrt_le_real_sqrt (a := 2 * m)
  have ht : ((2 * m / 3 : ℕ) : ℝ) ≤ 2 * m / 3 := by simpa using Nat.cast_div_le (α := ℝ) (m := 2 * m) (n := 3)
  have hl4 : 0 < log 4 := log_pos (by norm_num)
  suffices ((m : ℝ) * log 4 / (3 * L) - 1 - √(2 * m)) * L ≤ K m * L from le_of_mul_le_mul_right this hL
  rw [sub_mul, sub_mul, show (m : ℝ) * log 4 / (3 * L) * L = m * log 4 / 3 by field_simp]
  push_cast at h5
  nlinarith [mul_le_mul_of_nonneg_right hs hL.le, mul_le_mul_of_nonneg_right ht hl4.le]

lemma union_bd (T : Finset ℕ) (A : ℕ → Finset ℤ) :
    ∑ p ∈ T, (A p).card ≤ (T.biUnion A).card + ∑ p ∈ T, ∑ q ∈ T.erase p, (A p ∩ A q).card := by
  classical
  let B p := A p \ (T.erase p).biUnion A
  have hd : (T : Set ℕ).PairwiseDisjoint B := fun p _ q hq hpq =>
    disjoint_left.2 fun _ hxp hxq => (mem_sdiff.1 hxp).2 (mem_biUnion.2 ⟨q, mem_erase.2 ⟨hpq.symm, hq⟩, (mem_sdiff.1 hxq).1⟩)
  have hsub : T.biUnion B ⊆ T.biUnion A := fun _ hx =>
    let ⟨p, hp, h⟩ := mem_biUnion.1 hx; mem_biUnion.2 ⟨p, hp, (mem_sdiff.1 h).1⟩
  have hB : ∀ p ∈ T, (A p).card ≤ (B p).card + ∑ q ∈ T.erase p, (A p ∩ A q).card := fun p _ => by
    have := card_sdiff_add_card_inter (A p) ((T.erase p).biUnion A)
    have : (A p ∩ (T.erase p).biUnion A).card ≤ ∑ q ∈ T.erase p, (A p ∩ A q).card := by rw [inter_biUnion]; exact card_biUnion_le
    dsimp [B]; omega
  calc ∑ p ∈ T, (A p).card ≤ ∑ p ∈ T, (B p).card + ∑ p ∈ T, ∑ q ∈ T.erase p, (A p ∩ A q).card := by
        rw [← sum_add_distrib]; exact sum_le_sum hB
    _ ≤ _ := by rw [← card_biUnion hd]; exact Nat.add_le_add_right (card_le_card hsub) _

def cls (N p : ℕ) (c : ℤ) := (Icc (1 : ℤ) N).filter fun n => (p : ℤ) ∣ n - c

lemma cls_ge (N p : ℕ) (hp : 0 < p) (c : ℤ) : N / p ≤ (cls N p c).card := by
  set r : ℤ := (c - 1) % p + 1
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hr1 : 1 ≤ r := by have := Int.emod_nonneg (c - 1) hp'.ne'; omega
  have hrp : r ≤ p := by have := Int.emod_lt_of_pos (c - 1) hp'; omega
  have hrc : (p : ℤ) ∣ r - c := ⟨-((c - 1) / p), by dsimp [r]; rw [Int.emod_def]; ring⟩
  simpa using card_le_card_of_injOn (s := range (N / p)) (t := cls N p c) (fun j : ℕ => r + j * p)
    (fun j hj => by
      have h1 : (j + 1) * p ≤ N := (Nat.mul_le_mul_right p (mem_range.1 hj)).trans (Nat.div_mul_le_self N p)
      have h2 : (j : ℤ) * p + p ≤ N := by exact_mod_cast (by rwa [Nat.succ_mul] at h1 : j * p + p ≤ N)
      rw [mem_coe, cls, mem_filter, mem_Icc]
      refine ⟨⟨by nlinarith [Nat.cast_nonneg (α := ℤ) j], by linarith⟩, ?_⟩
      rw [show r + (j : ℤ) * p - c = r - c + j * p by ring]; exact dvd_add hrc (dvd_mul_left _ _))
    (fun _ _ _ _ h => by simp only [add_right_inj, mul_eq_mul_right_iff, Nat.cast_inj] at h; exact h.resolve_right hp'.ne')

lemma inter_le (N p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (c d : ℤ) :
    (cls N p c ∩ cls N q d).card ≤ N / (p * q) + 1 := by
  have hM : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hcop : IsCoprime (p : ℤ) q := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 hpq)
  simpa using card_le_card_of_injOn (s := cls N p c ∩ cls N q d) (t := range (N / (p * q) + 1))
    (fun n : ℤ => (n - 1).toNat / (p * q))
    (fun n hn => by
      simp only [mem_coe, mem_inter, cls, mem_filter, mem_Icc] at hn
      rw [mem_coe, mem_range, Nat.lt_succ_iff]; exact Nat.div_le_div_right (by omega))
    (fun n hn n' hn' h => by
      simp only [mem_coe, mem_inter, cls, mem_filter, mem_Icc] at hn hn'
      have hdp : (p : ℤ) ∣ n - n' := by simpa [sub_sub_sub_cancel_right] using dvd_sub hn.1.2 hn'.1.2
      have hdq : (q : ℤ) ∣ n - n' := by simpa [sub_sub_sub_cancel_right] using dvd_sub hn.2.2 hn'.2.2
      have hdM : ((p * q : ℕ) : ℤ) ∣ n - n' := by push_cast; exact hcop.mul_dvd hdp hdq
      set u := (n - 1).toNat; set u' := (n' - 1).toNat
      have hu1 : (u : ℤ) = n - 1 := Int.toNat_of_nonneg (by omega)
      have hu1' : (u' : ℤ) = n' - 1 := Int.toNat_of_nonneg (by omega)
      have e1 := Nat.div_add_mod u (p * q); have e2 := Nat.div_add_mod u' (p * q)
      simp only at h; rw [h] at e1
      have hdiff : n - n' = (u % (p * q) : ℤ) - u' % (p * q) := by
        have : (u % (p * q) : ℤ) + u' = u' % (p * q) + u := by
          exact_mod_cast (show u % (p * q) + u' = u' % (p * q) + u by generalize p * q * (u' / (p * q)) = X at e1 e2; omega)
        linarith
      rw [hdiff] at hdM
      have h1 : (u % (p * q) : ℤ) < (p * q : ℕ) := by exact_mod_cast Nat.mod_lt u hM
      have h2 : (u' % (p * q) : ℤ) < (p * q : ℕ) := by exact_mod_cast Nat.mod_lt u' hM
      have hne : (p : ℤ) * q ≠ 0 := by exact_mod_cast hM.ne'
      have hz := Int.eq_zero_of_abs_lt_dvd hdM (by
        rw [abs_lt]
        exact ⟨by linarith [Int.emod_nonneg (u : ℤ) hne], by linarith [Int.emod_nonneg (u' : ℤ) hne]⟩)
      linarith)

lemma asym (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∀ᶠ x : ℝ in atTop, 4 * x ^ (1 - δ) ≤ (x / 2) * log 4 / (3 * log (2 * x)) - 1 - √(2 * x) := by
  have hl4 : 0 < log 4 := log_pos (by norm_num)
  set c := δ * log 4 / 24
  have hc0 : 0 < c := by positivity
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < δ / 2)).eventually_ge_atTop (12 / c),
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 / 2 - δ / 2)).eventually_ge_atTop (3 * √2 / c),
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - δ / 2)).eventually_ge_atTop (3 / c)] with x hx1 h1 h2 h3
  have hx0 : 0 < x := by linarith
  have hl2x : 0 < log (2 * x) := log_pos (by linarith)
  have hlog : log (2 * x) ≤ (4 / δ) * x ^ (δ / 2) := by
    have h := log_le_rpow_div (by positivity : (0 : ℝ) ≤ 2 * x) (by positivity : 0 < δ / 2)
    rw [mul_rpow (by norm_num) hx0.le] at h
    have h2l : (2 : ℝ) ^ (δ / 2) ≤ 2 := by simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : δ / 2 ≤ 1)
    calc log (2 * x) ≤ 2 ^ (δ / 2) * x ^ (δ / 2) / (δ / 2) := h
      _ ≤ 2 * x ^ (δ / 2) / (δ / 2) := by gcongr
      _ = (4 / δ) * x ^ (δ / 2) := by field_simp; ring
  have hmain : c * x ^ (1 - δ / 2) ≤ (x / 2) * log 4 / (3 * log (2 * x)) := by
    rw [le_div_iff₀ (by positivity)]
    calc c * x ^ (1 - δ / 2) * (3 * log (2 * x))
        ≤ c * x ^ (1 - δ / 2) * (3 * ((4 / δ) * x ^ (δ / 2))) := by gcongr
      _ = (c * 12 / δ) * (x ^ (1 - δ / 2) * x ^ (δ / 2)) := by ring
      _ = (x / 2) * log 4 := by rw [← rpow_add hx0]; norm_num [c]; field_simp; ring
  have hs1 : x ^ (1 - δ / 2) = x ^ (1 - δ) * x ^ (δ / 2) := by rw [← rpow_add hx0]; ring_nf
  have hs2 : x ^ (1 - δ / 2) = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 - δ / 2) := by rw [← rpow_add hx0]; ring_nf
  have ha : 4 * x ^ (1 - δ) ≤ c / 3 * x ^ (1 - δ / 2) := by
    rw [hs1]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c / 3 * x ^ (1 - δ))
    have : c / 3 * x ^ (1 - δ) * (12 / c) = 4 * x ^ (1 - δ) := by field_simp; ring
    nlinarith
  have hb : √(2 * x) ≤ c / 3 * x ^ (1 - δ / 2) := by
    rw [hs2, sqrt_mul (by norm_num), sqrt_eq_rpow x]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c / 3 * x ^ (1 / 2 : ℝ))
    have : c / 3 * x ^ (1 / 2 : ℝ) * (3 * √2 / c) = √2 * x ^ (1 / 2 : ℝ) := by field_simp
    nlinarith
  have hcc : 1 ≤ c / 3 * x ^ (1 - δ / 2) := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ c / 3)
    have : c / 3 * (3 / c) = 1 := by field_simp
    linarith
  linarith

end OMAGreen43

open Green43 Finset Filter Real OMAGreen43 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @Green43.green_43.variants.general_exponent_lt_half := by
  intro α hα0 hα1 ε hε
  set δ := min (ε / α) (1 / 2)
  have hδ0 : 0 < δ := lt_min (div_pos hε hα0) (by norm_num)
  have hαδ : α * δ ≤ ε := (mul_le_mul_of_nonneg_left (min_le_left _ _) hα0.le).trans_eq (mul_div_cancel₀ _ hα0.ne')
  have hxN : Tendsto (fun N : ℕ => (N : ℝ) ^ α) atTop atTop := (tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop
  have hyN : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - 2 * α)) atTop atTop := (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hxN.eventually (asym δ hδ0 (min_le_right _ _)), hxN.eventually (eventually_ge_atTop 32),
    hxN.eventually ((tendsto_rpow_atTop hδ0).eventually_ge_atTop 128), hyN.eventually (eventually_ge_atTop (17 / 3)),
    eventually_ge_atTop 1] with N hF3 hF1 hF2 hF4 hN1 a
  set x : ℝ := (N : ℝ) ^ α
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hx0 : 0 < x := by linarith
  have hx2 : x ^ 2 = (N : ℝ) ^ (2 * α) := by rw [← rpow_natCast, ← rpow_mul (by linarith)]; ring_nf
  have hF4' : 16 * x + x ^ 2 ≤ 3 * N := by
    have h1 : 16 * x ≤ 16 * x ^ 2 := by nlinarith
    have hN : (N : ℝ) = (N : ℝ) ^ (2 * α) * (N : ℝ) ^ (1 - 2 * α) := by rw [← rpow_add (by linarith)]; simp
    have := mul_le_mul_of_nonneg_left hF4 (by positivity : (0 : ℝ) ≤ 3 * (N : ℝ) ^ (2 * α))
    have : 3 * (N : ℝ) ^ (2 * α) * (N : ℝ) ^ (1 - 2 * α) = 3 * N := by rw [mul_assoc, ← hN]
    rw [hx2] at h1 ⊢; linarith
  set m := ⌊x⌋₊
  have hm1 : (m : ℝ) ≤ x := Nat.floor_le hx0.le
  have hm2 : x < m + 1 := Nat.lt_floor_add_one x
  have hm4 : 4 ≤ m := by exact_mod_cast (show (3 : ℝ) < m by linarith)
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  have hK : 4 * x ^ (1 - δ) ≤ K m := by
    refine hF3.trans (le_trans ?_ (K_low m hm4))
    have hq : (x / 2) * log 4 / (3 * log (2 * x)) ≤ (m : ℝ) * log 4 / (3 * log (2 * (m : ℝ))) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (log_pos (by norm_num)).le)
        (mul_pos (by norm_num) (log_pos (by linarith)))
        (by linarith [log_le_log (by linarith : (0 : ℝ) < 2 * (m : ℝ)) (by linarith : 2 * (m : ℝ) ≤ 2 * x)])
    have hq' : (x / 2) * log 4 / (3 * log (2 * x)) ≤ (m : ℝ) * log 4 / (3 * log ((2 * m : ℕ) : ℝ)) := by
      push_cast; exact hq
    linarith [hq, hq', sqrt_le_sqrt (show (2 * (m : ℝ)) ≤ 2 * x by linarith),
      sqrt_le_sqrt (show ((2 * m : ℕ) : ℝ) ≤ 2 * x by push_cast; linarith)]
  set L := ⌊x / 16⌋₊
  have hL4 : 4 * x ^ (1 - δ) ≤ L := by
    have hxs : x = x ^ δ * x ^ (1 - δ) := by rw [← rpow_add hx0]; simp
    have := mul_le_mul_of_nonneg_right hF2 (by positivity : 0 ≤ x ^ (1 - δ))
    linarith [Nat.lt_floor_add_one (x / 16)]
  set k := min (K m) L
  have hkR : (k : ℝ) = min (K m : ℝ) L := Nat.cast_min ..
  have hk4 : 4 * x ^ (1 - δ) ≤ k := by rw [hkR]; exact le_min hK hL4
  have hkx : (k : ℝ) ≤ x / 16 := by rw [hkR]; exact (min_le_right _ _).trans (Nat.floor_le (by positivity))
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (s := (Ioc m (2 * m)).filter Nat.Prime) (n := k) (min_le_left _ _)
  have hTp : ∀ p ∈ T, p.Prime ∧ x ≤ p ∧ (p : ℝ) < 2 * x := fun p hp => by
    obtain ⟨hpI, hpr⟩ := mem_filter.1 (hTsub hp); obtain ⟨h1, h2⟩ := mem_Ioc.1 hpI
    refine ⟨hpr, by have : (m : ℝ) + 1 ≤ p := by { exact_mod_cast (show m + 1 ≤ p by omega) }; linarith, ?_⟩
    have hne : p ≠ 2 * m := fun h => by have := hpr.eq_one_or_self_of_dvd 2 ⟨m, h⟩; omega
    have : (p : ℝ) ≤ 2 * m - 1 := by
      have : ((2 * m - 1 : ℕ) : ℝ) = 2 * m - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← this]; exact_mod_cast (show p ≤ 2 * m - 1 by omega)
    linarith
  let A p := cls N p (a p)
  have hcardR : ((T.biUnion A).card : ℝ) ≤ sievedCard N a x (2 * x) := by
    classical
    exact_mod_cast card_le_card (show T.biUnion A ⊆ sievedSet N a x (2 * x) from fun n hn => by
      obtain ⟨p, hp, hn⟩ := mem_biUnion.1 hn; obtain ⟨hpr, h1, h2⟩ := hTp p hp
      simp only [A, cls, mem_filter] at hn; exact mem_filter.2 ⟨hn.1, p, hpr, h1, h2, hn.2⟩)
  have hAp : ∀ p ∈ T, (N : ℝ) / (2 * x) - 1 ≤ (A p).card := fun p hp => by
    obtain ⟨hpr, _, h2⟩ := hTp p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have h1 : (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
      rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
      have : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast Nat.lt_div_mul_add (a := N) hpr.pos
      linarith
    have h3 : (N : ℝ) / (2 * x) ≤ N / p := div_le_div_of_nonneg_left (by positivity) (by linarith) h2.le
    have h4 : ((N / p : ℕ) : ℝ) ≤ (A p).card := by exact_mod_cast cls_ge N p hpr.pos (a p)
    linarith
  have hApq : ∀ p ∈ T, ∀ q ∈ T.erase p, ((A p ∩ A q).card : ℝ) ≤ N / x ^ 2 + 1 := fun p hp q hq => by
    obtain ⟨hpr, hpx, _⟩ := hTp p hp; obtain ⟨hqr, hqx, _⟩ := hTp q (mem_of_mem_erase hq)
    have h2 : ((N / (p * q) : ℕ) : ℝ) ≤ N / (p * q) := by simpa using Nat.cast_div_le (α := ℝ) (m := N) (n := p * q)
    have h3 : (N : ℝ) / (p * q) ≤ N / x ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by rw [sq]; exact mul_le_mul hpx hqx hx0.le (by linarith))
    have h4 : ((A p ∩ A q).card : ℝ) ≤ ((N / (p * q) : ℕ) : ℝ) + 1 := by
      exact_mod_cast inter_le N p q hpr hqr (ne_of_mem_erase hq).symm (a p) (a q)
    linarith
  have hS1 : (k : ℝ) * ((N : ℝ) / (2 * x) - 1) ≤ ∑ p ∈ T, ((A p).card : ℝ) := by
    have := sum_le_sum hAp; rwa [sum_const, hTcard, nsmul_eq_mul] at this
  have hS2 : ∑ p ∈ T, ∑ q ∈ T.erase p, ((A p ∩ A q).card : ℝ) ≤ k * (k * (N / x ^ 2 + 1)) := by
    calc _ ≤ ∑ p ∈ T, ∑ q ∈ T.erase p, ((N : ℝ) / x ^ 2 + 1) := sum_le_sum fun p hp => sum_le_sum fun q hq => hApq p hp q hq
      _ ≤ ∑ _p ∈ T, (k : ℝ) * (N / x ^ 2 + 1) := sum_le_sum fun p _ => by
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hTcard ▸ card_erase_le : (T.erase p).card ≤ k)) (by positivity)
      _ = _ := by rw [sum_const, hTcard, nsmul_eq_mul]
  have hUR : ∑ p ∈ T, ((A p).card : ℝ) ≤ ((T.biUnion A).card : ℝ) + ∑ p ∈ T, ∑ q ∈ T.erase p, ((A p ∩ A q).card : ℝ) := by
    exact_mod_cast union_bd T A
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hq1 : (k : ℝ) * (N / x ^ 2 + 1) ≤ N / (16 * x) + x / 16 := by
    have := mul_le_mul_of_nonneg_right hkx (by positivity : (0 : ℝ) ≤ N / x ^ 2 + 1)
    have : x / 16 * (N / x ^ 2 + 1) = N / (16 * x) + x / 16 := by field_simp
    linarith
  have hq2 : 1 + x / 16 ≤ 3 * N / (16 * x) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hq3 : (N : ℝ) / (2 * x) - N / (16 * x) - N / (4 * x) = 3 * N / (16 * x) := by field_simp; ring
  have hmainR : (k : ℝ) * N / (4 * x) ≤ sievedCard N a x (2 * x) := by
    have := mul_le_mul_of_nonneg_left hq1 hk0
    have := mul_nonneg hk0 (show 0 ≤ 3 * N / (16 * x) - 1 - x / 16 by linarith)
    have : (k : ℝ) * ((N : ℝ) / (2 * x) - 1) - (k : ℝ) * (N / (16 * x) + x / 16) - (k : ℝ) * N / (4 * x) =
        (k : ℝ) * (3 * N / (16 * x) - 1 - x / 16) := by rw [← hq3]; ring
    linarith
  have hfin : (N : ℝ) ^ (1 - ε) ≤ (k : ℝ) * N / (4 * x) := by
    have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
    have h1 : 4 * x ^ (1 - δ) * N / (4 * x) ≤ (k : ℝ) * N / (4 * x) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk4 (by positivity)) (by positivity)
    have h2 : 4 * x ^ (1 - δ) * N / (4 * x) = N * x ^ (-δ) := by
      have : x ^ (1 - δ) = x * x ^ (-δ) := by rw [← rpow_one_add' hx0.le (ne_of_gt (by linarith))]; ring_nf
      rw [this]; field_simp
    have h3 : x ^ (-δ) = (N : ℝ) ^ (-(α * δ)) := by rw [← rpow_mul (by linarith)]; ring_nf
    have h4 : (N : ℝ) * (N : ℝ) ^ (-(α * δ)) = (N : ℝ) ^ (1 - α * δ) := by
      rw [← rpow_one_add' (by linarith) (ne_of_gt (by nlinarith))]; ring_nf
    have h5 : (N : ℝ) ^ (1 - ε) ≤ (N : ℝ) ^ (1 - α * δ) := rpow_le_rpow_of_exponent_le hNR (by linarith)
    rw [h2, h3, h4] at h1; linarith
  linarith
