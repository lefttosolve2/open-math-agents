import OMAStatements.S_mo_184712
import Mathlib

namespace OMA.W184712

open OMA.S_mo_184712 Finset

theorem diag_sq (i : ℕ) : diagEntry i false ^ 2 + diagEntry i true ^ 2 = 1 / (2 : ℚ) ^ i := by
  unfold diagEntry
  rcases Nat.even_or_odd i with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : (t + t + 1) / 2 = t := by omega
    have h2 : (t + t) % 2 = 0 := by omega
    simp only [h1, h2, true_or, if_true, Bool.true_eq_false, false_or, zero_ne_one, if_false]
    rw [show t + t = 2 * t by ring]
    ring
  · have h1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    have h2 : (2 * t + 1) % 2 = 1 := by omega
    simp only [h1, h2, true_or, or_true, if_true]
    ring

theorem gram_eq {N : ℕ} (i j : Fin N) : gram i j = 1 + if i = j then 1 / (2 : ℚ) ^ i.val else 0 := by
  unfold gram
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [design, one_mul]
  congr 1
  by_cases hij : i = j
  · subst hij
    simp only [if_true]
    rw [Finset.sum_eq_single i]
    · simp only [if_true, Fintype.sum_bool]
      rw [← diag_sq i.val]
      ring
    · intro b _ hb
      simp [hb]
    · simp
  · simp only [hij, if_false]
    apply Finset.sum_eq_zero
    intro l _
    apply Finset.sum_eq_zero
    intro k _
    by_cases hl : l = i
    · subst hl; simp [hij]
    · simp [hl]

theorem rhs_eq {N : ℕ} (i : Fin N) : rhs i = 1 := by
  unfold rhs
  rw [Fintype.sum_option]
  simp [design, response]

theorem normal_iff (m : ℕ) (S : Finset (Fin m)) (b : Fin m → ℚ) :
    NormalEq S b ↔ b = candidate S := by
  have hmass : 0 ≤ mass S := by
    unfold mass; positivity
  have hpos : 0 < 1 + mass S := by linarith
  have key : ∀ (b : Fin m → ℚ) (i : Fin m), i ∈ S →
      ∑ j ∈ S, gram i j * b j = (∑ j ∈ S, b j) + b i / 2 ^ i.val := by
    intro b i hi
    simp only [gram_eq, add_mul, one_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq S i, if_pos hi]
    ring
  constructor
  · rintro ⟨h0, h1⟩
    set B := ∑ j ∈ S, b j with hB
    have hbi : ∀ i ∈ S, b i = 2 ^ i.val * (1 - B) := by
      intro i hi
      have := h1 i hi
      rw [key b i hi, rhs_eq] at this
      field_simp at this
      linear_combination this
    have hBeq : B = (1 - B) * mass S := by
      calc B = ∑ j ∈ S, 2 ^ j.val * (1 - B) := Finset.sum_congr rfl hbi
        _ = (1 - B) * mass S := by rw [← Finset.sum_mul, mul_comm]; rfl
    have h1B : 1 - B = 1 / (1 + mass S) := by
      field_simp
      linear_combination -hBeq
    funext i
    unfold candidate
    split_ifs with hi
    · rw [hbi i hi, h1B]; ring
    · exact h0 i hi
  · rintro rfl
    refine ⟨fun i hi => by simp [candidate, hi], fun i hi => ?_⟩
    rw [key _ i hi, rhs_eq]
    have hs : ∑ j ∈ S, candidate S j = mass S / (1 + mass S) := by
      unfold mass
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      simp [candidate, hj, mass]
    rw [hs]
    simp only [candidate, if_pos hi]
    field_simp
    ring

/-! ## Integrality at a prime -/

def Ig (q : ℕ) (x : ℚ) : Prop := ¬ q ∣ x.den

theorem Ig_add {q : ℕ} (hq : q.Prime) {x y : ℚ} (hx : Ig q x) (hy : Ig q y) : Ig q (x + y) := by
  intro h
  rcases (Nat.Prime.dvd_mul hq).1 (h.trans (Rat.add_den_dvd x y)) with h1 | h1
  · exact hx h1
  · exact hy h1

theorem Ig_mul {q : ℕ} (hq : q.Prime) {x y : ℚ} (hx : Ig q x) (hy : Ig q y) : Ig q (x * y) := by
  intro h
  rcases (Nat.Prime.dvd_mul hq).1 (h.trans (Rat.mul_den_dvd x y)) with h1 | h1
  · exact hx h1
  · exact hy h1

theorem Ig_nat {q : ℕ} (hq : q.Prime) (a : ℕ) : Ig q (a : ℚ) := by
  intro h
  rw [Rat.den_natCast, Nat.dvd_one] at h
  exact hq.one_lt.ne' h

theorem Ig_neg {q : ℕ} {x : ℚ} (hx : Ig q x) : Ig q (-x) := by
  unfold Ig; rwa [Rat.neg_den]

theorem Ig_sum {q : ℕ} (hq : q.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, Ig q (f i)) : Ig q (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using Ig_nat hq 0
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact Ig_add hq (h a (Finset.mem_cons_self a s))
      (ih (fun i hi => h i (Finset.mem_cons_of_mem hi)))

theorem Ig_div_nat {q : ℕ} (hq : q.Prime) (a b : ℕ) (hb : ¬ q ∣ b) (hb0 : 0 < b) :
    Ig q ((a : ℚ) / b) := by
  rw [div_eq_mul_inv]
  apply Ig_mul hq (Ig_nat hq a)
  unfold Ig
  rw [Rat.inv_natCast_den_of_pos hb0]
  exact hb

theorem not_Ig_pow_div {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (m : ℕ) :
    ¬ Ig q ((2 : ℚ) ^ m / q) := by
  intro h
  apply h
  have hcop : Nat.Coprime ((2 : ℤ) ^ m).natAbs ((q : ℤ)).natAbs := by
    have e1 : ((2 : ℤ) ^ m).natAbs = 2 ^ m := by simp
    have e2 : ((q : ℤ)).natAbs = q := by simp
    rw [e1, e2]
    exact Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2))
  have h1 := Rat.den_div_eq_of_coprime (a := (2 : ℤ) ^ m) (b := (q : ℤ))
    (by exact_mod_cast hq.pos) hcop
  have e : ((2 : ℚ) ^ m / q) = (((2 : ℤ) ^ m : ℤ) : ℚ) / ((q : ℤ) : ℚ) := by push_cast; ring
  rw [e]
  have h2 : ((((2 : ℤ) ^ m : ℤ) : ℚ) / ((q : ℤ) : ℚ)).den = q := by exact_mod_cast h1
  rw [h2]

/-! ## Binary masses -/

def nmass {M : ℕ} (S : Finset (Fin M)) : ℕ := ∑ j ∈ S, 2 ^ j.val

theorem mass_eq {M : ℕ} (S : Finset (Fin M)) : mass S = (nmass S : ℚ) := by
  simp [mass, nmass]

theorem nmass_map {M : ℕ} (S : Finset (Fin M)) :
    nmass S = ∑ i ∈ S.map Fin.valEmbedding, 2 ^ i := by
  rw [nmass, Finset.sum_map]
  rfl

theorem nmass_lt {M : ℕ} (S : Finset (Fin M)) : nmass S < 2 ^ M := by
  rw [nmass_map]
  apply Nat.geomSum_lt (le_refl 2)
  intro k hk
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hk
  exact a.isLt

theorem nmass_inj {M : ℕ} {S T : Finset (Fin M)} (h : nmass S = nmass T) : S = T := by
  rw [nmass_map, nmass_map] at h
  exact Finset.map_injective _ (Finset.geomSum_injective (le_refl 2) h)

def Sq (m v : ℕ) : Finset (Fin (m + 1)) :=
  Finset.univ.filter (fun i => i.val ∈ v.bitIndices)

theorem nmass_Sq (m v : ℕ) (hv : v < 2 ^ (m + 1)) : nmass (Sq m v) = v := by
  rw [nmass_map]
  have : (Sq m v).map Fin.valEmbedding = v.bitIndices.toFinset := by
    ext i
    simp only [Finset.mem_map, Sq, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, List.mem_toFinset]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hi
      have h1 := Nat.two_pow_le_of_mem_bitIndices hi
      have h2 : i < m + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (h1.trans_lt hv)
      exact ⟨⟨i, h2⟩, hi, rfl⟩
  rw [this, Finset.sum_toFinset_bitIndices_two_pow]

theorem last_mem_Sq (m v : ℕ) (hv : v < 2 ^ (m + 1)) (hv2 : 2 ^ m ≤ v) :
    Fin.last m ∈ Sq m v := by
  by_contra h
  have hlt : nmass (Sq m v) < 2 ^ m := by
    rw [nmass_map]
    apply Nat.geomSum_lt (le_refl 2)
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hk
    have : a ≠ Fin.last m := fun e => h (e ▸ ha)
    exact Fin.val_lt_last this
  rw [nmass_Sq m v hv] at hlt
  omega

/-! ## The key divisibility -/

theorem dvd_den (m q : ℕ) (hm : 1 ≤ m) (hq : q.Prime) (hlo : 2 ^ m < q) (hhi : q ≤ 2 ^ (m + 1)) :
    q ∣ (coordinateAverage (Sq m (q - 1)).card (Fin.last m)).den := by
  have hq2 : q ≠ 2 := by
    intro e
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hv : q - 1 < 2 ^ (m + 1) := by omega
  have hS := nmass_Sq m (q - 1) hv
  have hlast := last_mem_Sq m (q - 1) hv (by omega)
  set S0 := Sq m (q - 1) with hS0
  set k := S0.card
  have hmem : S0 ∈ allOfSize (m + 1) k :=
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩
  have hterm : candidate S0 (Fin.last m) = (2 : ℚ) ^ m / q := by
    simp only [candidate, if_pos hlast, mass_eq, hS, Fin.val_last]
    congr 1
    rw [Nat.cast_sub hq.one_lt.le]
    ring
  have hrest : ∀ S ∈ (allOfSize (m + 1) k).erase S0, Ig q (candidate S (Fin.last m)) := by
    intro S hS'
    have hne : S ≠ S0 := Finset.ne_of_mem_erase hS'
    unfold candidate
    split_ifs with hl
    · rw [mass_eq, Fin.val_last]
      have e : (2 : ℚ) ^ m / (1 + (nmass S : ℚ)) = ((2 ^ m : ℕ) : ℚ) / ((1 + nmass S : ℕ) : ℚ) := by
        push_cast; ring
      rw [e]
      apply Ig_div_nat hq _ _ _ (by omega)
      intro hd
      obtain ⟨c, hc⟩ := hd
      have hlt := nmass_lt S
      have hc1 : c ≠ 0 := by rintro rfl; omega
      have hc2 : c = 1 := by
        by_contra hc2
        have : 2 * q ≤ q * c := by
          rw [mul_comm]; exact Nat.mul_le_mul_left q (by omega)
        omega
      subst hc2
      apply hne
      apply nmass_inj
      rw [hS]
      omega
    · simpa using Ig_nat hq 0
  have hT : ¬ Ig q (∑ S ∈ allOfSize (m + 1) k, candidate S (Fin.last m)) := by
    intro hT
    rw [← Finset.add_sum_erase _ _ hmem, hterm] at hT
    apply not_Ig_pow_div hq hq2 m
    have := Ig_add hq hT (Ig_neg (Ig_sum hq _ _ hrest))
    simpa using this
  by_contra hA
  apply hT
  have hcard : ((allOfSize (m + 1) k).card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨S0, hmem⟩).ne'
  have e : (∑ S ∈ allOfSize (m + 1) k, candidate S (Fin.last m)) =
      coordinateAverage k (Fin.last m) * ((allOfSize (m + 1) k).card : ℚ) := by
    unfold coordinateAverage
    field_simp
  rw [e]
  exact Ig_mul hq hA (Ig_nat hq _)

/-! ## Primes in a dyadic interval (Bertrand-type count) -/

theorem small_part (n : ℕ) (n_large : 2 < n) :
    ∏ x ∈ Finset.range (2 * n / 3 + 1), x ^ (Nat.centralBinom n).factorization x ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt n_large
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact Nat.pow_factorization_choose_le (mul_pos two_pos n_pos)
    have : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le

theorem cb_bound (n : ℕ) (n_large : 2 < n) :
    Nat.centralBinom n ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  conv_lhs => rw [← Nat.prod_pow_factorization_centralBinom n]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (2 * n + 1)) (· ≤ 2 * n / 3)]
  have hsmall : (Finset.range (2 * n + 1)).filter (· ≤ 2 * n / 3) =
      Finset.range (2 * n / 3 + 1) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hsmall]
  apply mul_le_mul' (small_part n n_large)
  set P := (Finset.Ioc n (2 * n)).filter Nat.Prime
  have hsub : P ⊆ (Finset.range (2 * n + 1)).filter (fun x => ¬ x ≤ 2 * n / 3) := by
    intro x hx
    simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hx
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.prod_subset hsub]
  · calc ∏ x ∈ P, x ^ (Nat.centralBinom n).factorization x ≤ ∏ x ∈ P, x := by
          apply Finset.prod_le_prod'
          intro x hx
          simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hx
          refine (pow_right_mono₀ hx.2.one_lt.le ?_).trans (pow_one x).le
          rw [Nat.centralBinom_eq_two_mul_choose]
          apply Nat.factorization_choose_le_one
          nlinarith
      _ ≤ (2 * n) ^ P.card := by
          apply Finset.prod_le_pow_card
          intro x hx
          simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hx
          exact hx.1.2
  · intro x hx hxP
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [P, Finset.mem_filter, Finset.mem_Ioc, not_and] at hxP
    by_cases hp : x.Prime
    · have hxn : x ≤ n := by
        by_contra hc
        exact hxP ⟨by omega, by omega⟩ hp
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hxn (by omega),
        pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]

/-! ## Exponentials beat polynomials -/

theorem exp_beats (K e N : ℕ) : ∃ t ≥ N, K * (t + 1) ^ e < 2 ^ (t + 1) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt e (by norm_num : (1 : ℝ) < 2)
  have h2 : ∀ᶠ x : ℕ in Filter.atTop, (x : ℝ) ^ e / 2 ^ x < 1 / ((K : ℝ) + 1) :=
    h.eventually (gt_mem_nhds (by positivity))
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 h2
  set t := max N a with ht
  refine ⟨t, le_max_left _ _, ?_⟩
  have h3 := ha (t + 1) (by omega)
  have hpos : (0 : ℝ) < 2 ^ (t + 1) := by positivity
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ hpos hK, one_mul] at h3
  have h4 : ((K * (t + 1) ^ e : ℕ) : ℝ) < ((2 ^ (t + 1) : ℕ) : ℝ) := by
    push_cast at h3 ⊢
    have h5 : (0 : ℝ) ≤ ((t : ℝ) + 1) ^ e := by positivity
    nlinarith
  exact_mod_cast h4

/-! ## Assembly of the second part -/

theorem part2 (C d N : ℕ) : ∃ m ≥ N, ∃ k, 1 ≤ k ∧ k ≤ m + 1 ∧
    C * (m + 2) ^ d < Nat.log2 ((coordinateAverage k (Fin.last m)).den) + 1 := by
  obtain ⟨t, htN, ht⟩ := exp_beats (15 + 12 * C * 3 ^ d) (d + 2) (N + 1)
  set m := 2 * t + 1 with hm
  set n := 2 ^ m with hn
  set X := 2 ^ (t + 1) with hXdef
  have hX2 : 2 * n = X * X := by
    rw [hn, hXdef, hm, ← pow_add, ← pow_succ']
    congr 1
    ring
  have hsq : Nat.sqrt (2 * n) = X := by rw [hX2]; exact Nat.sqrt_eq X
  have hX1 : 1 ≤ X := Nat.one_le_two_pow
  have hn8 : 8 ≤ n := by
    rw [hn]
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  set P := (Finset.Ioc n (2 * n)).filter Nat.Prime with hPdef
  have h4 := Nat.four_pow_le_two_mul_add_one_mul_central_binom n
  have hcb := cb_bound n (by omega)
  rw [hsq] at hcb
  have e2 : 2 * n = 2 ^ (m + 1) := by rw [hn, pow_succ]; ring
  have e3 : 2 * n + 1 ≤ 2 ^ (m + 2) := by
    rw [pow_succ, ← e2]; omega
  have hchain : 2 ^ (2 * n) ≤ 2 ^ ((m + 2) + (m + 1) * X + 2 * (2 * n / 3) + (m + 1) * P.card) := by
    calc 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
      _ ≤ (2 * n + 1) * Nat.centralBinom n := h4
      _ ≤ 2 ^ (m + 2) * ((2 * n) ^ X * 4 ^ (2 * n / 3) * (2 * n) ^ P.card) :=
          Nat.mul_le_mul e3 hcb
      _ = 2 ^ ((m + 2) + (m + 1) * X + 2 * (2 * n / 3) + (m + 1) * P.card) := by
          rw [e2, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul,
            ← pow_add, ← pow_add, ← pow_add]
          congr 1
          ring
  have hexp := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hchain
  have hbig : X * X ≤ 3 * (m + 2) + 3 * ((m + 1) * X) + 3 * ((m + 1) * P.card) := by
    have : 3 * (2 * (2 * n / 3)) ≤ 4 * n := by omega
    rw [← hX2]
    omega
  have hP : (m + 1) * (C * (m + 2) ^ d) < P.card := by
    by_contra hle
    push Not at hle
    set R := (m + 1) * (C * (m + 2) ^ d) with hR
    have hW : X * X ≤ (3 * (m + 2) + 3 * (m + 1) + 3 * ((m + 1) * R)) * X := by
      have h1 : 3 * ((m + 1) * P.card) ≤ 3 * ((m + 1) * R) := by
        exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ hle)
      have h2 : 3 * (m + 2) ≤ 3 * (m + 2) * X := Nat.le_mul_of_pos_right _ hX1
      have h3 : 3 * ((m + 1) * R) ≤ 3 * ((m + 1) * R) * X := Nat.le_mul_of_pos_right _ hX1
      have h4 : 3 * ((m + 1) * X) = 3 * (m + 1) * X := by ring
      nlinarith
    have hW2 : X ≤ 3 * (m + 2) + 3 * (m + 1) + 3 * ((m + 1) * R) :=
      Nat.le_of_mul_le_mul_right hW (by omega)
    have hK : 3 * (m + 2) + 3 * (m + 1) + 3 * ((m + 1) * R) ≤
        (15 + 12 * C * 3 ^ d) * (t + 1) ^ (d + 2) := by
      have hu1 : 1 ≤ t + 1 := by omega
      have hm1 : m + 1 = 2 * (t + 1) := by omega
      have hpow : (m + 2) ^ d ≤ 3 ^ d * (t + 1) ^ d := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d
      have hud : t + 1 ≤ (t + 1) ^ (d + 2) := Nat.le_self_pow (by omega) (t + 1)
      have hB : 3 * (m + 2) + 3 * (2 * (t + 1)) ≤ 15 * (t + 1) := by omega
      calc 3 * (m + 2) + 3 * (m + 1) + 3 * ((m + 1) * R)
          = (3 * (m + 2) + 3 * (2 * (t + 1))) +
              12 * ((t + 1) * (t + 1)) * (C * (m + 2) ^ d) := by rw [hR, hm1]; ring
        _ ≤ 15 * (t + 1) ^ (d + 2) + 12 * ((t + 1) * (t + 1)) * (C * (3 ^ d * (t + 1) ^ d)) := by
            apply Nat.add_le_add (hB.trans (Nat.mul_le_mul_left 15 hud))
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C hpow)
        _ = (15 + 12 * C * 3 ^ d) * (t + 1) ^ (d + 2) := by ring
    exact absurd (lt_of_le_of_lt (hW2.trans hK) ht) (lt_irrefl _)
  have hmaps : ∀ q ∈ P, (Sq m (q - 1)).card ∈ Finset.Icc 1 (m + 1) := by
    intro q hq
    simp only [hPdef, Finset.mem_filter, Finset.mem_Ioc] at hq
    have hv : q - 1 < 2 ^ (m + 1) := by omega
    have hl := last_mem_Sq m (q - 1) hv (by omega)
    refine Finset.mem_Icc.2 ⟨Finset.card_pos.2 ⟨_, hl⟩, ?_⟩
    calc (Sq m (q - 1)).card ≤ (Finset.univ : Finset (Fin (m + 1))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = m + 1 := by simp
  obtain ⟨k, hk, hcard⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps
    (by rw [Nat.card_Icc]; simpa using hP)
  refine ⟨m, by omega, k, (Finset.mem_Icc.1 hk).1, (Finset.mem_Icc.1 hk).2, ?_⟩
  set Pk := P.filter (fun q => (Sq m (q - 1)).card = k) with hPk
  set D := (coordinateAverage k (Fin.last m)).den
  have hdvd : ∏ q ∈ Pk, q ∣ D := by
    apply Finset.prod_primes_dvd
    · intro q hq
      simp only [hPk, hPdef, Finset.mem_filter] at hq
      exact hq.1.2.prime
    · intro q hq
      simp only [hPk, hPdef, Finset.mem_filter, Finset.mem_Ioc] at hq
      have := dvd_den m q (by omega) hq.1.2 hq.1.1.1 (by rw [← e2]; exact hq.1.1.2)
      rw [hq.2] at this
      exact this
  have hle : n ^ Pk.card ≤ ∏ q ∈ Pk, q := by
    apply Finset.pow_card_le_prod
    intro q hq
    simp only [hPk, hPdef, Finset.mem_filter, Finset.mem_Ioc] at hq
    exact hq.1.1.1.le
  have hD : 2 ^ (m * Pk.card) ≤ D := by
    rw [pow_mul, ← hn]
    exact hle.trans (Nat.le_of_dvd (Rat.den_pos _) hdvd)
  rw [Nat.log2_eq_log_two]
  have hlog := Nat.le_log_of_pow_le (by norm_num) hD
  have : Pk.card ≤ m * Pk.card := Nat.le_mul_of_pos_left _ (by omega)
  omega

end OMA.W184712

theorem OMA.solution : type_of% @OMA.S_mo_184712.main :=
  ⟨OMA.W184712.normal_iff, OMA.W184712.part2⟩
