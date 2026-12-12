import OMAReductions.R_oeis_a192628_R1_H1_R1

-- Credit: @chaselario

open PowerSeries Finset
open OMA.S_oeis_a192628 (S)
open OMA.S_oeis_a192628 renaming Sigma → σ₀

-- Frobenius doubles exponents without changing the coefficients over F₂.
private lemma square_coeff (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f ^ 2) = if 2 ∣ n then coeff (n / 2) f else 0 := by
  have h := MvPowerSeries.map_frobenius_expand 2 (by decide) (σ := Unit) (f := f)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply] at h
  have hh : f ^ 2 = PowerSeries.expand 2 (by decide) f := h.symm
  rw [hh, coeff_expand]

-- Every new divisor after doubling the index is even.
private lemma double_sigma (m : ℕ) : coeff (2 * m) σ₀ = coeff m σ₀ := by
  by_cases hm : m = 0
  · subst m
    rfl
  simp only [σ₀, coeff_mk, if_neg hm, if_neg (show 2 * m ≠ 0 by omega),
    ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  symm
  apply Finset.sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (Nat.mem_divisors.mp hd).1 _, by omega⟩
  · intro d hd hnot
    apply (ZMod.natCast_eq_zero_iff d 2).mpr
    by_contra h2
    have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    exact hnot (Nat.mem_divisors.mpr ⟨hcop.dvd_of_dvd_mul_left (Nat.mem_divisors.mp hd).1, hm⟩)

-- Triangular exponents are indexed by odd squares 8n+1. The bijection
-- below uses signed roots to avoid boundary cases in the inverse map.
private def tri (n : ℕ) : Prop := ∃ a : ℤ, a ^ 2 = 8 * (n : ℤ) + 1

private lemma oddSq (a : ℤ) (ha : a % 2 = 1) : ∃ n : ℕ, a ^ 2 = 8 * (n : ℤ) + 1 := by
  have h8 : a ^ 2 % 8 = 1 := by
    have h : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
    rw [pow_two, Int.mul_emod]
    rcases h with h | h | h | h <;> rw [h] <;> norm_num
  have := sq_nonneg a
  exact ⟨((a ^ 2 - 1) / 8).toNat, by omega⟩

private lemma oddRoot (a : ℤ) (ha : a ^ 2 % 2 = 1) : a % 2 = 1 := by
  rw [pow_two, Int.mul_emod] at ha
  by_contra h
  rw [show a % 2 = 0 by omega] at ha
  norm_num at ha

private def lhsPair (p : ℕ × ℕ) : Prop :=
  tri p.1 ∧ 2 ∣ p.1 ∧ tri p.2 ∧ ¬ 2 ∣ p.2

private def rhsPair (q : ℕ × ℕ) : Prop :=
  (2 ∣ q.1 ∧ tri (q.1 / 2)) ∧ (8 ∣ q.2 ∧ tri (q.2 / 8))

-- The signed product is lost when squaring, but its residue mod 8
-- uniquely recovers the sign on the right.
private def matchPair (p q : ℕ × ℕ) : Prop :=
  (8 * (p.1 : ℤ) + 1) * (8 * (p.2 : ℤ) + 1) =
    (4 * (q.1 : ℤ) + 1 - 4 * ((q.2 : ℤ) + 1)) ^ 2

private lemma uniqueLeft {p u q : ℕ × ℕ} (hp : lhsPair p) (hu : lhsPair u)
    (hs : p.1 + p.2 = u.1 + u.2) (h : matchPair p q) (h' : matchPair u q) : p = u := by
  have hsum : (p.1 : ℤ) + p.2 = (u.1 : ℤ) + u.2 := by exact_mod_cast hs
  unfold matchPair at h h'
  have hfac : 64 * (((p.1 : ℤ) - u.1) * ((p.1 : ℤ) - u.2)) = 0 := by
    linear_combination 64 * (p.1:ℤ) * hsum - h + h' + 8 * hsum
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (by decide)) with he | he
  · exact Prod.ext (by omega) (by omega)
  · have := hp.2.1
    have := hu.2.2.2
    omega

private lemma uniqueRight {p q v : ℕ × ℕ}
    (hs : q.1 + q.2 = v.1 + v.2) (h : matchPair p q) (h' : matchPair p v) : q = v := by
  unfold matchPair at h h'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.symm.trans h') with he | he
  · exact Prod.ext (by omega) (by omega)
  · omega

private lemma matchRight (p : ℕ × ℕ) (hp : lhsPair p) :
    ∃ q : ℕ × ℕ, rhsPair q ∧ p.1 + p.2 = q.1 + q.2 + 1 ∧ matchPair p q := by
  obtain ⟨⟨a, ha⟩, he, ⟨b, hb⟩, ho⟩ := hp
  have ha2 := oddRoot a (by omega)
  have hb2 := oddRoot b (by omega)
  obtain ⟨v, hv, hd⟩ : ∃ v : ℤ, v ^ 2 = 8 * (p.2 : ℤ) + 1 ∧ (a - v) % 4 = 0 := by
    by_cases h : (a - b) % 4 = 0
    · exact ⟨b, hb, h⟩
    · exact ⟨-b, by rw [neg_sq, hb], by omega⟩
  let c := (a + v) / 2
  let d := (a - v) / 4
  have hac : a = c + 2 * d := by dsimp [c,d]; omega
  have hvc : v = c - 2 * d := by dsimp [c,d]; omega
  obtain ⟨r, hr⟩ := oddSq c (by omega)
  rw [hac] at ha
  rw [hvc] at hv
  have ht : 8 * ((p.1 : ℤ) + p.2) = 16 * r + 8 * d ^ 2 := by
    linear_combination -ha - hv + 2 * hr
  obtain ⟨s, hs⟩ := oddSq d (oddRoot d (by omega))
  refine ⟨(2 * r, 8 * s), ?_, ?_, ?_⟩
  · simp only [rhsPair, dvd_mul_right, Nat.mul_div_cancel_left, Nat.succ_pos, true_and]
    exact ⟨⟨c, hr⟩, ⟨d, hs⟩⟩
  · dsimp only
    omega
  · unfold matchPair
    dsimp only
    push_cast
    rw [← ha, ← hv]
    have hh : 4 * (2 * (r : ℤ)) + 1 = c ^ 2 := by omega
    rw [hh, ← hs]
    ring

private lemma matchLeft (q : ℕ × ℕ) (hq : rhsPair q) :
    ∃ p : ℕ × ℕ, lhsPair p ∧ p.1 + p.2 = q.1 + q.2 + 1 ∧ matchPair p q := by
  obtain ⟨⟨he, c, hc⟩, ho, d, hd⟩ := hq
  have hc' : 4 * (q.1 : ℤ) + 1 = c ^ 2 := by omega
  have hd' : (q.2 : ℤ) + 1 = d ^ 2 := by omega
  have co := oddRoot c (by omega)
  obtain ⟨i, hi⟩ := oddSq (c + 2*d) (by omega)
  obtain ⟨j, hj⟩ := oddSq (c - 2*d) (by omega)
  have hsum : 8 * ((i : ℤ) + j) = 8 * ((q.1 : ℤ) + q.2 + 1) := by
    linear_combination -hi - hj - 2 * hc' - 8 * hd'
  have hm : matchPair (i,j) q := by
    unfold matchPair
    dsimp only
    rw [← hi, ← hj, hc', hd']
    ring
  by_cases h : 2 ∣ i
  · exact ⟨(i,j), ⟨⟨_, hi⟩, h, ⟨_, hj⟩, by dsimp; omega⟩, by dsimp; omega, hm⟩
  · refine ⟨(j,i), ⟨⟨_, hj⟩, by dsimp; omega, ⟨_, hi⟩, h⟩, by dsimp; omega, ?_⟩
    unfold matchPair at hm ⊢
    rw [mul_comm]
    exact hm

open Finset.HasAntidiagonal
open scoped Classical

private lemma pair_card (n : ℕ) :
    ((antidiagonal (n + 1)).filter lhsPair).card = ((antidiagonal n).filter rhsPair).card := by
  have aux : ∀ p ∈ (antidiagonal (n + 1)).filter lhsPair,
      ∃ q ∈ (antidiagonal n).filter rhsPair, matchPair p q := by
    intro p hp
    obtain ⟨hs, hl⟩ := mem_filter.mp hp
    have hps : p.1 + p.2 = n + 1 := by simpa using hs
    obtain ⟨q, hr, ht, h⟩ := matchRight p hl
    exact ⟨q, mem_filter.mpr ⟨by simpa using (show q.1 + q.2 = n by omega), hr⟩, h⟩
  choose f hf hr using aux
  refine Finset.card_bij f hf ?_ ?_
  · intro p hp u hu h
    have h1 := mem_filter.mp hp
    have h2 := mem_filter.mp hu
    have h3 := hr p hp
    rw [h] at h3
    apply uniqueLeft h1.2 h2.2 _ h3 (hr u hu)
    exact (show p.1 + p.2 = n + 1 by simpa using h1.1).trans
      (show u.1 + u.2 = n + 1 by simpa using h2.1).symm
  · intro q hq
    obtain ⟨hs, hq'⟩ := mem_filter.mp hq
    have hqs : q.1 + q.2 = n := by simpa using hs
    obtain ⟨p, hl, ht, h⟩ := matchLeft q hq'
    have hp : p ∈ (antidiagonal (n + 1)).filter lhsPair :=
      mem_filter.mpr ⟨by simpa using ht.trans (congrArg (· + 1) hqs), hl⟩
    refine ⟨p, hp, uniqueRight ?_ (hr p hp) h⟩
    rw [hqs]
    simpa using (mem_filter.mp (hf p hp)).1

private noncomputable def psi : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if tri n then 1 else 0

private noncomputable def ev : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if tri n ∧ 2 ∣ n then 1 else 0

private noncomputable def od : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if tri n ∧ ¬ 2 ∣ n then 1 else 0

private lemma split_psi : ev + od = psi := by
  ext n
  simp only [map_add, ev, od, psi, coeff_mk]
  by_cases h : 2 ∣ n <;> simp [h]

private lemma coeff8 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f ^ 8) = if 8 ∣ n then coeff (n / 8) f else 0 := by
  rw [show f ^ 8 = ((f ^ 2) ^ 2) ^ 2 by ring, square_coeff, square_coeff, square_coeff]
  simp only [Nat.div_div_eq_div_mul]
  split_ifs <;> first | rfl | omega

private lemma triangular_product : ev * od = X * (psi ^ 2 * psi ^ 8) := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, coeff_zero_eq_constantCoeff_apply, map_mul,
        ← coeff_zero_eq_constantCoeff_apply od, od, coeff_mk]
    simp
  | succ m =>
    rw [coeff_succ_X_mul, coeff_mul, coeff_mul]
    calc
      _ = (((antidiagonal (m + 1)).filter lhsPair).card : ZMod 2) := by
        rw [← Finset.sum_boole]
        refine Finset.sum_congr rfl ?_
        intro p _
        simp only [ev, od, coeff_mk, lhsPair]
        by_cases h₁ : tri p.1 <;> by_cases h₂ : 2 ∣ p.1 <;>
          by_cases h₃ : tri p.2 <;> by_cases h₄ : ¬ 2 ∣ p.2 <;>
          simp only [h₁, h₂, h₃, h₄, true_and, and_true, false_and, and_false, if_true,
            if_false, one_mul, zero_mul, mul_zero]
      _ = (((antidiagonal m).filter rhsPair).card : ZMod 2) := by rw [pair_card]
      _ = _ := by
        rw [← Finset.sum_boole]
        refine Finset.sum_congr rfl ?_
        intro p _
        rw [square_coeff, coeff8]
        simp only [psi, coeff_mk, rhsPair]
        by_cases h₁ : 2 ∣ p.1 <;> by_cases h₂ : tri (p.1 / 2) <;>
          by_cases h₃ : 8 ∣ p.2 <;> by_cases h₄ : tri (p.2 / 8) <;>
          simp only [h₁, h₂, h₃, h₄, and_true, and_false, if_true, if_false, mul_zero, mul_one]

-- Complementary divisors cancel in pairs at an odd index.
private lemma offDiagonal (s : Finset (ℕ × ℕ))
    (h : ∀ p ∈ s, p.1 ≠ p.2) (hs : ∀ p ∈ s, p.swap ∈ s) :
    ∑ _x ∈ s, (1 : ZMod 2) = 0 := by
  refine Finset.sum_involution (fun p _ => p.swap) (fun _ _ => by decide) ?_ hs (fun _ _ => rfl)
  intro p hp _ he
  exact h p hp (congrArg Prod.snd he)

private lemma sigma_odd (n : ℕ) (ho : ¬ 2 ∣ n) :
    coeff n σ₀ = if (∃ b : ℕ, b ^ 2 = n) then 1 else 0 := by
  rw [σ₀, coeff_mk, if_neg (show n ≠ 0 by omega), ArithmeticFunction.sigma_one_apply,
    Nat.cast_sum]
  calc
    _ = ∑ _d ∈ n.divisors, (1 : ZMod 2) := by
      refine Finset.sum_congr rfl ?_
      intro d hd
      apply (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide)
      exact fun he => ho (dvd_trans ((ZMod.natCast_eq_zero_iff d 2).mp he)
        (Nat.mem_divisors.mp hd).1)
    _ = ∑ _p ∈ n.divisorsAntidiagonal, (1 : ZMod 2) := by
      rw [← Nat.map_div_right_divisors, Finset.sum_map]
    _ = _ := by
      split_ifs with h
      · obtain ⟨b, hb⟩ := h
        have hm : (b,b) ∈ n.divisorsAntidiagonal :=
          Nat.mem_divisorsAntidiagonal.mpr ⟨by simpa [pow_two] using hb, by omega⟩
        rw [← Finset.add_sum_erase _ _ hm]
        apply add_eq_left.mpr
        apply offDiagonal
        · rintro ⟨i,j⟩ hp he
          change i = j at he
          subst j
          obtain ⟨hij, ht⟩ := Finset.mem_erase.mp hp
          have h2 : i ^ 2 = b ^ 2 := by rw [hb, pow_two]; exact (Nat.mem_divisorsAntidiagonal.mp ht).1
          have hi : i = b := by nlinarith
          exact hij (by rw [hi])
        · intro p hp
          obtain ⟨hneq, ht⟩ := Finset.mem_erase.mp hp
          refine Finset.mem_erase.mpr ⟨?_, Nat.swap_mem_divisorsAntidiagonal.mpr ht⟩
          exact fun he => hneq (congrArg Prod.swap he)
      · apply offDiagonal
        · intro p hp he
          exact h ⟨p.2, by rw [pow_two, ← he]; simpa [he] using
            (Nat.mem_divisorsAntidiagonal.mp hp).1⟩
        · exact fun _ hp => Nat.swap_mem_divisorsAntidiagonal.mpr hp

private lemma sigma_eq : σ₀ - σ₀ ^ 2 = X * psi ^ 8 := by
  ext n
  rw [map_sub, square_coeff]
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_succ_X_mul, coeff8]
    by_cases hd : 2 ∣ m + 1
    · rw [if_pos hd, if_neg (show ¬8 ∣ m by omega)]
      have h := double_sigma ((m + 1) / 2)
      rw [show 2 * ((m + 1) / 2) = m + 1 by omega] at h
      exact sub_eq_zero.mpr h
    rw [if_neg hd, sub_zero, sigma_odd _ hd, psi, coeff_mk]
    have he : (∃ b : ℕ, b ^ 2 = m + 1) ↔ 8 ∣ m ∧ tri (m / 8) := by
      constructor
      · rintro ⟨b, hb⟩
        have h : (b : ℤ) ^ 2 = m + (1 : ℤ) := by exact_mod_cast hb
        obtain ⟨z, hz⟩ := oddSq b (oddRoot _ (by omega))
        exact ⟨by omega, b, by omega⟩
      · rintro ⟨hm, b, hb⟩
        refine ⟨b.natAbs, ?_⟩
        have hf : (b.natAbs : ℤ) ^ 2 = m + (1 : ℤ) := by rw [Int.natCast_natAbs, sq_abs]; omega
        exact_mod_cast hf
    simp only [he, ite_and]

private lemma sigma_cc : constantCoeff σ₀ = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, σ₀, coeff_mk]
  simp

private lemma psi_cc : constantCoeff psi = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, psi, coeff_mk]
  exact if_pos (show tri 0 from ⟨1, by norm_num⟩)

private lemma inverse_sigma : σ₀ * σ₀⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel σ₀ (by rw [sigma_cc]; exact one_ne_zero)

-- The two pieces of psi are the roots of a quadratic. The constant
-- coefficient singles out the even piece as the product Sigma * psi.
private lemma psi_even : σ₀ * psi = ev := by
  have h : (σ₀ * psi - ev) * (σ₀ * psi - od) = 0 := by
    calc
      _ = (σ₀ * psi) ^ 2 - σ₀ * psi * (ev + od) + ev * od := by ring
      _ = -(σ₀ - σ₀ ^ 2) * psi ^ 2 + X * (psi ^ 2 * psi ^ 8) := by
        rw [split_psi, triangular_product]
        ring
      _ = 0 := by rw [sigma_eq]; ring
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp h).resolve_right
  intro he
  have h0 := congrArg constantCoeff he
  rw [map_sub, map_mul, sigma_cc, psi_cc, ← coeff_zero_eq_constantCoeff_apply od,
    od, coeff_mk, map_zero] at h0
  simp at h0

private lemma even_quotient : ∃ g : PowerSeries (ZMod 2), psi ^ 7 * σ₀⁻¹ = g ^ 2 := by
  let g : PowerSeries (ZMod 2) := PowerSeries.mk fun n => coeff (2 * n) ev
  have h : g ^ 2 = ev := by
    ext n
    rw [square_coeff]
    split_ifs with he
    · rw [show g = PowerSeries.mk (fun n => coeff (2 * n) ev) from rfl, coeff_mk, show 2 * (n / 2) = n by omega]
    · simp [ev, he]
  have hg : constantCoeff g = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, show g = PowerSeries.mk (fun n => coeff (2 * n) ev) from rfl, coeff_mk, ev, coeff_mk]
    simp [show tri 0 from ⟨1, by norm_num⟩]
  have hcancel : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g (by rw [hg]; exact one_ne_zero)
  refine ⟨psi ^ 4 * g⁻¹, ?_⟩
  calc
    _ = psi ^ 7 * σ₀⁻¹ * (g * g⁻¹) ^ 2 := by rw [hcancel, one_pow, mul_one]
    _ = psi ^ 7 * σ₀⁻¹ * ((σ₀ * psi) * (g⁻¹)^2) := by rw [mul_pow, h, psi_even]
    _ = (σ₀ * σ₀⁻¹) * (psi ^ 4 * g⁻¹) ^ 2 := by ring
    _ = _ := by rw [inverse_sigma, one_mul]

-- Only the last term of this finite expansion can contribute at 7 mod 8.
private lemma reciprocal_expansion :
    σ₀⁻¹ = 1 + X * psi ^ 8 + X ^ 3 * (psi ^ 3) ^ 8 +
      X ^ 7 * (psi ^ 7 * σ₀⁻¹) ^ 8 := by
  let F := σ₀⁻¹
  let D := X * psi ^ 8
  have h : F = 1 + D * F ^ 2 := by
    have hid : D * F ^ 2 = F - 1 := by
      dsimp [D,F]
      rw [← sigma_eq, sub_mul, ← mul_pow, inverse_sigma, one_pow, pow_two, ← mul_assoc,
        inverse_sigma, one_mul]
    rw [hid]
    ring
  have hs : ∀ a b : PowerSeries (ZMod 2), (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    ext n
    simp only [square_coeff, map_add]
    split <;> simp
  have h2 : F ^ 2 = 1 + D ^ 2 * F ^ 4 := by
    conv_lhs => rw [h, hs, one_pow, mul_pow, ← pow_mul]
  have h4 : F ^ 4 = 1 + D ^ 4 * F ^ 8 := by
    conv_lhs =>
      rw [show F ^ 4 = (F ^ 2) ^ 2 by ring, h2, hs, one_pow, mul_pow, ← pow_mul, ← pow_mul]
  calc
    _ = 1 + D * (1 + D ^ 2 * (1 + D ^ 4 * F ^ 8)) := by
      exact h.trans (by rw [h2, h4])
    _ = _ := by dsimp [D,F]; ring

theorem OMA.solution : OMA.R_oeis_a192628_R1_H1_R1.H3 := by
  intro k hk h15
  apply hk
  rw [reciprocal_expansion, map_add, map_add, map_add, coeff_one, if_neg (show k ≠ 0 by omega)]
  obtain ⟨g, hg⟩ := even_quotient
  have h1 : coeff k (X * psi ^ 8) = 0 := by
    rw [show k = k - 1 + 1 by omega, coeff_succ_X_mul, coeff8, if_neg (by omega)]
  have h3 : coeff k (X ^ 3 * (psi ^ 3) ^ 8) = 0 := by
    rw [show k = k - 3 + 3 by omega, coeff_X_pow_mul, coeff8, if_neg (by omega)]
  have h7 : coeff k (X ^ 7 * (psi ^ 7 * σ₀⁻¹) ^ 8) = 0 := by
    rw [show k = k - 7 + 7 by omega, coeff_X_pow_mul, coeff8, if_pos (by omega), hg,
      square_coeff, if_neg (by omega)]
  rw [h1, h3, h7]
  simp
