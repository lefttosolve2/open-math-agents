import FormalConjectures.ErdosProblems.«940»
import Mathlib.Analysis.PSeries
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

open Finset Filter
open scoped Topology Pointwise Function NumberTheorySymbols Classical

namespace PowerfulSums

lemma square_cube {n : ℕ} (hn : 0 < n) (hfull : (2 : ℕ).Full n) : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ^ 2 * b ^ 3 = n := by
  obtain ⟨b, c, hb, hc, heq, hsq⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hbcdvd : b ∣ c := (Nat.factorization_le_iff_dvd hb.ne' hc.ne').1 fun p => by
    by_cases hp : p.Prime
    · by_cases hpdvd : p ∣ b
      · have hbp := Nat.factorization_eq_one_of_squarefree hsq hp hpdvd
        have hp2 := (hp.pow_dvd_iff_le_factorization hn.ne').1 (hfull p (Nat.mem_primeFactors.2 ⟨hp, heq ▸ dvd_mul_of_dvd_right hpdvd _, hn.ne'⟩))
        rw [← heq, Nat.factorization_mul (pow_ne_zero _ hc.ne') hb.ne', Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hbp] at hp2
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
  obtain ⟨a, ha⟩ := hbcdvd
  exact ⟨a, b, Nat.pos_of_ne_zero fun h => by simp [h] at ha; omega, hb, by rw [← heq, ha]; ring⟩

lemma nonres_sq {A B p x y : ℕ} (hp : p.Prime) (hχ : jacobiSym (-((A : ℤ) * B)) p = -1)
    (h : p ∣ A * x ^ 2 + B * y ^ 2) : p ^ 2 ∣ A * x ^ 2 + B * y ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hnon : ¬ IsSquare (-((A : ZMod p) * B)) := by simpa only [Int.cast_neg, Int.cast_mul, Int.cast_natCast] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hχ
  have hA : (A : ZMod p) ≠ 0 := fun hz => hnon (by rw [hz, zero_mul, neg_zero]; exact ⟨0, by simp⟩)
  have hs : (A : ZMod p) * (x : ZMod p) ^ 2 + (B : ZMod p) * (y : ZMod p) ^ 2 = 0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 h
  have hy : (y : ZMod p) = 0 := by
    by_contra hy; exact hnon ⟨(A : ZMod p) * (x : ZMod p) / (y : ZMod p), by rw [← pow_two]; field_simp; linear_combination -hs⟩
  rw [hy, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hs
  have hx : (x : ZMod p) = 0 := by by_contra hx; exact pow_ne_zero _ hx ((mul_eq_zero.1 hs).resolve_left hA)
  exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 hx) 2) A)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 hy) 2) B)

private def negP (d p : ℕ) : Prop := p.Prime ∧ J(-(d : ℤ) | p) = -1
private noncomputable def pW (d p : ℕ) : ℝ := if negP d p then (p : ℝ)⁻¹ else 0
private lemma pW_nn (d p : ℕ) : 0 ≤ pW d p := by unfold pW; split <;> positivity

lemma not_summable_negP {d : ℕ} (hd : 0 < d) : ¬ Summable (pW d) := fun hsumAll => by
  have res_cnt (M N p : ℕ) (hp : p.Prime) (hM : 2 ≤ M) : ((Icc 1 N).filter fun j => p ∣ M * j - 1).card ≤ N / p + 1 := by
    let : Fact p.Prime := ⟨hp⟩
    rw [← card_range (N / p + 1)]
    refine card_le_card_of_injOn (· / p) (fun j hj => mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.1 (mem_filter.1 hj).1).2)))
      fun i hi j hj hij => ?_
    obtain ⟨hiR, hiD⟩ := mem_filter.1 hi; obtain ⟨hjR, hjD⟩ := mem_filter.1 hj
    have hi0 := (mem_Icc.1 hiR).1; have hj0 := (mem_Icc.1 hjR).1
    have h_i : (M : ZMod p) * i = 1 := by
      have he := (ZMod.natCast_eq_zero_iff _ _).2 hiD; push_cast [Nat.cast_sub (show 1 ≤ M * i by nlinarith)] at he; exact sub_eq_zero.1 he
    have h_j : (M : ZMod p) * j = 1 := by
      have he := (ZMod.natCast_eq_zero_iff _ _).2 hjD; push_cast [Nat.cast_sub (show 1 ≤ M * j by nlinarith)] at he; exact sub_eq_zero.1 he
    have hq : i % p = j % p := (ZMod.natCast_eq_natCast_iff' ..).1 (mul_left_cancel₀ (fun h => by simp [h] at h_i) (h_i.trans h_j.symm))
    change i / p = j / p at hij; rw [← Nat.div_add_mod i p, ← Nat.div_add_mod j p, hij, hq]
  obtain ⟨s, hs⟩ := hsumAll.vanishing (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  obtain ⟨K, hK⟩ := exists_nat_subset_range s
  let M := 4 * d * K.factorial; have hM : 2 ≤ M := by dsimp [M]; nlinarith [Nat.factorial_pos K]
  obtain ⟨t, ht⟩ := hsumAll.vanishing (Iio_mem_nhds (show (0 : ℝ) < 1 / (4 * M) by positivity))
  obtain ⟨N₀, hN₀⟩ := exists_nat_subset_range t; let N := max N₀ 1
  let P := (Icc (K + 1) (M * N)).filter (negP d)
  have hcover : Icc 1 N ⊆ P.biUnion fun p => (Icc 1 N).filter fun j => p ∣ M * j - 1 := fun j hj => by
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.1 hj
    have hMj : 1 ≤ M * j := by nlinarith
    have hMj' : 0 < M * j - 1 := by
      have : M ≤ M * j := by simpa using Nat.mul_le_mul_left M hj₁
      omega
    have hmod' : M * j - 1 ≡ 4 * d - 1 [MOD 4 * d] := Nat.ModEq.sub hMj (by omega)
      (by change (M * j) % (4 * d) = (4 * d) % (4 * d); rw [Nat.mod_self, Nat.mod_eq_zero_of_dvd ⟨K.factorial * j, by dsimp [M]; ring⟩]) rfl
    have hjodd : Odd (M * j - 1) := Nat.odd_iff.2 (by
      have : M * j = 4 * (d * K.factorial * j) := by dsimp [M]; ring
      omega)
    have hlast : J(-(d : ℤ) | 4 * d - 1) = -1 := by
      let q := 4 * d - 1; have hqm : q % 4 = 3 := by dsimp [q]; omega
      have ho : Odd q := Nat.odd_iff.2 (by omega)
      have htwo : (2 : ℤ).gcd (q : ℤ) = 1 := by simpa [Int.gcd_eq_natAbs, Nat.Coprime] using ho.coprime_two_left
      have hfour : J(4 | q) = 1 := by convert jacobiSym.sq_one' htwo using 2; norm_num
      have hn : J(-1 | q) = -1 := by rw [jacobiSym.at_neg_one ho, ZMod.χ₄_nat_three_mod_four hqm]
      have hm : J((-(d : ℤ)) * 4 | q) = J(-1 | q) := jacobiSym.mod_left' (by
        rw [show (-(d : ℤ)) * 4 = -1 - q by dsimp [q]; push_cast [Nat.cast_sub (show 1 ≤ 4 * d by omega)]; ring, Int.sub_emod_right])
      rwa [jacobiSym.mul_left, hfour, mul_one, hn] at hm
    have hjχ : J(-(d : ℤ) | M * j - 1) = -1 := by
      rw [jacobiSym.mod_right _ hjodd, show (-(d : ℤ)).natAbs = d by simp]
      change (M * j - 1) % (4 * d) = (4 * d - 1) % (4 * d) at hmod'
      rw [hmod', Nat.mod_eq_of_lt (by omega)]; exact hlast
    have ⟨p, hpp, hpdiv, hpχ⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ M * j - 1 ∧ J(-(d : ℤ) | p) = -1 := by
      by_contra! hnone
      have hpos : 0 ≤ J(-(d : ℤ) | M * j - 1) := by
        unfold jacobiSym; refine List.prod_nonneg fun z hz => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_pmap.1 hz; have hp' := Nat.prime_of_mem_primeFactorsList hp
        let : Fact p.Prime := ⟨hp'⟩; rw [jacobiSym.legendreSym.to_jacobiSym]
        rcases jacobiSym.trichotomy (-(d : ℤ)) p with h0 | h1 | hn
        · simp [h0]
        · simp [h1]
        · exact (hnone p hp' (Nat.dvd_of_mem_primeFactorsList hp) hn).elim
      omega
    have hpK : K < p := by
      by_contra! hle
      have hpM : p ∣ M := dvd_mul_of_dvd_right (Nat.dvd_factorial hpp.pos hle) (4 * d)
      exact hpp.not_dvd_one (by convert Nat.dvd_sub (dvd_mul_of_dvd_left hpM j) hpdiv using 1; omega)
    exact mem_biUnion.2 ⟨p, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, (Nat.le_of_dvd hMj' hpdiv).trans ((Nat.sub_le ..).trans (Nat.mul_le_mul_left _ hj₂))⟩, hpp, hpχ⟩,
      mem_filter.2 ⟨hj, hpdiv⟩⟩
  let Q := P.filter (· ≤ N); let R := P.filter fun p => ¬ p ≤ N
  have hQ : ∑ p ∈ Q, pW d p < 1 / 8 := hs Q (disjoint_left.2 fun p hq hps => by
    have := (mem_Icc.1 (mem_filter.1 (mem_filter.1 hq).1).1).1; have := mem_range.1 (hK hps); omega)
  have hR : ∑ p ∈ R, pW d p < 1 / (4 * M) := ht R (disjoint_left.2 fun p hq hps => by
    have := (mem_filter.1 hq).2; have := mem_range.1 (hN₀ hps); dsimp [N] at *; omega)
  have hsum : (N : ℝ) ≤ ∑ p ∈ P, (((Icc 1 N).filter fun j => p ∣ M * j - 1).card : ℝ) := by
    exact_mod_cast (show N = (Icc 1 N).card by simp [Nat.card_Icc]).trans_le ((card_le_card hcover).trans card_biUnion_le)
  have hQbound : (∑ p ∈ Q, (((Icc 1 N).filter fun j => p ∣ M * j - 1).card : ℝ)) ≤ 2 * N * ∑ p ∈ Q, pW d p := by
    rw [mul_sum]; refine sum_le_sum fun p hp => ?_
    obtain ⟨hpP, hpN⟩ := mem_filter.1 hp; have hpneg := (mem_filter.1 hpP).2
    have hp' : (0 : ℝ) < p := by exact_mod_cast hpneg.1.pos
    have hrat : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := (le_div_iff₀ hp').2 (by exact_mod_cast Nat.div_mul_le_self N p)
    have hrat1 : (1 : ℝ) ≤ (N : ℝ) / p := (le_div_iff₀ hp').2 (by rw [one_mul]; exact_mod_cast hpN)
    have hbound : (((Icc 1 N).filter fun j => p ∣ M * j - 1).card : ℝ) ≤ ((N / p : ℕ) : ℝ) + 1 := by exact_mod_cast res_cnt M N p hpneg.1 hM
    rw [pW, if_pos hpneg, ← div_eq_mul_inv, mul_div_assoc]; linarith
  have hRbound : (∑ p ∈ R, (((Icc 1 N).filter fun j => p ∣ M * j - 1).card : ℝ)) ≤ M * N * ∑ p ∈ R, pW d p := by
    rw [mul_sum]; refine sum_le_sum fun p hp => ?_
    obtain ⟨hpP, hpN⟩ := mem_filter.1 hp; have hpneg := (mem_filter.1 hpP).2
    have hp' : (0 : ℝ) < p := by exact_mod_cast hpneg.1.pos
    have hb : (((Icc 1 N).filter fun j => p ∣ M * j - 1).card : ℝ) ≤ 1 := by
      exact_mod_cast (by simpa [Nat.div_eq_of_lt (by omega : N < p)] using res_cnt M N p hpneg.1 hM)
    refine hb.trans ?_; rw [pW, if_pos hpneg, ← div_eq_mul_inv, le_div_iff₀ hp', one_mul]
    exact_mod_cast (mem_Icc.1 (mem_filter.1 hpP).1).2
  rw [← sum_filter_add_sum_filter_not P (· ≤ N)] at hsum
  have hN0 : 0 < N := by dsimp [N]; omega
  have h₁ := mul_lt_mul_of_pos_left hQ (by positivity : (0 : ℝ) < 2 * N)
  have h₂ := mul_lt_mul_of_pos_left hR (by positivity : (0 : ℝ) < M * N)
  rw [show (M : ℝ) * N * (1 / (4 * M)) = N / 4 by field_simp] at h₂
  change (N : ℝ) ≤ (∑ p ∈ Q, _) + ∑ p ∈ R, _ at hsum; linarith

lemma finite_sieve_ratio (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ) (hN : (∏ p : ↥P, p.val ^ 2) ≤ N)
    (A : Finset ℕ) (hA : A ⊆ range N) (hgood : ∀ x ∈ A, ∀ p ∈ P, p ∣ x → p ^ 2 ∣ x) :
    (A.card : ℝ) / N ≤ 2 * ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) := by
  let allowed (p : ℕ) := (range (p ^ 2)).filter fun r => ¬ p ∣ r ∨ r = 0
  have card_allowed {p : ℕ} (hp : p.Prime) : (allowed p).card = p ^ 2 - (p - 1) := by
    let bad := (Ico 1 p).map ⟨(p * ·), fun _ _ h => mul_left_cancel₀ hp.ne_zero h⟩
    have hbad : bad ⊆ range (p ^ 2) := fun r hr => by
      obtain ⟨k, hk, rfl⟩ := mem_map.1 hr; exact mem_range.2 (by change p * k < p ^ 2; rw [sq]; exact Nat.mul_lt_mul_of_pos_left (mem_Ico.1 hk).2 hp.pos)
    have heq : allowed p = range (p ^ 2) \ bad := by
      ext r; simp only [allowed, mem_filter, Finset.mem_sdiff]; refine and_congr_right fun hr => ⟨?_, fun hb => ?_⟩
      · rintro (h | rfl) hb
        · obtain ⟨x, _, hxeq⟩ := mem_map.1 hb; exact h ⟨x, hxeq.symm⟩
        · obtain ⟨x, hx, hxeq⟩ := mem_map.1 hb; have := (mem_Ico.1 hx).1; change p * x = 0 at hxeq; nlinarith [hp.pos]
      · by_cases hd : p ∣ r
        · right; obtain ⟨x, rfl⟩ := hd; by_contra hm; apply hb
          have hx : 0 < x := by cases x <;> simp_all
          exact mem_map.2 ⟨x, mem_Ico.2 ⟨hx, Nat.lt_of_mul_lt_mul_left (sq p ▸ mem_range.1 hr)⟩, rfl⟩
        · exact Or.inl hd
    rw [heq, card_sdiff_of_subset hbad, card_range]; simp [bad, Nat.card_Ico]
  let sqp (p : ↥P) := p.val ^ 2; let M := ∏ p : ↥P, sqp p; let K := ∏ p : ↥P, (p.val ^ 2 - (p.val - 1))
  have hS (p : ↥P) : 0 < sqp p := pow_pos (hP p.val p.2).pos _
  have hcop : Pairwise (Nat.Coprime on sqp) := fun a b hab =>
    (((Nat.coprime_primes (hP a.val a.2) (hP b.val b.2)).2 fun h => hab (Subtype.ext h)).pow_left _).pow_right _
  let iso := ZMod.prodEquivPi sqp hcop
  let tag : ↥A → Fin (N / M + 1) × ((p : ↥P) → ↥(allowed p.val)) := fun a =>
    (⟨a.val / M, Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.1 (hA a.2)).le)⟩,
      fun p => ⟨a.val % sqp p, mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ (hS p)),
        if hloc : p.val ∣ a.val % sqp p then Or.inr (Nat.mod_eq_zero_of_dvd (hgood a.val a.2 p.val p.2
          (Nat.dvd_iff_mod_eq_zero.2 (Nat.mod_mod_of_dvd a.val ⟨p.val, sq p.val⟩ ▸ Nat.mod_eq_zero_of_dvd hloc))))
        else Or.inl hloc⟩⟩)
  have htag : Function.Injective tag := fun a b hab => Subtype.ext (by
    have hquo : a.val / M = b.val / M := congrArg (fun x => x.1.val) hab
    have hrem : a.val % M = b.val % M := (ZMod.natCast_eq_natCast_iff' ..).1 (iso.injective (funext fun p => by
      change ZMod.prodEquivPi sqp hcop (a.val : ZMod M) p = ZMod.prodEquivPi sqp hcop (b.val : ZMod M) p
      simp only [ZMod.prodEquivPi_apply, map_natCast]; exact (ZMod.natCast_eq_natCast_iff' ..).2 (congrArg (fun x => (x.2 p).val) hab)))
    rw [← Nat.div_add_mod a.val M, ← Nat.div_add_mod b.val M, hquo, hrem])
  have hc0 : A.card ≤ (N / M + 1) * K := by
    have hc := Fintype.card_le_of_injective tag htag
    change Fintype.card ↥A ≤ Fintype.card (Fin (N / M + 1) × ((p : ↥P) → ↥(allowed p.val))) at hc
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi] at hc
    simpa only [Fintype.card_coe, fun p : ↥P => card_allowed (hP p.val p.2), M, K, sqp] using hc
  have hM : 0 < M := prod_pos fun p _ => hS p
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hNp : (0 : ℝ) < N := by exact_mod_cast hM.trans_le hN
  have hNM : (1 : ℝ) ≤ (N : ℝ) / M := (le_div_iff₀ hMp).2 (by rw [one_mul]; exact_mod_cast hN)
  have hdiv : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := (le_div_iff₀ hMp).2 (by exact_mod_cast Nat.div_mul_le_self N M)
  have hprod : (K : ℝ) / M ≤ ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) := calc
    (K : ℝ) / M = ∏ p : ↥P, (((p.val ^ 2 - (p.val - 1) : ℕ) : ℝ) / (p.val : ℝ) ^ 2) := by dsimp [K, M, sqp]; push_cast; rw [prod_div_distrib]
    _ ≤ ∏ p : ↥P, (1 - 1 / (2 * (p.val : ℝ))) := prod_le_prod (fun _ _ => by positivity) fun p _ => by
      have hp := hP _ p.2; have hcast : (2 : ℝ) ≤ p.val := by exact_mod_cast hp.two_le
      rw [Nat.cast_sub ((Nat.sub_le ..).trans (Nat.le_self_pow (by decide) _)), Nat.cast_sub hp.pos]; push_cast; field_simp; nlinarith
    _ = ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) := prod_attach P fun p => (1 : ℝ) - 1 / (2 * p)
  have hc : (A.card : ℝ) ≤ (((N / M : ℕ) : ℝ) + 1) * K := by exact_mod_cast hc0
  calc (A.card : ℝ) / N ≤ (((N / M : ℕ) : ℝ) + 1) * K / N := by gcongr
    _ ≤ ((N : ℝ) / M + (N : ℝ) / M) * K / N := by gcongr
    _ = 2 * ((K : ℝ) / M) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by norm_num)

private def products (B N : ℕ) : Finset ℕ := (Icc B N).biUnion fun b => (Icc 1 (Nat.sqrt (N / b ^ 3))).image fun a => a ^ 2 * b ^ 3
private noncomputable def cW (b : ℕ) : ℝ := ((b : ℝ) ^ (3 / 2 : ℝ))⁻¹

lemma mem_products {a b B N : ℕ} (ha : 0 < a) (hb : 0 < b) (hbB : B ≤ b) (hab : a ^ 2 * b ^ 3 ≤ N) : a ^ 2 * b ^ 3 ∈ products B N :=
  mem_biUnion.2 ⟨b, mem_Icc.2 ⟨hbB, (Nat.le_self_pow (by decide : 3 ≠ 0) b).trans ((Nat.le_mul_of_pos_left _ (by positivity : 0 < a ^ 2)).trans hab)⟩,
    mem_image.2 ⟨a, mem_Icc.2 ⟨ha, Nat.le_sqrt'.2 ((Nat.le_div_iff_mul_le (by positivity)).2 hab)⟩, rfl⟩⟩

lemma card_products (B N : ℕ) (hB : 0 < B) : ((products B N).card : ℝ) ≤ Real.sqrt N * ∑ b ∈ Icc B N, cW b := by
  calc ((products B N).card : ℝ) ≤ ∑ b ∈ Icc B N, (((Icc 1 (Nat.sqrt (N / b ^ 3))).image fun a => a ^ 2 * b ^ 3).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ b ∈ Icc B N, (Nat.sqrt (N / b ^ 3) : ℝ) := sum_le_sum fun b _ => by exact_mod_cast card_image_le.trans (by simp [Nat.card_Icc])
    _ ≤ ∑ b ∈ Icc B N, Real.sqrt N * cW b := sum_le_sum fun b hb => by
      have hb' : (0 : ℝ) < b := by exact_mod_cast hB.trans_le (mem_Icc.1 hb).1
      have hreal : (Nat.sqrt (N / b ^ 3) : ℝ) ^ 2 ≤ (N : ℝ) / (b : ℝ) ^ 3 := (le_div_iff₀ (by positivity)).2 (by
        exact_mod_cast (Nat.mul_le_mul_right _ (Nat.sqrt_le' _)).trans (Nat.div_mul_le_self _ _))
      have h := Real.le_sqrt_of_sq_le hreal; rw [Real.sqrt_div (by positivity), div_eq_mul_inv] at h
      simpa only [show Real.sqrt ((b : ℝ) ^ 3) = (b : ℝ) ^ (3 / 2 : ℝ) by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hb'.le]; norm_num, cW] using h
    _ = _ := (mul_sum ..).symm

lemma fixed_form_bound (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (((range N).filter fun x => ∃ y z : ℕ, a * y ^ 2 + b * z ^ 2 = x).card : ℝ) ≤ ε * N := by
  let d := a * b
  have hsum := (not_summable_iff_tendsto_nat_atTop_of_nonneg (pW_nn d)).1 (not_summable_negP (by dsimp [d]; positivity))
  obtain ⟨K, hK⟩ := ((tendsto_atTop.1 hsum) (-2 * Real.log (ε / 2))).exists
  let P := (range K).filter (negP d); have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_filter.1 hp).2.1
  have hbig : -Real.log (ε / 2) ≤ ∑ p ∈ P, 1 / (2 * (p : ℝ)) := by
    rw [show (∑ p ∈ range K, pW d p) = ∑ p ∈ P, (p : ℝ)⁻¹ by simp only [pW, P, sum_filter]] at hK
    rw [← show (∑ p ∈ P, (p : ℝ)⁻¹) / 2 = ∑ p ∈ P, 1 / (2 * (p : ℝ)) by rw [sum_div]; exact sum_congr rfl fun _ _ => by rw [one_div, mul_inv]; ring]; linarith
  have hsmall : 2 * ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) ≤ ε := by
    have hle : (∏ p ∈ P, (1 - 1 / (2 * (p : ℝ)))) ≤ Real.exp (-(∑ p ∈ P, 1 / (2 * (p : ℝ)))) := by
      rw [← sum_neg_distrib, Real.exp_sum]
      exact prod_le_prod (fun p hp => by
        have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
        rw [sub_nonneg, div_le_one₀ (by linarith)]; linarith)
        fun p _ => by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / (2 * (p : ℝ))))
    calc _ ≤ 2 * Real.exp (-(∑ p ∈ P, 1 / (2 * (p : ℝ)))) := by gcongr
      _ ≤ 2 * Real.exp (Real.log (ε / 2)) := by gcongr; linarith
      _ = ε := by rw [Real.exp_log (by positivity)]; ring
  let M := ∏ p : ↥P, p.val ^ 2; have hM : 0 < M := prod_pos fun p _ => pow_pos (hP _ p.2).pos _
  filter_upwards [eventually_ge_atTop M] with N hn
  let A := (range N).filter fun x => ∃ y z : ℕ, a * y ^ 2 + b * z ^ 2 = x
  have hh := (finite_sieve_ratio P hP N hn A (filter_subset _ _) fun x hx p hp hpx => by
    obtain ⟨_, y, z, rfl⟩ := mem_filter.1 hx; exact nonres_sq (hP p hp) (by simpa [d] using (mem_filter.1 hp).2.2) hpx).trans hsmall
  exact (div_le_iff₀ (show (0 : ℝ) < N by exact_mod_cast hM.trans_le hn)).1 hh

end PowerfulSums

open PowerfulSums in
theorem OMA.solution : type_of% @Erdos940.erdos_940.variants.two := by
  let T : Set ℕ := {n | ∃ S : Multiset ℕ, S.card ≤ 2 ∧ (∀ s ∈ S, (2 : ℕ).Full s) ∧ n = S.sum}
  change T.HasDensity 0; rw [Set.HasDensity, Metric.tendsto_nhds]; intro ε hε
  have hcs : Summable cW := Real.summable_nat_rpow_inv.2 (by norm_num)
  have hcWnn (b : ℕ) : 0 ≤ cW b := by unfold cW; positivity
  have hT : 0 ≤ ∑' b : ℕ, cW b := tsum_nonneg hcWnn
  let C := 1 + ∑' b : ℕ, cW b; have hC : 0 < C := by dsimp [C]; linarith
  have hCbound (N : ℕ) (hN : 1 ≤ N) : ((insert 0 (products 1 N)).card : ℝ) ≤ C * Real.sqrt N := calc
    _ ≤ ((products 1 N).card : ℝ) + 1 := by exact_mod_cast card_insert_le 0 (products 1 N)
    _ ≤ Real.sqrt N * (∑' b : ℕ, cW b) + Real.sqrt N := add_le_add ((card_products 1 N (by decide)).trans
        (mul_le_mul_of_nonneg_left (hcs.sum_le_tsum _ fun b _ => hcWnn b) (Real.sqrt_nonneg _)))
        (Real.le_sqrt_of_sq_le (by exact_mod_cast (show 1 ^ 2 ≤ N by simpa using hN)))
    _ = _ := by dsimp [C]; ring
  let δ := ε / (4 * C); have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨s, hs⟩ := hcs.vanishing (Iio_mem_nhds hδ); obtain ⟨B₀, hB₀⟩ := exists_nat_subset_range s
  let B := max B₀ 2; have hB : 2 ≤ B := le_max_right _ _
  have htail (N : ℕ) : ((products B N).card : ℝ) ≤ δ * Real.sqrt N := (card_products B N (by omega)).trans (by
    rw [mul_comm δ]; exact mul_le_mul_of_nonneg_left (Set.mem_Iio.1 (hs (Icc B N) (disjoint_left.2 fun x hx hx' => by
      have := (mem_Icc.1 hx).1; have := mem_range.1 (hB₀ hx'); have : B₀ ≤ B := le_max_left _ _; omega))).le (Real.sqrt_nonneg _))
  let P := Ico 1 B ×ˢ Ico 1 B; let η := ε / (4 * (P.card + 1)); have hη : 0 < η := by dsimp [η]; positivity
  let forms (N : ℕ) (p : ℕ × ℕ) := (range N).filter fun x => ∃ y z : ℕ, p.1 ^ 3 * y ^ 2 + p.2 ^ 3 * z ^ 2 = x
  have hevent : ∀ᶠ N : ℕ in atTop, ∀ p ∈ P, ((forms N p).card : ℝ) ≤ η * N := (eventually_all_finset P).2 fun p hp =>
    have ⟨h₁, h₂⟩ := mem_product.1 hp; fixed_form_bound _ _ (pow_pos (mem_Ico.1 h₁).1 _) (pow_pos (mem_Ico.1 h₂).1 _) η hη
  filter_upwards [eventually_ge_atTop (1 : ℕ), hevent] with N hN hsmall
  let A := (range N).filter (· ∈ T); let Small := P.biUnion (forms N); let Large := products B N + insert 0 (products 1 N)
  have sc0 {x : ℕ} (hfull : (2 : ℕ).Full x) : ∃ a b : ℕ, 0 < b ∧ a ^ 2 * b ^ 3 = x ∧ (0 < a ∨ b = 1 ∧ x = 0) := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact ⟨0, 1, by decide, by simp, by simp⟩
    · obtain ⟨a, b, ha, hb, he⟩ := square_cube hx hfull; exact ⟨a, b, hb, he, Or.inl ha⟩
  have hcover : A ⊆ Small ∪ Large := fun x hx => by
    obtain ⟨hxN, S, hS, hfull, hsum⟩ := mem_filter.1 hx; have hxN' := mem_range.1 hxN
    have ⟨u, v, hu, hv, huv⟩ : ∃ u v : ℕ, (2 : ℕ).Full u ∧ (2 : ℕ).Full v ∧ u + v = S.sum := by
      rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h0 | h1 | h2
      · rw [Multiset.card_eq_zero.1 h0]; exact ⟨0, 0, Nat.Full.zero_right _, Nat.Full.zero_right _, by simp⟩
      · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 h1; exact ⟨a, 0, hfull a (by simp), Nat.Full.zero_right _, by simp⟩
      · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 h2; exact ⟨a, b, hfull a (by simp), hfull b (by simp), by simp⟩
    obtain ⟨a₁, b₁, hb₁, ha₁, hz₁⟩ := sc0 hu; obtain ⟨a₂, b₂, hb₂, ha₂, hz₂⟩ := sc0 hv
    have hsum' : u + v = x := huv.trans hsum.symm
    have hat₁ : u ∈ insert 0 (products 1 N) := hz₁.elim (fun hz => mem_insert_of_mem (ha₁ ▸ mem_products hz hb₁ hb₁ (by omega))) fun ⟨_, h⟩ => h ▸ mem_insert_self ..
    have hat₂ : v ∈ insert 0 (products 1 N) := hz₂.elim (fun hz => mem_insert_of_mem (ha₂ ▸ mem_products hz hb₂ hb₂ (by omega))) fun ⟨_, h⟩ => h ▸ mem_insert_self ..
    by_cases ht₁ : B ≤ b₁
    · exact mem_union_right _ (mem_add.2 ⟨u, ha₁ ▸ mem_products (hz₁.resolve_right (by omega)) hb₁ ht₁ (by omega), v, hat₂, hsum'⟩)
    by_cases ht₂ : B ≤ b₂
    · exact mem_union_right _ (mem_add.2 ⟨v, ha₂ ▸ mem_products (hz₂.resolve_right (by omega)) hb₂ ht₂ (by omega), u, hat₁, (add_comm v u).trans hsum'⟩)
    · exact mem_union_left _ (mem_biUnion.2 ⟨(b₁, b₂), mem_product.2 ⟨mem_Ico.2 ⟨hb₁, by omega⟩, mem_Ico.2 ⟨hb₂, by omega⟩⟩,
        mem_filter.2 ⟨hxN, a₁, a₂, by dsimp; rw [mul_comm _ (a₁ ^ 2), mul_comm _ (a₂ ^ 2), ha₁, ha₂, hsum']⟩⟩)
  have hsmall' : (Small.card : ℝ) ≤ (ε / 4) * N := calc
    (Small.card : ℝ) ≤ ∑ p ∈ P, ((forms N p).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _p ∈ P, η * N := sum_le_sum hsmall
    _ = (P.card : ℝ) * (η * N) := by simp
    _ ≤ (P.card + 1 : ℝ) * (η * N) := by gcongr; linarith
    _ = (ε / 4) * N := by dsimp [η]; field_simp
  have hlarge : (Large.card : ℝ) ≤ (ε / 4) * N := calc
    (Large.card : ℝ) ≤ ((products B N).card : ℝ) * (insert 0 (products 1 N)).card := by exact_mod_cast card_add_le
    _ ≤ (δ * Real.sqrt N) * (C * Real.sqrt N) := mul_le_mul (htail N) (hCbound N hN) (by positivity) (by positivity)
    _ = (δ * C) * (Real.sqrt N) ^ 2 := by ring
    _ = (ε / 4) * N := by rw [Real.sq_sqrt (by positivity)]; dsimp [δ]; field_simp
  have ha : (A.card : ℝ) ≤ (ε / 2) * N := by
    have hb : (A.card : ℝ) ≤ (Small.card : ℝ) + Large.card := by exact_mod_cast (card_le_card hcover).trans (card_union_le ..)
    linarith
  have hset : (A : Set ℕ) = T ∩ Set.Iio N := by ext x; simp [A, and_comm]
  have hpd : T.partialDensity Set.univ N = (A.card : ℝ) / N := by simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio, ← hset, Set.ncard_coe_finset]
  rw [Real.dist_eq, hpd, sub_zero, abs_of_nonneg (by positivity)]
  exact ((div_le_iff₀ (show (0 : ℝ) < N by exact_mod_cast hN)).2 ha).trans_lt (by linarith)
